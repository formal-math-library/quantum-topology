/-
Coloured resolutions that are plain outside a disc, copied into another completion.
-/
import Canon.Lemmas.FloerLinks.Locality.Rigid
import Canon.Lemmas.FloerLinks.Sweep.DotSlide

/-!
# Copies of the inside of a coloured resolution

A coloured resolution is plain outside a disc when it is oriented at the crossings outside and has
one pigment on every segment that leaves.  In another diagram with the same tangle inside it has
exactly one copy that is plain outside with the same pigment, with the same choices and pigments
inside, and the copy keeps the pigments of both strands at a crossing when it does.

## Main definitions

* `FloerLinks.Locality.IsPlainOutside`: oriented and of one pigment outside.
* `FloerLinks.Locality.IsInnerCopy`: the same choices and pigments inside.

## Main results

* `FloerLinks.Locality.mem_interior_of_isVertex`: all vertices are inside.
* `FloerLinks.Locality.exists_innerCopy`: **the copy.**
* `FloerLinks.Locality.IsInnerCopy.unique`: there is one only.
* `FloerLinks.Locality.slideWeight_innerCopy`: it keeps the pigments at the crossings.
-/

open GlFoam GlFoam.DrawnDiagram FoamCat FloerLinks.OneLine
open FloerLinks.RootValue FloerLinks.Monochrome FloerLinks.Sweep

noncomputable section

namespace FloerLinks.Locality

set_option maxSynthPendingDepth 3

variable {N : ℕ} {D E : DrawnDiagram} {U : Set (ℝ × ℝ)} {m m' : ℕ} {a : Fin N} {Γ Δ : PlaneWeb}

/-- The coloured resolution is oriented at the first `m` crossings and one pigment colours every
segment that leaves the disc. -/
def IsPlainOutside (U : Set (ℝ × ℝ)) (m : ℕ) (a : Fin N) (x : Coloured N D) : Prop :=
  (∀ c : Fin D.numCrossings, (c : ℕ) < m → (x.1 c : ℕ) = 0) ∧
    ∀ e, LeavesDisc U (D.resolution x.1) e → x.2.1 e = {a}

/-- The coloured resolutions make the same choices inside and have the same pigments there. -/
def IsInnerCopy (U : Set (ℝ × ℝ)) (m m' : ℕ) (x : Coloured N D) (y : Coloured N E) : Prop :=
  (∀ i, innerState D m x.1 i = innerState E m' y.1 i) ∧ SameInnerColours U x.2.1 y.2.1

/-- Being a copy is symmetric. -/
theorem IsInnerCopy.symm {x : Coloured N D} {y : Coloured N E} (h : IsInnerCopy U m m' x y) :
    IsInnerCopy U m' m y x :=
  ⟨fun i => (h.1 i).symm,
    fun i j h₁ h₂ q₁ q₂ => (h.2 j i (q₁ ▸ h₁) (q₂ ▸ h₂) q₁.symm q₂.symm).symm⟩

/-- The oriented resolution of one pigment, as a coloured resolution. -/
abbrev orientedColoured (hD : D.IsUncoloured) (a : Fin N) : Coloured N D :=
  ⟨orientedState D, monochromeColouring hD a⟩

/-- It is plain outside. -/
theorem isPlainOutside_orientedColoured (hD : D.IsUncoloured) :
    IsPlainOutside U m a (orientedColoured hD a) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The oriented resolutions of one pigment are copies. -/
theorem isInnerCopy_orientedColoured (hD : D.IsUncoloured) (hE : E.IsUncoloured) :
    IsInnerCopy U m m' (orientedColoured hD a) (orientedColoured hE a) :=
  ⟨fun i => (innerState_orientedState i).trans (innerState_orientedState i).symm,
    fun _ _ _ _ _ _ => rfl⟩

/-- A piece of a crossing outside leaves the disc, one of a crossing inside lies in it. -/
theorem piece_leaves_iff (hU : Convex ℝ U) (hint : (interior U).Nonempty) (hD : FitsDisc D U m)
    (c : Fin D.numCrossings) (k : Fin 8) :
    (D.pieceTail (.inr (c, k)) ∉ U ∨ D.pieceHead (.inr (c, k)) ∉ U) ↔ (c : ℕ) < m := by
  constructor
  · intro h
    by_contra hge
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hD.2.2.2 c (not_lt.1 hge)
    have hsub : convexHull ℝ (corners D c) ⊆ U := convexHull_min (by
      rintro y (rfl | rfl | rfl | rfl) <;> assumption) hU
    exact h.elim (fun q => q (hsub (D.node_mem_hull c _))) fun q =>
      q (hsub (D.node_mem_hull c _))
  · intro hc
    exact (piece_mem_interior c k).1.imp (notMem_of_mem_interior hU hint (hD.2.2.1 c hc))
      (notMem_of_mem_interior hU hint (hD.2.2.1 c hc))

/-- Segments of thickness above one are middles of crossings inside where the outside is
oriented. -/
theorem thickness_le_one_or_interior (hU : Convex ℝ U) (hDu : D.IsUncoloured)
    (hD : FitsDisc D U m) {r : D.State}
    (hr : ∀ c : Fin D.numCrossings, (c : ℕ) < m → (r c : ℕ) = 0)
    (e : Fin (D.resolution r).numEdges) :
    (D.resolution r).thickness e ≤ 1 ∨
      ((D.resolution r).tail e ∈ interior U ∧ (D.resolution r).head e ∈ interior U) := by
  show D.pieceThickness r (D.pieceAt r e) ≤ 1 ∨
    (D.pieceTail (D.pieceAt r e) ∈ interior U ∧ D.pieceHead (D.pieceAt r e) ∈ interior U)
  generalize D.pieceAt r e = x
  rcases x with g | ⟨c, k⟩
  · refine Or.inl ?_
    simp only [DrawnDiagram.pieceThickness, Sum.elim_inl]
    split_ifs <;> simp [hDu g]
  rw [FoamCat.pieceThickness_ladder hDu]
  have hs := choice_le_one hDu r c
  by_cases hc : (c : ℕ) < m
  · rw [hr c hc]
    exact Or.inl (by fin_cases k <;> simp [ladderLabel])
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hD.2.2.2 c (not_lt.1 hc)
  have hsub : convexHull ℝ (corners D c) ⊆ U := convexHull_min (by
    rintro y (rfl | rfl | rfl | rfl) <;> assumption) hU
  by_cases hk : k = 2
  · subst hk
    exact Or.inr ⟨interior_mono hsub (node_mem_interior c (k := ladderSource 2) (by decide)),
      interior_mono hsub (node_mem_interior c (k := ladderTarget 2) (by decide))⟩
  · refine Or.inl ?_
    fin_cases k <;> first
      | exact absurd rfl hk
      | (simp [ladderLabel]; done)
      | (simp [ladderLabel]; omega)

/-- **Where the outside is oriented all vertices are inside.** -/
theorem mem_interior_of_isVertex (hU : Convex ℝ U) (hDu : D.IsUncoloured) (hD : FitsDisc D U m)
    {r : D.State} (hr : ∀ c : Fin D.numCrossings, (c : ℕ) < m → (r c : ℕ) = 0) {p : ℝ × ℝ}
    (hv : (D.resolution r).IsVertex p) : p ∈ interior U := by
  classical
  have hc : ((D.resolution r).segmentsThrough p).card = 3 := by
    rw [PlaneWeb.IsVertex] at hv
    convert hv using 2
    ext e
    simp [PlaneWeb.mem_segmentsThrough]
  obtain ⟨g, b, c, hA, -, -, -, -, hth⟩ := PlaneWeb.exists_split hc
  have := (D.resolution r).thickness_pos b
  have := (D.resolution r).thickness_pos c
  rcases thickness_le_one_or_interior hU hDu hD hr g with h | ⟨h₁, h₂⟩
  · omega
  · rcases PlaneWeb.mem_segmentsThrough.1 (show g ∈ (D.resolution r).segmentsThrough p by
      simp [hA]) with h | h
    exacts [h ▸ h₁, h ▸ h₂]

/-- **A resolution oriented outside ends in arcs on the rim.** -/
theorem isArcEnd_of_plain (hU : StrictConvex ℝ U) (hint : (interior U).Nonempty)
    (hDu : D.IsUncoloured) (hD : FitsDisc D U m) {r : D.State}
    (hr : ∀ c : Fin D.numCrossings, (c : ℕ) < m → (r c : ℕ) = 0) :
    IsArcEnd U (D.resolution r) :=
  ⟨fun e => (isClearOutside_resolution hU.convex hint hD
    (hasClearSegments_of_strictConvex hU hD) r e).imp id And.left,
    fun _ _ hp hv => hp (mem_interior_of_isVertex hU.convex hDu hD hr hv)⟩

/-- A segment leaving the disc has thickness one where the outside is oriented. -/
theorem thickness_eq_one_of_leaves (hU : Convex ℝ U) (hDu : D.IsUncoloured) (hD : FitsDisc D U m)
    {r : D.State} (hr : ∀ c : Fin D.numCrossings, (c : ℕ) < m → (r c : ℕ) = 0)
    {e : Fin (D.resolution r).numEdges} (he : LeavesDisc U (D.resolution r) e) :
    (D.resolution r).thickness e = 1 := by
  have := (D.resolution r).thickness_pos e
  rcases thickness_le_one_or_interior hU hDu hD hr e with h | ⟨h₁, h₂⟩
  · omega
  · exact (he.elim (· (interior_subset h₁)) (· (interior_subset h₂))).elim

open Classical in
/-- **Colourings carry over the inside:** where two webs are one inside the disc and end in arcs
on its rim, a colouring of one with one pigment outside gives one of the other. -/
theorem exists_colouring_inner (hΓ : IsArcEnd U Γ) (hΔ : IsArcEnd U Δ)
    (hin : innerSegments U Γ = innerSegments U Δ)
    (hthin : ∀ e, LeavesDisc U Γ e → Γ.thickness e = 1)
    {γ : Fin Δ.numEdges → Finset (Fin N)} (hγ : Δ.IsColouring γ)
    (hout : ∀ e, LeavesDisc U Δ e → γ e = {a}) :
    ∃ δ, Γ.IsColouring δ ∧ SameInnerColours U δ γ ∧ ∀ e, LeavesDisc U Γ e → δ e = {a} := by
  have tw : ∀ i, ¬ LeavesDisc U Γ i → ∃ j, Δ.tail j = Γ.tail i ∧ Δ.head j = Γ.head i ∧
      Δ.thickness j = Γ.thickness i := fun i hi => by
    rw [LeavesDisc, not_or, not_not, not_not] at hi
    obtain ⟨j, -, -, e⟩ := hin.subset (⟨i, hi.1, hi.2, rfl⟩ :
      (Γ.tail i, Γ.head i, Γ.thickness i) ∈ innerSegments U Γ)
    simp only [Prod.mk.injEq] at e
    exact ⟨j, e.1.symm, e.2.1.symm, e.2.2.symm⟩
  have tw' : ∀ j, ¬ LeavesDisc U Δ j → ∃ i, Γ.tail i = Δ.tail j ∧ Γ.head i = Δ.head j ∧
      Γ.thickness i = Δ.thickness j := fun j hj => by
    rw [LeavesDisc, not_or, not_not, not_not] at hj
    obtain ⟨i, -, -, e⟩ := hin.symm.subset (⟨j, hj.1, hj.2, rfl⟩ :
      (Δ.tail j, Δ.head j, Δ.thickness j) ∈ innerSegments U Δ)
    simp only [Prod.mk.injEq] at e
    exact ⟨i, e.1.symm, e.2.1.symm, e.2.2.symm⟩
  obtain ⟨δ, hδo, hδi⟩ : ∃ δ : Fin Γ.numEdges → Finset (Fin N),
      (∀ e, LeavesDisc U Γ e → δ e = {a}) ∧
      ∀ e, ¬ LeavesDisc U Γ e → ∀ j, Δ.tail j = Γ.tail e → Δ.head j = Γ.head e → δ e = γ j := by
    refine ⟨fun e => if he : LeavesDisc U Γ e then {a} else γ (tw e he).choose,
      fun e he => dif_pos he, fun e he j h₁ h₂ => ?_⟩
    obtain ⟨q₁, q₂, -⟩ := (tw e he).choose_spec
    simp only [dif_neg he]
    exact congrArg γ (PlaneWeb.eq_of_ends _ (by rw [q₁, q₂, h₁, h₂]))
  refine ⟨δ, PlaneWeb.isColouring_iff_sum.2 ⟨fun e => ?_, fun p i => ?_⟩,
    fun e j h₁ h₂ q₁ q₂ => hδi e (fun h => h.elim (· h₁) (· h₂)) j q₁ q₂, hδo⟩
  · by_cases he : LeavesDisc U Γ e
    · rw [hδo e he, Finset.card_singleton, hthin e he]
    · obtain ⟨j, q₁, q₂, q₃⟩ := tw e he
      rw [hδi e he j q₁ q₂, hγ.1 j, q₃]
  -- a point where all segments carry one set of pigments passes it on
  have uniform : ∀ s : Finset (Fin N), (∀ e, Γ.tail e = p ∨ Γ.head e = p → δ e = s) →
      (∀ e, Γ.tail e = p ∨ Γ.head e = p → Γ.thickness e = s.card) →
      ∑ e, (if i ∈ δ e then (1 : ℤ) else 0) *
        ((if Γ.head e = p then 1 else 0) - if Γ.tail e = p then 1 else 0) = 0 := by
    intro s hs hth
    rcases Nat.eq_zero_or_pos s.card with h0 | h0
    · refine Finset.sum_eq_zero fun e _ => ?_
      by_cases hep : Γ.tail e = p ∨ Γ.head e = p
      · exact absurd ((hth e hep).trans h0) (Γ.thickness_pos e).ne'
      · rw [not_or] at hep
        simp [hep.1, hep.2]
    have hf := congrArg (fun n : ℕ => (n : ℤ)) (Γ.flow p)
    simp only [Nat.cast_sum, Finset.sum_filter] at hf
    refine (mul_eq_zero.1 (show (s.card : ℤ) * ∑ e, (if i ∈ δ e then (1 : ℤ) else 0) *
        ((if Γ.head e = p then 1 else 0) - if Γ.tail e = p then 1 else 0) = 0 from ?_)).resolve_left
      (by omega)
    rw [Finset.mul_sum, Finset.sum_congr rfl fun e _ => show (s.card : ℤ) *
        ((if i ∈ δ e then (1 : ℤ) else 0) *
          ((if Γ.head e = p then 1 else 0) - if Γ.tail e = p then 1 else 0)) =
        (if i ∈ s then (1 : ℤ) else 0) * ((if Γ.head e = p then (Γ.thickness e : ℤ) else 0) -
          if Γ.tail e = p then (Γ.thickness e : ℤ) else 0) by
      by_cases hep : Γ.tail e = p ∨ Γ.head e = p
      · rw [hs e hep, hth e hep]
        split_ifs <;> ring
      · rw [not_or] at hep
        simp [hep.1, hep.2], ← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [show (∑ e, if Γ.head e = p then (Γ.thickness e : ℤ) else 0) =
      ∑ e, if Γ.tail e = p then (Γ.thickness e : ℤ) else 0 by simpa using hf, sub_self, mul_zero]
  by_cases hpint : p ∈ interior U
  · -- inside, the segments at the point are those of the other web
    have inner : ∀ {A : PlaneWeb}, IsArcEnd U A → ∀ e, A.tail e = p ∨ A.head e = p →
        ¬ LeavesDisc U A e := fun {A} hA e he hl => by
      refine hA.notMem_interior hl (p := p) ?_ hpint
      rcases he with h | h <;> rw [← h]
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    choose φ hφ₁ hφ₂ hφ₃ using tw
    refine Eq.trans (Finset.sum_subset (Finset.subset_univ
      (Finset.univ.filter fun e => Γ.tail e = p ∨ Γ.head e = p)) fun e _ he => ?_).symm
      (Eq.trans ?_ ((PlaneWeb.isColouring_iff_sum.1 hγ).2 p i))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at he
      simp [he.1, he.2]
    refine Eq.trans ?_ (Finset.sum_subset (Finset.subset_univ
      (Finset.univ.filter fun e => Δ.tail e = p ∨ Δ.head e = p)) fun e _ he => ?_)
    swap
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at he
      simp [he.1, he.2]
    refine Finset.sum_bij (fun e he => φ e (inner hΓ e (Finset.mem_filter.1 he).2))
      (fun e he => ?_) (fun e he f hf hef => ?_) (fun j hj => ?_) fun e he => ?_
    · rw [Finset.mem_filter, hφ₁, hφ₂]
      exact ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2⟩
    · have g₁ := hφ₁ e (inner hΓ e (Finset.mem_filter.1 he).2)
      have g₂ := hφ₂ e (inner hΓ e (Finset.mem_filter.1 he).2)
      rw [hef, hφ₁] at g₁
      rw [hef, hφ₂] at g₂
      exact PlaneWeb.eq_of_ends _ (by simp only [g₁, g₂])
    · obtain ⟨k, q₁, q₂, -⟩ := tw' j (inner hΔ j (Finset.mem_filter.1 hj).2)
      have hk : k ∈ Finset.univ.filter fun e => Γ.tail e = p ∨ Γ.head e = p := by
        rw [Finset.mem_filter, q₁, q₂]
        exact ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2⟩
      exact ⟨k, hk, PlaneWeb.eq_of_ends _ (by rw [hφ₁, hφ₂, q₁, q₂])⟩
    · rw [hδi e (inner hΓ e (Finset.mem_filter.1 he).2) _ (hφ₁ _ _) (hφ₂ _ _), hφ₁, hφ₂]
  by_cases hall : ∀ e, Γ.tail e = p ∨ Γ.head e = p → LeavesDisc U Γ e
  · exact uniform {a} (fun e he => hδo e (hall e he))
      fun e he => by rw [Finset.card_singleton, hthin e (hall e he)]
  -- on the rim an inner segment goes on in one other
  push Not at hall
  obtain ⟨f, hf, hfin⟩ := hall
  have hpU : p ∈ U := by
    rw [LeavesDisc, not_or, not_not, not_not] at hfin
    rcases hf with h | h
    exacts [h ▸ hfin.1, h ▸ hfin.2]
  have two : ∀ {A : PlaneWeb}, IsArcEnd U A → ∀ g, g ∈ A.segmentsThrough p →
      (A.segmentsThrough p).card = 2 := fun {A} hA g hg => by
    have hdeg := A.degree p ((PlaneWeb.mem_segmentsThrough.1 hg).imp (fun h => ⟨g, h⟩)
      fun h => ⟨g, h⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdeg
    exact hdeg.resolve_right (hA.not_isVertex p hpU hpint)
  have hfp := PlaneWeb.mem_segmentsThrough.2 hf
  obtain ⟨g, hA, hfg, -, hth⟩ := PlaneWeb.exists_opposite hfp (two hΓ f hfp)
  have hgp : g ∈ Γ.segmentsThrough p := by simp [hA]
  obtain ⟨f', q₁, q₂, q₃⟩ := tw f hfin
  have hfp' : f' ∈ Δ.segmentsThrough p :=
    PlaneWeb.mem_segmentsThrough.2 (by rw [q₁, q₂]; exact hf)
  obtain ⟨g', hA', hfg', -, -⟩ := PlaneWeb.exists_opposite hfp' (two hΔ f' hfp')
  have hgp' : g' ∈ Δ.segmentsThrough p := by simp [hA']
  have heq : δ g = γ f' := by
    by_cases hg : LeavesDisc U Γ g
    · rw [hδo g hg]
      by_cases hg' : LeavesDisc U Δ g'
      · rw [← hout g' hg']
        exact hγ.eq_of_card_two hfp' (two hΔ f' hfp') g' hgp'
      · exfalso
        obtain ⟨k, r₁, r₂, -⟩ := tw' g' hg'
        have hk : k ∈ Γ.segmentsThrough p := PlaneWeb.mem_segmentsThrough.2 (by
          rw [r₁, r₂]; exact PlaneWeb.mem_segmentsThrough.1 hgp')
        rw [hA, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact hfg' (PlaneWeb.eq_of_ends _ (by rw [q₁, q₂, ← r₁, ← r₂]))
        · exact hg' (by rw [LeavesDisc, ← r₁, ← r₂]; exact hg)
    · obtain ⟨k, r₁, r₂, -⟩ := tw g hg
      rw [hδi g hg k r₁ r₂]
      exact hγ.eq_of_card_two hfp' (two hΔ f' hfp') k
        (PlaneWeb.mem_segmentsThrough.2 (by rw [r₁, r₂]; exact PlaneWeb.mem_segmentsThrough.1 hgp))
  refine uniform (γ f') (fun e he => ?_) fun e he => ?_
  all_goals
    have hmem := PlaneWeb.mem_segmentsThrough.2 he
    rw [hA, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
  exacts [hδi _ hfin f' q₁ q₂, heq, by rw [hγ.1 f', q₃], by rw [hγ.1 f', q₃, hth]]

open Classical in
/-- **A coloured resolution plain outside has a copy** in a diagram with the same inside. -/
theorem exists_innerCopy (hU : StrictConvex ℝ U) (hint : (interior U).Nonempty)
    (hDu : D.IsUncoloured) (hEu : E.IsUncoloured) (hD : FitsDisc D U m) (hE : FitsDisc E U m')
    (hs : SameInside D E U m m') {x : Coloured N E} (hx : IsPlainOutside U m' a x) :
    ∃ x₀ : Coloured N D, IsPlainOutside U m a x₀ ∧ IsInnerCopy U m m' x₀ x := by
  have hn := hs.2.1
  let r : D.State := fun c => if (c : ℕ) < m then 0 else
    ⟨innerState E m' x.1 ((c : ℕ) - m), by
      rw [innerState]
      split_ifs with h
      · have := choice_le_one hEu x.1 ⟨m' + ((c : ℕ) - m), h⟩
        simp [DrawnDiagram.leftColour, DrawnDiagram.rightColour, hDu _]
        omega
      · exact Nat.succ_pos _⟩
  have hr : ∀ c : Fin D.numCrossings, (c : ℕ) < m → (r c : ℕ) = 0 := fun c hc => by
    simp [r, hc]
  have hi : ∀ i, innerState D m r i = innerState E m' x.1 i := fun i => by
    rw [innerState]
    split_ifs with h
    · simp [r]
    · rw [innerState, dif_neg (by omega)]
  obtain ⟨δ, hδ, hcol, hδo⟩ := exists_colouring_inner (isArcEnd_of_plain hU hint hDu hD hr)
    (isArcEnd_of_plain hU hint hEu hE hx.1)
    (innerSegments_resolution_congr hU.convex hint hDu hEu hs hD hE r x.1 hi)
    (fun e he => thickness_eq_one_of_leaves hU.convex hDu hD hr he)
    (Finset.mem_filter.1 x.2.2).2 hx.2
  exact ⟨⟨r, δ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hδ⟩⟩, ⟨hr, hδo⟩, hi, hcol⟩

/-- **There is one copy only.** -/
theorem IsInnerCopy.unique (hU : Convex ℝ U) (hint : (interior U).Nonempty)
    (hDu : D.IsUncoloured) (hEu : E.IsUncoloured) (hD : FitsDisc D U m) (hE : FitsDisc E U m')
    (hs : SameInside D E U m m') {x : Coloured N E} {x₀ x₁ : Coloured N D}
    (h₀ : IsInnerCopy U m m' x₀ x) (h₁ : IsInnerCopy U m m' x₁ x)
    (hp₀ : IsPlainOutside U m a x₀) (hp₁ : IsPlainOutside U m a x₁) : x₀ = x₁ := by
  obtain ⟨r₀, δ₀⟩ := x₀
  obtain ⟨r₁, δ₁⟩ := x₁
  obtain rfl : r₀ = r₁ := funext fun c => Fin.ext <| by
    by_cases hc : (c : ℕ) < m
    · exact (hp₀.1 c hc).trans (hp₁.1 c hc).symm
    · have e := (h₀.1 ((c : ℕ) - m)).trans (h₁.1 ((c : ℕ) - m)).symm
      have hlt : m + ((c : ℕ) - m) < D.numCrossings := by omega
      rw [innerState, innerState, dif_pos hlt, dif_pos hlt,
        show (⟨m + ((c : ℕ) - m), hlt⟩ : Fin D.numCrossings) = c from
          Fin.ext (by simp only; omega)] at e
      exact e
  refine congrArg _ (Subtype.ext (funext fun e => ?_))
  by_cases he : LeavesDisc U (D.resolution r₀) e
  · exact (hp₀.2 e he).trans (hp₁.2 e he).symm
  · rw [LeavesDisc, not_or, not_not, not_not] at he
    obtain ⟨j, -, -, q⟩ := (innerSegments_resolution_congr hU hint hDu hEu hs hD hE r₀ x.1
      h₀.1).subset (⟨e, he.1, he.2, rfl⟩ :
      ((D.resolution r₀).tail e, (D.resolution r₀).head e, (D.resolution r₀).thickness e) ∈
        innerSegments U (D.resolution r₀))
    simp only [Prod.mk.injEq] at q
    exact (h₀.2 e j he.1 he.2 q.1.symm q.2.1.symm).trans
      (h₁.2 e j he.1 he.2 q.1.symm q.2.1.symm).symm

/-- **The copy keeps the pigments at the crossings.** -/
theorem slideWeight_innerCopy (hU : Convex ℝ U) (hint : (interior U).Nonempty)
    (hDu : D.IsUncoloured) (hEu : E.IsUncoloured) (hD : FitsDisc D U m)
    (hs : SameInside D E U m m') {x₀ : Coloured N D} {x : Coloured N E}
    (h : IsInnerCopy U m m' x₀ x) (hp : IsPlainOutside U m a x₀)
    (hx : ∀ c, slideWeight c x = 0) (c : Fin D.numCrossings) : slideWeight c x₀ = 0 := by
  rw [slideWeight_eq_zero_iff hDu]
  by_cases hc : (c : ℕ) < m
  · have key : ∀ k : Fin 8, D.pieceThickness x₀.1 (.inr (c, k)) ≠ 0 →
        pigments x₀ (.inr (c, k)) = {a} := fun k hk => by
      obtain ⟨e, he⟩ := D.exists_pieceAt hk
      rw [pigments, ← he]
      refine (D.pieceColour_pieceAt x₀.2.1 e).trans ?_
      refine hp.2 e ?_
      show D.pieceTail (D.pieceAt x₀.1 e) ∉ U ∨ D.pieceHead (D.pieceAt x₀.1 e) ∉ U
      rw [he]
      exact (piece_leaves_iff hU hint hD c k).2 hc
    rw [key 0 (by rw [thickness_end hDu _ _ (by decide)]; exact one_ne_zero),
      key 6 (by rw [thickness_end hDu _ _ (by decide)]; exact one_ne_zero)]
  obtain ⟨c', hc', -, q₁, q₂, q₃, q₄⟩ := exists_crossing_of_sameInside hs (not_lt.1 hc)
  obtain ⟨hnode, -⟩ := node_congr q₁ q₂ q₃ q₄
  have key : ∀ k : Fin 8, k = 0 ∨ k = 1 ∨ k = 6 ∨ k = 7 →
      pigments x₀ (.inr (c, k)) = pigments x (.inr (c', k)) := fun k hk => by
    obtain ⟨e, he⟩ := D.exists_pieceAt (r := x₀.1) (x := .inr (c, k))
      (by rw [thickness_end hDu _ _ hk]; exact one_ne_zero)
    obtain ⟨e', he'⟩ := E.exists_pieceAt (r := x.1) (x := .inr (c', k))
      (by rw [thickness_end hEu _ _ hk]; exact one_ne_zero)
    have hin := mt (piece_leaves_iff hU hint hD c k).1 hc
    rw [not_or, not_not, not_not] at hin
    rw [pigments, pigments, ← he, ← he']
    refine (D.pieceColour_pieceAt x₀.2.1 e).trans
      (Eq.trans ?_ (E.pieceColour_pieceAt x.2.1 e').symm)
    refine h.2 e e' ?_ ?_ ?_ ?_
    · show D.pieceTail (D.pieceAt x₀.1 e) ∈ U
      rw [he]
      exact hin.1
    · show D.pieceHead (D.pieceAt x₀.1 e) ∈ U
      rw [he]
      exact hin.2
    · show E.pieceTail (E.pieceAt x.1 e') = D.pieceTail (D.pieceAt x₀.1 e)
      rw [he, he']
      exact (congrFun hnode _).symm
    · show E.pieceHead (E.pieceAt x.1 e') = D.pieceHead (D.pieceAt x₀.1 e)
      rw [he, he']
      exact (congrFun hnode _).symm
  rw [key 0 (by decide), key 6 (by decide)]
  exact (slideWeight_eq_zero_iff hEu).1 (hx c')

end FloerLinks.Locality
