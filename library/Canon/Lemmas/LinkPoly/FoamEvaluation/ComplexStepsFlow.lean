/-
The pigments of two successive membrane foams round one quadrilateral.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepsEuler

/-!
# The pigments of two successive steps

If two steps round one quadrilateral never reverse a side, the two membranes have different
pigments; the sides of the middle web carry one of them and not both, those of the outer webs
both or neither.  No other segment at a corner of the quadrilateral carries just one of them.

* `GlFoam.pigmentFlow_two_steps`: the sides of the three webs.
* `GlFoam.eulerChar_bichrome_two_steps`: the bichrome surfaces of the two membrane foams.
* `GlFoam.not_bichrome_of_corner`, `GlFoam.isSide_of_bichrome`: the segments at the corners.
-/

namespace GlFoam

open Triangulation

variable {N : ℕ}

namespace PlaneWeb

variable {Γ : PlaneWeb} {γ : Fin Γ.numEdges → Finset (Fin N)}

/-- A flow along a pair against which no segment runs is zero or one. -/
theorem pigmentFlow_mem_of_forward {p q : ℝ × ℝ} (h : ∀ e, ¬ (Γ.tail e = q ∧ Γ.head e = p))
    (i : Fin N) : 0 ≤ Γ.pigmentFlow γ i p q ∧ Γ.pigmentFlow γ i p q ≤ 1 := by
  by_cases hex : ∃ e, Γ.tail e = p ∧ Γ.head e = q
  · obtain ⟨e, rfl, rfl⟩ := hex
    rw [pigmentFlow_eq]
    split_ifs <;> simp
  · rw [pigmentFlow_eq_zero _ _ _ fun e he =>
      (Sym2.eq_iff.1 he).elim (fun he => hex ⟨e, he⟩) (h e)]
    simp

/-- A pigment other than the two passes on a curve of two pigments. -/
theorem IsColouring.exists_ne_bichrome (h : Γ.IsColouring γ) {i j : Fin N} {p : ℝ × ℝ}
    {e : Fin Γ.numEdges} (he : Γ.tail e = p ∨ Γ.head e = p) (hb : ¬ (i ∈ γ e ↔ j ∈ γ e)) :
    ∃ e', e' ≠ e ∧ (Γ.tail e' = p ∨ Γ.head e' = p) ∧ ¬ (i ∈ γ e' ↔ j ∈ γ e') := by
  wlog hi : i ∈ γ e generalizing i j
  · obtain ⟨e', h₁, h₂, h₃⟩ := this (i := j) (j := i) (fun h => hb h.symm) (by tauto)
    exact ⟨e', h₁, h₂, fun h => h₃ h.symm⟩
  have hj : j ∉ γ e := fun hj => hb ⟨fun _ => hj, fun _ => hi⟩
  have hne := Γ.tail_ne_head
  rcases he with he | he
  · obtain ⟨y, hy, hiy⟩ := (h.2.2.2 p i).2 ⟨e, he, hi⟩
    by_cases hjy : j ∈ γ y
    · obtain ⟨z, hz, hjz⟩ := (h.2.2.2 p j).1 ⟨y, hy, hjy⟩
      have hze : z ≠ e := fun e' => hj (e' ▸ hjz)
      refine ⟨z, hze, Or.inl hz, fun hiff => ?_⟩
      exact Finset.disjoint_left.1 (h.2.2.1 z e hze (hz.trans he.symm)) (hiff.2 hjz) hi
    · exact ⟨y, fun e' => hne e (he.trans (e' ▸ hy).symm), Or.inr hy,
        fun hiff => hjy (hiff.1 hiy)⟩
  · obtain ⟨y, hy, hiy⟩ := (h.2.2.2 p i).1 ⟨e, he, hi⟩
    by_cases hjy : j ∈ γ y
    · obtain ⟨z, hz, hjz⟩ := (h.2.2.2 p j).2 ⟨y, hy, hjy⟩
      have hze : z ≠ e := fun e' => hj (e' ▸ hjz)
      refine ⟨z, hze, Or.inr hz, fun hiff => ?_⟩
      exact Finset.disjoint_left.1 (h.2.1 z e hze (hz.trans he.symm)) (hiff.2 hjz) hi
    · exact ⟨y, fun e' => hne e ((e' ▸ hy).trans he.symm), Or.inl hy,
        fun hiff => hjy (hiff.1 hiy)⟩

/-- No three segments at a point carry exactly one of two pigments each. -/
theorem IsColouring.not_three_bichrome (h : Γ.IsColouring γ) {i j : Fin N} {p : ℝ × ℝ}
    {a b c : Fin Γ.numEdges} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : Γ.tail a = p ∨ Γ.head a = p) (hb : Γ.tail b = p ∨ Γ.head b = p)
    (hc : Γ.tail c = p ∨ Γ.head c = p) :
    ¬ (¬ (i ∈ γ a ↔ j ∈ γ a) ∧ ¬ (i ∈ γ b ↔ j ∈ γ b) ∧ ¬ (i ∈ γ c ↔ j ∈ γ c)) := by
  classical
  have h3 : ({a, b, c} : Finset (Fin Γ.numEdges)).card = 3 :=
    Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hsub : ({a, b, c} : Finset (Fin Γ.numEdges)) ⊆ Γ.segmentsThrough p := by
    simp [Finset.insert_subset_iff, mem_segmentsThrough, ha, hb, hc]
  have hcard : (Γ.segmentsThrough p).card = 3 := by
    have := Finset.card_le_card hsub
    rcases card_segmentsThrough (mem_segmentsThrough.2 ha) with h' | h' <;> omega
  obtain ⟨x, y, z, hA, -, hyz, -, hor, -⟩ := exists_split hcard
  rintro ⟨h₁, h₂, h₃⟩
  have hall : ∀ e ∈ Γ.segmentsThrough p, ¬ (i ∈ γ e ↔ j ∈ γ e) := fun e he => by
    rw [← Finset.eq_of_subset_of_card_le hsub (by omega)] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption
  have hx := hall x (by simp [hA]); have hy := hall y (by simp [hA]); have hz := hall z (by simp [hA])
  obtain ⟨hi, hi'⟩ := h.mem_thick_iff hA hyz hor i
  obtain ⟨hj, hj'⟩ := h.mem_thick_iff hA hyz hor j
  rw [hi, hj] at hx
  clear hall h₁ h₂ h₃ hi hj
  by_cases i ∈ γ y <;> by_cases i ∈ γ z <;> by_cases j ∈ γ y <;> simp_all

/-- The bichrome pairs depend on the differences of the flows only. -/
theorem bichromePairs_eq {Γ' : PlaneWeb} {γ' : Fin Γ'.numEdges → Finset (Fin N)} {i j : Fin N}
    (h : ∀ p q, Γ'.pigmentFlow γ' i p q - Γ'.pigmentFlow γ' j p q =
      Γ.pigmentFlow γ i p q - Γ.pigmentFlow γ j p q) :
    Γ'.bichromePairs γ' i j = Γ.bichromePairs γ i j := by
  ext e
  induction e using Sym2.ind with
  | h p q =>
    rw [mem_bichromePairs, mem_bichromePairs]
    have := h p q
    omega

end PlaneWeb

variable {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ}

/-- A segment that is a side of the quadrilateral. -/
def IsSide (P : Fin 4 → ℝ × ℝ) (a b : ℝ × ℝ) : Prop :=
  ∃ k, s(P k, P (k + 1)) = s(a, b)

/-- Only one pair besides the sides leaves a corner. -/
theorem IsSquareStep.eq_of_not_side (h : IsSquareStep Γ Γ' P) {k : Fin 4}
    {x y : Fin Γ.numEdges ⊕ Fin Γ'.numEdges}
    (hx : unionTail Γ Γ' x = P k ∨ unionHead Γ Γ' x = P k)
    (hy : unionTail Γ Γ' y = P k ∨ unionHead Γ Γ' y = P k)
    (hx' : ¬ IsSide P (unionTail Γ Γ' x) (unionHead Γ Γ' x))
    (hy' : ¬ IsSide P (unionTail Γ Γ' y) (unionHead Γ Γ' y)) :
    s(unionTail Γ Γ' x, unionHead Γ Γ' x) = s(unionTail Γ Γ' y, unionHead Γ Γ' y) := by
  classical
  obtain ⟨u, hu⟩ : ∃ u, s(unionTail Γ Γ' x, unionHead Γ Γ' x) = s(P k, u) := by
    rcases hx with e | e
    exacts [⟨_, by rw [e]⟩, ⟨_, by rw [e, Sym2.eq_swap]⟩]
  obtain ⟨v, hv⟩ : ∃ v, s(unionTail Γ Γ' y, unionHead Γ Γ' y) = s(P k, v) := by
    rcases hy with e | e
    exacts [⟨_, by rw [e]⟩, ⟨_, by rw [e, Sym2.eq_swap]⟩]
  by_contra hne
  have huv : u ≠ v := fun e => hne (by rw [hu, hv, e])
  have h₁ : ∀ w ∈ ({u, v} : Finset (ℝ × ℝ)), w ≠ P (k + 1) ∧ w ≠ P (k + 3) := by
    have key : ∀ z w, ¬ IsSide P (unionTail Γ Γ' z) (unionHead Γ Γ' z) →
        s(unionTail Γ Γ' z, unionHead Γ Γ' z) = s(P k, w) → w ≠ P (k + 1) ∧ w ≠ P (k + 3) :=
      fun z w hz hw => ⟨fun e => hz ⟨k, by rw [hw, e]⟩, fun e => hz ⟨k + 3, by
        rw [hw, e, show k + 3 + 1 = k by omega, Sym2.eq_swap]⟩⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro w (rfl | rfl)
    exacts [key x _ hx' hu, key y _ hy' hv]
  set T : Set (ℝ × ℝ) := {q | ∃ x, (unionTail Γ Γ' x = P k ∧ unionHead Γ Γ' x = q) ∨
    (unionTail Γ Γ' x = q ∧ unionHead Γ Γ' x = P k)}
  have hT : ∀ w z, s(unionTail Γ Γ' z, unionHead Γ Γ' z) = s(P k, w) → w ∈ T := fun w z e =>
    ⟨z, (Sym2.eq_iff.1 e).imp id id⟩
  obtain ⟨z₁, hz₁⟩ := h.exists_segment k
  obtain ⟨z₃, hz₃⟩ := h.exists_segment (k + 3)
  rw [show k + 3 + 1 = k by omega, Sym2.eq_swap (a := P (k + 3))] at hz₃
  have hsub : (({u, v, P (k + 1), P (k + 3)} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆ T := by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    exact ⟨hT u x hu, hT v y hv, hT _ z₁ hz₁, hT _ z₃ hz₃⟩
  have hfin : T.Finite :=
    ((Set.finite_range (unionHead Γ Γ')).union (Set.finite_range (unionTail Γ Γ'))).subset (by
      rintro q ⟨z, ⟨-, e⟩ | ⟨e, -⟩⟩
      exacts [Or.inl ⟨z, e⟩, Or.inr ⟨z, e⟩])
  have h4 := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset] at h4
  have h13 : P (k + 1) ≠ P (k + 3) := h.corner_injective.ne (by omega)
  have hu' := h₁ u (by simp)
  have hv' := h₁ v (by simp)
  rw [Finset.card_insert_of_notMem (by simp [huv, hu'.1, hu'.2]),
    Finset.card_insert_of_notMem (by simp [hv'.1, hv'.2]), Finset.card_pair h13] at h4
  have hT₃ : T.ncard ≤ 3 := h.valence (P k)
  omega

/-- If no side carries just one of two pigments, no segment at a corner does. -/
theorem not_bichrome_of_corner {Δ : PlaneWeb} {γ : Fin Δ.numEdges → Finset (Fin N)}
    (hγ : Δ.IsColouring γ) {i j : Fin N}
    (hside : ∀ k, Δ.pigmentFlow γ i (P k) (P (k + 1)) = Δ.pigmentFlow γ j (P k) (P (k + 1)))
    {k : Fin 4}
    (hone : ∀ e e', (Δ.tail e = P k ∨ Δ.head e = P k) → (Δ.tail e' = P k ∨ Δ.head e' = P k) →
      ¬ IsSide P (Δ.tail e) (Δ.head e) → ¬ IsSide P (Δ.tail e') (Δ.head e') → e = e')
    {e : Fin Δ.numEdges} (he : Δ.tail e = P k ∨ Δ.head e = P k) : i ∈ γ e ↔ j ∈ γ e := by
  by_contra hb
  have hns : ∀ e', ¬ (i ∈ γ e' ↔ j ∈ γ e') → ¬ IsSide P (Δ.tail e') (Δ.head e') :=
    fun e' hb' ⟨l, hl⟩ => (Δ.pigmentFlow_ne_iff γ i j _ _).2 ⟨e', hl.symm, hb'⟩ (hside l)
  obtain ⟨e', hne, he', hb'⟩ := hγ.exists_ne_bichrome he hb
  exact hne (hone e' e he' he (hns e' hb') (hns e hb))

/-- If every side carries just one of two pigments, the other segments at the corners do not. -/
theorem isSide_of_bichrome {Δ : PlaneWeb} {γ : Fin Δ.numEdges → Finset (Fin N)}
    (hγ : Δ.IsColouring γ) {i j : Fin N} (hinj : Function.Injective P)
    (hside : ∀ k, Δ.pigmentFlow γ i (P k) (P (k + 1)) ≠ Δ.pigmentFlow γ j (P k) (P (k + 1)))
    {k : Fin 4} {e : Fin Δ.numEdges} (he : Δ.tail e = P k ∨ Δ.head e = P k)
    (hb : ¬ (i ∈ γ e ↔ j ∈ γ e)) : IsSide P (Δ.tail e) (Δ.head e) := by
  by_contra hns
  obtain ⟨a, ha, ha'⟩ := (Δ.pigmentFlow_ne_iff γ i j _ _).1 (hside k)
  obtain ⟨b, hb₁, hb'⟩ := (Δ.pigmentFlow_ne_iff γ i j _ _).1 (hside (k + 3))
  rw [show k + 3 + 1 = k by omega] at hb₁
  have hab : a ≠ b := by
    rintro rfl
    rcases Sym2.eq_iff.1 (ha.symm.trans hb₁) with ⟨e₁, -⟩ | ⟨-, e₁⟩ <;>
      · have := hinj e₁
        omega
  have hend : ∀ x (u v : ℝ × ℝ), s(Δ.tail x, Δ.head x) = s(u, v) →
      (Δ.tail x = u ∨ Δ.head x = u) ∧ (Δ.tail x = v ∨ Δ.head x = v) := fun x u v hx => by
    rcases Sym2.eq_iff.1 hx with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> simp [e₁, e₂]
  refine hγ.not_three_bichrome (a := a) (b := b) (c := e) hab (fun h => ?_) (fun h => ?_)
    (hend a _ _ ha).1 (hend b _ _ hb₁).2 he ⟨ha', hb', hb⟩
  · exact hns ⟨k + 3, by rw [show k + 3 + 1 = k by omega, ← hb₁, h]⟩
  · exact hns ⟨k, by rw [← ha, h]⟩

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} (h₁ : IsSquareStep Γ₀ Γ₁ P) (h₂ : IsSquareStep Γ₁ Γ₂ P)
  (c₁ : Colouring N (membraneFoam h₁)) (c₂ : Colouring N (membraneFoam h₂)) {p q : Fin N}
  (hmid : (FoamBetween.membrane h₁).topPigments c₁ = (FoamBetween.membrane h₂).bottomPigments c₂)
  (hp : c₁.pigments (membraneFan Γ₀ Γ₁ (Sum.inr (Sum.inr ())) 0) = {p})
  (hq : c₂.pigments (membraneFan Γ₁ Γ₂ (Sum.inr (Sum.inr ())) 0) = {q})
include hmid hp hq

/-- The pigments of two steps that reverse no side differ, and the sides of the middle web carry
just one of them, those of the outer webs none or both. -/
theorem pigmentFlow_two_steps
    (hdir : ∀ a b, ¬ (Γ₀.tail a = Γ₂.head b ∧ Γ₀.head a = Γ₂.tail b)) :
    p ≠ q ∧ ∀ k,
      Γ₀.pigmentFlow ((FoamBetween.membrane h₁).bottomPigments c₁) p (P k) (P (k + 1)) =
        Γ₀.pigmentFlow ((FoamBetween.membrane h₁).bottomPigments c₁) q (P k) (P (k + 1)) ∧
      Γ₁.pigmentFlow ((FoamBetween.membrane h₁).topPigments c₁) p (P k) (P (k + 1)) ≠
        Γ₁.pigmentFlow ((FoamBetween.membrane h₁).topPigments c₁) q (P k) (P (k + 1)) ∧
      Γ₂.pigmentFlow ((FoamBetween.membrane h₂).topPigments c₂) p (P k) (P (k + 1)) =
        Γ₂.pigmentFlow ((FoamBetween.membrane h₂).topPigments c₂) q (P k) (P (k + 1)) := by
  classical
  set γ₀ := (FoamBetween.membrane h₁).bottomPigments c₁
  set γ₁ := (FoamBetween.membrane h₁).topPigments c₁ with hγ₁
  set γ₂ := (FoamBetween.membrane h₂).topPigments c₂
  have hcnt : ∀ k, (((Finset.univ.filter fun j => P j = P k ∧ P (j + 1) = P (k + 1)).card : ℤ) -
      (Finset.univ.filter fun j => P j = P (k + 1) ∧ P (j + 1) = P k).card) = 1 := fun k => by
    rw [Finset.card_eq_one.2 ⟨k, Finset.eq_singleton_iff_unique_mem.2 ⟨by simp,
      fun j hj => h₁.corner_injective (Finset.mem_filter.1 hj).2.1⟩⟩,
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ hj => by
        have := h₁.corner_injective hj.1
        have := h₁.corner_injective hj.2
        omega)]
    rfl
  have f₁ : ∀ k i, Γ₁.pigmentFlow γ₁ i (P k) (P (k + 1)) =
      Γ₀.pigmentFlow γ₀ i (P k) (P (k + 1)) + if i = p then 1 else 0 := fun k i => by
    have := pigmentFlow_membrane h₁ c₁ i (P k) (P (k + 1))
    rw [hp, hcnt] at this
    simpa using this
  have f₂ : ∀ k i, Γ₂.pigmentFlow γ₂ i (P k) (P (k + 1)) =
      Γ₁.pigmentFlow γ₁ i (P k) (P (k + 1)) + if i = q then 1 else 0 := fun k i => by
    have := pigmentFlow_membrane h₂ c₂ i (P k) (P (k + 1))
    rw [hq, hcnt, ← hmid] at this
    simpa using this
  have hsign : ∀ k,
      (∀ i, 0 ≤ Γ₀.pigmentFlow γ₀ i (P k) (P (k + 1)) ∧
        Γ₀.pigmentFlow γ₀ i (P k) (P (k + 1)) ≤ 1 ∧
        0 ≤ Γ₂.pigmentFlow γ₂ i (P k) (P (k + 1)) ∧ Γ₂.pigmentFlow γ₂ i (P k) (P (k + 1)) ≤ 1) ∨
      ∀ i, -1 ≤ Γ₀.pigmentFlow γ₀ i (P k) (P (k + 1)) ∧
        Γ₀.pigmentFlow γ₀ i (P k) (P (k + 1)) ≤ 0 ∧
        -1 ≤ Γ₂.pigmentFlow γ₂ i (P k) (P (k + 1)) ∧
        Γ₂.pigmentFlow γ₂ i (P k) (P (k + 1)) ≤ 0 := by
    intro k
    by_cases hf : (∀ e, ¬ (Γ₀.tail e = P (k + 1) ∧ Γ₀.head e = P k)) ∧
        ∀ e, ¬ (Γ₂.tail e = P (k + 1) ∧ Γ₂.head e = P k)
    · refine Or.inl fun i => ?_
      obtain ⟨a₁, a₂⟩ := PlaneWeb.pigmentFlow_mem_of_forward (γ := γ₀) hf.1 i
      obtain ⟨b₁, b₂⟩ := PlaneWeb.pigmentFlow_mem_of_forward (γ := γ₂) hf.2 i
      exact ⟨a₁, a₂, b₁, b₂⟩
    · have hb : (∀ e, ¬ (Γ₀.tail e = P k ∧ Γ₀.head e = P (k + 1))) ∧
          ∀ e, ¬ (Γ₂.tail e = P k ∧ Γ₂.head e = P (k + 1)) := by
        rcases not_and_or.1 hf with hf | hf <;> obtain ⟨e, he⟩ := not_forall_not.1 hf
        · exact ⟨fun a ha => h₁.not_against (Sum.inl e) (Sum.inl a)
              ⟨he.1.trans ha.2.symm, he.2.trans ha.1.symm⟩,
            fun b hb => hdir e b ⟨he.1.trans hb.2.symm, he.2.trans hb.1.symm⟩⟩
        · exact ⟨fun a ha => hdir a e ⟨ha.1.trans he.2.symm, ha.2.trans he.1.symm⟩,
            fun b hb => h₂.not_against (Sum.inr e) (Sum.inr b)
              ⟨he.1.trans hb.2.symm, he.2.trans hb.1.symm⟩⟩
      refine Or.inr fun i => ?_
      obtain ⟨a₁, a₂⟩ := PlaneWeb.pigmentFlow_mem_of_forward (γ := γ₀) hb.1 i
      obtain ⟨b₁, b₂⟩ := PlaneWeb.pigmentFlow_mem_of_forward (γ := γ₂) hb.2 i
      rw [PlaneWeb.pigmentFlow_swap] at a₁ a₂ b₁ b₂
      omega
  have hpq : p ≠ q := by
    rintro rfl
    have := f₁ 0 p; have := f₂ 0 p
    simp only [if_true] at *
    rcases hsign 0 with hs | hs <;> have := hs p <;> omega
  refine ⟨hpq, fun k => ?_⟩
  have := f₁ k p; have := f₁ k q; have := f₂ k p; have := f₂ k q
  simp only [hpq, hpq.symm, if_true, if_false] at *
  rcases hsign k with hs | hs <;> have := hs p <;> have := hs q <;> omega

open Classical in
/-- The bichrome surfaces of two successive steps depend on the order of their pigments only
through that pair itself. -/
theorem eulerChar_bichrome_two_steps (hpq : p ≠ q) {i j : Fin N}
    (hij : ¬ ((i = p ∧ j = q) ∨ (i = q ∧ j = p))) :
    eulerChar (membraneVertex Γ₀ Γ₁ P) (c₁.bichrome i j) +
        eulerChar (membraneVertex Γ₁ Γ₂ P) (c₂.bichrome i j) =
      if ¬ ((i = p ∨ i = q) ↔ (j = p ∨ j = q)) then
        1 + pairEuler (Γ₀.bichromePairs ((FoamBetween.membrane h₁).bottomPigments c₁) i j ∪
          Γ₂.bichromePairs ((FoamBetween.membrane h₂).topPigments c₂) i j ∪
          Finset.univ.image fun k => s(P k, P (k + 1)))
      else 0 := by
  rw [eulerChar_bichrome_membrane h₁ c₁ hp, eulerChar_bichrome_membrane h₂ c₂ hq, ← hmid]
  set γ₀ := (FoamBetween.membrane h₁).bottomPigments c₁
  set γ₁ := (FoamBetween.membrane h₁).topPigments c₁
  set γ₂ := (FoamBetween.membrane h₂).topPigments c₂
  have hB₁ : (i = p ↔ j = p) → Γ₁.bichromePairs γ₁ i j = Γ₀.bichromePairs γ₀ i j := fun hiff =>
    PlaneWeb.bichromePairs_eq fun a b => by
      rw [pigmentFlow_membrane h₁ c₁, pigmentFlow_membrane h₁ c₁, hp]
      simp only [Finset.mem_singleton, hiff]
      ring
  have hB₂ : (i = q ↔ j = q) → Γ₂.bichromePairs γ₂ i j = Γ₁.bichromePairs γ₁ i j := fun hiff =>
    PlaneWeb.bichromePairs_eq fun a b => by
      rw [pigmentFlow_membrane h₂ c₂, pigmentFlow_membrane h₂ c₂, hq]
      simp only [Finset.mem_singleton, hiff, ← hmid]
      ring
  have hz₀ := PlaneWeb.pairEuler_bichromePairs
    ((FoamBetween.membrane h₁).isColouring_bottomPigments c₁) i j
  have hz₁ := PlaneWeb.pairEuler_bichromePairs
    ((FoamBetween.membrane h₁).isColouring_topPigments c₁) i j
  by_cases hM₁ : (i = p ↔ j = p) <;> by_cases hM₂ : (i = q ↔ j = q)
  · rw [if_neg (not_not.2 hM₁), if_neg (not_not.2 hM₁), if_neg (not_not.2 hM₂),
      if_neg (not_not.2 hM₂), if_neg (by tauto), Finset.union_empty, Finset.union_empty,
      hB₁ hM₁, hB₂ hM₂, hB₁ hM₁, Finset.union_self, hz₀]
    rfl
  · rw [if_neg (not_not.2 hM₁), if_neg (not_not.2 hM₁), if_pos hM₂, if_pos hM₂,
      if_pos (by grind), Finset.union_empty, hB₁ hM₁, Finset.union_self, hz₀]
    ring
  · rw [if_pos hM₁, if_pos hM₁, if_neg (not_not.2 hM₂), if_neg (not_not.2 hM₂),
      if_pos (by grind), Finset.union_empty, hB₂ hM₂, Finset.union_self, hz₁]
    ring
  · exact absurd (by grind) hij

end GlFoam
