/-
The colourings of the straight foam of a subdivision.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoam
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepPigments

/-!
# Colourings of straight foams

A colouring gives all triangles over a segment and its pieces the same pigments, and every
colouring of the web gives one of the foam: at an upright edge the pigments balance as they do at
the point below it.

* `GlFoam.fanSegment`: the segment of the web under a fan.
* `GlFoam.IsSubdivision.straight_pigments`: the pigments of a colouring.
* `GlFoam.IsSubdivision.exists_straight_colouring`: the colouring of a colouring of the web.
-/

namespace GlFoam

open Triangulation

variable {N : ℕ} {Γ Γ' : PlaneWeb} {parent : Fin Γ'.numEdges → Fin Γ.numEdges} {rev : Bool}

/-- The segment of the web under a fan. -/
def fanSegment (Γ Γ' : PlaneWeb) (parent : Fin Γ'.numEdges → Fin Γ.numEdges) :
    SubdivisionFan Γ Γ' → Fin Γ.numEdges
  | .inl e => e
  | .inr (.inl f) => parent f
  | .inr (.inr e) => e

/-- The ends of fans over two segments agree only if the segments do, and never crosswise. -/
theorem fan_ends_eq_iff (Δ : PlaneWeb) (rev : Bool) (a e : Fin Δ.numEdges) :
    ((fanFinish Δ rev a = fanFinish Δ rev e ∧ fanStart Δ rev a = fanStart Δ rev e) ↔ a = e) ∧
      ((fanStart Δ rev a = fanStart Δ rev e ∧ fanFinish Δ rev a = fanFinish Δ rev e) ↔ a = e) ∧
      ¬ (fanStart Δ rev a = fanFinish Δ rev e ∧ fanFinish Δ rev a = fanStart Δ rev e) ∧
      ¬ (fanFinish Δ rev a = fanStart Δ rev e ∧ fanStart Δ rev a = fanFinish Δ rev e) := by
  have key : ∀ x y, fanStart Δ rev x = fanStart Δ rev y → fanFinish Δ rev x = fanFinish Δ rev y →
      x = y := fun x y h₁ h₂ => Δ.eq_of_ends (Sym2.eq_iff.2 (by
    cases rev <;> simp_all [fanStart, fanFinish]))
  have cross : ∀ x y, fanStart Δ rev x = fanFinish Δ rev y →
      fanFinish Δ rev x = fanStart Δ rev y → False := fun x y h₁ h₂ => by
    obtain rfl : x = y := Δ.eq_of_ends (Sym2.eq_iff.2 (by
      cases rev <;> simp_all [fanStart, fanFinish]))
    exact (fan_ends Δ rev x).1 h₁
  exact ⟨⟨fun h => key a e h.2 h.1, fun h => h ▸ ⟨rfl, rfl⟩⟩,
    ⟨fun h => key a e h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩,
    fun h => cross a e h.1 h.2, fun h => cross a e h.2 h.1⟩

/-- At a point a pigment of a colouring begins as many fans as it finishes. -/
theorem PlaneWeb.IsColouring.sum_finish_sub_start {Δ : PlaneWeb}
    {γ : Fin Δ.numEdges → Finset (Fin N)} (hγ : Δ.IsColouring γ) (rev : Bool) (p : ℝ × ℝ)
    (i : Fin N) :
    ∑ e, (if i ∈ γ e then
      (if fanFinish Δ rev e = p then 1 else 0) - (if fanStart Δ rev e = p then (1 : ℤ) else 0)
      else 0) = 0 ∧
    ∑ e, (if i ∈ γ e then
      (if fanStart Δ rev e = p then 1 else 0) - (if fanFinish Δ rev e = p then (1 : ℤ) else 0)
      else 0) = 0 := by
  have k := hγ.sum_out_sub_in p i
  have k' : ∑ e, (if i ∈ γ e then
      (if Δ.head e = p then 1 else 0) - (if Δ.tail e = p then (1 : ℤ) else 0) else 0) = 0 := by
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) k
    by_cases hi : i ∈ γ e <;> simp [hi]
  cases rev
  exacts [⟨k, k'⟩, ⟨k', k⟩]

open Classical in
/-- The balance at a side of a rim as a sum over all cells. -/
theorem pigmentBalance_straight_rim (π : Fin (subdivisionSize Γ Γ') → Finset (Fin N)) (i : Fin N)
    (a : SubdivisionCell Γ Γ') :
    pigmentBalance (subdivisionVertex Γ Γ' parent rev) π i (subdivisionCell Γ Γ' a, 0) =
      ∑ u, if i ∈ π (subdivisionCell Γ Γ' u) then
        (if rimTail Γ Γ' rev u = rimTail Γ Γ' rev a ∧ rimHead Γ Γ' rev u = rimHead Γ Γ' rev a
          then (1 : ℤ) else 0) -
          (if rimTail Γ Γ' rev u = rimHead Γ Γ' rev a ∧ rimHead Γ Γ' rev u = rimTail Γ Γ' rev a
            then 1 else 0)
      else 0 := by
  have hset : sidesAlong (subdivisionVertex Γ Γ' parent rev) (subdivisionCell Γ Γ' a, 0) =
      (Finset.univ.filter fun u => s(rimTail Γ Γ' rev u, rimHead Γ Γ' rev u) =
        s(rimTail Γ Γ' rev a, rimHead Γ Γ' rev a)).image
          fun u => (subdivisionCell Γ Γ' u, (0 : Fin 3)) := by
    ext x
    rw [IsSubdivision.mem_sidesAlong_rim a x]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨u, hx, hu⟩ => ⟨u, hu, hx.symm⟩, fun ⟨u, hu, hx⟩ => ⟨u, hx.symm, hu⟩⟩
  rw [pigmentBalance, hset, Finset.sum_image fun u _ v _ h =>
    (subdivisionCell Γ Γ').injective (congrArg Prod.fst h), Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hne := (rim_levels (rev := rev) a).2.2
  simp only [(rimSide_ends (parent := parent) u).1, (rimSide_ends (parent := parent) a).1,
    Sym2.eq_iff]
  by_cases hi : i ∈ π (subdivisionCell Γ Γ' u)
  · simp only [hi, if_true]
    by_cases h₁ : rimTail Γ Γ' rev u = rimTail Γ Γ' rev a <;>
      by_cases h₂ : rimHead Γ Γ' rev u = rimHead Γ Γ' rev a <;>
      simp_all [hne.symm] ; split_ifs <;> simp
  · simp [hi]

/-- The sides along a spoke lie in its fan. -/
theorem spoke_fan {a : SubdivisionCell Γ Γ'} {k : Fin 3} (hk : k ≠ 0)
    {x : Fin (subdivisionSize Γ Γ') × Fin 3}
    (hx : x ∈ sidesAlong (subdivisionVertex Γ Γ' parent rev) (subdivisionCell Γ Γ' a, k)) :
    cellFan Γ Γ' parent ((subdivisionCell Γ Γ').symm x.1) = cellFan Γ Γ' parent a := by
  obtain ⟨t, l⟩ := x
  obtain ⟨b, rfl⟩ := (subdivisionCell Γ Γ').surjective t
  rw [Equiv.symm_apply_apply]
  obtain ⟨n₁, n₂⟩ := fanApex_ne_rim (rev := rev) (cellFan Γ Γ' parent a) b
  refine (fanApex_injective (rev := rev) ?_).symm
  simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and, edge, tail, head,
    subdivisionVertex_cell, Sym2.eq_iff] at hx
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  all_goals obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  all_goals simp at hx
  all_goals rcases hx with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  all_goals first
    | exact e₁.symm
    | exact e₂.symm
    | exact absurd e₁.symm n₁
    | exact absurd e₁.symm n₂
    | exact absurd e₂.symm n₁
    | exact absurd e₂.symm n₂

open Classical in
/-- The balances at the two levels between the layers. -/
theorem pigmentBalance_straight_level {π : Fin (subdivisionSize Γ Γ') → Finset (Fin N)}
    {g : SubdivisionFan Γ Γ' → Finset (Fin N)}
    (hg : ∀ u, π (subdivisionCell Γ Γ' u) = g (cellFan Γ Γ' parent u)) (i : Fin N) :
    (∀ e,
      pigmentBalance (subdivisionVertex Γ Γ' parent rev) π i
          (subdivisionCell Γ Γ' (.inl (e, 2)), 0) =
        (if i ∈ g (.inl e) then 1 else 0) - (if i ∈ g (.inr (.inr e)) then 1 else 0) ∧
      pigmentBalance (subdivisionVertex Γ Γ' parent rev) π i
          (subdivisionCell Γ Γ' (.inr (.inr (.inl (e, 0)))), 0) =
        (if i ∈ g (.inr (.inr e)) then 1 else 0) - (if i ∈ g (.inl e) then 1 else 0)) ∧
    ∀ f,
      pigmentBalance (subdivisionVertex Γ Γ' parent rev) π i
          (subdivisionCell Γ Γ' (.inr (.inl (f, 2))), 0) =
        (if i ∈ g (.inr (.inl f)) then 1 else 0) -
          (if i ∈ g (.inr (.inr (parent f))) then 1 else 0) ∧
      pigmentBalance (subdivisionVertex Γ Γ' parent rev) π i
          (subdivisionCell Γ Γ' (.inr (.inr (.inr f))), 0) =
        (if i ∈ g (.inr (.inr (parent f))) then 1 else 0) -
          (if i ∈ g (.inr (.inl f)) then 1 else 0) := by
  have hinj := (subdivisionLevel_ne (rev := rev)).1
  constructor <;> intro e <;> constructor <;>
    rw [pigmentBalance_straight_rim] <;>
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_three, hg,
      rimTail, rimHead, cellFan, hinj.eq_iff, fan_ends_eq_iff]
  all_goals rw [Fintype.sum_eq_single e fun x hx => by simp [hx],
    Fintype.sum_eq_single e fun x hx => by simp [hx]]
  all_goals simp
  all_goals split_ifs <;> simp_all

namespace IsSubdivision

variable (h : IsSubdivision Γ Γ' parent)

include h

open Classical in
/-- The pigments of a colouring of the web balance in the straight foam. -/
theorem pigmentBalance_straight {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ)
    (hγ' : Γ'.IsColouring (γ ∘ parent)) {π : Fin (subdivisionSize Γ Γ') → Finset (Fin N)}
    (hπ : ∀ u, π (subdivisionCell Γ Γ' u) = γ (fanSegment Γ Γ' parent (cellFan Γ Γ' parent u)))
    (s : Fin (subdivisionSize Γ Γ') × Fin 3)
    (hs : ¬ IsBoundary (subdivisionVertex Γ Γ' parent rev) s) (i : Fin N) :
    pigmentBalance (subdivisionVertex Γ Γ' parent rev) π i s = 0 := by
  obtain ⟨t, k⟩ := s
  obtain ⟨a, rfl⟩ := (subdivisionCell Γ Γ').surjective t
  by_cases hk : k = 0
  swap
  · obtain ⟨s', hset, hne, ht, -⟩ := h.spoke_pair (rev := rev) a hk
    have hfan := spoke_fan hk (x := s') (by rw [hset]; simp)
    obtain ⟨b, hb⟩ := (subdivisionCell Γ Γ').surjective s'.1
    rw [← hb, Equiv.symm_apply_apply] at hfan
    have hne' : tail (subdivisionVertex Γ Γ' parent rev) s' ≠
        tail (subdivisionVertex Γ Γ' parent rev) (subdivisionCell Γ Γ' a, k) := by
      rw [ht]
      exact fun e => by
        have := subdivisionVertex_injective _ e
        omega
    rw [pigmentBalance, hset, Finset.sum_pair hne, ← hb, hπ, hπ, hfan]
    simp only [hne', if_true, if_false]
    split_ifs <;> norm_num
  subst hk
  have hinj := (subdivisionLevel_ne (rev := rev)).1
  obtain ⟨hlow, hup⟩ := pigmentBalance_straight_level (rev := rev) (g := fun u => γ (fanSegment Γ Γ' parent u)) hπ i
  have kL := hγ.sum_finish_sub_start rev
  have kU := hγ'.sum_finish_sub_start rev
  simp only [Function.comp_apply] at kU
  have outer : ∀ c, s(rimTail Γ Γ' rev c, rimHead Γ Γ' rev c) =
      s(rimTail Γ Γ' rev a, rimHead Γ Γ' rev a) →
      (∀ e, a = .inl (e, 0) → c = a) ∧ ∀ e, a = .inr (.inl (e, 0)) → c = a := by
    intro c hc
    constructor <;> rintro e rfl <;>
      rcases c with ⟨b, x⟩ | ⟨b, x⟩ | ⟨b, x⟩ | b <;> try fin_cases x
    all_goals simp [rimTail, rimHead, hinj.eq_iff, fan_ends_eq_iff] at hc ⊢
    all_goals assumption
  have bdry : ∀ (_ : ∀ c, s(rimTail Γ Γ' rev c, rimHead Γ Γ' rev c) =
      s(rimTail Γ Γ' rev a, rimHead Γ Γ' rev a) → c = a),
      IsBoundary (subdivisionVertex Γ Γ' parent rev) (subdivisionCell Γ Γ' a, 0) := fun hall =>
    Finset.card_eq_one.2 ⟨_, Finset.eq_singleton_iff_unique_mem.2 ⟨self_mem_sidesAlong _,
      fun x hx => by
        obtain ⟨c, rfl, hc⟩ := (mem_sidesAlong_rim a x).1 hx
        rw [hall c hc]⟩⟩
  have upright : ∀ a, (∃ p, (rimTail Γ Γ' rev a).1 = p ∧ (rimHead Γ Γ' rev a).1 = p) →
      pigmentBalance (subdivisionVertex Γ Γ' parent rev) π i (subdivisionCell Γ Γ' a, 0) = 0 := by
    rintro a ⟨p, hp⟩
    rw [pigmentBalance_straight_rim]
    obtain ⟨⟨k, hk⟩, ⟨l, hl⟩, hkl⟩ := rim_levels (rev := rev) a
    have hkl' : k ≠ l := fun e => hkl (Prod.ext (hp.1.trans hp.2.symm) (by rw [hk, hl, e]))
    rw [show rimTail Γ Γ' rev a = (p, subdivisionLevel rev k) from Prod.ext hp.1 hk,
      show rimHead Γ Γ' rev a = (p, subdivisionLevel rev l) from Prod.ext hp.2 hl]
    fin_cases k <;> fin_cases l <;>
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_three,
        hπ, rimTail, rimHead, cellFan, fanSegment, hinj.eq_iff] at hkl' ⊢
    all_goals first
      | exact (kL _ i).1 | exact (kL _ i).2 | exact (kU _ i).1 | exact (kU _ i).2
  rcases a with ⟨e, j⟩ | ⟨e, j⟩ | ⟨e, j⟩ | e
  · fin_cases j
    · exact absurd (bdry fun c hc => (outer c hc).1 e rfl) hs
    · exact upright _ ⟨_, rfl, rfl⟩
    · exact (hlow e).1.trans (sub_self _)
    · exact upright _ ⟨_, rfl, rfl⟩
  · fin_cases j
    · exact absurd (bdry fun c hc => (outer c hc).2 e rfl) hs
    · exact upright _ ⟨_, rfl, rfl⟩
    · exact (hup e).1.trans (sub_self _)
    · exact upright _ ⟨_, rfl, rfl⟩
  · fin_cases j
    · exact (hlow e).2.trans (sub_self _)
    · exact upright _ ⟨_, rfl, rfl⟩
    · exact upright _ ⟨_, rfl, rfl⟩
  · exact (hup e).2.trans (sub_self _)

/-- Every colouring of the web is one of the straight foam. -/
theorem exists_straight_colouring {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ)
    (hγ' : Γ'.IsColouring (γ ∘ parent)) :
    ∃ c : Colouring N (h.straightFoam rev), ∀ u,
      c.pigments (subdivisionCell Γ Γ' u) = γ (fanSegment Γ Γ' parent (cellFan Γ Γ' parent u)) := by
  let π : Fin (subdivisionSize Γ Γ') → Finset (Fin N) := fun t =>
    γ (fanSegment Γ Γ' parent (cellFan Γ Γ' parent ((subdivisionCell Γ Γ').symm t)))
  have hπ : ∀ u, π (subdivisionCell Γ Γ' u) =
      γ (fanSegment Γ Γ' parent (cellFan Γ Γ' parent u)) := fun u => by simp [π]
  have hcard : ∀ t, (π t).card = (h.straightFoam rev).thickness ((h.straightFoam rev).facet t) := by
    intro t
    obtain ⟨u, rfl⟩ := (subdivisionCell Γ Γ').surjective t
    show _ = subdivisionLabel Γ Γ' _
    refine (congrArg Finset.card (hπ u)).trans ((hγ.1 _).trans ?_)
    rw [h.label_eq]
    rcases cellFan Γ Γ' parent u with e | e | e
    exacts [rfl, (h.thickness_eq e).symm, rfl]
  obtain ⟨c, hc⟩ := exists_colouring_of_balance (F := h.straightFoam rev) π hcard
    fun s hs i => h.pigmentBalance_straight hγ hγ' hπ s hs i
  exact ⟨c, fun u => (congrFun hc _).trans (hπ u)⟩

/-- Successive triangles of a fan lie in one facet. -/
theorem pigments_succ (c : Colouring N (h.straightFoam rev)) {a b : SubdivisionCell Γ Γ'}
    (hf : cellFan Γ Γ' parent b = cellFan Γ Γ' parent a)
    (hc : rimTail Γ Γ' rev b = rimHead Γ Γ' rev a) :
    c.pigments (subdivisionCell Γ Γ' b) = c.pigments (subdivisionCell Γ Γ' a) := by
  by_cases hab : a = b
  · rw [hab]
  refine congrArg c.1 (Quot.sound ⟨fun e => hab ((subdivisionCell Γ Γ').injective e.symm), 2, 1,
    ?_, ?_⟩)
  · simp [straightFoam, edge, tail, head, subdivisionVertex_cell, hf, hc, Sym2.eq_swap]
  · obtain ⟨s', hset, hne, -, -⟩ := h.spoke_pair (rev := rev) b (k := 2) (by decide)
    exact (congrArg Finset.card hset).trans (Finset.card_pair hne)

/-- The pigments of the first triangle of a fan. -/
noncomputable def fanPigments (c : Colouring N (h.straightFoam rev)) :
    SubdivisionFan Γ Γ' → Finset (Fin N)
  | .inl e => c.pigments (subdivisionCell Γ Γ' (.inl (e, 0)))
  | .inr (.inl f) => c.pigments (subdivisionCell Γ Γ' (.inr (.inl (f, 0))))
  | .inr (.inr e) => c.pigments (subdivisionCell Γ Γ' (.inr (.inr (.inl (e, 0)))))

/-- A colouring gives a fan the pigments of its first triangle. -/
theorem pigments_eq_fanPigments (c : Colouring N (h.straightFoam rev))
    (a : SubdivisionCell Γ Γ') :
    c.pigments (subdivisionCell Γ Γ' a) = h.fanPigments c (cellFan Γ Γ' parent a) := by
  revert a
  have mid : ∀ (e : Fin Γ.numEdges) (j : Fin 3),
      c.pigments (subdivisionCell Γ Γ' (.inr (.inr (.inl (e, j))))) =
        h.fanPigments c (.inr (.inr e)) := by
    intro e j
    fin_cases j
    exacts [rfl, h.pigments_succ c rfl rfl,
      (h.pigments_succ c (a := .inr (.inr (.inl (e, 2)))) (b := .inr (.inr (.inl (e, 0)))) rfl
        rfl).symm]
  rintro (⟨e, j⟩ | ⟨e, j⟩ | ⟨e, j⟩ | f)
  · have hs := fun j : Fin 4 =>
      h.pigments_succ c (a := .inl (e, j)) (b := .inl (e, j + 1)) rfl rfl
    fin_cases j
    exacts [rfl, hs 0, (hs 1).trans (hs 0), (hs 2).trans ((hs 1).trans (hs 0))]
  · have hs := fun j : Fin 4 =>
      h.pigments_succ c (a := .inr (.inl (e, j))) (b := .inr (.inl (e, j + 1))) rfl rfl
    fin_cases j
    exacts [rfl, hs 0, (hs 1).trans (hs 0), (hs 2).trans ((hs 1).trans (hs 0))]
  · exact mid e j
  · refine h.induction f (motive := fun f =>
      c.pigments (subdivisionCell Γ Γ' (.inr (.inr (.inr f)))) =
        h.fanPigments c (.inr (.inr (parent f))))
      ?_ ?_
    · intro f hf
      cases rev
      · exact (h.pigments_succ c (a := .inr (.inr (.inl (parent f, 1))))
          (b := .inr (.inr (.inr f))) rfl
          (by simp [rimTail, rimHead, fanFinish, hf])).trans (mid _ 1)
      · exact (h.pigments_succ c (a := .inr (.inr (.inr f)))
          (b := .inr (.inr (.inl (parent f, 2)))) rfl
          (by simp [rimTail, rimHead, fanStart, hf])).symm.trans (mid _ 2)
    · intro f' f hpf heq ih
      rw [← hpf, ← ih]
      cases rev
      · exact h.pigments_succ c (by simp [cellFan, hpf])
          (by simp [rimTail, rimHead, fanStart, fanFinish, heq])
      · exact (h.pigments_succ c (by simp [cellFan, hpf])
          (by simp [rimTail, rimHead, fanStart, fanFinish, heq])).symm

omit h in
/-- An edge of two cells is none of the boundary. -/
theorem not_isBoundary_of_pair {a b : SubdivisionCell Γ Γ'} (hab : a ≠ b)
    (he : s(rimTail Γ Γ' rev b, rimHead Γ Γ' rev b) =
      s(rimTail Γ Γ' rev a, rimHead Γ Γ' rev a)) :
    ¬ IsBoundary (subdivisionVertex Γ Γ' parent rev) (subdivisionCell Γ Γ' a, 0) := by
  intro hb
  have hm := (mem_sidesAlong_rim (parent := parent) a _).2 ⟨b, rfl, he⟩
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hb
  have h1 := self_mem_sidesAlong (vertex := subdivisionVertex Γ Γ' parent rev)
    (subdivisionCell Γ Γ' a, (0 : Fin 3))
  rw [hx, Finset.mem_singleton] at hm h1
  exact hab ((subdivisionCell Γ Γ').injective (congrArg Prod.fst (h1.trans hm.symm)))

/-- A colouring is fixed by its pigments next to the plane of the web. -/
theorem straight_pigments (c : Colouring N (h.straightFoam rev)) (u : SubdivisionCell Γ Γ') :
    c.pigments (subdivisionCell Γ Γ' u) = c.pigments
      (subdivisionCell Γ Γ' (.inl (fanSegment Γ Γ' parent (cellFan Γ Γ' parent u), 0))) := by
  classical
  let π : Fin (subdivisionSize Γ Γ') → Finset (Fin N) := c.pigments
  have hbal : ∀ (a b : SubdivisionCell Γ Γ'), a ≠ b →
      s(rimTail Γ Γ' rev b, rimHead Γ Γ' rev b) = s(rimTail Γ Γ' rev a, rimHead Γ Γ' rev a) →
        ∀ i, pigmentBalance (subdivisionVertex Γ Γ' parent rev) π i
          (subdivisionCell Γ Γ' a, 0) = 0 := fun a b hab he i =>
    c.pigmentBalance_eq_zero (F := h.straightFoam rev) (not_isBoundary_of_pair hab he) i
  have hg : ∀ a, π (subdivisionCell Γ Γ' a) = h.fanPigments c (cellFan Γ Γ' parent a) :=
    h.pigments_eq_fanPigments c
  obtain ⟨hlev₁, hlev₂⟩ : (∀ i e, (if i ∈ h.fanPigments c (.inl e) then (1 : ℤ) else 0) -
        (if i ∈ h.fanPigments c (.inr (.inr e)) then 1 else 0) = 0) ∧
      ∀ i f, (if i ∈ h.fanPigments c (.inr (.inl f)) then (1 : ℤ) else 0) -
        (if i ∈ h.fanPigments c (.inr (.inr (parent f))) then 1 else 0) = 0 := by
    refine ⟨fun i e => ?_, fun i f => ?_⟩
    · exact ((pigmentBalance_straight_level (rev := rev) hg i).1 e).1.symm.trans
        (hbal _ (.inr (.inr (.inl (e, 0)))) (by simp) (by simp [rimTail, rimHead, Sym2.eq_swap]) i)
    · exact ((pigmentBalance_straight_level (rev := rev) hg i).2 f).1.symm.trans
        (hbal _ (.inr (.inr (.inr f))) (by simp) (by simp [rimTail, rimHead, Sym2.eq_swap]) i)
  have same : ∀ {A B : Finset (Fin N)},
      (∀ i, (if i ∈ A then (1 : ℤ) else 0) - (if i ∈ B then 1 else 0) = 0) → A = B := by
    intro A B hAB
    ext i
    have := hAB i
    by_cases h₁ : i ∈ A <;> by_cases h₂ : i ∈ B <;> simp_all
  refine (hg u).trans (Eq.trans ?_ (hg _).symm)
  show _ = h.fanPigments c (.inl _)
  rcases cellFan Γ Γ' parent u with e | e | e
  · rfl
  · exact (same fun i => hlev₂ i e).trans (same fun i => hlev₁ i _).symm
  · exact (same fun i => hlev₁ i e).symm

end IsSubdivision

end GlFoam
