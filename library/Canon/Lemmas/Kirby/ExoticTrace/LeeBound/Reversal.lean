/-
The negative crossings of a diagram with some components reversed.
-/
import Canon.Lemmas.Diagram.PresentsReorient
import Canon.Lemmas.Lee.LinkingHeights

/-!
# Negative crossings after reversing components

Reversing a set of components of a diagram changes the sign at exactly the crossings of a
reversed and a kept component, so the number of negative crossings grows by the linking numbers of
the ordered pairs of components that the set tells apart.  If the linking numbers are all equal
once the components marked by `δ` are reversed, this number depends only on the size of the set
`δ + ε`, and is the same for that size and its complement.  So among `2r + 1` components the
choices with `r` or `r + 1` marked components all have as many negative crossings as one of them,
and there are `2 * C(2r+1, r)` of them.

## Main results

* `Diagram.PD.IsMarking.card_negative_reorient`: the change of the number of negative crossings.
* `Diagram.PD.IsMarking.card_negative_reorient_of_linkingNumber`: equal linking numbers.
* `Diagram.PD.IsMarking.card_negative_of_mem_middleReversals`: the middle sizes.
* `Diagram.card_middleReversals`: their number.
-/

open scoped Manifold

noncomputable section

namespace Diagram

/-- The choices `ε` of reversed components that, after `δ`, leave `r` or `r + 1` of the `2r + 1`
components reversed. -/
def middleReversals (r : ℕ) (δ : Fin (2 * r + 1) → Bool) :
    Finset (Fin (2 * r + 1) → Bool) :=
  Finset.univ.filter fun ε => (Finset.univ.filter fun i => δ i != ε i).card = r ∨
    (Finset.univ.filter fun i => δ i != ε i).card = r + 1

/-- There are `2 * C(2r+1, r)` middle choices. -/
theorem card_middleReversals (r : ℕ) (δ : Fin (2 * r + 1) → Bool) :
    (middleReversals r δ).card = 2 * Nat.choose (2 * r + 1) r := by
  classical
  let S : Finset (Finset (Fin (2 * r + 1))) :=
    Finset.univ.powersetCard r ∪ Finset.univ.powersetCard (r + 1)
  have hS : S.card = 2 * Nat.choose (2 * r + 1) r := by
    rw [Finset.card_union_of_disjoint, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, Nat.choose_symm_of_eq_add (by omega : 2 * r + 1 = r + (r + 1))]
    · omega
    · refine Finset.disjoint_left.2 fun s h h' => ?_
      rw [Finset.mem_powersetCard] at h h'
      omega
  rw [← hS]
  refine Finset.card_nbij' (fun ε => Finset.univ.filter fun i => δ i != ε i)
    (fun s i => δ i != decide (i ∈ s)) (fun ε hε => ?_) (fun s hs => ?_) (fun ε _ => ?_)
    fun s _ => ?_
  · simpa [middleReversals, S, Finset.mem_powersetCard] using hε
  · have h : (Finset.univ.filter fun i => δ i != (δ i != decide (i ∈ s))) = s := by
      ext i
      cases δ i <;> simp
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [h]
    simpa [S, Finset.mem_powersetCard] using hs
  · funext i
    cases hd : δ i <;> cases he : ε i <;> simp [hd, he]
  · ext i
    cases δ i <;> simp

/-- The ordered pairs that a choice of components tells apart, counted by the sizes of its two
parts. -/
theorem sum_sum_bne_eq {k : ℕ} (t : Fin k → Bool) :
    (∑ i, ∑ j, if t i ≠ t j then (1 : ℤ) else 0) =
      2 * ((Finset.univ.filter fun i => t i).card : ℤ) *
        ((k : ℤ) - (Finset.univ.filter fun i => t i).card) := by
  have h1 : ∀ i j, (if t i ≠ t j then (1 : ℤ) else 0) =
      (if t i then 1 else 0) + (if t j then 1 else 0) -
        2 * (if t i then 1 else 0) * (if t j then 1 else 0) := by
    intro i j
    cases t i <;> cases t j <;> simp
  have hs : (∑ i, if t i then (1 : ℤ) else 0) = (Finset.univ.filter fun i => t i).card := by
    rw [Finset.sum_boole]
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hs]
  ring

namespace PD

variable {k : ℕ} {P : PD} {o o' : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} {ε : Fin k → Bool}

/-- The sign of a crossing changes exactly when one of its two strands is reversed. -/
theorem sign_of_out_eq (ho : ∀ d, o'.out d = (o.out d != ε (comp d))) (c : P.Crossing) :
    P.sign o' c =
      if ε (comp (c, 0)) ≠ ε (comp (c, 1)) then -P.sign o c else P.sign o c := by
  rw [KhovanovB.sign_eq_ite_orientedState o', KhovanovB.sign_eq_ite_orientedState o,
    P.orientedState_apply o', P.orientedState_apply o, ho, ho]
  cases o.out (c, 0) <;> cases o.out (c, 1) <;> cases ε (comp (c, 0)) <;>
    cases ε (comp (c, 1)) <;> cases P.oddOver c <;> rfl

/-- **Reversing components.**  The number of negative crossings grows by the linking numbers of
the ordered pairs of components of which exactly one is reversed. -/
theorem IsMarking.card_negative_reorient (hm : P.IsMarking o D comp par) (hD : D.IsDiagramOf L)
    (ho : ∀ d, o'.out d = (o.out d != ε (comp d))) :
    ((Finset.univ.filter fun c => P.sign o' c = -1).card : ℤ) =
      (Finset.univ.filter fun c => P.sign o c = -1).card +
        ∑ i, ∑ j, if ε i ≠ ε j then L.linkingNumber i j else 0 := by
  classical
  obtain ⟨L', hiso, hproj⟩ := hD
  have hlk : ∀ i j : Fin k, (if ε i ≠ ε j then L.linkingNumber i j else 0) =
      ∑ c : P.Crossing, if comp (c, if P.oddOver c then 1 else 0) = i then
        (if comp (c, if P.oddOver c then 0 else 1) = j then
          (if ε i ≠ ε j then P.sign o c else 0) else 0) else 0 := by
    intro i j
    by_cases hij : ε i ≠ ε j
    · rw [if_pos hij, hiso.linkingNumber_eq, ← hm.sum_sign_over_eq hproj
        (fun h' => hij (congrArg ε h')), Finset.sum_filter]
      exact Finset.sum_congr rfl fun c _ => by rw [← ite_and, if_pos hij]
    · rw [if_neg hij]
      exact (Finset.sum_eq_zero fun c _ => by rw [if_neg hij, ite_self, ite_self]).symm
  simp only [hlk]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm, ← Finset.sum_boole,
    ← Finset.sum_boole, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, sign_of_out_eq ho c]
  rw [KhovanovB.sign_eq_ite_orientedState o c]
  cases P.oddOver c <;> cases h0 : ε (comp (c, 0)) <;> cases h1 : ε (comp (c, 1)) <;>
    cases P.orientedState o c <;> simp [h0, h1]

/-- **Equal linking numbers.**  If the linking numbers are all `l` once the components marked by
`δ` are reversed, only the numbers of marked components before and after count. -/
theorem IsMarking.card_negative_reorient_of_linkingNumber (hm : P.IsMarking o D comp par)
    (hD : D.IsDiagramOf L) {δ : Fin k → Bool} {l : ℤ}
    (hl : ∀ i j, i ≠ j → L.linkingNumber i j = if δ i = δ j then l else -l)
    (ho : ∀ d, o'.out d = (o.out d != ε (comp d))) :
    ((Finset.univ.filter fun c => P.sign o' c = -1).card : ℤ) =
      (Finset.univ.filter fun c => P.sign o c = -1).card +
        (2 * l * (Finset.univ.filter fun i => δ i != ε i).card *
            ((k : ℤ) - (Finset.univ.filter fun i => δ i != ε i).card) -
          2 * l * (Finset.univ.filter fun i => δ i).card *
            ((k : ℤ) - (Finset.univ.filter fun i => δ i).card)) := by
  rw [hm.card_negative_reorient hD ho]
  congr 1
  have h : ∀ i j, (if ε i ≠ ε j then L.linkingNumber i j else 0) =
      l * ((if (δ i != ε i) ≠ (δ j != ε j) then (1 : ℤ) else 0) -
        if δ i ≠ δ j then (1 : ℤ) else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp
    rw [hl i j hij]
    cases δ i <;> cases δ j <;> cases ε i <;> cases ε j <;> simp
  simp only [h, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_sum_bne_eq]
  ring

/-- **The middle sizes.**  Among `2r + 1` components with equal linking numbers after reversing
the `r` marked ones, the middle choices all leave the number of negative crossings as it is. -/
theorem IsMarking.card_negative_of_mem_middleReversals {r : ℕ} {D : PlaneDiagram (2 * r + 1)}
    {comp : P.Dart → Fin (2 * r + 1)} (hm : P.IsMarking o D comp par)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (2 * r + 1)} (hD : D.IsDiagramOf L)
    {δ : Fin (2 * r + 1) → Bool} {l : ℤ} (hδ : (Finset.univ.filter fun i => δ i).card = r)
    (hl : ∀ i j, i ≠ j → L.linkingNumber i j = if δ i = δ j then l else -l)
    {ε : Fin (2 * r + 1) → Bool} (hε : ε ∈ middleReversals r δ)
    (o' : P.Orientation) (ho : ∀ d, o'.out d = (o.out d != ε (comp d))) :
    (Finset.univ.filter fun c => P.sign o' c = -1).card =
      (Finset.univ.filter fun c => P.sign o c = -1).card := by
  have h := hm.card_negative_reorient_of_linkingNumber hD hl ho
  rw [hδ] at h
  rcases (Finset.mem_filter.1 hε).2 with hc | hc <;>
    (rw [hc] at h; push_cast at h; ring_nf at h; exact_mod_cast h)

end PD

end Diagram
