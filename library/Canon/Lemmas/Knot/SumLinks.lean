/-
Links of a disjoint union of two manifolds.
-/
import Canon.Lemmas.Knot.Isotopy
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Links of a disjoint union of two manifolds

A component of a link of a disjoint union `M ⊕ M'` lies in one of the two summands, and an
isotopy keeps it there; so equivalent links have the same number of components in `M'`.  The
components of a link of `M` can be put in the two copies of `M` in `M ⊕ M`.

The number of components of a link `L` of `M ⊕ M'` that lie in `M'` is written
`(Finset.univ.filter fun i => (L i 0).isRight = true).card`: a component lies in `M'` when its
point at the parameter `0` does.

## Main definitions

* `Knot.Link.sumOf L ε`: the link of `M ⊕ M` made of the components of a link `L` of `M`, each
  put in the first or in the second copy of `M`.

## Main results

* `Knot.Link.Equivalent.card_filter_isRight_eq`: equivalent links have the same number of
  components in the second summand.
* `Knot.Link.card_filter_isRight_sumOf`: the number of components of `Knot.Link.sumOf L ε` in
  the second copy.
* `Knot.Link.carrier_sumOf_false`: the image of a link put in the first copy.
-/

open scoped Manifold ContDiff

namespace Knot.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] {n : ℕ}

/-- A component of a link of a disjoint union lies in one summand. -/
theorem isRight_apply (L : Link I (M ⊕ M') n) (i : Fin n) (s t : ℝ) :
    (L i s).isRight = (L i t).isRight :=
  PreconnectedSpace.constant inferInstance (continuous_isRight.comp (L.contMDiff i).continuous)

/-- An isotopy of links of a disjoint union keeps every component in its summand. -/
theorem IsotopicB.isRight_eq {L L' : Link I (M ⊕ M') n} (h : L.IsotopicB L') (i : Fin n) :
    (L i 0).isRight = (L' i 0).isRight := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  have hc : Continuous fun u : ℝ => (F u i 0).isRight :=
    continuous_isRight.comp ((hF i).continuous.comp (continuous_id.prodMk continuous_const))
  exact PreconnectedSpace.constant inferInstance hc

/-- Equivalent links of a disjoint union have the same number of components in the second
summand. -/
theorem Equivalent.card_filter_isRight_eq {L L' : Link I (M ⊕ M') n} (h : L.Equivalent L') :
    (Finset.univ.filter fun i => (L i 0).isRight = true).card =
      (Finset.univ.filter fun i => (L' i 0).isRight = true).card := by
  obtain ⟨σ, hσ⟩ := h
  rw [Finset.card_filter, Finset.card_filter,
    ← Equiv.sum_comp σ fun i => if (L i 0).isRight = true then 1 else 0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hσ.isRight_eq i]
  rfl

/-- The curve of a disjoint union `M ⊕ M` that follows a component of a link of `M` in one of
the two copies is smooth. -/
theorem contMDiff_sumOf (L : Link I M n) (ε : Fin n → Bool) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞
      (fun t => if ε i = true then (Sum.inr (L i t) : M ⊕ M) else Sum.inl (L i t)) := by
  cases h : ε i
  · simp only [Bool.false_eq_true, if_false]
    exact ContMDiff.inl.comp (L.contMDiff i)
  · simp only [if_true]
    exact ContMDiff.inr.comp (L.contMDiff i)

/-- The link of the disjoint union `M ⊕ M` of two copies of `M` made of the components of the
link `L` of `M`: the component `i` lies in the second copy if `ε i` is true and in the first
copy otherwise, with the parametrization of `L`. -/
def sumOf (L : Link I M n) (ε : Fin n → Bool) : Link I (M ⊕ M) n where
  isManifold := haveI := L.isManifold; inferInstance
  t2Space := haveI := L.t2Space; inferInstance
  toFun i t := if ε i = true then Sum.inr (L i t) else Sum.inl (L i t)
  contMDiff' := L.contMDiff_sumOf ε
  periodic' i t := by
    simp only
    rw [L.periodic i t]
  mfderiv_ne_zero' i t h0 := by
    have hfold : ContMDiff I I ∞ (Sum.elim id id : M ⊕ M → M) :=
      ContMDiff.sumElim contMDiff_id contMDiff_id
    have hcomp : (Sum.elim id id : M ⊕ M → M) ∘
        (fun t => if ε i = true then (Sum.inr (L i t) : M ⊕ M) else Sum.inl (L i t)) = L i := by
      funext t
      cases ε i <;> rfl
    have hd := mfderiv_comp t (hfold.mdifferentiableAt (by simp))
      ((L.contMDiff_sumOf ε i).mdifferentiableAt (by simp))
    rw [hcomp, h0, ContinuousLinearMap.comp_zero] at hd
    exact L.mfderiv_ne_zero i t hd
  injective' i j s t h := by
    cases hi : ε i <;> cases hj : ε j <;> simp only [hi, hj, if_true] at h
    · exact L.injective (Sum.inl.inj h)
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact L.injective (Sum.inr.inj h)

theorem sumOf_apply (L : Link I M n) (ε : Fin n → Bool) (i : Fin n) (t : ℝ) :
    L.sumOf ε i t = if ε i = true then Sum.inr (L i t) else Sum.inl (L i t) :=
  rfl

/-- The number of components of `Knot.Link.sumOf L ε` in the second copy of `M` is the number of
indices `i` at which `ε i` is true. -/
theorem card_filter_isRight_sumOf (L : Link I M n) (ε : Fin n → Bool) :
    (Finset.univ.filter fun i => (L.sumOf ε i 0).isRight = true).card =
      (Finset.univ.filter fun i => ε i = true).card := by
  refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
  rw [sumOf_apply]
  cases ε i <;> simp

/-- The image of a link all of whose components are put in the first copy of `M` is the image
of the link in the first copy. -/
theorem carrier_sumOf_false (L : Link I M n) :
    (L.sumOf fun _ => false).carrier = Sum.inl '' L.carrier := by
  ext x
  simp only [mem_carrier, Set.mem_image, sumOf_apply, Bool.false_eq_true, if_false]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨L i t, ⟨i, t, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨i, t, rfl⟩, rfl⟩
    exact ⟨i, t, rfl⟩

end Knot.Link
