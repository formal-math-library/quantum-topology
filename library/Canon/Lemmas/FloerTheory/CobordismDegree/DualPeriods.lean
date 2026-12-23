/-
Intersection numbers of periodic domains from the closed cochain dual to one of them.
-/
import Canon.Lemmas.FloerTheory.CobordismDegree.TripleForm

/-!
# Closed cochains dual to periodic domains

In a Heegaard triple subordinate to a framed link, let a closed one-cochain of the surface extend
over the exterior of the link, and let the form take on it and every other cochain of this kind the
value of the latter on the part in `c` of the boundary of a triply periodic domain.  Then the value
of the cochain on the part in `c` of the boundary of a second domain is the intersection number.

## Main results

* `FloerTheory.CobordismDegree.sum_circlePeriods_eq_of_dual`: the intersection number.
-/

open Set Function Module Bruschlinsky SingularCochain HeegaardFloer HeegaardFloer.CurveFamily
  FloerAnalysis FloerTheory.AbsoluteGrading

noncomputable section

namespace FloerTheory.CobordismDegree

/-- **Two relations** with parts in three isotropic subspaces: the products of the second part of
one with the third part of the other are equal. -/
theorem apply_eq_apply_of_relations {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ω : LinearMap.BilinForm K V} (halt : ω.IsAlt) {A B C A' B' C' : V} (hA : ω A A' = 0)
    (hB : ω B B' = 0) (hC : ω C C' = 0) (e : A + B + C = 0) (e' : A' + B' + C' = 0) :
    ω B C' = ω B' C := by
  rw [show A = -(B + C) by rw [← sub_eq_zero, ← e]; abel,
    show A' = -(B' + C') by rw [← sub_eq_zero, ← e']; abel] at hA
  simp only [map_neg, map_add, LinearMap.neg_apply, LinearMap.add_apply, hB, hC] at hA
  rw [← LinearMap.IsAlt.neg halt C B']
  linear_combination hA

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d n : ℕ}
  {a b c : Fin d → Circle → S} {z : S}

/-- **The boundary of a triply periodic domain is a relation** among the classes of the circles. -/
theorem sum_smul_circleClass_eq_zero (K : Type*) [Field K] (hT : IsPointedTriple a b c z)
    {P : S → ℤ} {ja jb jc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja jb jc) :
    ∑ i, (ja i : K) • circleClass K (circleMap (hT.2.1.1 i)) +
      ∑ i, (jb i : K) • circleClass K (circleMap (hT.2.2.1.1 i)) +
      ∑ i, (jc i : K) • circleClass K (circleMap (hT.2.2.2.1.1 i)) = 0 :=
  LinearMap.ext fun u => by
    have h := LinearMap.congr_fun (sum_smul_degree_eq_zero hT hP) u
    simp only [LinearMap.add_apply, sum_smul_circleClass_apply, LinearMap.zero_apply] at h ⊢
    exact_mod_cast congrArg (Int.cast : ℤ → K) h

/-- **The value of a cochain dual to a periodic domain** on a second one is their intersection
number. -/
theorem sum_circlePeriods_eq_of_dual {K : Type*} [Field K] [CharZero K]
    (hT : IsTwoHandleTriple a b c z n) {P P' : S → ℤ} {ja jb jc ja' jb' jc' : Fin d → ℤ}
    (hP : HasPeriodicBoundary a b c z P ja jb jc)
    (hP' : HasPeriodicBoundary a b c z P' ja' jb' jc') {φ : oneCocycles S K}
    (hφ : IsExteriorCocycle hT.1 φ)
    (h : ∀ φ' : oneCocycles S K, IsExteriorCocycle hT.1 φ' →
      ∑ j, jc j * (circlePeriods hT.1 φ').2 j =
        partnerForm (crossingMatrix K b c) (circlePeriods hT.1 φ) (circlePeriods hT.1 φ')) :
    ∑ j, jc' j * (circlePeriods hT.1 φ).2 j =
      ((∑ i, ∑ j, jb i * jc' j * algebraicIntersection (b i) (c j) : ℤ) : K) := by
  have := hT.1.1.compactSpace
  obtain ⟨hS, ha, hb, hc, -, -, hbc, -⟩ := id hT.1
  obtain ⟨Q, hQ, halt, hn, hfin, hdim⟩ := exists_intersectionForm_of_system K hS ha
  obtain ⟨τ, hτ⟩ := exists_isPartnerPair hT hQ halt
  have hM : crossingMatrix K b c = fun i j => Q (circleClass K (circleMap (hb.1 i)))
      (circleClass K (circleMap (hc.1 j))) := funext fun i => funext fun j =>
    (hQ.apply_eq_algebraicIntersection (hb.1 i) (hc.1 j) (hbc i j)).symm
  have hiso : ∀ {g : Fin d → Circle → S} (hg : IsAttachingFamily g z),
      ∀ u ∈ systemSpan K hg, ∀ w ∈ systemSpan K hg, Q u w = 0 := fun hg =>
    hQ.systemSpan_isotropic hg
  have hmem : ∀ {g : Fin d → Circle → S} (hg : IsAttachingFamily g z) (j : Fin d → ℤ),
      ∑ i, (j i : K) • circleClass K (circleMap (hg.1 i)) ∈ systemSpan K hg := fun hg j =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- the value of a cochain on a combination of circles of `c`, with the product as functional
  have hval : ∀ {A B C : H1 S →ₗ[ℤ] K} {χ : oneCocycles S K}, C ∈ systemSpan K hc →
      A + B + C = 0 → (∀ γ, period χ γ = Q (circleClass K γ) A) → ∀ k : Fin d → ℤ,
        ∑ j, k j * (circlePeriods hT.1 χ).2 j =
          Q B (∑ i, (k i : K) • circleClass K (circleMap (hc.1 i))) := fun {A B C χ} hC e hχ k => by
    have h1 : ∑ j, k j * (circlePeriods hT.1 χ).2 j =
        Q (∑ i, (k i : K) • circleClass K (circleMap (hc.1 i))) A := by
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => congrArg _ (hχ _)
    rw [h1, show A = -B - C by rw [← sub_eq_zero, ← e]; abel, map_sub, map_neg,
      hiso hc _ (hmem hc k) _ hC, sub_zero, LinearMap.IsAlt.neg halt]
  have hper : ∀ {A : H1 S →ₗ[ℤ] K} {χ : oneCocycles S K},
      (∀ γ, period χ γ = Q (circleClass K γ) A) → circlePeriods hT.1 χ =
        (fun i => Q (circleClass K (circleMap (hb.1 i))) A,
          fun i => Q (circleClass K (circleMap (hc.1 i))) A) := fun hχ =>
    Prod.ext (funext fun i => hχ _) (funext fun i => hχ _)
  obtain ⟨Φ, hΦ⟩ := exists_functional hS φ
  obtain ⟨A, hA, B, hB, C, hC, e, hΦA⟩ := exists_relation hn halt
    (hQ.orthogonal_systemSpan hn hdim ha).le (hQ.orthogonal_systemSpan hn hdim hb).le hτ
    (Φ := Φ) (fun i => (hΦ _).symm.trans (hφ.left i)) fun i hi => (hΦ _).symm.trans (hφ.right i
      fun j => Int.cast_eq_zero.1 ((congrFun (congrFun hM i) j).trans (hi j)))
  have hφA : ∀ γ, period φ γ = Q (circleClass K γ) A := fun γ => (hΦ γ).trans (hΦA _)
  -- the cochain of the second domain
  have e₁ := sum_smul_circleClass_eq_zero K hT.1 hP
  have e₂ := sum_smul_circleClass_eq_zero K hT.1 hP'
  obtain ⟨φ', hφ'⟩ := exists_oneCocycle hS
    (Q.flip (∑ i, (ja' i : K) • circleClass K (circleMap (ha.1 i))))
  have h1 := h φ' ⟨fun i => (hφ' _).trans (hiso ha _ (Submodule.subset_span ⟨i, rfl⟩) _
    (hmem ha ja')), fun i hi => (hφ' _).trans ?_⟩
  · rw [hval (hmem hc jc') e₂ hφ', hper hφA, hper hφ', hM, partnerForm_relation halt
      (fun i j => hiso hb _ (Submodule.subset_span ⟨i, rfl⟩) _ (Submodule.subset_span ⟨j, rfl⟩))
      (fun i j => hiso hc _ (Submodule.subset_span ⟨i, rfl⟩) _ (Submodule.subset_span ⟨j, rfl⟩))
      hτ hB hC e (hmem hb jb') (hmem hc jc') e₂] at h1
    rw [hval hC e hφA, ← hQ.sum_apply hb hc hbc,
      apply_eq_apply_of_relations halt (hiso ha _ hA _ (hmem ha ja')) (hiso hb _ hB _ (hmem hb jb'))
        (hiso hc _ hC _ (hmem hc jc')) e e₂, ← h1]
    exact (apply_eq_apply_of_relations halt (hiso ha _ (hmem ha ja) _ (hmem ha ja'))
      (hiso hb _ (hmem hb jb) _ (hmem hb jb')) (hiso hc _ (hmem hc jc) _ (hmem hc jc')) e₁ e₂).symm
  · have hi' : ∀ j, Q (circleClass K (circleMap (hb.1 i))) (circleClass K (circleMap (hc.1 j))) =
        0 := fun j => by
      rw [hQ.apply_eq_algebraicIntersection (hb.1 i) (hc.1 j) (hbc i j), hi, Int.cast_zero]
    show Q (circleClass K (circleMap (hb.1 i)))
      (∑ i, (ja' i : K) • circleClass K (circleMap (ha.1 i))) = 0
    rw [show ∑ i, (ja' i : K) • circleClass K (circleMap (ha.1 i)) =
      -∑ i, (jb' i : K) • circleClass K (circleMap (hb.1 i)) -
        ∑ i, (jc' i : K) • circleClass K (circleMap (hc.1 i)) by rw [← sub_eq_zero, ← e₂]; abel,
      map_sub, map_neg, hiso hb _ (Submodule.subset_span ⟨i, rfl⟩) _ (hmem hb jb'), neg_zero,
      zero_sub, map_sum, neg_eq_zero]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, hi', smul_zero]

end FloerTheory.CobordismDegree
