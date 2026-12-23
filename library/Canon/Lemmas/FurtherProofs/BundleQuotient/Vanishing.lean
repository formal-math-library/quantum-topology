import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionCurve

/-!
# Sections with many values leave no first cohomology

Serre duality turns a first cohomology class of a bundle with zeros along a divisor into a map from
the bundle to the differentials with poles along this divisor.  If combinations of few sections of
the bundle take all values at many places, then so do combinations of few such differentials, and
there are not enough of them.

## Main results

* `CurveField.subsingleton_H1_twist_neg`
-/

open AlgebraicSet Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]

/-- A nonzero linear map takes a value on a lattice that it does not take on the vectors with a
zero. -/
theorem exists_forall_twist_ne {L : Place k K → Submodule k V}
    (hL : IsLatticeFamily L) (x : Place k K) {W : Type*} [AddCommGroup W] [Module K W]
    {φ : V →ₗ[K] W} (hφ : φ ≠ 0) :
    ∃ u ∈ L x, ∀ v ∈ twist L (-Finsupp.single x 1) x, φ v ≠ φ u := by
  classical
  obtain ⟨v₀, hv₀⟩ : ∃ v, φ v ≠ 0 := by
    by_contra! h
    exact hφ (LinearMap.ext h)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Dual K W, ψ (φ v₀) ≠ 0 := by
    by_contra! h
    exact hv₀ ((forall_dual_apply_eq_zero_iff K _).1 h)
  obtain ⟨b, hb⟩ := hL.exists_basis x
  -- a basis vector of least order
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image {j | ψ (φ (b j)) ≠ 0}
    (fun j => ord x (ψ (φ (b j)))) (by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      refine hψ ?_
      rw [← b.sum_repr v₀]
      simp only [map_sum, map_smul]
      exact Finset.sum_eq_zero fun i hi => by rw [not_not.1 (h hi), smul_zero])
  refine ⟨b j, hb ▸ self_mem_basisLattice b x j, fun v hv h => ?_⟩
  have h1 : ψ (φ v) ∈ ordGE x (1 + ord x (ψ (φ (b j)))) := by
    rw [← b.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine sum_mem fun i _ => mul_mem_ordGE ?_ ?_
    · have h2 := (mem_twist_iff hb).1 hv i
      rw [le_placeOrd_iff] at h2
      simpa using h2
    · rw [mem_ordGE]
      exact or_iff_not_imp_left.2 fun h2 => hmin i (by simpa using h2)
  rw [h, mem_ordGE, or_iff_right (by simpa using hj)] at h1
  linarith

variable [IsAlgClosed k] [IsCurveField k K] [CharZero k]

/-- **Sections with many values leave no first cohomology.** If the combinations of `r` sections
with the covectors `l` have all values at `q` places and the differentials with poles at `D` have
dimension less than `q / r`, the family with zeros at `D` has no first cohomology. -/
theorem subsingleton_H1_twist_neg {L : Place k K → Submodule k V}
    (hL : IsLatticeFamily L) {q r : ℕ} {x : Fin q → Place k K} {l : Fin q → Fin r → k}
    {D : Place k K →₀ ℤ}
    (hs : ∀ u : Fin q → V, (∀ i, u i ∈ L (x i)) → ∃ s : Fin r → V, (∀ p, s p ∈ H0 L) ∧
      ∀ i, ∑ p, l i p • s p - u i ∈ twist L (-Finsupp.single (x i) 1) (x i))
    (hq : r * finrank k (H1 (divisorLattice (-D))) < q) : Subsingleton (H1 (twist L (-D))) := by
  classical
  have hLD := hL.twist (-D)
  have hD := isLatticeFamily_divisorLattice (-D)
  have := hLD.isFiniteFamily.2
  have := hD.isFiniteFamily.2
  have : Module.Finite k (dualForms (divisorLattice (-D))) :=
    Module.Finite.equiv (LinearEquiv.ofBijective _ (bijective_dualityPairing hD)).symm
  refine Module.finrank_zero_iff (R := k).1 ?_
  rw [← finrank_dualForms hLD]
  by_contra hn
  obtain ⟨ξ, hξ, hξ0⟩ : ∃ ξ ∈ dualForms (twist L (-D)), ξ ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot fun h => hn (by rw [h, finrank_bot])
  -- the values of `ξ` at sections have poles at `D`
  have hpole : ∀ v ∈ H0 L, LinearMap.toSpanSingleton K _ (ξ v) ∈ dualForms (divisorLattice (-D)) :=
    fun v hv y f hf => by
      rw [LinearMap.toSpanSingleton_apply, ← map_smul]
      refine hξ y _ fun g hg => ?_
      rw [smul_smul]
      have h := mul_mem_ordGE hg hf
      rw [add_neg_cancel, ordGE_zero] at h
      exact hL.smul_mem h (mem_H0.1 hv y)
  choose u hu hu' using fun i => exists_forall_twist_ne hL (x i) hξ0
  choose s hs0 hs using fun i => hs (Pi.single i (u i)) fun j => by
    rcases eq_or_ne j i with rfl | h
    · simpa using hu j
    · simp [h]
  let τ : Fin q → Fin r → dualForms (divisorLattice (-D)) := fun i p => ⟨_, hpole _ (hs0 i p)⟩
  have hτ : LinearIndependent k τ := Fintype.linearIndependent_iff.2 fun c hc j => by
    have h1 : ∀ p, ξ (∑ i, c i • s i p) = 0 := fun p => by
      have h2 := LinearMap.congr_fun (congrArg Subtype.val (congrFun hc p)) (1 : K)
      rw [map_sum]
      simpa [τ, LinearMap.map_smul_of_tower] using h2
    have h2 : ∑ p, l j p • ∑ i, c i • s i p - c j • u j ∈
        twist L (-Finsupp.single (x j) 1) (x j) := by
      have h3 := sum_mem fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (c i) (hs i j)
      have h4 : ∑ i, c i • (Pi.single i (u i) : Fin q → V) j = c j • u j := by
        rw [Finset.sum_eq_single j (fun i _ h => by rw [Pi.single_eq_of_ne h.symm, smul_zero])
          (by simp), Pi.single_eq_same]
      simp only [smul_sub, Finset.sum_sub_distrib, h4, Finset.smul_sum, smul_comm (c _)] at h3
      rw [Finset.sum_comm] at h3
      simpa only [Finset.smul_sum] using h3
    by_contra h3
    refine hu' j _ (Submodule.smul_mem _ (-(c j)⁻¹) h2) ?_
    rw [LinearMap.map_smul_of_tower, map_sub, map_sum, Finset.sum_eq_zero fun p _ => by
      rw [LinearMap.map_smul_of_tower, h1, smul_zero], zero_sub, LinearMap.map_smul_of_tower,
      smul_neg, neg_smul, neg_neg, inv_smul_smul₀ h3]
  have h1 := hτ.fintype_card_le_finrank
  simp only [finrank_pi_fintype, finrank_dualForms hD, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at h1
  omega

end CurveField
