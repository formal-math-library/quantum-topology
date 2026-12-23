import Canon.Lemmas.Lie.FixedPointFreePair.Fixed
import Canon.Lemmas.Lie.TrigonometricRMatrix.FixedEngel
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# The dimension of commuting fixed points in a class of automorphisms

An eigenvector of an automorphism acts nilpotently when its eigenvalue is no root of unity of small
order. So near an automorphism whose fixed points are semisimple no eigenvalue but `1` is near `1`,
and along an entire family of automorphisms the multiplicity of `1` is at least its value there.

## Main results

* `LieAlgebra.finrank_fixed_le`: the multiplicity of `1` along an entire family.
-/

noncomputable section

open Module Module.End Filter Topology

namespace LieAlgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

/-- An eigenvector acts nilpotently when no small power of its eigenvalue is one. -/
theorem pow_ad_eq_zero_of_apply_eq_smul (A : L ≃ₗ⁅ℂ⁆ L) {a : ℂ} {v : L} (hv : A v = a • v)
    (ha : ∀ j, 0 < j → j ≤ finrank ℂ L → a ^ j ≠ 1) : ad ℂ L v ^ finrank ℂ L = 0 := by
  set E : ℂ → Submodule ℂ L := fun b ↦ maxGenEigenspace (A : L →ₗ[ℂ] L) b
  have hE : ∀ y : L, y ∈ ⨆ b, E b := fun y ↦ by
    rw [show ⨆ b, E b = ⊤ from iSup_maxGenEigenspace_eq_top _]; trivial
  have hvE : v ∈ E a := by
    refine (mem_maxGenEigenspace _ _ _).2 ⟨1, ?_⟩
    rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
    exact hv
  refine LinearMap.ext fun y ↦ ?_
  induction hE y using Submodule.iSup_induction' with
  | zero => simp
  | add u w _ _ hu hw => rw [map_add, hu, hw, LinearMap.zero_apply, LinearMap.zero_apply,
      LinearMap.zero_apply, add_zero]
  | mem b y hy =>
    by_contra hne
    rw [LinearMap.zero_apply] at hne
    have hy0 : ∀ k ≤ finrank ℂ L, (ad ℂ L v ^ k) y ≠ 0 := fun k hk h0 ↦ hne (by
      rw [← Nat.sub_add_cancel hk, pow_add, Module.End.mul_apply, h0, map_zero])
    have hmem : ∀ k, (ad ℂ L v ^ k) y ∈ E (a ^ k * b) := fun k ↦ by
      induction k with
      | zero => simpa using hy
      | succ k ih =>
        rw [pow_succ' (ad ℂ L v), Module.End.mul_apply, pow_succ' a, mul_assoc]
        exact LieHom.lie_mem_maxGenEigenspace A.toLieHom hvE ih
    have hb : b ≠ 0 := by
      rintro rfl
      obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).1 hy
      rw [zero_smul, sub_zero] at hk
      have hinj : Function.Injective ((A : L →ₗ[ℂ] L) ^ k) := by
        rw [Module.End.coe_pow]
        exact Function.Injective.iterate A.injective k
      exact hy0 0 (Nat.zero_le _) (by simpa using hinj (hk.trans (map_zero _).symm))
    have ha0 : a ≠ 0 := by
      rintro rfl
      refine hy0 1 ?_ ?_
      · by_contra h
        have h0 : finrank ℂ L = 0 := by omega
        exact hy0 0 (Nat.zero_le _) (by
          have := finrank_zero_iff.1 h0
          exact Subsingleton.elim _ _)
      · rw [zero_smul] at hv
        rw [A.injective (hv.trans (map_zero A).symm)]
        simp
    have hinj : Function.Injective fun k : Fin (finrank ℂ L + 1) ↦ a ^ (k : ℕ) * b := by
      have key : ∀ i j : ℕ, i < j → j ≤ finrank ℂ L → a ^ i * b ≠ a ^ j * b := fun i j hij hj h ↦ by
        have h1 := mul_right_cancel₀ hb h
        rw [← Nat.add_sub_cancel' hij.le, pow_add] at h1
        exact ha (j - i) (by omega) (by omega)
          (mul_left_cancel₀ (pow_ne_zero i ha0) (h1.symm.trans (mul_one _).symm))
      intro i j hij
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hij (key i j h (by omega))
      · exact h
      · exact absurd hij.symm (key j i h (by omega))
    have hlin := iSupIndep.linearIndependent _
      ((independent_maxGenEigenspace (A : L →ₗ[ℂ] L)).comp hinj)
      (v := fun k : Fin (finrank ℂ L + 1) ↦ (ad ℂ L v ^ (k : ℕ)) y) (fun k ↦ hmem k)
      fun k ↦ hy0 k (by omega)
    have := hlin.fintype_card_le_finrank
    simp at this

/-- Near a member of an entire family whose fixed points do not act nilpotently no eigenvalue but
`1` is near `1`. -/
theorem exists_eventually_eq_one (A : ℂ → L ≃ₗ⁅ℂ⁆ L)
    (hA : ∀ (x : L) (ξ : Dual ℂ L), Differentiable ℂ fun u ↦ ξ (A u x))
    (h0 : ∀ v, A 0 v = v → ad ℂ L v ^ finrank ℂ L = 0 → v = 0) :
    ∃ δ > 0, ∀ᶠ u in 𝓝 (0 : ℂ), ∀ a, HasEigenvalue (A u : L →ₗ[ℂ] L) a → ‖a - 1‖ < δ → a = 1 := by
  classical
  let b := Module.finBasis ℂ L
  let c := b.equivFun
  let M : ℂ → Matrix _ _ ℂ := fun u ↦ LinearMap.toMatrix b b (A u : L →ₗ[ℂ] L)
  have hM : Continuous M := continuous_matrix fun i j ↦ by
    simpa [M, LinearMap.toMatrix_apply] using (hA (b j) (b.coord i)).continuous
  let T : (Fin (finrank ℂ L) → ℂ) →ₗ[ℂ] Matrix (Fin (finrank ℂ L)) (Fin (finrank ℂ L)) ℂ :=
    (LinearMap.toMatrix b b).toLinearMap ∘ₗ (ad ℂ L : L →ₗ[ℂ] Module.End ℂ L) ∘ₗ c.symm.toLinearMap
  have hT : Continuous T := T.continuous_of_finiteDimensional
  have hMc : ∀ u v, (M u).mulVec (c v) = c (A u v) := fun u v ↦
    LinearMap.toMatrix_mulVec_repr b b (A u : L →ₗ[ℂ] L) v
  have hTc : ∀ v, T (c v) = LinearMap.toMatrix b b (ad ℂ L v) := fun v ↦ by
    simp [T]
  have hTpow : ∀ v, T (c v) ^ finrank ℂ L = LinearMap.toMatrix b b (ad ℂ L v ^ finrank ℂ L) :=
    fun v ↦ by rw [hTc, LinearMap.toMatrix_pow]
  have hev : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 1), ∀ w ∈ Metric.sphere (0 : Fin (finrank ℂ L) → ℂ) 1,
      (M p.1).mulVec w ≠ p.2 • w ∨ T w ^ finrank ℂ L ≠ 0 := by
    refine IsCompact.eventually_forall_of_forall_eventually (isCompact_sphere _ _) fun w hw ↦ ?_
    obtain ⟨v, rfl⟩ := c.surjective w
    have hv : v ≠ 0 := by
      rintro rfl
      simp at hw
    have h1 : (M 0).mulVec (c v) ≠ (1 : ℂ) • c v ∨ T (c v) ^ finrank ℂ L ≠ 0 := by
      by_contra! h
      refine hv (h0 v (c.injective ?_) ((LinearMap.toMatrix b b).injective ?_))
      · rw [← hMc, h.1, one_smul]
      · rw [← hTpow, h.2, map_zero]
    have hc1 : Continuous fun p : (ℂ × ℂ) × (Fin (finrank ℂ L) → ℂ) ↦
        (M p.1.1).mulVec p.2 - p.1.2 • p.2 := by fun_prop
    have hc2 : Continuous fun p : (ℂ × ℂ) × (Fin (finrank ℂ L) → ℂ) ↦ T p.2 ^ finrank ℂ L := by
      fun_prop
    rcases h1 with h1 | h1
    · filter_upwards [hc1.continuousAt.eventually_ne (sub_ne_zero.2 h1)] with p hp
      exact Or.inl (sub_ne_zero.1 hp)
    · filter_upwards [hc2.continuousAt.eventually_ne h1] with p hp
      exact Or.inr hp
  have hroot : ∀ᶠ a in 𝓝 (1 : ℂ), a ≠ 1 → ∀ j, 0 < j → j ≤ finrank ℂ L → a ^ j ≠ 1 := by
    let S : Finset ℂ := (Finset.range (finrank ℂ L + 1)).biUnion fun j ↦
      (Polynomial.nthRootsFinset j (1 : ℂ)).erase 1
    have hS : (S : Set ℂ)ᶜ ∈ 𝓝 (1 : ℂ) :=
      S.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp [S])
    filter_upwards [hS] with a ha ha1 j hj hjL h
    refine ha (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 (by omega), ?_⟩))
    exact Finset.mem_erase.2 ⟨ha1, (Polynomial.mem_nthRootsFinset hj _).2 h⟩
  have hall := hev.and (hroot.prod_inr_nhds 0)
  rw [nhds_prod_eq, eventually_prod_iff] at hall
  obtain ⟨pa, hpa, pb, hpb, h⟩ := hall
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 hpb
  refine ⟨δ, hδ, hpa.mono fun u hu a ha haδ ↦ ?_⟩
  by_contra ha1
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  obtain ⟨h1, h2⟩ := h hu (hδb (by rwa [dist_eq_norm]))
  have hcv : c v ≠ 0 := fun e ↦ hv.2 (c.injective (e.trans (map_zero c).symm))
  have hnorm : ‖c v‖ ≠ 0 := norm_ne_zero_iff.2 hcv
  have hw := h1 ((‖c v‖⁻¹ : ℂ) • c v) (by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ hnorm])
  have hAv : A u v = a • v := hv.apply_eq_smul
  rw [← map_smul, hMc, hTpow] at hw
  rcases hw with hw | hw
  · exact hw (by rw [map_smul, hAv, map_smul, map_smul, map_smul, smul_comm])
  · refine hw ?_
    rw [pow_ad_eq_zero_of_apply_eq_smul (A u) (a := a) (by rw [map_smul, hAv, smul_comm]) (h2 ha1),
      map_zero]

/-- A monic polynomial whose nonzero roots are bounded below has a bounded below lowest coefficient.
-/
theorem _root_.Polynomial.pow_le_norm_trailingCoeff {p : Polynomial ℂ} (hp : p.Monic) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : ∀ a, p.IsRoot a → a ≠ 0 → δ ≤ ‖a‖) :
    δ ^ p.natDegree ≤ ‖p.trailingCoeff‖ := by
  have hs := IsAlgClosed.splits p
  have key : ∀ S : Multiset ℂ, (∀ a ∈ S, a ≠ 0 → δ ≤ ‖a‖) → δ ^ Multiset.card S ≤
      ‖(S.map fun a ↦ Polynomial.X - Polynomial.C a).prod.trailingCoeff‖ := fun S ↦ by
    induction S using Multiset.induction_on with
    | empty => simp [Polynomial.trailingCoeff]
    | cons a S ih =>
      intro hr
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, Polynomial.trailingCoeff_mul,
        norm_mul, pow_succ']
      refine mul_le_mul ?_ (ih fun a ha ↦ hr a (Multiset.mem_cons_of_mem ha)) (by positivity)
        (norm_nonneg _)
      rcases eq_or_ne a 0 with rfl | ha
      · simpa [Polynomial.trailingCoeff] using hδ1
      · rw [Polynomial.trailingCoeff, Polynomial.natTrailingDegree_eq_zero.2 (Or.inr (by simpa))]
        simpa using hr a (Multiset.mem_cons_self _ _) ha
  rw [hs.natDegree_eq_card_roots]
  conv_rhs => rw [hs.eq_prod_roots_of_monic hp]
  exact key _ fun a ha ↦ h a (Polynomial.isRoot_of_mem_roots ha)

/-- **The multiplicity of `1` along an entire family of automorphisms** is at least its value at a
member whose fixed points do not act nilpotently. -/
theorem finrank_fixed_le (A : ℂ → L ≃ₗ⁅ℂ⁆ L)
    (hA : ∀ (x : L) (ξ : Dual ℂ L), Differentiable ℂ fun u ↦ ξ (A u x))
    (h0 : ∀ v, A 0 v = v → ad ℂ L v ^ finrank ℂ L = 0 → v = 0) (t : ℂ) :
    finrank ℂ (maxGenEigenspace (A 0 : L →ₗ[ℂ] L) 1) ≤
      finrank ℂ (maxGenEigenspace (A t : L →ₗ[ℂ] L) 1) := by
  classical
  let b := Module.finBasis ℂ L
  let N : ℂ → Matrix _ _ ℂ := fun u ↦
    LinearMap.toMatrix b b ((A u : L →ₗ[ℂ] L) - (1 : ℂ) • 1)
  have hN : ∀ i j, Differentiable ℂ fun u ↦ N u i j := fun i j ↦ by
    simpa [N, LinearMap.toMatrix_apply] using (hA (b j) (b.coord i)).sub_const (b.repr (b j) i)
  have hcoeff := differentiable_charpoly_coeff N hN
  have hiff : ∀ u, finrank ℂ (maxGenEigenspace (A u : L →ₗ[ℂ] L) 1) =
      (N u).charpoly.natTrailingDegree := fun u ↦ by
    rw [maxGenEigenspace_eq_maxGenEigenspace_zero, LinearMap.finrank_maxGenEigenspace_zero_eq,
      LinearMap.charpoly_toMatrix]
  rw [hiff, hiff]
  obtain ⟨δ, hδ, hnear⟩ := exists_eventually_eq_one A hA h0
  have hpos : 0 < min δ 1 ^ finrank ℂ L := by positivity
  have hsmall : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ k ∈ Finset.range (N 0).charpoly.natTrailingDegree,
      ‖(N u).charpoly.coeff k‖ < min δ 1 ^ finrank ℂ L := by
    refine (Finset.eventually_all _).2 fun k hk ↦ ?_
    refine ((hcoeff k).continuous.norm.tendsto 0).eventually (gt_mem_nhds ?_)
    rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (Finset.mem_range.1 hk), norm_zero]
    exact hpos
  have hzero : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ k < (N 0).charpoly.natTrailingDegree,
      (N u).charpoly.coeff k = 0 := by
    filter_upwards [hnear, hsmall] with u hu1 hu2 k hk
    refine Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hk.trans_le ?_)
    by_contra! hlt
    refine (hu2 _ (Finset.mem_range.2 hlt)).not_ge ?_
    have h1 := Polynomial.pow_le_norm_trailingCoeff (Matrix.charpoly_monic (N u)) (δ := min δ 1)
      (by positivity) (min_le_right _ _) fun a ha ha0 ↦ ?_
    · rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h1
    · by_contra! hlt
      refine ha0 ?_
      have h2 := hu1 (a + 1) ?_ (by simpa using hlt.trans_le (min_le_left _ _))
      · simpa using h2
      · rw [LinearMap.charpoly_toMatrix, ← hasEigenvalue_iff_isRoot_charpoly] at ha
        obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
        refine hasEigenvalue_of_hasEigenvector (x := v) ⟨mem_eigenspace_iff.2 ?_, hv.2⟩
        have h3 := hv.apply_eq_smul
        rw [LinearMap.sub_apply, one_smul, Module.End.one_apply, sub_eq_iff_eq_add] at h3
        rw [h3, add_smul, one_smul]
  refine Polynomial.le_natTrailingDegree (Matrix.charpoly_monic _).ne_zero fun k hk ↦ ?_
  exact congrFun (((hcoeff k).differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    analyticOnNhd_const (hzero.mono fun u hu ↦ hu k hk)) t

end LieAlgebra
