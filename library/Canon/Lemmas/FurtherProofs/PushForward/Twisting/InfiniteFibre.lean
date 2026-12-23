/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.LevelMonodromy
import Canon.Lemmas.RootSystem.HighestExists

/-!
# Twistings with monodromy have infinite-dimensional fibres

Along a loop the determinants of the representations of a torus on a finite-dimensional fibre do
not change, as the elements of finite order of the torus go to roots of unity.

## Main results

* `KTheory.CompactOperatorBundle.HasLoopMonodromy.not_finiteDimensional`
-/

open Set Module
open scoped Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P ι : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] [Fintype ι]
  {τ : CompactOperatorBundle G X H P} {a : (ι → ℝ) → G} {γ : ℝ → X} {ℓ : ι → ℝ}

omit [CompleteSpace H] [Nontrivial H] in
/-- The determinant of a strongly continuous family of operators of a finite-dimensional space is
continuous. -/
theorem continuousOn_det [FiniteDimensional ℂ H] {Y : Type*} [TopologicalSpace Y] {s : Set Y}
    {f : Y → H →L[ℂ] H} (hf : ∀ v, ContinuousOn (fun y => f y v) s) :
    ContinuousOn (fun y => LinearMap.det (f y : H →ₗ[ℂ] H)) s := by
  simp only [← LinearMap.det_toMatrix (finBasis ℂ H)]
  refine continuousOn_iff_continuous_domRestrict.2 (Continuous.matrix_det
    (continuous_matrix fun i j => ?_))
  simp only [LinearMap.toMatrix_apply]
  exact ((finBasis ℂ H).coord i).continuous_of_finiteDimensional.comp
    (continuousOn_iff_continuous_domRestrict.1 (hf (finBasis ℂ H j)))

/-- **A twisting with monodromy has infinite-dimensional fibres.** -/
theorem HasLoopMonodromy.not_finiteDimensional [DecidableEq ι] (h : τ.HasLoopMonodromy a γ ℓ)
    {i : ι} (hi : ℓ i ≠ 0) : ¬ FiniteDimensional ℂ H := by
  intro hH
  obtain ⟨hγ, ⟨S⟩, hS⟩ := h
  obtain ⟨w, hw⟩ := τ.exists_act_eq (S.frame 0) (S.frame 1)
    ((S.proj_frame 0 (by simp)).trans (hγ.symm.trans (S.proj_frame 1 (by simp)).symm))
  obtain ⟨N, hN⟩ := exists_nat_gt (finrank ℂ H * |ℓ i|)
  have hN₀ : (0 : ℝ) < N := (by positivity : 0 ≤ finrank ℂ H * |ℓ i|).trans_lt hN
  let y : ι → ℝ := Pi.single i (1 / N)
  let δ : (H →L[ℂ] H) →* ℂ :=
    LinearMap.det.comp (ContinuousLinearMap.toLinearMapRingHom : (H →L[ℂ] H) →+* _).toMonoidHom
  have hD : ContinuousOn (fun s => δ (S.rep s y)) (Icc 0 1) := continuousOn_det fun v =>
    (S.continuous_rep v).comp (f := fun s => (s, y)) (by fun_prop) fun s hs => ⟨hs, trivial⟩
  have hDN : MapsTo (fun s => δ (S.rep s y)) (Icc 0 1) {z | z ^ N = 1} := fun s hs => by
    have h₀ : S.rep s 0 = 1 := by simpa [Pi.zero_def] using S.rep_int s hs 0
    have hk : ∀ k : ℕ, S.rep s ((k : ℝ) • y) = S.rep s y ^ k := fun k => by
      induction k with
      | zero => simpa using h₀
      | succ k ih => rw [Nat.cast_succ, add_smul, one_smul, S.rep_add s hs, ih, pow_succ]
    have hy : (N : ℝ) • y = fun j => ((Pi.single i 1 : ι → ℤ) j : ℝ) := by
      ext j
      rcases eq_or_ne j i with rfl | hj
      · simp [y, hN₀.ne']
      · simp [y, hj]
    change δ (S.rep s y) ^ N = 1
    rw [← map_pow, ← SubmonoidClass.coe_pow, ← hk, hy, S.rep_int s hs, OneMemClass.coe_one, map_one]
  have hfin : {z : ℂ | z ^ N = 1}.Finite :=
    (Polynomial.nthRoots N (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => by
      simpa [Polynomial.mem_nthRoots (Nat.cast_pos.1 hN₀)] using hz
  have hD₁ : δ (S.rep 1 y) = δ (S.rep 0 y) :=
    isPreconnected_Icc.constant_of_mapsTo hfin.isDiscrete hD hDN (by simp) (by simp)
  have hunit : ∀ u : unitary (H →L[ℂ] H), δ u ≠ 0 := fun u h => by
    have h' := congrArg δ (Unitary.star_mul_self_of_mem u.2)
    rw [map_mul, h, mul_zero, map_one] at h'
    exact zero_ne_one h'
  have key := congrArg δ (hS S w hw.symm y)
  have hsum : ∑ j, ℓ j * y j = ℓ i / N := by
    simp [y, Pi.single_apply, div_eq_mul_inv]
  have hsmul : ∀ (c : ℂ) (A : H →L[ℂ] H), δ (c • A) = c ^ finrank ℂ H * δ A := fun c A =>
    LinearMap.det_smul c (A : H →ₗ[ℂ] H)
  rw [map_mul δ, hsmul, map_mul δ, hD₁, hsum, mul_comm (δ w)] at key
  have hc := mul_right_cancel₀ (mul_ne_zero (hunit (S.rep 0 y)) (hunit w)) ((one_mul _).trans key)
  rw [← Circle.coe_pow, ← Circle.exp_nsmul, eq_comm, Circle.coe_eq_one, Circle.exp_eq_one] at hc
  obtain ⟨k, hk⟩ := hc
  have hn : (0 : ℝ) < finrank ℂ H := Nat.cast_pos.2 finrank_pos
  have hkN : finrank ℂ H * ℓ i = k * N := by
    rw [nsmul_eq_mul] at hk
    have hπ := Real.pi_pos.ne'
    field_simp at hk
    linarith
  have hk₁ : |(k : ℝ)| < 1 := by
    have h := congrArg abs hkN
    rw [abs_mul, abs_mul, abs_of_pos hn, abs_of_pos hN₀] at h
    exact lt_of_mul_lt_mul_right (by rwa [one_mul, ← h]) hN₀.le
  have hk₀ : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk₁)
  rw [hk₀, Int.cast_zero, zero_mul] at hkN
  exact mul_ne_zero hn.ne' hi hkN

end KTheory.CompactOperatorBundle

namespace KTheory.ConjugationTwisting

open QuantumGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L]
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (LieAlgebra.IsKilling.rootSystem H).Base}
  {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)] {C : ∀ j, CartanDatum (I j)}
  {e : (Σ j, I j) ≃ ↥b.support} {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P}

/-- **A twisting of a level that is not zero has infinite-dimensional fibres.** -/
theorem HasLevel.not_finiteDimensional {k : J → ℤ} (h : HasLevel φ H C e τ k) {j : J}
    (hC : (C j).IsFiniteType) (hI : (C j).IsIndecomposable) (i : I j) (hk : k j ≠ 0) :
    ¬ FiniteDimensional ℂ K := by
  classical
  obtain ⟨a, -, -, -, hmon⟩ := h.exists_monodromy
  obtain ⟨ℓ, hℓ, -, hm⟩ := hmon j i
  refine CompactOperatorBundle.HasLoopMonodromy.not_finiteDimensional hm (i := ⟨j, i⟩) ?_
  have hN := (C j).rootNorm_pos_of_mem_roots (hC.isGreatest_highestRoot hI).1
  have hd := (C j).d_pos i
  rw [hℓ, (C j).cartan_diag]
  positivity

end KTheory.ConjugationTwisting
