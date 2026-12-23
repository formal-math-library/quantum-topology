/-
Linear maps of a product with the plane which keep the three sectors are isotopic to the identity.
-/
import Canon.Lemmas.HandleCalculus.AdaptedBall.Family
import Canon.Lemmas.Surface.PlaneIsotopy

/-!
# Linear maps that keep the sectors

A linear map of `V × ℝ²` which keeps the products with the three sectors has the form
`(x, w) ↦ (A x + B w, s w)` with `s > 0`.  When `det A > 0` it is joined to the identity by maps
of this form, so near the origin it is the end of an isotopy with arbitrarily small support which
keeps the sectors.

## Main results

* `HandleCalculus.blockMap`: the maps of this form.
* `HandleCalculus.det_blockMap`: their determinant.
* `HandleCalculus.exists_sectorFamily_blockMap`: the isotopy.
-/

open Set Function Metric Filter Manifold
open scoped NNReal Topology ContDiff Manifold

noncomputable section

namespace HandleCalculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The linear map `(x, w) ↦ (A x + B w, s w)`. -/
def blockMap (A : V →L[ℝ] V) (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] V) (s : ℝ) :
    V × EuclideanSpace ℝ (Fin 2) →L[ℝ] V × EuclideanSpace ℝ (Fin 2) :=
  (A.comp (ContinuousLinearMap.fst ℝ V (EuclideanSpace ℝ (Fin 2))) +
      B.comp (ContinuousLinearMap.snd ℝ V (EuclideanSpace ℝ (Fin 2)))).prod
    (s • ContinuousLinearMap.snd ℝ V (EuclideanSpace ℝ (Fin 2)))

@[simp] theorem blockMap_apply (A : V →L[ℝ] V) (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] V) (s : ℝ)
    (p : V × EuclideanSpace ℝ (Fin 2)) : blockMap A B s p = (A p.1 + B p.2, s • p.2) := rfl

variable [FiniteDimensional ℝ V]

/-- A block map with invertible blocks is invertible. -/
theorem bijective_blockMap {A : V →L[ℝ] V} (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] V) {s : ℝ}
    (hA : Injective A) (hs : s ≠ 0) : Bijective (blockMap A B s) := by
  have hinj : Injective (blockMap A B s) := by
    intro p q h
    simp only [blockMap_apply, Prod.mk.injEq] at h
    have h2 : p.2 = q.2 := smul_right_injective _ hs h.2
    rw [h2, add_left_inj] at h
    exact Prod.ext (hA h.1) h2
  exact ⟨hinj, (blockMap A B s).toLinearMap.surjective_of_injective hinj⟩

/-- The determinant of a block map does not depend on the upper corner. -/
theorem det_blockMap (A : V →L[ℝ] V) (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] V) (s : ℝ) :
    LinearMap.det (blockMap A B s : V × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) =
      LinearMap.det (A : V →ₗ[ℝ] V) * s ^ 2 := by
  classical
  let b := Module.finBasis ℝ V
  let b' := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hM : LinearMap.toMatrix (b.prod b') (b.prod b')
      (blockMap A B s : V × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) =
      Matrix.fromBlocks (LinearMap.toMatrix b b (A : V →ₗ[ℝ] V))
        (LinearMap.toMatrix b' b (B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] V)) 0
        (s • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [← LinearMap.det_toMatrix (b.prod b'), hM, Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

/-- Near the origin the continuous linear map `L` is the end of a sector-keeping isotopy with
arbitrarily small support. -/
def IsGermIsotopic
    (L : V × EuclideanSpace ℝ (Fin 2) →L[ℝ] V × EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ R > 0, ∃ Θ, IsSectorFamily (ball 0 R) Θ ∧ Θ 1 =ᶠ[𝓝 0] L

variable {L L₁ L₂ : V × EuclideanSpace ℝ (Fin 2) →L[ℝ] V × EuclideanSpace ℝ (Fin 2)}

omit [FiniteDimensional ℝ V] in
theorem IsGermIsotopic.comp (h₁ : IsGermIsotopic L₁) (h₂ : IsGermIsotopic L₂) :
    IsGermIsotopic (L₁.comp L₂) := by
  intro R hR
  obtain ⟨Θ₁, h1, e1⟩ := h₁ R hR
  obtain ⟨Θ₂, h2, e2⟩ := h₂ R hR
  refine ⟨_, h1.comp h2, ?_⟩
  have ht : Tendsto L₂ (𝓝 0) (𝓝 0) := by simpa using L₂.continuous.tendsto 0
  filter_upwards [e2, ht.eventually e1] with p hp hp'
  rw [hp, ContinuousLinearMap.comp_apply, hp']

omit [FiniteDimensional ℝ V] in
theorem IsGermIsotopic.inverse (h : IsGermIsotopic L₁)
    (hr : L₁.comp L₂ = .id ℝ _) : IsGermIsotopic L₂ := by
  intro R hR
  obtain ⟨Θ, hΘ, e⟩ := h R hR
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  refine ⟨Θ', hΘ', ?_⟩
  have ht : Tendsto L₂ (𝓝 0) (𝓝 0) := by simpa using L₂.continuous.tendsto 0
  filter_upwards [ht.eventually e] with p hp
  have h1 := congrArg (· p) hr
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
  rw [h1] at hp
  conv_lhs => rw [← hp]
  exact (hinv 1 _).1

/-- A linear map near the identity which multiplies the plane part by a number is isotopic. -/
theorem exists_isGermIsotopic_of_small :
    ∃ η > 0, ∀ L : V × EuclideanSpace ℝ (Fin 2) →L[ℝ] V × EuclideanSpace ℝ (Fin 2),
      ‖L - .id ℝ _‖ ≤ η → (∀ p, ∃ a : ℝ, (L p).2 = a • p.2) → IsGermIsotopic L := by
  obtain ⟨η, hη, h⟩ := exists_sectorFamily_of_small (V := V)
  refine ⟨η, hη, fun L hL hr R hR => ?_⟩
  obtain ⟨Θ, hΘ, e⟩ := h R univ (fun p => (L - .id ℝ _) p) hR isOpen_univ (subset_univ _)
    (L - .id ℝ _).contDiff.contDiffOn (map_zero _)
    (fun p _ => by rw [ContinuousLinearMap.fderiv]; exact hL)
    fun p _ c _ => by
      obtain ⟨a, ha⟩ := hr p
      exact ⟨a - 1, by simp [ha, sub_smul]⟩
  exact ⟨Θ, hΘ, e.trans (Eventually.of_forall fun p => by simp)⟩

/-- **Linear maps that keep the sectors are isotopic to the identity.** -/
theorem exists_sectorFamily_blockMap {A : V →L[ℝ] V} (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] V)
    {s : ℝ} (hA : 0 < LinearMap.det (A : V →ₗ[ℝ] V)) (hs : 0 < s) :
    IsGermIsotopic (blockMap A B s) := by
  obtain ⟨η, hη, hsmall⟩ := exists_isGermIsotopic_of_small (V := V)
  obtain ⟨P, hP, hPs, hP0, hP1⟩ := Surface.Plane.exists_linear_family A hA
  let M : ℝ → V × EuclideanSpace ℝ (Fin 2) →L[ℝ] V × EuclideanSpace ℝ (Fin 2) :=
    fun t => blockMap (P t) ((1 - t) • B) (Real.exp ((1 - t) * Real.log s))
  have hMb : ∀ t, Bijective (M t) := fun t => bijective_blockMap _
    ((P t).toContinuousLinearEquivOfDetNeZero (hP t).ne').injective (Real.exp_pos _).ne'
  have hMc : Continuous M := by
    refine continuous_clm_apply.2 fun p => ?_
    have h1 : Continuous fun t => P t p.1 :=
      hPs.continuous.comp (continuous_id.prodMk continuous_const)
    simp only [M, blockMap_apply, smul_apply]
    fun_prop
  have hM0 : M 0 = blockMap A B s := by
    simp [M, hP0, Real.exp_log hs]
  have hM1 : M 1 = .id ℝ _ := by
    refine ContinuousLinearMap.ext fun p => ?_
    simp [M, hP1]
  have hlocal : ∀ t, ∀ᶠ u in 𝓝 t, IsGermIsotopic (M u) ↔ IsGermIsotopic (M t) := by
    intro t
    let N : (V × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (V × EuclideanSpace ℝ (Fin 2)) :=
      (LinearEquiv.ofBijective (M t).toLinearMap (hMb t)).toContinuousLinearEquiv
    have hN : ∀ p, N p = M t p := fun p => rfl
    let Q : ℝ → V × EuclideanSpace ℝ (Fin 2) →L[ℝ] V × EuclideanSpace ℝ (Fin 2) :=
      fun u => (M u).comp (N.symm : V × EuclideanSpace ℝ (Fin 2) →L[ℝ] _)
    have hQc : Continuous Q := hMc.clm_comp continuous_const
    have hQt : Q t = .id ℝ _ := ContinuousLinearMap.ext fun p => by
      show M t (N.symm p) = p
      rw [← hN, N.apply_symm_apply]
    have hev : ∀ᶠ u in 𝓝 t, ‖Q u - .id ℝ _‖ ≤ η := by
      have h := ((hQc.sub (continuous_const (y := ContinuousLinearMap.id ℝ
        (V × EuclideanSpace ℝ (Fin 2))))).norm.tendsto t)
      simp only [Pi.sub_apply, hQt, sub_self, norm_zero] at h
      exact (h.eventually (eventually_le_nhds hη)).mono fun u hu => hu
    filter_upwards [hev] with u hu
    have hrow : ∀ p, ∃ a : ℝ, (Q u p).2 = a • p.2 := fun p => by
      refine ⟨Real.exp ((1 - u) * Real.log s) / Real.exp ((1 - t) * Real.log s), ?_⟩
      have h : p.2 = Real.exp ((1 - t) * Real.log s) • (N.symm p).2 := by
        conv_lhs => rw [← N.apply_symm_apply p, hN]
        rfl
      rw [h, smul_smul, div_mul_cancel₀ _ (Real.exp_pos _).ne']
      rfl
    have hQ : IsGermIsotopic (Q u) := hsmall _ hu hrow
    have e : M u = (Q u).comp (M t) := ContinuousLinearMap.ext fun p => by
      show M u p = M u (N.symm (M t p))
      rw [← hN, N.symm_apply_apply]
    refine ⟨fun h => ?_, fun h => e ▸ hQ.comp h⟩
    let Nu : (V × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (V × EuclideanSpace ℝ (Fin 2)) :=
      (LinearEquiv.ofBijective (M u).toLinearMap (hMb u)).toContinuousLinearEquiv
    have hNu : ∀ p, Nu p = M u p := fun p => rfl
    have hQinv : IsGermIsotopic ((M t).comp (Nu.symm : V × EuclideanSpace ℝ (Fin 2) →L[ℝ] _)) :=
      hQ.inverse
        (ContinuousLinearMap.ext fun p => by
          show M u (N.symm (M t (Nu.symm p))) = p
          rw [← hN, N.symm_apply_apply, ← hNu, Nu.apply_symm_apply])
    have e' : M t = ((M t).comp (Nu.symm : V × EuclideanSpace ℝ (Fin 2) →L[ℝ] _)).comp (M u) :=
      ContinuousLinearMap.ext fun p => by
        show M t p = M t (Nu.symm (M u p))
        rw [← hNu, Nu.symm_apply_apply]
    exact e' ▸ hQinv.comp h
  have hconst : IsLocallyConstant fun t => IsGermIsotopic (M t) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t => (hlocal t).mono fun u h => propext h
  rw [← hM0, hconst.apply_eq_of_preconnectedSpace 0 1, hM1]
  exact fun R _ => ⟨_, IsSectorFamily.refl _, Eventually.of_forall fun _ => rfl⟩

end HandleCalculus
