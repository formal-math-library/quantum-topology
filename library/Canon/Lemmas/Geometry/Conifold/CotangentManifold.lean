import Canon.Geometry.Conifold.CotangentSphere
import Canon.Lemmas.Manifold.CanonicalForm
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.QuaternionFrameSmooth

/-!
# The cotangent bundle of the three-sphere as a manifold

The set of the pairs `(q, p)` of a unit vector of `ℝ⁴` and a vector orthogonal to it is the image of
the cotangent bundle of the three-sphere under a smooth embedding, which takes a covector `ξ` at `q`
to the pair with `ξ = ⟪p, ·⟫`.  The Liouville form `p dq` pulls back to the canonical one-form.

## Main results

* `ConifoldTransition.exists_isSmoothEmbedding_cotangentSphere`
-/

open Bundle Manifold Metric Module Set
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace ConifoldTransition

variable (ξ : CotangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))

/-- The vector `p` orthogonal to `q` with `ξ = ⟪p, ·⟫`, for a covector `ξ` of the sphere at `q`. -/
def covectorVector : EuclideanSpace ℝ (Fin 4) :=
  ∑ i, ξ.2 (quatFrame ξ.proj (EuclideanSpace.single i 1)) •
    quatMul ξ.proj (EuclideanSpace.single i 1)

/-- The covector `⟪p, ·⟫` of the sphere at `q`. -/
def covectorOfVector (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 4)) :
    CotangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨x.1, (innerSL ℝ x.2).comp (mvfderiv (𝓡 3) (Subtype.val :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x.1)⟩

/-- The covector is the scalar product with its vector. -/
theorem inner_covectorVector (v : TangentSpace (𝓡 3) ξ.proj) :
    ⟪covectorVector ξ, mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      EuclideanSpace ℝ (Fin 4)) ξ.proj v⟫ = ξ.2 v := by
  obtain ⟨a, rfl⟩ := (quatFrame ξ.proj).surjective v
  have ha : a = ∑ i, a i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  rw [mvfderiv_coe_quatFrame, covectorVector, sum_inner]
  conv_rhs => rw [ha, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_quatMul_quatMul, norm_eq_of_mem_sphere, map_smul, map_smul]
  simp [EuclideanSpace.inner_single_left, mul_comm]

/-- The vector is tangent to the sphere. -/
theorem inner_proj_covectorVector :
    ⟪(ξ.proj : EuclideanSpace ℝ (Fin 4)), covectorVector ξ⟫ = 0 := by
  simp [covectorVector, inner_sum, inner_smul_right, inner_quatMul_self]

/-- A covector is recovered from its vector. -/
theorem covectorOfVector_covectorVector : covectorOfVector (ξ.proj, covectorVector ξ) = ξ :=
  congrArg (TotalSpace.mk ξ.proj) (ContinuousLinearMap.ext (inner_covectorVector ξ))

/-- A vector that is tangent to the sphere is recovered from its covector. -/
theorem covectorVector_covectorOfVector {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {p : EuclideanSpace ℝ (Fin 4)} (h : ⟪(q : EuclideanSpace ℝ (Fin 4)), p⟫ = 0) :
    covectorVector (covectorOfVector (q, p)) = p := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hm : covectorVector (covectorOfVector (q, p)) - p ∈
      (ℝ ∙ (q : EuclideanSpace ℝ (Fin 4)))ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.2 <| by
      rw [inner_sub_right, h, sub_zero]
      exact inner_proj_covectorVector (covectorOfVector (q, p))
  rw [← range_mvfderiv_subtypeVal (n := 3) q] at hm
  obtain ⟨v, hv⟩ := hm
  refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
  nth_rewrite 2 [← hv]
  rw [inner_sub_left, sub_eq_zero]
  exact inner_covectorVector (covectorOfVector (q, p)) v

/-- The vector depends smoothly on the covector. -/
theorem contMDiff_covectorVector :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      covectorVector := by
  have hπ : ContMDiff ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) (𝓡 3) ∞
      fun ξ : CotangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => ξ.proj :=
    Bundle.contMDiff_proj _
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  refine contMDiff_finsetSum fun i _ => ?_
  have h₁ : ContMDiff ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) ∞
      fun ξ : CotangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
        ξ.2 (quatFrame ξ.proj (EuclideanSpace.single i 1)) := fun ξ =>
    (contMDiffAt_totalSpace.1 (ContMDiff.clm_bundle_apply (F₁ := EuclideanSpace ℝ (Fin 3))
      (F₂ := ℝ) (E₁ := (TangentSpace (𝓡 3) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Type _))
      (E₂ := Bundle.Trivial (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ℝ)
      (b := fun ξ : CotangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => ξ.proj)
      (ϕ := fun ξ => ξ.2) contMDiff_id
      ((contMDiff_quatFrame (EuclideanSpace.single i 1)).comp hπ) ξ)).2
  exact h₁.smul ((contDiff_quatMul_left (EuclideanSpace.single i 1)).contMDiff.comp
    (contMDiff_coe_sphere.comp hπ))

/-- The covector depends smoothly on the vector. -/
theorem contMDiff_covectorOfVector :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ∞ covectorOfVector := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  intro x₀
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_fst, ?_⟩
  have h := (contMDiff_coe_sphere (n := 3) (m := ∞) (E := EuclideanSpace ℝ (Fin 4))
    x₀.1).mfderiv_const (m := ∞) le_rfl
  have h' : ContMDiffAt ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) ∞ (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ×
        EuclideanSpace ℝ (Fin 4) => innerSL ℝ x.2) x₀ :=
    (innerSL ℝ).contDiff.contMDiff.contMDiffAt.comp x₀ contMDiffAt_snd
  refine (h'.clm_comp (h.comp x₀ contMDiffAt_fst)).congr_of_eventuallyEq <|
    .of_forall fun x => ContinuousLinearMap.ext fun w => ?_
  simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_apply, Function.comp_apply, inTangentCoordinates,
    TangentBundle.continuousLinearMapAt_model_space, id_eq, coe_innerSL_apply]
  rfl

/-- The derivative of the map to the pairs `(q, p)`. -/
theorem mfderiv_covectorVector
    (w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ξ) :
    mfderiv ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
      (fun ξ => ((ξ.proj : EuclideanSpace ℝ (Fin 4)), covectorVector ξ)) ξ w =
      (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        EuclideanSpace ℝ (Fin 4)) ξ.proj (mfderiv ((𝓡 3).prod
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) (𝓡 3) TotalSpace.proj ξ w),
        mfderiv ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          covectorVector ξ w) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hπ : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) (𝓡 3)
      TotalSpace.proj ξ := (Bundle.contMDiff_proj _ (n := ∞) ξ).mdifferentiableAt (by simp)
  have hι := (contMDiff_coe_sphere (n := 3) (m := ∞) (E := EuclideanSpace ℝ (Fin 4))
    ξ.proj).mdifferentiableAt (by simp)
  have h := mfderiv_prodMk (hι.comp ξ hπ)
    ((contMDiff_covectorVector ξ).mdifferentiableAt (by simp))
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  refine (congrArg (· w) h).trans ?_
  exact Prod.ext (congrArg (· w) (mfderiv_comp ξ hι hπ)) rfl

private theorem eq_zero_of_comp_prod {V W W' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
    {A : W × W' →L[ℝ] V} {B : V →L[ℝ] W} {C : V →L[ℝ] W'} (h : .id ℝ V = A.comp (B.prod C)) {w : V}
    (hB : B w = 0) (hC : C w = 0) : w = 0 := by
  rw [← ContinuousLinearMap.id_apply (R₁ := ℝ) w, h, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, hB, hC, Prod.mk_zero_zero, map_zero]

/-- The derivative of the map to the pairs `(q, p)` is injective. -/
theorem injective_mfderiv_covectorVector :
    Function.Injective (mfderiv ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
      (fun ξ => ((ξ.proj : EuclideanSpace ℝ (Fin 4)), covectorVector ξ)) ξ) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hπ : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) (𝓡 3)
      TotalSpace.proj ξ := (Bundle.contMDiff_proj _ (n := ∞) ξ).mdifferentiableAt (by simp)
  have hv := (contMDiff_covectorVector ξ).mdifferentiableAt (by simp)
  have hc := mfderiv_comp ξ ((contMDiff_covectorOfVector
    (ξ.proj, covectorVector ξ)).mdifferentiableAt (by simp)) (hπ.prodMk hv)
  rw [mfderiv_prodMk hπ hv, show covectorOfVector ∘ (fun ξ => (ξ.proj, covectorVector ξ)) = id from
    funext covectorOfVector_covectorVector, mfderiv_id] at hc
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  rw [mfderiv_covectorVector] at hw
  have h₁ := injective_mvfderiv_subtypeVal_sphere (n := 3) ξ.proj
    ((congrArg Prod.fst hw).trans (map_zero _).symm)
  exact eq_zero_of_comp_prod (V := EuclideanSpace ℝ (Fin 3) × (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
    (W := EuclideanSpace ℝ (Fin 3)) (W' := EuclideanSpace ℝ (Fin 4)) (w := w) hc h₁
    (congrArg Prod.snd hw :)

/-- **The cotangent bundle of the three-sphere** is smoothly embedded in `ℝ⁴ × ℝ⁴` with image the
set of the pairs `(q, p)`: a covector `ξ` at `q` goes to the pair with `ξ = ⟪p, ·⟫`.  The Liouville
form `p dq` pulls back to the canonical one-form of the cotangent bundle. -/
theorem exists_isSmoothEmbedding_cotangentSphere :
    ∃ Φ : CotangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      IsSmoothEmbedding ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ∞ Φ ∧
      range Φ = cotangentSphere ∧ ∀ ξ, (Φ ξ).1 = ξ.proj ∧
        (∀ v, ξ.2 v = ⟪(Φ ξ).2, mvfderiv (𝓡 3) (Subtype.val :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ξ.proj v⟫) ∧
        ∀ w, liouvilleOneForm (Φ ξ) ![mfderiv ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) Φ ξ w] =
            Manifold.canonicalForm (𝓡 3) ξ w := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hπ : ContMDiff ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) (𝓡 3) ∞
      fun ξ : CotangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => ξ.proj :=
    Bundle.contMDiff_proj _
  refine ⟨fun ξ => (ξ.proj, covectorVector ξ), ⟨?_, ?_⟩, ?_, fun ξ => ⟨rfl, fun v =>
    (inner_covectorVector ξ v).symm, fun w => ?_⟩⟩
  · have h₁ := (contMDiff_coe_sphere.comp hπ).prodMk_space contMDiff_covectorVector
    have h₂ := injective_mfderiv_covectorVector
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3) × (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
        (CotangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
      inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) _)
    have h₃ : IsManifold ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ∞
        (CotangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := inferInstance
    rw [← modelWithCornersSelf_prod] at h₁ h₂ h₃ ⊢
    exact isImmersion_of_injective_mfderiv (by simp) h₁ h₂
  · exact (Topology.IsEmbedding.subtypeVal.prodMap .id).comp (Function.LeftInverse.isEmbedding
      (g := fun ξ : CotangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
        (ξ.proj, covectorVector ξ)) covectorOfVector_covectorVector
      contMDiff_covectorOfVector.continuous
      (hπ.continuous.prodMk contMDiff_covectorVector.continuous))
  · refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨ξ, rfl⟩
      exact ⟨norm_eq_of_mem_sphere _, inner_proj_covectorVector ξ⟩
    · exact ⟨covectorOfVector (⟨x.1, by simpa using hx.1⟩, x.2),
        Prod.ext rfl (covectorVector_covectorOfVector hx.2)⟩
  · rw [mfderiv_covectorVector]
    exact inner_covectorVector ξ _

end ConifoldTransition
