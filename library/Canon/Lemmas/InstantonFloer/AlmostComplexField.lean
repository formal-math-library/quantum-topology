import Canon.Lemmas.InstantonFloer.SelfDualEnd
import Canon.Lemmas.InstantonFloer.SurfaceTangent
import Canon.Lemmas.InstantonFloer.TangentField
import Canon.Lemmas.Manifold.Parallelizable

/-!
# Almost complex structures on the manifold `ℝ × S³`

An endomorphism of the tangent bundle of the manifold `ℝ × S³` has matrices in the frame
`(∂/∂t, e₁, e₂, e₃)`.  It is an almost complex structure with a surface `S` as almost complex
submanifold exactly when its matrices are one in the sense of `SingularInstanton.IsAlmostComplex`.

## Main definitions

* `SingularInstanton.tangentComponents`: the components of a tangent vector in the frame.
* `SingularInstanton.IsAlmostComplexField`: almost complex structures on the manifold for which `S`
  is an almost complex submanifold.
* `SingularInstanton.HasMatrices`: the matrices of endomorphisms of the tangent spaces.

## Main results

* `SingularInstanton.isAlmostComplex_iff_exists_field`,
  `SingularInstanton.isAlmostComplexField_iff`: **the two notions agree.**
-/

open scoped Manifold Quaternion ContDiff Topology RealInnerProductSpace
open Metric Set Filter Matrix Bundle

noncomputable section

namespace SingularInstanton

attribute [local instance] Manifold.finrank_real_quaternion_fact

/-- The manifold `ℝ × S³`, with the sphere of unit quaternions. -/
abbrev SphereCylinder : Type := ℝ × sphere (0 : ℍ[ℝ]) 1

/-- The model of the manifold `ℝ × S³`. -/
abbrev cylinderModel : ModelWithCorners ℝ (ℝ × EuclideanSpace ℝ (Fin 3))
    (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) := 𝓘(ℝ, ℝ).prod (𝓡 3)

/-- The inclusion of the manifold `ℝ × S³` in `ℝ × ℍ`. -/
def cylinderVal (p : SphereCylinder) : ℝ × ℍ[ℝ] := (p.1, p.2)

/-- The tangent vector `v` of the manifold `ℝ × S³` as a vector of `ℝ × ℍ`. -/
def cylinderVector (v : TangentBundle cylinderModel SphereCylinder) : ℝ × ℍ[ℝ] :=
  mfderiv cylinderModel 𝓘(ℝ, ℝ × ℍ[ℝ]) cylinderVal v.1 v.2

theorem contMDiff_cylinderVal :
    ContMDiff cylinderModel 𝓘(ℝ, ℝ × ℍ[ℝ]) ∞ cylinderVal :=
  contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd)

theorem contMDiff_cylinderVector :
    ContMDiff cylinderModel.tangent 𝓘(ℝ, ℝ × ℍ[ℝ]) ∞ cylinderVector :=
  (contMDiff_snd_tangentBundle_modelSpace (ℝ × ℍ[ℝ]) 𝓘(ℝ, ℝ × ℍ[ℝ])).comp
    (contMDiff_cylinderVal.contMDiff_tangentMap (m := ∞) le_rfl)

theorem cylinderVector_eq (p : SphereCylinder) (v : TangentSpace cylinderModel p) :
    cylinderVector ⟨p, v⟩ =
      (v.1, mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) p.2 v.2) := by
  have hc := (contMDiff_cylinderVal.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt
  have h2 := HasMFDerivAt.comp p
    ((contMDiff_coe_sphere (n := 3) (E := ℍ[ℝ]) (m := ∞)).mdifferentiableAt (x := p.2)
      (by simp)).hasMFDerivAt
    (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (M := ℝ) (M' := sphere (0 : ℍ[ℝ]) 1) p)
  exact Prod.ext
    (DFunLike.congr_fun (hasMFDerivAt_unique
      ((ContinuousLinearMap.fst ℝ ℝ ℍ[ℝ]).hasMFDerivAt.comp p hc) (hasMFDerivAt_fst p)) v)
    (DFunLike.congr_fun (hasMFDerivAt_unique
      ((ContinuousLinearMap.snd ℝ ℝ ℍ[ℝ]).hasMFDerivAt.comp p hc) h2) v)

theorem inner_cylinderVector (v : TangentBundle cylinderModel SphereCylinder) :
    ⟪(v.1.2 : ℍ[ℝ]), (cylinderVector v).2⟫ = 0 := by
  obtain ⟨p, v⟩ := v
  rw [cylinderVector_eq]
  refine Submodule.mem_orthogonal_singleton_iff_inner_right.1 ?_
  rw [← range_mvfderiv_subtypeVal (n := 3) p.2]
  exact ⟨v.2, rfl⟩

theorem injective_cylinderVector (p : SphereCylinder) :
    Function.Injective fun v : TangentSpace cylinderModel p => cylinderVector ⟨p, v⟩ := by
  intro v w h
  simp only [cylinderVector_eq] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext h1 (Manifold.injective_mfderiv_coe_sphere p.2 h2)

/-- The components of a tangent vector of `ℝ × S³` in the frame `(∂/∂t, e₁, e₂, e₃)`. -/
def tangentComponents (v : TangentBundle cylinderModel SphereCylinder) : Fin 4 → ℝ :=
  Fin.cons (cylinderVector v).1 fun k => ⟪(cylinderVector v).2, (v.1.2 : ℍ[ℝ]) * imUnit k⟫

theorem ofComponents_tangentComponents (v : TangentBundle cylinderModel SphereCylinder) :
    ofComponents (cylinderVal v.1) (tangentComponents v) = cylinderVector v :=
  Prod.ext rfl (sum_inner_smul_mul_imUnit (mem_sphere_zero_iff_norm.1 v.1.2.2)
    (inner_cylinderVector v))

theorem contMDiff_tangentComponents :
    ContMDiff cylinderModel.tangent 𝓘(ℝ, Fin 4 → ℝ) ∞ tangentComponents := by
  refine contMDiff_pi_space.2 fun μ => ?_
  refine Fin.cases ?_ (fun k => ?_) μ
  · exact contDiff_fst.contMDiff.comp contMDiff_cylinderVector
  · have h1 := contDiff_snd.contMDiff.comp contMDiff_cylinderVector
    have h2 : ContMDiff cylinderModel.tangent 𝓘(ℝ, ℍ[ℝ]) ∞
        fun v : TangentBundle cylinderModel SphereCylinder => (v.1.2 : ℍ[ℝ]) * imUnit k :=
      (contDiff_snd.mul (contDiff_const (c := imUnit k))).contMDiff.comp
        (contMDiff_cylinderVal.comp (contMDiff_proj _))
    exact (contDiff_inner (𝕜 := ℝ)).contMDiff.comp (h1.prodMk_space h2)

/-- The velocities at the time zero of the curves of a smooth family depend smoothly on them. -/
theorem contMDiff_velocity {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ F H'} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold I' ∞ N] {G : N × ℝ → M}
    (hG : ContMDiff (I'.prod 𝓘(ℝ, ℝ)) I ∞ G) :
    ContMDiff I' I.tangent ∞ fun x => (⟨G (x, 0),
      mfderiv 𝓘(ℝ, ℝ) I (fun s => G (x, s)) 0 (1 : ℝ)⟩ : TangentBundle I M) := by
  have h1 : ContMDiff I' (I'.tangent.prod 𝓘(ℝ, ℝ).tangent) ∞ fun x : N =>
      ((⟨x, 0⟩ : TangentBundle I' N),
        (Bundle.TotalSpace.mk' ℝ (0 : ℝ) (1 : ℝ) : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    (Bundle.contMDiff_zeroSection ℝ _).prodMk contMDiff_const
  refine (((hG.contMDiff_tangentMap (m := ∞) le_rfl).comp
    contMDiff_equivTangentBundleProd_symm).comp h1).congr fun x => ?_
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv 𝓘(ℝ, ℝ) I (fun s => G (x, s)) 0 (1 : ℝ) =
    mfderiv (I'.prod 𝓘(ℝ, ℝ)) I G (x, (0 : ℝ)) ((0 : F), (1 : ℝ))
  refine ((mfderiv_prod_eq_add_apply (hG.mdifferentiableAt (by simp))).trans ?_).symm
  exact (congrArg₂ (· + ·) (map_zero (mfderiv I' I (fun z => G (z, (0 : ℝ))) x)) rfl).trans
    (zero_add _)

/-- The part of a vector with given components that is tangent to the sphere is orthogonal to the
point. -/
theorem inner_ofComponents_cylinder (p : SphereCylinder) (c : Fin 4 → ℝ) :
    ⟪(p.2 : ℍ[ℝ]), (ofComponents (cylinderVal p) c).2⟫ = 0 :=
  inner_self_sum_smul_mul_imUnit (p.2 : ℍ[ℝ]) fun k => c k.succ

theorem add_smul_ofComponents_ne_zero (p : SphereCylinder) (c : Fin 4 → ℝ) (s : ℝ) :
    (p.2 : ℍ[ℝ]) + s • (ofComponents (cylinderVal p) c).2 ≠ 0 := fun h => by
  have h1 := congrArg (fun w => ⟪(p.2 : ℍ[ℝ]), w⟫) h
  simp only [inner_add_right, inner_smul_right, inner_ofComponents_cylinder,
    real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 p.2.2, inner_zero_right] at h1
  norm_num at h1

/-- The curve through the point `p` of `ℝ × S³` whose velocity has the components `c`. -/
def cylinderCurve (q : (SphereCylinder × (Fin 4 → ℝ)) × ℝ) : SphereCylinder :=
  (q.1.1.1 + q.2 * q.1.2 0, Set.codRestrict (fun q : (SphereCylinder × (Fin 4 → ℝ)) × ℝ =>
    ‖(q.1.1.2 : ℍ[ℝ]) + q.2 • (ofComponents (cylinderVal q.1.1) q.1.2).2‖⁻¹ •
      ((q.1.1.2 : ℍ[ℝ]) + q.2 • (ofComponents (cylinderVal q.1.1) q.1.2).2)) _
    (fun q => mem_sphere_zero_iff_norm.2
      (norm_smul_inv_norm (add_smul_ofComponents_ne_zero q.1.1 q.1.2 q.2))) q)

theorem cylinderVal_cylinderCurve (p : SphereCylinder) (c : Fin 4 → ℝ) (s : ℝ) :
    cylinderVal (cylinderCurve ((p, c), s)) =
      toCylinder (cylinderVal p + s • ofComponents (cylinderVal p) c) := rfl

theorem contMDiff_cylinderCurve :
    ContMDiff ((cylinderModel.prod 𝓘(ℝ, Fin 4 → ℝ)).prod 𝓘(ℝ, ℝ))
      cylinderModel ∞ cylinderCurve := by
  have hp : ContMDiff ((cylinderModel.prod 𝓘(ℝ, Fin 4 → ℝ)).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, ℝ × ℍ[ℝ]) ∞ fun q : (SphereCylinder × (Fin 4 → ℝ)) × ℝ => cylinderVal q.1.1 :=
    contMDiff_cylinderVal.comp contMDiff_fst.fst
  have hc : ContMDiff ((cylinderModel.prod 𝓘(ℝ, Fin 4 → ℝ)).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, Fin 4 → ℝ) ∞ fun q : (SphereCylinder × (Fin 4 → ℝ)) × ℝ => q.1.2 := contMDiff_fst.snd
  have hs : ContMDiff ((cylinderModel.prod 𝓘(ℝ, Fin 4 → ℝ)).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, ℝ) ∞ fun q : (SphereCylinder × (Fin 4 → ℝ)) × ℝ => q.2 := contMDiff_snd
  have h1 := (hp.prodMk_space hc).prodMk_space hs
  have h2 : ContDiff ℝ ∞ fun q : ((ℝ × ℍ[ℝ]) × (Fin 4 → ℝ)) × ℝ =>
      q.1.1 + q.2 • ofComponents q.1.1 q.1.2 := by
    unfold ofComponents
    fun_prop
  have h3 := h2.contMDiff.comp h1
  refine ContMDiff.prodMk (contDiff_fst.contMDiff.comp h3) (ContMDiff.codRestrict_sphere ?_ _)
  intro q
  exact (contDiffAt_inv_norm_smul (add_smul_ofComponents_ne_zero q.1.1 q.1.2 q.2)).contMDiffAt.comp
    q ((contDiff_snd.contMDiff.comp h3) q)

theorem cylinderCurve_zero (p : SphereCylinder) (c : Fin 4 → ℝ) : cylinderCurve ((p, c), 0) = p :=
  Prod.ext (by simp [cylinderCurve]) (Subtype.ext (by simp [cylinderCurve]))

/-- The tangent vector of `ℝ × S³` at `p` with the components `c` in the frame. -/
def frameTangent (p : SphereCylinder) (c : Fin 4 → ℝ) : TangentSpace cylinderModel p :=
  mfderiv 𝓘(ℝ, ℝ) cylinderModel (fun s => cylinderCurve ((p, c), s)) 0 (1 : ℝ)

theorem contMDiff_frameTangent :
    ContMDiff (cylinderModel.prod 𝓘(ℝ, Fin 4 → ℝ)) cylinderModel.tangent ∞
      fun q : SphereCylinder × (Fin 4 → ℝ) =>
        (⟨q.1, frameTangent q.1 q.2⟩ : TangentBundle cylinderModel SphereCylinder) :=
  (contMDiff_velocity contMDiff_cylinderCurve).congr fun q =>
    Bundle.TotalSpace.ext (cylinderCurve_zero q.1 q.2).symm (heq_of_eq rfl)

theorem cylinderVector_frameTangent (p : SphereCylinder) (c : Fin 4 → ℝ) :
    cylinderVector ⟨p, frameTangent p c⟩ = ofComponents (cylinderVal p) c := by
  set f : ℝ → SphereCylinder := fun s => cylinderCurve ((p, c), s) with hf
  have h0 : f 0 = p := cylinderCurve_zero p c
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) cylinderModel f 0 :=
    ((contMDiff_cylinderCurve.comp (contMDiff_const.prodMk contMDiff_id)) 0).mdifferentiableAt
      (by simp)
  have h2 : HasDerivAt (cylinderVal ∘ f) (ofComponents (cylinderVal p) c) 0 := by
    refine hasDerivAt_toCylinder (γ := fun s => cylinderVal p + s • ofComponents (cylinderVal p) c)
      ?_ (by simp) (mem_sphere_zero_iff_norm.1 p.2.2)
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ofComponents (cylinderVal p) c)).const_add
      (cylinderVal p)
  have h3 := mfderiv_comp_apply (0 : ℝ) (contMDiff_cylinderVal.mdifferentiableAt (by simp)) h1
    (1 : ℝ)
  rw [mfderiv_eq_fderiv, h0] at h3
  have h4 : fderiv ℝ (cylinderVal ∘ f) 0 (1 : ℝ) = ofComponents (cylinderVal p) c := by
    rw [fderiv_apply_one_eq_deriv, h2.deriv]
  exact h3.symm.trans h4

theorem tangentComponents_frameTangent (p : SphereCylinder) (c : Fin 4 → ℝ) :
    tangentComponents ⟨p, frameTangent p c⟩ = c := by
  refine funext fun μ => Fin.cases ?_ (fun k => ?_) μ
  · show (cylinderVector ⟨p, frameTangent p c⟩).1 = c 0
    rw [cylinderVector_frameTangent, ofComponents]
  · show ⟪(cylinderVector ⟨p, frameTangent p c⟩).2, (p.2 : ℍ[ℝ]) * imUnit k⟫ = c k.succ
    rw [cylinderVector_frameTangent]
    exact inner_sum_smul_mul_imUnit (mem_sphere_zero_iff_norm.1 p.2.2) (fun k => c k.succ) k

theorem frameTangent_tangentComponents (p : SphereCylinder) (v : TangentSpace cylinderModel p) :
    frameTangent p (tangentComponents ⟨p, v⟩) = v :=
  injective_cylinderVector p ((cylinderVector_frameTangent p _).trans
    (ofComponents_tangentComponents ⟨p, v⟩))

variable {S : Set (ℝ × ℍ[ℝ])} {J : Gram4}
  {T : ∀ p : SphereCylinder, TangentSpace cylinderModel p →L[ℝ] TangentSpace cylinderModel p}

/-- The tangent vectors of the manifold `ℝ × S³` at `p` that are tangent to the set `S`: the
velocities of the curves in `S`. -/
def tangentsTo (S : Set (ℝ × ℍ[ℝ])) (p : SphereCylinder) : Set (TangentSpace cylinderModel p) :=
  {v | ∃ γ : ℝ → ℝ × ℍ[ℝ], γ 0 = cylinderVal p ∧ HasDerivAt γ (cylinderVector ⟨p, v⟩) 0 ∧
    ∀ᶠ s in 𝓝 0, γ s ∈ S}

theorem mem_tangentsTo_iff {p : SphereCylinder} {v : TangentSpace cylinderModel p} :
    v ∈ tangentsTo S p ↔ tangentComponents ⟨p, v⟩ ∈ tangentVectors S (cylinderVal p) := by
  simp only [tangentsTo, tangentVectors, mem_ofPred_eq]
  rw [ofComponents_tangentComponents ⟨p, v⟩]

/-- The endomorphisms `T` of the tangent spaces of the manifold `ℝ × S³` form an almost complex
structure that induces the orientation, and the set `S` is an almost complex submanifold. -/
structure IsAlmostComplexField (S : Set (ℝ × ℍ[ℝ])) (T : ∀ p : SphereCylinder,
    TangentSpace cylinderModel p →L[ℝ] TangentSpace cylinderModel p) : Prop where
  /-- The endomorphisms depend smoothly on the point. -/
  contMDiff : ContMDiff cylinderModel.tangent cylinderModel.tangent ∞
    fun v : TangentBundle cylinderModel SphereCylinder =>
      (⟨v.1, T v.1 v.2⟩ : TangentBundle cylinderModel SphereCylinder)
  apply_apply : ∀ p v, T p (T p v) = -v
  /-- Every basis `(v, T v, w, T w)` has the orientation of the frame. -/
  orientation : ∀ p v w, 0 ≤ (Matrix.of ![tangentComponents ⟨p, v⟩, tangentComponents ⟨p, T p v⟩,
    tangentComponents ⟨p, w⟩, tangentComponents ⟨p, T p w⟩]).det
  /-- The tangent planes of `S` are carried into themselves. -/
  mapsTo : ∀ p, cylinderVal p ∈ S → MapsTo (T p) (tangentsTo S p) (tangentsTo S p)

/-- The endomorphisms `T` of the tangent spaces of the manifold `ℝ × S³` have the matrices `J` in
the frame `(∂/∂t, e₁, e₂, e₃)`. -/
def HasMatrices (T : ∀ p : SphereCylinder,
    TangentSpace cylinderModel p →L[ℝ] TangentSpace cylinderModel p) (J : Gram4) :
    Prop :=
  ∀ p v, tangentComponents ⟨p, T p v⟩ = J p.1 p.2 *ᵥ tangentComponents ⟨p, v⟩

/-- Functions on the manifold `ℝ × S³` are smooth when their extensions that are constant on rays
are. -/
theorem contDiffOn_iff_contMDiff_cylinder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → ℍ[ℝ] → F} :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => f p.1 (‖p.2‖⁻¹ • p.2)) {p | p.2 ≠ 0} ↔
      ContMDiff cylinderModel 𝓘(ℝ, F) ∞ fun p : SphereCylinder => f p.1 p.2 := by
  have ho : IsOpen {p : ℝ × ℍ[ℝ] | p.2 ≠ 0} := isOpen_ne.preimage continuous_snd
  constructor
  · intro h p
    have hp : ‖(p.2 : ℍ[ℝ])‖ = 1 := mem_sphere_zero_iff_norm.1 p.2.2
    have h1 : (cylinderVal p).2 ≠ 0 := fun h0 => by
      have h2 : (p.2 : ℍ[ℝ]) = 0 := h0
      simp [h2] at hp
    refine ((h.contDiffAt (ho.mem_nhds h1)).contMDiffAt.comp p
      (contMDiff_cylinderVal p)).congr_of_eventuallyEq (.of_forall fun q => ?_)
    simp [cylinderVal, mem_sphere_zero_iff_norm.1 q.2.2]
  · intro h p hp
    let U : TopologicalSpace.Opens (ℝ × ℍ[ℝ]) := ⟨_, ho⟩
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun q : U => ‖(q : ℝ × ℍ[ℝ]).2‖⁻¹ • (q : ℝ × ℍ[ℝ]).2 := fun q =>
      contMDiffAt_subtype_iff.2 ((contDiffAt_inv_norm_smul (x := (q : ℝ × ℍ[ℝ]).2) q.2).comp _
        contDiffAt_snd).contMDiffAt
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℍ[ℝ]) (𝓡 3) ∞ (Set.codRestrict _ _ fun q : U =>
        mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) q.2)) :=
      ContMDiff.codRestrict_sphere h1 _
    have h3 : ContMDiff 𝓘(ℝ, ℝ × ℍ[ℝ]) 𝓘(ℝ, ℝ) ∞ fun q : U => (q : ℝ × ℍ[ℝ]).1 := fun q =>
      contMDiffAt_subtype_iff.2 contDiffAt_fst.contMDiffAt
    have h4 := h.comp (h3.prodMk h2)
    exact ((contMDiffAt_subtype_iff (x := (⟨p, hp⟩ : U))).1 (h4 _)).contDiffAt.contDiffWithinAt

theorem tangentComponents_linear (p : SphereCylinder) :
    IsLinearMap ℝ fun v : TangentSpace cylinderModel p => tangentComponents ⟨p, v⟩ := by
  have h : IsLinearMap ℝ fun v : TangentSpace cylinderModel p => cylinderVector ⟨p, v⟩ :=
    ⟨fun v w => map_add (mfderiv cylinderModel 𝓘(ℝ, ℝ × ℍ[ℝ]) cylinderVal p) v w,
      fun a v => map_smul (mfderiv cylinderModel 𝓘(ℝ, ℝ × ℍ[ℝ]) cylinderVal p) a v⟩
  constructor
  · refine fun v w => funext fun μ => Fin.cases ?_ (fun k => ?_) μ
    · exact congrArg Prod.fst (h.map_add v w)
    · exact (congrArg (fun u : ℝ × ℍ[ℝ] => ⟪u.2, (p.2 : ℍ[ℝ]) * imUnit k⟫) (h.map_add v w)).trans
        (inner_add_left _ _ _)
  · refine fun a v => funext fun μ => Fin.cases ?_ (fun k => ?_) μ
    · exact congrArg Prod.fst (h.map_smul a v)
    · exact (congrArg (fun u : ℝ × ℍ[ℝ] => ⟪u.2, (p.2 : ℍ[ℝ]) * imUnit k⟫) (h.map_smul a v)).trans
        (real_inner_smul_left _ _ _)

/-- The components in the frame are coordinates of the tangent space. -/
def componentsEquiv (p : SphereCylinder) : TangentSpace cylinderModel p ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := tangentComponents ⟨p, v⟩
  map_add' := (tangentComponents_linear p).map_add
  map_smul' := (tangentComponents_linear p).map_smul
  invFun := frameTangent p
  left_inv := frameTangent_tangentComponents p
  right_inv := tangentComponents_frameTangent p

/-- The endomorphisms of the tangent spaces with given matrices. -/
theorem exists_hasMatrices_field (J : Gram4) : ∃ T, HasMatrices T J := by
  have h (p : SphereCylinder) : FiniteDimensional ℝ (TangentSpace cylinderModel p) :=
    inferInstanceAs (FiniteDimensional ℝ (ℝ × EuclideanSpace ℝ (Fin 3)))
  have h' (p : SphereCylinder) : T2Space (TangentSpace cylinderModel p) :=
    inferInstanceAs (T2Space (ℝ × EuclideanSpace ℝ (Fin 3)))
  refine ⟨fun p => LinearMap.toContinuousLinearMap ((componentsEquiv p).symm.toLinearMap ∘ₗ
    (J p.1 p.2).mulVecLin ∘ₗ (componentsEquiv p).toLinearMap), fun p v => ?_⟩
  exact (componentsEquiv p).apply_symm_apply _

/-- Endomorphisms of the tangent spaces are given by their matrices. -/
theorem exists_hasMatrices (T : ∀ p : SphereCylinder,
    TangentSpace cylinderModel p →L[ℝ] TangentSpace cylinderModel p) :
    ∃ J, HasMatrices T J := by
  classical
  refine ⟨fun t x => if h : ‖x‖ = 1 then LinearMap.toMatrix' ((componentsEquiv
    (t, ⟨x, mem_sphere_zero_iff_norm.2 h⟩)).toLinearMap ∘ₗ (T _).toLinearMap ∘ₗ
      (componentsEquiv (t, ⟨x, mem_sphere_zero_iff_norm.2 h⟩)).symm.toLinearMap) else 0,
    fun p v => ?_⟩
  beta_reduce
  rw [dif_pos (mem_sphere_zero_iff_norm.1 p.2.2), LinearMap.toMatrix'_mulVec]
  exact congrArg (fun u => tangentComponents ⟨p, T p u⟩) (frameTangent_tangentComponents p v).symm

theorem HasMatrices.mulVec_eq (h : HasMatrices T J) (p : SphereCylinder) (c : Fin 4 → ℝ) :
    J p.1 p.2 *ᵥ c = tangentComponents ⟨p, T p (frameTangent p c)⟩ := by
  rw [h p, tangentComponents_frameTangent]

/-- Endomorphisms are an almost complex structure exactly when their matrices are one. -/
theorem HasMatrices.isAlmostComplex_iff (h : HasMatrices T J) (hS : IsSurface S) :
    IsAlmostComplex S J ↔ IsAlmostComplexField S T := by
  have hp (t : ℝ) (x : ℍ[ℝ]) (hx : ‖x‖ = 1) : ∃ p : SphereCylinder, p.1 = t ∧ (p.2 : ℍ[ℝ]) = x :=
    ⟨(t, ⟨x, mem_sphere_zero_iff_norm.2 hx⟩), rfl, rfl⟩
  rw [SingularInstanton.isAlmostComplex_iff]
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    refine ⟨?_, fun p v => ?_, fun p v w => ?_, fun p hpS v hv => ?_⟩
    · have h4 : ContMDiff cylinderModel.tangent 𝓘(ℝ, Fin 4 → ℝ) ∞
          fun v : TangentBundle cylinderModel SphereCylinder =>
            J v.1.1 v.1.2 *ᵥ tangentComponents v := by
        refine contMDiff_pi_space.2 fun μ => ?_
        simp only [mulVec, dotProduct]
        exact contMDiff_finsetSum fun ν _ => ContMDiff.smul
          ((contDiffOn_iff_contMDiff_cylinder (f := fun t x => J t x μ ν).1 (h1 μ ν)).comp
            (contMDiff_proj _)) (contMDiff_pi_space.1 contMDiff_tangentComponents ν)
      refine (contMDiff_frameTangent.comp ((contMDiff_proj _).prodMk h4)).congr fun v => ?_
      exact Bundle.TotalSpace.ext rfl (heq_of_eq ((frameTangent_tangentComponents v.1
        (T v.1 v.2)).symm.trans (congrArg (frameTangent v.1) (h v.1 v.2))))
    · refine (componentsEquiv p).injective ?_
      rw [map_neg]
      show tangentComponents ⟨p, T p (T p v)⟩ = -tangentComponents ⟨p, v⟩
      rw [h, h, mulVec_mulVec, (h2 p.1 p.2 (mem_sphere_zero_iff_norm.1 p.2.2)).1, neg_mulVec,
        one_mulVec]
    · rw [h, h]
      have h4 := h2 p.1 p.2 (mem_sphere_zero_iff_norm.1 p.2.2)
      exact h4.2.det_planes_nonneg h4.1 _ _
    · rw [mem_tangentsTo_iff] at hv ⊢
      rw [h]
      exact h3 _ hpS hv
  · intro hT
    refine ⟨hS, fun μ ν => contDiffOn_iff_contMDiff_cylinder (f := fun t x => J t x μ ν).2 ?_,
      fun t x hx => ?_, fun p hpS => ?_⟩
    · have h4 := contMDiff_pi_space.1 (contMDiff_tangentComponents.comp (hT.contMDiff.comp
        (contMDiff_frameTangent.comp (contMDiff_id.prodMk
          (contMDiff_const (c := (Pi.single ν 1 : Fin 4 → ℝ))))))) μ
      refine h4.congr fun p => ?_
      have h5 := congrFun (h.mulVec_eq p (Pi.single ν 1)) μ
      rw [mulVec_single_one] at h5
      exact h5
    · obtain ⟨p, rfl, rfl⟩ := hp t x hx
      constructor
      · refine Matrix.toLin'.injective (LinearMap.ext fun c => ?_)
        simp only [toLin'_apply, ← mulVec_mulVec, neg_mulVec, one_mulVec]
        rw [h.mulVec_eq p c, ← h, hT.apply_apply]
        exact (map_neg (componentsEquiv p) _).trans
          (congrArg Neg.neg (tangentComponents_frameTangent p c))
      · intro w
        have h4 := hT.orientation p (frameTangent p (Pi.single 0 1)) (frameTangent p w)
        simpa only [h p, tangentComponents_frameTangent] using h4
    · have h4 := hS.1 p hpS
      intro c hc
      obtain ⟨q, hq, hq'⟩ := hp p.1 p.2 h4
      obtain rfl : cylinderVal q = p := Prod.ext hq hq'
      have h5 : frameTangent q c ∈ tangentsTo S q := by
        rwa [mem_tangentsTo_iff, tangentComponents_frameTangent]
      have h6 := hT.mapsTo q hpS h5
      rw [mem_tangentsTo_iff, h, tangentComponents_frameTangent] at h6
      exact h6

/-- **Almost complex structures on the manifold `ℝ × S³`.** -/
theorem isAlmostComplex_iff_exists_field : IsAlmostComplex S J ↔
    IsSurface S ∧ ∃ T, HasMatrices T J ∧ IsAlmostComplexField S T := by
  constructor
  · intro h
    obtain ⟨T, hT⟩ := exists_hasMatrices_field J
    exact ⟨h.isSurface, T, hT, (hT.isAlmostComplex_iff h.isSurface).1 h⟩
  · rintro ⟨hS, T, hT, h⟩
    exact (hT.isAlmostComplex_iff hS).2 h

/-- Every almost complex structure on the manifold `ℝ × S³` is given by its matrices. -/
theorem isAlmostComplexField_iff (hS : IsSurface S) :
    IsAlmostComplexField S T ↔ ∃ J, HasMatrices T J ∧ IsAlmostComplex S J := by
  constructor
  · intro h
    obtain ⟨J, hJ⟩ := exists_hasMatrices T
    exact ⟨J, hJ, (hJ.isAlmostComplex_iff hS).2 h⟩
  · rintro ⟨J, hJ, h⟩
    exact (hJ.isAlmostComplex_iff hS).1 h

end SingularInstanton
