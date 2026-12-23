/-
The trivial bundle of the non-zero quaternions over the three-torus and its constant connections.
-/
import Canon.Bordism.Basic
import Canon.Gauge.FlatConnection
import Canon.Lemmas.Gauge.FormAlongMap
import Canon.Lemmas.Gauge.TrivialUnitsBundle
import Canon.Lemmas.Gauge.TrivialUnitsFormInChart
import Canon.Lemmas.Gauge.UnitsLieAlgebra
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Manifold.ModelChange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# The quaternion bundle over the three-torus

The product of the torus `ℝ³/ℤ³` with the group of non-zero quaternions, charted over `ℝ⁷`, is a
smooth principal bundle.  A linear map `L` from `ℝ³` to the quaternions gives it the connection
`(u, w) ↦ a⁻¹ w + a⁻¹ (L u) a` at `(x, a)`.

## Main results

* `Gauge.TorusQuaternion.form_mem`: these are connections.
* `Gauge.TorusQuaternion.isFlatConnection_iff`: such a connection is flat iff the values of `L`
  commute.
* `Gauge.TorusQuaternion.form_leftMul`: multiplication of the fibre coordinate by `g` on the left
  pulls the connection of `L` back to that of `g⁻¹ L g`.
* `Gauge.TorusQuaternion.not_exists_pullback`: no equivariant diffeomorphism pulls the connection
  of `π i dt₀` back to the product connection, as the holonomy along the circle is `-1`.
-/

open Bundle MulOpposite Set Function
open scoped Manifold ContDiff Quaternion Topology
open Manifold (FlatTorus)

noncomputable section

namespace Gauge.TorusQuaternion

open PrincipalBundle

/-- The three-torus. -/
abbrev T3 : Type := FlatTorus 3

/-- Three-space. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The quaternions. -/
abbrev Quat : Type := ℍ[ℝ]

/-- The torus with its standard orientation. -/
def torus : BordismB.ClosedOrientedManifold 3 :=
  { carrier := T3, orientation := FlatTorus.orientation 3 }

/-- The coordinate framing of the torus. -/
def framing (x : T3) : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x :=
  LinearEquiv.refl ℝ R3

theorem contMDiff_constSection (c : R3) :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, R3)) ∞
      fun x : T3 => (⟨x, c⟩ : TangentBundle (𝓡 3) T3) := by
  intro x₀
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, (contMDiffAt_const (c := c)).congr_of_eventuallyEq ?_⟩
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) x₀] with x hx
  exact congrArg (fun L : R3 →L[ℝ] R3 => L c)
    (FlatTorus.tangentCoordChange_eq_id (mem_extChartAt_source x) hx)

theorem isLocalFrameOn_framing :
    IsLocalFrameOn (𝓡 3) R3 ∞ (fun i (x : T3) => framing x (EuclideanSpace.single i 1)) univ where
  linearIndependent {_} _ := by
    have h : LinearIndependent ℝ fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ) := by
      rw [show (fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)) =
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis : Fin 3 → _) from funext fun i => by simp]
      exact Module.Basis.linearIndependent _
    exact h
  generating {x} _ := by
    refine le_of_eq ?_
    rw [show (fun i => framing x (EuclideanSpace.single i 1)) =
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (framing x) : Fin 3 → _) from
        funext fun i => by simp]
    exact (Module.Basis.span_eq _).symm
  contMDiffOn i := (contMDiff_constSection (EuclideanSpace.single i 1)).contMDiffOn

/-- A tangent vector of the torus, read in three-space, depends smoothly on it. -/
theorem contMDiff_tangent_snd :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, R3) ∞ fun p : TangentBundle (𝓡 3) T3 => (p.2 : R3) := by
  intro p₀
  have hs : p₀ ∈ (trivializationAt R3 (TangentSpace (𝓡 3)) p₀.1).source :=
    (trivializationAt R3 (TangentSpace (𝓡 3)) p₀.1).mem_source.mpr
      (FiberBundle.mem_baseSet_trivializationAt' p₀.1)
  have hn := (trivializationAt R3 (TangentSpace (𝓡 3)) p₀.1).open_source.mem_nhds hs
  have hc := (contMDiff_snd.contMDiffAt).comp p₀
    (((trivializationAt R3 (TangentSpace (𝓡 3)) p₀.1).contMDiffOn (IB := 𝓡 3)
      (n := ∞)).contMDiffAt hn)
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [hn] with p hp
  have hb : p.1 ∈ (extChartAt (𝓡 3) p₀.1).source := by
    have := (trivializationAt R3 (TangentSpace (𝓡 3)) p₀.1).mem_source.mp hp
    simpa using this
  exact (congrArg (fun L : R3 →L[ℝ] R3 => L p.2)
    (FlatTorus.tangentCoordChange_eq_id (x := p.1) (y := p₀.1) (z := p.1)
      (mem_extChartAt_source p.1) hb)).symm

/-- Three-space times the quaternions, as seven-space. -/
def modelEquiv : (R3 × Quat) ≃L[ℝ] EuclideanSpace ℝ (Fin 7) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      Quaternion.finrank_eq_four])

/-- The change of model. -/
def modelHomeo : OpenPartialHomeomorph (ModelProd R3 Quat) (EuclideanSpace ℝ (Fin 7)) :=
  modelEquiv.toHomeomorph.toOpenPartialHomeomorph

theorem contMDiffOn_modelHomeo :
    ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, Quat)) (𝓡 7) ∞ modelHomeo modelHomeo.source :=
  Manifold.contMDiffOn_of_model_eq (Φ := modelEquiv) (U := univ)
    modelEquiv.continuous.continuousOn modelEquiv.contDiff.contDiffOn (subset_univ _)
    fun _ _ => rfl

theorem contMDiffOn_modelHomeo_symm :
    ContMDiffOn (𝓡 7) ((𝓡 3).prod 𝓘(ℝ, Quat)) ∞ modelHomeo.symm modelHomeo.target :=
  Manifold.contMDiffOn_of_model_eq (Φ := modelEquiv.symm) (U := univ)
    modelEquiv.symm.continuous.continuousOn modelEquiv.symm.contDiff.contDiffOn (subset_univ _)
    fun _ _ => rfl

/-- The trivial bundle of the non-zero quaternions over the torus. -/
abbrev bundle : PrincipalBundle.{0} Quatˣ T3 := PrincipalBundle.trivial T3 Quatˣ

instance : ChartedSpace (EuclideanSpace ℝ (Fin 7)) bundle.E :=
  Manifold.ModelChange.instChartedSpace modelHomeo (T3 × Quatˣ) fun _ => trivial

instance : IsManifold (𝓡 7) ∞ bundle.E :=
  Manifold.ModelChange.isManifold ((𝓡 3).prod 𝓘(ℝ, Quat)) (𝓡 7) contMDiffOn_modelHomeo
    contMDiffOn_modelHomeo_symm (T3 × Quatˣ) fun _ => trivial

/-- The identity of the total space, between its two models. -/
def model : (T3 × Quatˣ) ≃ₘ⟮(𝓡 3).prod 𝓘(ℝ, Quat), 𝓡 7⟯ bundle.E :=
  Manifold.ModelChange.diffeomorph ((𝓡 3).prod 𝓘(ℝ, Quat)) (𝓡 7) contMDiffOn_modelHomeo
    contMDiffOn_modelHomeo_symm (T3 × Quatˣ) fun _ => trivial

/-- A point in the product. -/
abbrev coords (p : bundle.E) : T3 × Quatˣ := model.symm p

/-- The differential of the change of model, into the product. -/
def dCoords (p : bundle.E) : TangentSpace (𝓡 7) p →L[ℝ] R3 × Quat :=
  mfderiv (𝓡 7) ((𝓡 3).prod 𝓘(ℝ, Quat)) coords p

theorem contMDiff_coords : ContMDiff (𝓡 7) ((𝓡 3).prod 𝓘(ℝ, Quat)) ∞ coords :=
  model.symm.contMDiff

theorem mfderiv_model_dCoords (p : bundle.E) (v : TangentSpace (𝓡 7) p) :
    mfderiv ((𝓡 3).prod 𝓘(ℝ, Quat)) (𝓡 7) model (coords p) (dCoords p v) = v := by
  refine (mfderiv_comp_apply p (model.mdifferentiable (by simp) _)
    (model.symm.mdifferentiable (by simp) _) v).symm.trans ?_
  rw [show (model ∘ model.symm : bundle.E → bundle.E) = id from
    funext model.apply_symm_apply, mfderiv_id]
  rfl

theorem isSmooth_bundle : bundle.IsSmooth (𝓡 3) 𝓘(ℝ, Quat) (𝓡 7) := by
  refine ⟨contMDiff_fst.comp contMDiff_coords, fun b => ?_, ?_⟩
  · refine ⟨{ toOpenPartialHomeomorph := (Homeomorph.refl (T3 × Quatˣ)).toOpenPartialHomeomorph
              baseSet := univ
              open_baseSet := isOpen_univ
              source_eq := rfl
              target_eq := by simp
              proj_toFun := fun _ _ => rfl }, mem_univ b, fun _ _ _ => rfl, ?_, ?_⟩
    · exact model.symm.contMDiff.contMDiffOn
    · exact model.contMDiff.contMDiffOn
  · exact model.contMDiff.comp
      ((contMDiff_fst.comp (contMDiff_coords.comp contMDiff_fst)).prodMk
        ((contMDiff_snd.comp (contMDiff_coords.comp contMDiff_fst)).mul contMDiff_snd))

/-- The form `(u, w) ↦ a⁻¹ w + a⁻¹ (L u) a` at a point of the product. -/
def prodForm (L : R3 →L[ℝ] Quat) (q : T3 × Quatˣ) : R3 × Quat →L[ℝ] Quat :=
  unitsFormAt (fun _ => L) (0, q.2)

theorem prodForm_apply (L : R3 →L[ℝ] Quat) (q : T3 × Quatˣ) (v : R3 × Quat) :
    prodForm L q v =
      ((q.2⁻¹ : Quatˣ) : Quat) * v.2 + ((q.2⁻¹ : Quatˣ) : Quat) * (L v.1 * (q.2 : Quat)) :=
  rfl

/-- The connection form of `L`. -/
def form (L : R3 →L[ℝ] Quat) (p : bundle.E) :
    TangentSpace (𝓡 7) p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, Quat) Quatˣ :=
  (prodForm L (coords p) ∘L dCoords p : TangentSpace (𝓡 7) p →L[ℝ] Quat)

theorem form_apply (L : R3 →L[ℝ] Quat) (p : bundle.E) (v : TangentSpace (𝓡 7) p) :
    @id Quat (form L p v) = prodForm L (coords p) (dCoords p v) :=
  rfl

theorem contMDiff_prodForm (L : R3 →L[ℝ] Quat) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ, Quat)).tangent 𝓘(ℝ, Quat) ∞
      fun v : TangentBundle ((𝓡 3).prod 𝓘(ℝ, Quat)) (T3 × Quatˣ) =>
        prodForm L v.1 v.2 := by
  have hu : ContMDiff ((𝓡 3).prod 𝓘(ℝ, Quat)).tangent 𝓘(ℝ, R3) ∞
      (fun v : TangentBundle ((𝓡 3).prod 𝓘(ℝ, Quat)) (T3 × Quatˣ) =>
        (@id (R3 × Quat) v.2).1) :=
    (contMDiff_tangent_snd.comp (contMDiff_fst.contMDiff_tangentMap (m := ∞) le_rfl)).congr
      fun v => (congrArg (fun t : TangentBundle (𝓡 3) T3 => (t.2 : R3)) tangentMap_prodFst).symm
  have haw : ContMDiff ((𝓡 3).prod 𝓘(ℝ, Quat)).tangent ((𝓘(ℝ, Quat)).prod 𝓘(ℝ, Quat)) ∞
      (fun v : TangentBundle ((𝓡 3).prod 𝓘(ℝ, Quat)) (T3 × Quatˣ) =>
        ((v.1.2, (@id (R3 × Quat) v.2).2) : Quatˣ × Quat)) :=
    ((Manifold.contMDiff_tangentBundle_toProd (I := 𝓘(ℝ, Quat)) (M := Quatˣ)
        (fun _ _ => rfl) (fun _ => by simp)).comp
      (contMDiff_snd.contMDiff_tangentMap (m := ∞) le_rfl)).congr
      fun v => (congrArg (fun t : TangentBundle 𝓘(ℝ, Quat) Quatˣ => ((t.1, t.2) : Quatˣ × Quat))
        tangentMap_prodSnd).symm
  have ha := contMDiff_fst.comp haw
  have hw := contMDiff_snd.comp haw
  have hLu : ContMDiff ((𝓡 3).prod 𝓘(ℝ, Quat)).tangent 𝓘(ℝ, Quat) ∞
      (fun v : TangentBundle ((𝓡 3).prod 𝓘(ℝ, Quat)) (T3 × Quatˣ) =>
        L (@id (R3 × Quat) v.2).1) :=
    L.contMDiff.comp hu
  have hva := Units.contMDiff_val.comp ha
  have hvi := Units.contMDiff_val.comp ha.inv
  have hm : ContMDiff 𝓘(ℝ, Quat × Quat) 𝓘(ℝ, Quat) ∞ fun x : Quat × Quat => x.1 * x.2 :=
    (contDiff_fst.mul contDiff_snd).contMDiff
  exact ((hm.comp (hvi.prodMk_space hw)).add
    (hm.comp (hvi.prodMk_space (hm.comp (hLu.prodMk_space hva))))).congr
    fun v => prodForm_apply L v.1 v.2

theorem contMDiff_form (L : R3 →L[ℝ] Quat) :
    ContMDiff (𝓡 7).tangent 𝓘(ℝ, Quat) ∞
      fun v : TangentBundle (𝓡 7) bundle.E => @id Quat (form L v.1 v.2) :=
  ((contMDiff_prodForm L).comp (contMDiff_coords.contMDiff_tangentMap (m := ∞) le_rfl)).congr
    fun v => form_apply L v.1 v.2

/-- Right multiplication of the group coordinate has the differential `(u, w) ↦ (u, w g)`. -/
theorem mfderiv_mulRight (g : Quatˣ) (q : T3 × Quatˣ) (v : R3 × Quat) :
    (mfderiv ((𝓡 3).prod 𝓘(ℝ, Quat)) ((𝓡 3).prod 𝓘(ℝ, Quat))
      (fun r : T3 × Quatˣ => (r.1, r.2 * g)) q v : R3 × Quat) = (v.1, v.2 * (g : Quat)) := by
  have h1 : HasMFDerivAt ((𝓡 3).prod 𝓘(ℝ, Quat)) 𝓘(ℝ, Quat) (fun r : T3 × Quatˣ => 1 * r.2 * g) q
      (((ContinuousLinearMap.mul ℝ Quat ((1 : Quatˣ) : Quat)).comp
        ((ContinuousLinearMap.mul ℝ Quat).flip (g : Quat))).comp
          (ContinuousLinearMap.snd ℝ R3 Quat)) :=
    (Units.hasMFDerivAt_mul_mul (𝕜 := ℝ) 1 g q.2).comp q (hasMFDerivAt_snd q)
  have h2 := (hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓘(ℝ, Quat)) q).prodMk h1
  rw [show (fun r : T3 × Quatˣ => (r.1, r.2 * g)) = fun r => (r.1, 1 * r.2 * g) from
    funext fun r => by rw [one_mul], h2.mfderiv]
  exact Prod.ext rfl
    (show ((1 : Quatˣ) : Quat) * (v.2 * (g : Quat)) = v.2 * (g : Quat) by
      rw [Units.val_one, one_mul])

theorem dCoords_smul (g : Quatˣ) (p : bundle.E) (v : TangentSpace (𝓡 7) p) :
    dCoords (op g • p) (mfderiv (𝓡 7) (𝓡 7) (fun q : bundle.E => op g • q) p v) =
      ((dCoords p v).1, (dCoords p v).2 * (g : Quat)) := by
  have hR : MDifferentiableAt (𝓡 7) (𝓡 7) (fun q : bundle.E => op g • q) p :=
    (isSmooth_bundle.contMDiff_smul.comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have hM : ContMDiff ((𝓡 3).prod 𝓘(ℝ, Quat)) ((𝓡 3).prod 𝓘(ℝ, Quat)) ∞
      (fun r : T3 × Quatˣ => (r.1, r.2 * g)) :=
    contMDiff_fst.prodMk (contMDiff_snd.mul contMDiff_const)
  have h1 := mfderiv_comp_apply p (model.symm.mdifferentiable (by simp) (op g • p)) hR v
  have h2 := mfderiv_comp_apply p (hM.mdifferentiableAt (by simp) (x := coords p))
    (model.symm.mdifferentiable (by simp) p) v
  exact h1.symm.trans (h2.trans (mfderiv_mulRight g (coords p) _))

theorem dCoords_orbit (p : bundle.E) (ξ : GroupLieAlgebra 𝓘(ℝ, Quat) Quatˣ) :
    dCoords p (mfderiv 𝓘(ℝ, Quat) (𝓡 7) (fun a : Quatˣ => op a • p) 1 ξ) =
      (0, ((coords p).2 : Quat) * @id Quat ξ) := by
  have ho : MDifferentiableAt 𝓘(ℝ, Quat) (𝓡 7) (fun a : Quatˣ => op a • p) 1 :=
    (isSmooth_bundle.contMDiff_smul.comp
      (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp_apply_of_eq (g := coords) (1 : Quatˣ)
    (model.symm.mdifferentiable (by simp) p) ho
    (show op (1 : Quatˣ) • p = p by rw [op_one, one_smul]) ξ
  refine h1.symm.trans ?_
  have h2 := (hasMFDerivAt_const (I := 𝓘(ℝ, Quat)) (I' := 𝓡 3) (coords p).1 (1 : Quatˣ)).prodMk
    (Units.hasMFDerivAt_mul_mul (𝕜 := ℝ) (coords p).2 1 (1 : Quatˣ))
  rw [show (coords ∘ fun a : Quatˣ => op a • p) =
    fun a => ((coords p).1, (coords p).2 * a * 1) from funext fun a => by rw [mul_one]; rfl,
    h2.mfderiv]
  exact Prod.ext rfl
    (show ((coords p).2 : Quat) * (@id Quat ξ * ((1 : Quatˣ) : Quat)) = _ by
      rw [Units.val_one, mul_one])

theorem form_mem (L : R3 →L[ℝ] Quat) :
    form L ∈ bundle.connections 𝓘(ℝ, Quat) (𝓡 7) isSmooth_bundle := by
  refine ⟨contMDiff_form L, fun g p v => ?_, fun p ξ => ?_⟩
  · exact ((congrArg (prodForm L (coords (op g • p))) (dCoords_smul g p v)).trans
      (unitsFormAt_mul_right (fun _ => L) g (0, (coords p).2) (dCoords p v))).trans
      (LieGroup.adjoint_units_apply g⁻¹ (form L p v)).symm
  · exact (congrArg (prodForm L (coords p)) (dCoords_orbit p ξ)).trans
      (unitsFormAt_orbit (fun _ => L) (0, (coords p).2) _)

/-- The connection of `L`. -/
def connection (L : R3 →L[ℝ] Quat) : bundle.connections 𝓘(ℝ, Quat) (𝓡 7) isSmooth_bundle :=
  ⟨form L, form_mem L⟩

/-- The covering of the bundle by an open set of `ℝ³ × ℍ`; only its values at the points with a
unit as second coordinate are used. -/
def cover (y : R3 × Quat) : bundle.E :=
  model (FlatTorus.proj y.1, (extChartAt 𝓘(ℝ, Quat) (1 : Quatˣ)).symm y.2)

theorem cover_coe (x : R3) (a : Quatˣ) : cover (x, (a : Quat)) = model (FlatTorus.proj x, a) := by
  rw [cover, Units.extChartAt_symm_val]

theorem contMDiffAt_cover (x : R3) (a : Quatˣ) :
    ContMDiffAt 𝓘(ℝ, R3 × Quat) (𝓡 7) ∞ cover (x, (a : Quat)) := by
  have h1 : ContMDiffAt 𝓘(ℝ, Quat) 𝓘(ℝ, Quat) ∞ (extChartAt 𝓘(ℝ, Quat) (1 : Quatˣ)).symm
      (a : Quat) :=
    (contMDiffOn_extChartAt_symm (1 : Quatˣ)).contMDiffAt
      ((isOpen_extChartAt_target (1 : Quatˣ)).mem_nhds
        ((extChartAt 𝓘(ℝ, Quat) (1 : Quatˣ)).map_source (x := a) (by simp)))
  exact model.contMDiff.contMDiffAt.comp _
    (((FlatTorus.contMDiff_proj ∞).contMDiffAt.comp (x, (a : Quat))
      contDiff_fst.contMDiff.contMDiffAt).prodMk
      (h1.comp (x, (a : Quat)) contDiff_snd.contMDiff.contMDiffAt))

theorem dCoords_cover (x : R3) (a : Quatˣ) (v : R3 × Quat) :
    dCoords (cover (x, (a : Quat)))
      (mfderiv 𝓘(ℝ, R3 × Quat) (𝓡 7) cover (x, (a : Quat)) v) = v := by
  refine (mfderiv_comp_apply (x, (a : Quat)) (model.symm.mdifferentiable (by simp) _)
    ((contMDiffAt_cover x a).mdifferentiableAt (by simp)) v).symm.trans ?_
  have hf : HasMFDerivAt 𝓘(ℝ, R3 × Quat) (𝓡 3) (fun y : R3 × Quat => FlatTorus.proj y.1)
      (x, (a : Quat)) (ContinuousLinearMap.fst ℝ R3 Quat) := by
    have h := ((FlatTorus.contMDiff_proj (d := 3) ∞).mdifferentiableAt (by simp)
      (x := x)).hasMFDerivAt.comp (x, (a : Quat))
      (hasMFDerivAt_iff_hasFDerivAt.2 ((ContinuousLinearMap.fst ℝ R3 Quat).hasFDerivAt))
    rw [FlatTorus.mfderiv_proj] at h
    exact h
  have hi : HasMFDerivAt 𝓘(ℝ, Quat) 𝓘(ℝ, Quat) (extChartAt 𝓘(ℝ, Quat) (1 : Quatˣ)).symm
      (a : Quat) (ContinuousLinearMap.id ℝ Quat) := by
    have h := mdifferentiableWithinAt_extChartAt_symm
      ((extChartAt 𝓘(ℝ, Quat) (1 : Quatˣ)).map_source (x := a) (by simp))
    have h' := h.hasMFDerivWithinAt
    erw [Units.mfderivWithin_extChartAt_symm (𝕜 := ℝ) 1 a] at h'
    rw [modelWithCornersSelf_coe, range_id] at h'
    exact hasMFDerivWithinAt_univ.1 h'
  have h2 := hf.prodMk (hi.comp (x, (a : Quat))
    (hasMFDerivAt_iff_hasFDerivAt.2 ((ContinuousLinearMap.snd ℝ R3 Quat).hasFDerivAt)))
  rw [show (model.symm ∘ cover) = fun y : R3 × Quat =>
    (FlatTorus.proj y.1, (extChartAt 𝓘(ℝ, Quat) (1 : Quatˣ)).symm y.2) from
      funext fun y => model.symm_apply_apply _]
  exact congrArg (fun T : R3 × Quat →L[ℝ] R3 × Quat => T v) h2.mfderiv

/-- The form of `L`, along the covering, is the chart expression of the constant potential. -/
theorem form_cover (L : R3 →L[ℝ] Quat) (x : R3) (a : Quatˣ) (v : R3 × Quat) :
    @id Quat (form L (cover (x, (a : Quat)))
      (mfderiv 𝓘(ℝ, R3 × Quat) (𝓡 7) cover (x, (a : Quat)) v)) =
      unitsFormChart (fun _ : R3 => L) (x, (a : Quat)) v := by
  refine (congrArg (prodForm L (coords (cover (x, (a : Quat))))) (dCoords_cover x a v)).trans ?_
  rw [cover_coe, show coords (model (FlatTorus.proj x, a)) = _ from model.symm_apply_apply _]
  exact (congrArg (fun T : R3 × Quat →L[ℝ] Quat => T v)
    (unitsFormChart_coe (fun _ : R3 => L) (x, a))).symm

/-- The curvature of the connection of `L`, along the covering. -/
theorem curvatureForm_cover (L : R3 →L[ℝ] Quat) (x : R3) (a : Quatˣ) (v w : R3 × Quat) :
    @id Quat (LieGroup.curvatureForm 𝓘(ℝ, Quat) (𝓡 7) (form L) (cover (x, (a : Quat)))
      (mfderiv 𝓘(ℝ, R3 × Quat) (𝓡 7) cover (x, (a : Quat)) v)
      (mfderiv 𝓘(ℝ, R3 × Quat) (𝓡 7) cover (x, (a : Quat)) w)) =
      ↑a⁻¹ * (L v.1 * L w.1 - L w.1 * L v.1) * a := by
  refine (congrArg (@id Quat) (LieGroup.curvatureForm_mfderiv (contMDiff_form L)
    (contMDiffAt_cover x a) v w)).trans ?_
  have ho : IsOpen {y : R3 × Quat | IsUnit y.2} := Units.isOpen.preimage continuous_snd
  have hev : ∀ c : R3 × Quat, (fun y : R3 × Quat => @id Quat (form L (cover y)
      (mfderiv 𝓘(ℝ, R3 × Quat) (𝓡 7) cover y c))) =ᶠ[𝓝 (x, (a : Quat))]
      fun y => unitsFormChart (fun _ : R3 => L) y c := fun c => by
    filter_upwards [ho.mem_nhds (show IsUnit (a : Quat) from a.isUnit)] with y hy
    obtain ⟨b, hb⟩ := hy
    obtain ⟨x', y'⟩ := y
    subst hb
    exact form_cover L x' b c
  obtain ⟨D, hD, eD⟩ := hasFDerivAt_unitsFormChart_apply
    (hasFDerivAt_const L x : HasFDerivAt (fun _ : R3 => L) _ x) a w
  obtain ⟨D', hD', eD'⟩ := hasFDerivAt_unitsFormChart_apply
    (hasFDerivAt_const L x : HasFDerivAt (fun _ : R3 => L) _ x) a v
  show _ + @id Quat (⁅form L (cover (x, (a : Quat))) _, form L (cover (x, (a : Quat))) _⁆ :
    GroupLieAlgebra 𝓘(ℝ, Quat) Quatˣ) = _
  rw [Units.lie_eq_mul_sub_mul, form_cover, form_cover, unitsFormChart_mul, unitsFormChart_mul,
    (hev w).fderiv_eq, (hev v).fderiv_eq, hD.fderiv, hD'.fderiv]
  show D v - D' w + _ = _
  rw [eD, eD']
  simp only [zero_apply, zero_mul, mul_zero, add_zero]
  noncomm_ring

/-- The connection of `L` is flat iff the values of `L` commute. -/
theorem isFlatConnection_iff (L : R3 →L[ℝ] Quat) :
    IsFlatConnection (connection L) ↔ ∀ u u' : R3, L u * L u' = L u' * L u := by
  refine ⟨fun h u u' => ?_, fun h p v w => ?_⟩
  · have h1 := (curvatureForm_cover L 0 1 (u, 0) (u', 0)).symm.trans (congrArg (@id Quat) (h _ _ _))
    rw [inv_one, Units.val_one, one_mul, mul_one] at h1
    exact sub_eq_zero.1 h1
  · obtain ⟨x, a, rfl⟩ : ∃ x a, cover (x, ((a : Quatˣ) : Quat)) = p :=
      ⟨FlatTorus.lift (coords p).1, (coords p).2, by
        rw [cover_coe, FlatTorus.proj_lift]; exact model.apply_symm_apply p⟩
    have hsurj : ∀ u : TangentSpace (𝓡 7) (cover (x, (a : Quat))),
        mfderiv 𝓘(ℝ, R3 × Quat) (𝓡 7) cover (x, (a : Quat))
          (dCoords (cover (x, (a : Quat))) u) = u := fun u =>
      (mfderiv_model_dCoords _ _).symm.trans
        ((congrArg (mfderiv ((𝓡 3).prod 𝓘(ℝ, Quat)) (𝓡 7) model
          (coords (cover (x, (a : Quat))))) (dCoords_cover x a _)).trans
          (mfderiv_model_dCoords _ u))
    have h1 := curvatureForm_cover L x a (dCoords _ v) (dCoords _ w)
    rw [hsurj, hsurj, h, sub_self, mul_zero, zero_mul] at h1
    exact h1

/-- The linear map `u ↦ uᵢ c`. -/
def axis (c : Quat) (i : Fin 3) : R3 →L[ℝ] Quat :=
  (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).smulRight c

theorem axis_apply (c : Quat) (i : Fin 3) (u : R3) : axis c i u = u i • c :=
  rfl

/-- The values of one axis commute. -/
theorem commute_axis (c : Quat) (i : Fin 3) (u u' : R3) :
    axis c i u * axis c i u' = axis c i u' * axis c i u := by
  simp only [axis_apply, smul_mul_smul_comm, mul_comm (u i) (u' i)]

/-- The quaternion `i`. -/
def qi : Quat := ⟨0, 1, 0, 0⟩

/-- The quaternion `j`. -/
def qj : Quat := ⟨0, 0, 1, 0⟩

/-- The quaternion `k`. -/
def qk : Quat := ⟨0, 0, 0, 1⟩

/-- The potential `i dt₀ + j dt₁`. -/
def twoAxes : R3 →L[ℝ] Quat := axis qi 0 + axis qj 1

/-- The values of `i dt₀ + j dt₁` do not commute. -/
theorem not_commute_twoAxes : ¬ ∀ u u' : R3, twoAxes u * twoAxes u' = twoAxes u' * twoAxes u := by
  intro h
  have h0 : twoAxes (EuclideanSpace.single 0 1) = qi := by
    simp [twoAxes, axis_apply]
  have h1 : twoAxes (EuclideanSpace.single 1 1) = qj := by
    simp [twoAxes, axis_apply]
  have h2 := congrArg (fun q : Quat => q.imK)
    (h (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1))
  rw [h0, h1] at h2
  rw [Quaternion.imK_mul, Quaternion.imK_mul] at h2
  norm_num [qi, qj] at h2

/-- The connection of `i dt₀ + j dt₁` is not flat. -/
theorem not_isFlatConnection_twoAxes : ¬ IsFlatConnection (connection twoAxes) := fun h =>
  not_commute_twoAxes ((isFlatConnection_iff _).1 h)

/-- The potential `g⁻¹ L g`. -/
def conj (g : Quatˣ) (L : R3 →L[ℝ] Quat) : R3 →L[ℝ] Quat :=
  ((ContinuousLinearMap.mul ℝ Quat ((g⁻¹ : Quatˣ) : Quat)).comp
    ((ContinuousLinearMap.mul ℝ Quat).flip (g : Quat))).comp L

theorem conj_apply (g : Quatˣ) (L : R3 →L[ℝ] Quat) (u : R3) :
    conj g L u = ((g⁻¹ : Quatˣ) : Quat) * (L u * (g : Quat)) :=
  rfl

theorem commute_conj (g : Quatˣ) {L : R3 →L[ℝ] Quat} (h : ∀ u u', L u * L u' = L u' * L u)
    (u u' : R3) : conj g L u * conj g L u' = conj g L u' * conj g L u := by
  have e : ∀ a b : R3, conj g L a * conj g L b =
      ((g⁻¹ : Quatˣ) : Quat) * (L a * L b * (g : Quat)) := fun a b => by
    rw [conj_apply, conj_apply]
    calc _ = ((g⁻¹ : Quatˣ) : Quat) * (L a * (((g : Quatˣ) : Quat) * ((g⁻¹ : Quatˣ) : Quat)) *
            (L b * (g : Quat))) := by noncomm_ring
      _ = _ := by rw [Units.mul_inv, mul_one]; noncomm_ring
  rw [e, e, h]

/-- Left multiplication of the fibre coordinate. -/
def leftMul (g : Quatˣ) : bundle.E ≃ₘ⟮𝓡 7, 𝓡 7⟯ bundle.E where
  toFun p := model ((coords p).1, g * (coords p).2)
  invFun p := model ((coords p).1, g⁻¹ * (coords p).2)
  left_inv p := by
    show model ((coords (model _)).1, g⁻¹ * (coords (model _)).2) = p
    rw [show coords (model ((coords p).1, g * (coords p).2)) = _ from model.symm_apply_apply _,
      inv_mul_cancel_left]
    exact model.apply_symm_apply p
  right_inv p := by
    show model ((coords (model _)).1, g * (coords (model _)).2) = p
    rw [show coords (model ((coords p).1, g⁻¹ * (coords p).2)) = _ from model.symm_apply_apply _,
      mul_inv_cancel_left]
    exact model.apply_symm_apply p
  contMDiff_toFun := model.contMDiff.comp ((contMDiff_fst.comp contMDiff_coords).prodMk
    (contMDiff_const.mul (contMDiff_snd.comp contMDiff_coords)))
  contMDiff_invFun := model.contMDiff.comp ((contMDiff_fst.comp contMDiff_coords).prodMk
    (contMDiff_const.mul (contMDiff_snd.comp contMDiff_coords)))

theorem proj_leftMul (g : Quatˣ) (p : bundle.E) : bundle.proj (leftMul g p) = bundle.proj p :=
  rfl

theorem leftMul_smul (g a : Quatˣ) (p : bundle.E) :
    leftMul g (op a • p) = op a • leftMul g p :=
  congrArg model (Prod.ext rfl (mul_assoc g (coords p).2 a).symm)

theorem coords_leftMul (g : Quatˣ) (p : bundle.E) :
    coords (leftMul g p) = ((coords p).1, g * (coords p).2) :=
  model.symm_apply_apply _

theorem dCoords_leftMul (g : Quatˣ) (p : bundle.E) (v : TangentSpace (𝓡 7) p) :
    dCoords (leftMul g p) (mfderiv (𝓡 7) (𝓡 7) (leftMul g) p v) =
      ((dCoords p v).1, (g : Quat) * (dCoords p v).2) := by
  have h1 := mfderiv_comp_apply p (model.symm.mdifferentiable (by simp) (leftMul g p))
    ((leftMul g).mdifferentiable (by simp) p) v
  have hm : HasMFDerivAt ((𝓡 3).prod 𝓘(ℝ, Quat)) 𝓘(ℝ, Quat)
      (fun r : T3 × Quatˣ => g * r.2 * 1) (coords p)
      (((ContinuousLinearMap.mul ℝ Quat (g : Quat)).comp
        ((ContinuousLinearMap.mul ℝ Quat).flip ((1 : Quatˣ) : Quat))).comp
          (ContinuousLinearMap.snd ℝ R3 Quat)) :=
    (Units.hasMFDerivAt_mul_mul (𝕜 := ℝ) g 1 (coords p).2).comp (coords p)
      (hasMFDerivAt_snd (coords p))
  have h2 := (hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓘(ℝ, Quat)) (coords p)).prodMk hm
  have h3 := mfderiv_comp_apply p h2.mdifferentiableAt (model.symm.mdifferentiable (by simp) p) v
  rw [h2.mfderiv] at h3
  refine h1.symm.trans ?_
  rw [show (model.symm ∘ leftMul g) =
    (fun r : T3 × Quatˣ => (r.1, g * r.2 * 1)) ∘ coords from funext fun q => by
      rw [Function.comp_apply, Function.comp_apply, mul_one]; exact coords_leftMul g q]
  refine h3.trans (Prod.ext rfl ?_)
  show (g : Quat) * ((dCoords p v).2 * ((1 : Quatˣ) : Quat)) = _
  rw [Units.val_one, mul_one]

/-- Left multiplication by `g` pulls the connection of `L` back to that of `g⁻¹ L g`. -/
theorem form_leftMul (g : Quatˣ) (L : R3 →L[ℝ] Quat) (p : bundle.E) (v : TangentSpace (𝓡 7) p) :
    @id Quat (form L (leftMul g p) (mfderiv (𝓡 7) (𝓡 7) (leftMul g) p v)) =
      form (conj g L) p v := by
  refine (congrArg (prodForm L (coords (leftMul g p))) (dCoords_leftMul g p v)).trans ?_
  rw [coords_leftMul, prodForm_apply]
  show _ = prodForm (conj g L) (coords p) (dCoords p v)
  rw [prodForm_apply, conj_apply]
  simp only [mul_inv_rev, Units.val_mul]
  calc _ = ((coords p).2⁻¹ : Quatˣ) * ((((g⁻¹ : Quatˣ) : Quat) * (g : Quat)) * (dCoords p v).2) +
        ((coords p).2⁻¹ : Quatˣ) * (((g⁻¹ : Quatˣ) : Quat) * (L (dCoords p v).1 * (g : Quat)) *
          ((coords p).2 : Quat)) := by noncomm_ring
    _ = _ := by rw [Units.inv_mul, one_mul]

theorem hasMFDerivAt_val (a : Quatˣ) :
    HasMFDerivAt 𝓘(ℝ, Quat) 𝓘(ℝ, Quat) (Units.val : Quatˣ → Quat) a
      (ContinuousLinearMap.id ℝ Quat) := by
  refine ⟨Units.continuous_val.continuousAt, ?_⟩
  refine (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓘(ℝ, Quat)) a] with y hy
    simpa [writtenInExtChartAt, chartAt_self_eq] using (extChartAt 𝓘(ℝ, Quat) a).right_inv hy
  · simpa [writtenInExtChartAt, chartAt_self_eq] using
      congrArg Units.val (Units.extChartAt_symm_val (𝕜 := ℝ) a a)

/-- No equivariant diffeomorphism over a diffeomorphism of the torus pulls the connection of
`π i dt₀` back to the product connection: parallel transport once around the circle is `-1`. -/
theorem not_exists_pullback :
    ¬ ∃ (φ : T3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ T3) (Φ : bundle.E ≃ₘ⟮𝓡 7, 𝓡 7⟯ bundle.E),
      (∀ p, bundle.proj (Φ p) = φ (bundle.proj p)) ∧
      ∀ p v, @id Quat (form (axis (Real.pi • qi) 0) (Φ p) (mfderiv (𝓡 7) (𝓡 7) Φ p v)) =
        form 0 p v := by
  rintro ⟨φ, Φ, hp, hΘ⟩
  let e₀ : R3 := EuclideanSpace.single 0 1
  let γ : ℝ → T3 := fun s => FlatTorus.proj (s • e₀)
  let σ : ℝ → bundle.E := fun s => model (φ.symm (γ s), 1)
  let F : ℝ → T3 × Quatˣ := fun s => coords (Φ (σ s))
  let h : ℝ → Quat := fun s => ((F s).2 : Quat)
  have hγd : ∀ s, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) γ s
      ((ContinuousLinearMap.id ℝ R3).comp ((1 : ℝ →L[ℝ] ℝ).smulRight e₀)) := fun s => by
    have h1 := ((FlatTorus.contMDiff_proj (d := 3) ∞).mdifferentiableAt (by simp)
      (x := s • e₀)).hasMFDerivAt
    rw [FlatTorus.mfderiv_proj] at h1
    have h2 : HasFDerivAt (fun t : ℝ => t • e₀) ((1 : ℝ →L[ℝ] ℝ).smulRight e₀) s :=
      (hasFDerivAt_id s).smul_const e₀
    exact h1.comp s (hasMFDerivAt_iff_hasFDerivAt.2 h2)
  have hγc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ :=
    (FlatTorus.contMDiff_proj ∞).comp (contDiff_id.smul contDiff_const).contMDiff
  have hσ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 7) ∞ σ :=
    model.contMDiff.comp ((φ.symm.contMDiff.comp hγc).prodMk contMDiff_const)
  have hF : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 3).prod 𝓘(ℝ, Quat)) ∞ F :=
    contMDiff_coords.comp (Φ.contMDiff.comp hσ)
  have hF1 : (fun s => (F s).1) = γ := funext fun s => (hp (σ s)).trans (by
    show φ (coords (σ s)).1 = γ s
    rw [show coords (σ s) = _ from model.symm_apply_apply _]
    exact φ.apply_symm_apply _)
  have hode : ∀ s, HasDerivAt h (-(Real.pi • qi * h s)) s := by
    intro s
    obtain ⟨D, hD⟩ : ∃ D : R3 × Quat, D = mfderiv 𝓘(ℝ, ℝ) ((𝓡 3).prod 𝓘(ℝ, Quat)) F s (1 : ℝ) :=
      ⟨_, rfl⟩
    have hd := (hF.mdifferentiableAt (by simp) (x := s)).hasMFDerivAt
    have hD1 : D.1 = e₀ := by
      have h1 := (hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓘(ℝ, Quat)) (F s)).comp s hd
      have h2 := congrArg (fun T : ℝ →L[ℝ] R3 => T 1)
        (hasMFDerivAt_unique h1 ((hγd s).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => congrFun hF1 t)))
      rw [hD]
      exact h2.trans (one_smul ℝ e₀)
    have hh : HasDerivAt h D.2 s := by
      have h1 := ((hasMFDerivAt_val (F s).2).comp s
        ((hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓘(ℝ, Quat)) (F s)).comp s hd))
      have h2 : HasFDerivAt (𝕜 := ℝ) h
          (((ContinuousLinearMap.id ℝ Quat).comp ((ContinuousLinearMap.snd ℝ R3 Quat).comp
            (mfderiv 𝓘(ℝ, ℝ) ((𝓡 3).prod 𝓘(ℝ, Quat)) F s : ℝ →L[ℝ] R3 × Quat)))) s :=
        hasMFDerivAt_iff_hasFDerivAt.1 h1
      rw [hD]
      exact h2.hasDerivAt
    have h0 : prodForm 0 (coords (σ s))
        (dCoords (σ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 7) σ s (1 : ℝ))) = 0 := by
      have h1 := mfderiv_comp_apply s (model.symm.mdifferentiable (by simp) (σ s))
        (hσ.mdifferentiableAt (by simp)) (1 : ℝ)
      have h2 := ((hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓘(ℝ, Quat)) (coords (σ s))).comp s
        ((contMDiff_coords.comp hσ).mdifferentiableAt (by simp) (x := s)).hasMFDerivAt)
      have h3 : (Prod.snd ∘ coords ∘ σ : ℝ → Quatˣ) = fun _ => 1 := funext fun t =>
        congrArg Prod.snd (model.symm_apply_apply _)
      have h4 := congrArg (fun T : ℝ →L[ℝ] Quat => T 1)
        (hasMFDerivAt_unique h2 ((hasMFDerivAt_const (I' := 𝓘(ℝ, Quat)) (1 : Quatˣ) s).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => congrFun h3 t)))
      have h5 : (dCoords (σ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 7) σ s (1 : ℝ))).2 = 0 := by
        refine (congrArg Prod.snd h1.symm).trans ?_
        exact h4
      rw [prodForm_apply, h5]
      simp
    have h1 := mfderiv_comp_apply s (model.symm.mdifferentiable (by simp) (Φ (σ s)))
      ((Φ.contMDiff.comp hσ).mdifferentiableAt (by simp)) (1 : ℝ)
    have h1' := h1.trans (congrArg
      (mfderiv (𝓡 7) ((𝓡 3).prod 𝓘(ℝ, Quat)) model.symm (Φ (σ s)))
      (mfderiv_comp_apply s (Φ.mdifferentiable (by simp) (σ s))
        (hσ.mdifferentiableAt (by simp)) (1 : ℝ)))
    have h2 : prodForm (axis (Real.pi • qi) 0) (F s) D = 0 := by
      rw [hD]
      exact (congrArg (prodForm _ (F s)) h1').trans ((hΘ (σ s) _).trans h0)
    rw [prodForm_apply, ← mul_add] at h2
    have h3 : D.2 + axis (Real.pi • qi) 0 D.1 * ((F s).2 : Quat) = 0 := by
      have h4 := congrArg (((F s).2 : Quat) * ·) h2
      simpa using h4
    have h5 : axis (Real.pi • qi) 0 D.1 = Real.pi • qi := by
      rw [hD1, axis_apply]
      simp [e₀]
    rw [h5] at h3
    rw [eq_neg_of_add_eq_zero_left h3] at hh
    exact hh
  let k : ℝ → Quat := fun s => Real.cos (Real.pi * s) • h s + Real.sin (Real.pi * s) • (qi * h s)
  have hqq : qi * qi = -1 := by
    ext
    · rw [Quaternion.re_mul]; simp [qi]
    · rw [Quaternion.imI_mul]; simp [qi]
    · rw [Quaternion.imJ_mul]; simp [qi]
    · rw [Quaternion.imK_mul]; simp [qi]
  have hk : ∀ s, HasDerivAt k 0 s := by
    intro s
    have hl : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi s := by
      simpa using (hasDerivAt_id s).const_mul Real.pi
    have hd := ((hl.cos).smul (hode s)).add ((hl.sin).smul ((hode s).const_mul qi))
    refine hd.congr_deriv ?_
    simp only [smul_mul_assoc, mul_neg, mul_smul_comm, ← mul_assoc, hqq, neg_mul, one_mul,
      smul_neg, neg_neg, smul_smul]
    module
  have h10 : h 1 = h 0 := by
    have : F 1 = F 0 := by
      have : γ 1 = γ 0 := by
        show FlatTorus.proj ((1 : ℝ) • e₀) = FlatTorus.proj ((0 : ℝ) • e₀)
        rw [one_smul, zero_smul]
        simpa [e₀] using FlatTorus.proj_add_single_one (0 : R3) 0
      show coords (Φ (model (φ.symm (γ 1), 1))) = coords (Φ (model (φ.symm (γ 0), 1)))
      rw [this]
    show ((F 1).2 : Quat) = ((F 0).2 : Quat)
    rw [this]
  have h11 : k 1 = k 0 :=
    is_const_of_deriv_eq_zero (fun s => (hk s).differentiableAt) (fun s => (hk s).deriv) 1 0
  simp [k, h10] at h11
  have h12 : (2 : ℝ) • h 0 = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h11]
    exact neg_add_cancel _
  exact (F 0).2.ne_zero ((smul_eq_zero.1 h12).resolve_left two_ne_zero)

end Gauge.TorusQuaternion

end
