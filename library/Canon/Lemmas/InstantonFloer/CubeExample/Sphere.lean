/-
The forms of cone angle π of the example on the 3-sphere, a closed manifold.
-/
import Canon.Lemmas.InstantonFloer.CubeExample.Morse
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Manifold.ConeAnglePiMetric.Transport
import Canon.Manifold.Orientation.Sphere
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The example in the 3-sphere

The inverse stereographic projection carries the links and the surfaces of the example to the
closed manifold `S³`.  They stay in the ball of radius two, so the forms of the example are kept
in the ball of radius three and are blended with the round metric towards the pole.

## Main definitions and results

* `InstantonFloer.CubeExample.threeSphere`: the 3-sphere as an oriented manifold.
* `InstantonFloer.CubeExample.sphereVertexForm`, `sphereEdgeForm`: the two forms, of cone angle
  `π` along the images of the links and of the completed surfaces.
* `InstantonFloer.CubeExample.sphereEdgeForm_eq_cylinderForm`: where the form of a surface is a
  product.
-/

open Set Filter Topology Metric Bundle
open Manifold (inducedForm inducedForm_apply blendForm blendForm_apply dotForm dotForm_apply
  IsConeAnglePiMetric)
open Manifold.ConeTube (coneForm)
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace InstantonFloer.CubeExample

/-- Euclidean 3-space. -/
abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean 4-space, around the 3-sphere. -/
abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of Euclidean 4-space. -/
abbrev S₃ : Type := sphere (0 : E₄) 1

/-- The 3-sphere as an oriented 3-manifold. -/
abbrev threeSphere : Manifold.OrientedManifold.{0} (𝓡 3) where
  carrier := S₃
  orientation := Manifold.sphereOrientation 3

/-! ### The weight and the projection -/

/-- The weight: one on the ball of radius three, zero near the pole. -/
def poleCutoff (y : E₄) : ℝ := Real.smoothTransition (10 * (1 - y 3) - 1)

/-- The weight is smooth. -/
theorem contDiff_poleCutoff : ContDiff ℝ ∞ poleCutoff :=
  Real.smoothTransition.contDiff.comp <|
    (contDiff_const.mul (contDiff_const.sub (contDiff_euclidean.1 contDiff_id 3))).sub
      contDiff_const

/-- The weight vanishes near the pole. -/
theorem eventually_poleCutoff_eq_zero {y : E₄} (hy : y 3 = 1) :
    ∀ᶠ z in 𝓝 y, poleCutoff z = 0 := by
  have hc : Continuous fun z : E₄ => z 3 := (EuclideanSpace.proj (3 : Fin 4)).continuous
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds (show (19 / 20 : ℝ) < y 3 by
    rw [hy]; norm_num)] with z hz
  exact Real.smoothTransition.zero_of_nonpos (by linarith [show (19 / 20 : ℝ) < z 3 from hz])

/-- The weight is one on the ball of radius three. -/
theorem poleCutoff_stereoInv {x : E₃} (hx : ‖x‖ ≤ 3) :
    poleCutoff (Knot.stereoInv x : E₄) = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  rw [Knot.stereoInv_apply]
  simp only [Matrix.cons_val]
  rw [one_sub_div hpos.ne', le_sub_iff_add_le, ← mul_div_assoc, le_div_iff₀ hpos]
  nlinarith [norm_nonneg x]

/-- A point of the sphere where the weight is not zero comes from `ℝ³`. -/
theorem exists_stereoInv_eq {y : S₃} (hy : poleCutoff y ≠ 0) : ∃ x, Knot.stereoInv x = y :=
  ⟨_, Subtype.ext (Knot.stereoInv_stereoProj (by simp) fun h =>
    hy (eventually_poleCutoff_eq_zero h).self_of_nhds)⟩

/-- The differential of the inclusion of the sphere in `ℝ⁴`. -/
def sphereDiff (y : S₃) : E₃ →L[ℝ] E₄ := mfderiv (𝓡 3) 𝓘(ℝ, E₄) ((↑) : S₃ → E₄) y

/-- The differential of the inverse stereographic projection. -/
def stereoDiff (x : E₃) : E₃ →L[ℝ] E₃ := mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv x

/-- The differential of the inclusion is injective. -/
theorem sphereDiff_ne_zero (y : S₃) {v : E₃} (hv : v ≠ 0) : sphereDiff y v ≠ 0 := fun h => by
  have : Fact (Module.finrank ℝ E₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact hv (injective_mvfderiv_subtypeVal_sphere y (h.trans (map_zero (sphereDiff y)).symm))

/-- The differential of the inverse projection is bijective. -/
theorem bijective_stereoDiff (x : E₃) : Function.Bijective (stereoDiff x) := by
  have h : Function.Injective (stereoDiff x : E₃ →ₗ[ℝ] E₃) := Knot.mfderiv_stereoInv_injective x
  exact ⟨h, LinearMap.injective_iff_surjective.1 h⟩

/-- The stereographic projection undoes the differential of its inverse. -/
theorem fderiv_stereoProj_stereoDiff (x a : E₃) :
    fderiv ℝ Knot.stereoProj (Knot.stereoInv x : E₄)
      (sphereDiff (Knot.stereoInv x) (stereoDiff x a)) = a := by
  have : Fact (Module.finrank ℝ E₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hg : DifferentiableAt ℝ (fun x : E₃ => (Knot.stereoInv x : E₄)) x :=
    Knot.contDiff_coe_stereoInv.differentiable (by simp) x
  have e : fderiv ℝ (fun x : E₃ => (Knot.stereoInv x : E₄)) x a =
      sphereDiff (Knot.stereoInv x) (stereoDiff x a) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp_apply x ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp))
      (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp)) a
  have h : (fderiv ℝ Knot.stereoProj (Knot.stereoInv x : E₄)).comp
      (fderiv ℝ (fun x : E₃ => (Knot.stereoInv x : E₄)) x) = ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp x
      (Knot.differentiableAt_stereoProj (Knot.stereoInv_apply_three_ne_one x)) hg,
      show Knot.stereoProj ∘ (fun x : E₃ => (Knot.stereoInv x : E₄)) = id from
        funext Knot.stereoProj_stereoInv, fderiv_id]
  rw [← e]
  exact DFunLike.congr_fun h a

/-- The stereographic projection and its differential are smooth off the pole. -/
theorem contDiffAt_fderiv_stereoProj {y : E₄} (hy : y 3 ≠ 1) :
    ContDiffAt ℝ ∞ Knot.stereoProj y ∧ ContDiffAt ℝ ∞ (fderiv ℝ Knot.stereoProj) y := by
  have h := Knot.contDiffOn_stereoProj.contDiffAt
    ((isOpen_ne_fun (EuclideanSpace.proj (3 : Fin 4)).continuous continuous_const).mem_nhds hy)
  exact ⟨h, h.fderiv_right (by simp)⟩

/-! ### The metrics of the vertices -/

/-- The metric of a vertex on `ℝ⁴`: that of the example, blended with the Euclidean one. -/
def vertexBlend (j : ZMod 3) : E₄ → E₄ →L[ℝ] E₄ →L[ℝ] ℝ :=
  blendForm poleCutoff Knot.stereoProj (fderiv ℝ Knot.stereoProj)
    (coneForm (exampleSet j) exampleRadius) (dotForm E₄)

/-- The metric of a vertex on the 3-sphere. -/
def sphereVertexForm (j : ZMod 3) : ∀ y : S₃,
    TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y →L[ℝ] ℝ :=
  inducedForm (𝓡 3) ((↑) : S₃ → E₄) (vertexBlend j)

/-- The value of the metric of a vertex. -/
theorem sphereVertexForm_apply (j : ZMod 3) (y : S₃) (v w : E₃) :
    sphereVertexForm j y v w = vertexBlend j y (sphereDiff y v) (sphereDiff y w) := rfl

/-- The metric of a vertex has cone angle `π` along its link in the 3-sphere. -/
theorem isConeAnglePiMetric_sphereVertexForm (j : ZMod 3) :
    IsConeAnglePiMetric 1 (𝓡 3) (Knot.stereoInv '' exampleSet j) (sphereVertexForm j) := by
  have : Fact (Module.finrank ℝ E₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hg := isConeAnglePiMetric_vertexForm j
  have hoff : ∀ x ∉ exampleSet j, x ∈ (𝓡 3).interior E₃ \ exampleSet j := fun x hx =>
    ⟨by rw [ModelWithCorners.interior_eq_univ]; trivial, hx⟩
  have hsymm : ∀ x ∉ exampleSet j, ∀ a b : E₃, coneForm (exampleSet j) exampleRadius x a b =
      coneForm (exampleSet j) exampleRadius x b a := fun x hx => hg.symm x (hoff x hx)
  have hpos : ∀ x ∉ exampleSet j, ∀ a : E₃, a ≠ 0 →
      0 < coneForm (exampleSet j) exampleRadius x a a := fun x hx => hg.pos x (hoff x hx)
  have hsymm' : ∀ y ∉ Knot.stereoInv '' exampleSet j, ∀ v w : E₃,
      vertexBlend j (y : E₄) (sphereDiff y v) (sphereDiff y w) =
        vertexBlend j (y : E₄) (sphereDiff y w) (sphereDiff y v) := fun y hy v w => by
    refine Manifold.blendForm_symm (fun h0 => ?_) (by
      rw [dotForm_apply, dotForm_apply, real_inner_comm])
    obtain ⟨x, rfl⟩ := exists_stereoInv_eq h0
    rw [Knot.stereoProj_stereoInv]
    exact hsymm x (fun hx => hy ⟨x, hx, rfl⟩) _ _
  have hpos' : ∀ y ∉ Knot.stereoInv '' exampleSet j, ∀ v : E₃, v ≠ 0 →
      0 < vertexBlend j (y : E₄) (sphereDiff y v) (sphereDiff y v) := fun y hy v hv => by
    refine Manifold.blendForm_pos (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
      (fun h0 => ?_) (by
        rw [dotForm_apply]
        exact real_inner_self_pos.2 (sphereDiff_ne_zero y hv))
    obtain ⟨x, rfl⟩ := exists_stereoInv_eq h0
    obtain ⟨a, rfl⟩ := (bijective_stereoDiff x).2 v
    rw [Knot.stereoProj_stereoInv, fderiv_stereoProj_stereoDiff]
    exact hpos x (fun hx => hy ⟨x, hx, rfl⟩) a fun h => hv (by rw [h, map_zero])
  have hpull : ∀ x : E₃, ‖x‖ < 3 → ∀ a b : E₃,
      vertexBlend j (Knot.stereoInv x : E₄) (sphereDiff (Knot.stereoInv x) (stereoDiff x a))
        (sphereDiff (Knot.stereoInv x) (stereoDiff x b)) =
        coneForm (exampleSet j) exampleRadius x a b := fun x hx a b => by
    rw [vertexBlend, blendForm_apply, poleCutoff_stereoInv hx.le, Knot.stereoProj_stereoInv,
      fderiv_stereoProj_stereoDiff, fderiv_stereoProj_stereoDiff]
    ring
  refine hg.of_isOpenEmbedding Knot.contMDiff_stereoInv Knot.isOpenEmbedding_stereoInv
    bijective_stereoDiff (fun y hy => ?_) hsymm' hpos'
    (O := {x : E₃ | ‖x‖ < 3}) (isOpen_lt continuous_norm continuous_const)
    (fun x hx => show ‖x‖ < 3 by linarith [norm_le_two_of_mem_exampleSet hx]) hpull
  refine Manifold.contMDiffAt_inducedForm (contMDiff_coe_sphere y) ?_
  by_cases h3 : (y : E₄) 3 = 1
  · exact Manifold.contDiffAt_blendForm_of_eventually_eq_zero (eventually_poleCutoff_eq_zero h3)
  obtain ⟨hP, hD⟩ := contDiffAt_fderiv_stereoProj h3
  refine Manifold.contDiffAt_blendForm contDiff_poleCutoff.contDiffAt hP hD ?_
  exact (Manifold.ConeTube.contDiffOn_coneForm finrank_euclideanSpace_fin
    (isRegularZeroSet_exampleSet j) (isClosed_exampleSet j)
    (hasTube_exampleRadius j).1).contDiffAt
    ((isClosed_exampleSet j).isOpen_compl.mem_nhds fun hm =>
      hy ⟨_, hm, Subtype.ext (Knot.stereoInv_stereoProj (by simp) h3)⟩)

/-! ### The metrics of the edges -/

/-- The map `(t, y) ↦ (t, y)` of the cylinder into `ℝ × ℝ⁴`. -/
def cylinderInclusion (z : ℝ × S₃) : ℝ × E₄ := (z.1, (z.2 : E₄))

/-- The inclusion of the cylinder is smooth. -/
theorem contMDiff_cylinderInclusion :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × E₄) ∞ cylinderInclusion := by
  have : Fact (Module.finrank ℝ E₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd)

/-- The differential of the inclusion of the cylinder. -/
theorem mfderiv_cylinderInclusion (z : ℝ × S₃) (v : ℝ × E₃) :
    (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × E₄) cylinderInclusion z v : ℝ × E₄) =
      (v.1, sphereDiff z.2 v.2) := by
  have : Fact (Module.finrank ℝ E₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hc : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E₄) ((↑) : S₃ → E₄) z.2 :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp)
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  show mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E₄))
    (Prod.map id ((↑) : S₃ → E₄)) z v = _
  rw [mfderiv_prodMap mdifferentiableAt_id hc, mfderiv_id]
  rfl

/-- The differential of the projection of the cylinder, in `ℝ × ℝ⁴`. -/
def cylinderProjDiff (y : ℝ × E₄) : ℝ × E₄ →L[ℝ] ℝ × E₃ :=
  (ContinuousLinearMap.inl ℝ ℝ E₃).comp (ContinuousLinearMap.fst ℝ ℝ E₄) +
    (ContinuousLinearMap.inr ℝ ℝ E₃).comp
      ((fderiv ℝ Knot.stereoProj y.2).comp (ContinuousLinearMap.snd ℝ ℝ E₄))

/-- The differential of the projection on a vector. -/
theorem cylinderProjDiff_apply (y v : ℝ × E₄) :
    cylinderProjDiff y v = (v.1, fderiv ℝ Knot.stereoProj y.2 v.2) := by
  simp [cylinderProjDiff]

/-- The Euclidean form of `ℝ × ℝ⁴`. -/
def cylinderDot : ℝ × E₄ →L[ℝ] ℝ × E₄ →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ E₄)
      (ContinuousLinearMap.fst ℝ ℝ E₄) +
    (dotForm E₄).bilinearComp (ContinuousLinearMap.snd ℝ ℝ E₄) (ContinuousLinearMap.snd ℝ ℝ E₄)

/-- The Euclidean form on two vectors. -/
theorem cylinderDot_apply (v w : ℝ × E₄) :
    cylinderDot v w = v.1 * w.1 + ⟪v.2, w.2⟫_ℝ := rfl

/-- The form `G` of the cylinder `ℝ × ℝ³` on `ℝ × ℝ⁴`, blended with the Euclidean one. -/
def cylinderBlend (G : ℝ × E₃ → ℝ × E₃ →L[ℝ] ℝ × E₃ →L[ℝ] ℝ) :
    ℝ × E₄ → ℝ × E₄ →L[ℝ] ℝ × E₄ →L[ℝ] ℝ :=
  blendForm (fun y => poleCutoff y.2) (fun y => (y.1, Knot.stereoProj y.2)) cylinderProjDiff G
    cylinderDot

/-- The form `G` of the cylinder `ℝ × ℝ³` as a form on `ℝ × S₃`. -/
def sphereCylinderForm (G : ℝ × E₃ → ℝ × E₃ →L[ℝ] ℝ × E₃ →L[ℝ] ℝ) :
    ∀ z : ℝ × S₃, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) z →L[ℝ]
      TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) z →L[ℝ] ℝ :=
  inducedForm (𝓘(ℝ, ℝ).prod (𝓡 3)) cylinderInclusion (cylinderBlend G)

/-- The metric of an edge on `ℝ × S₃`. -/
def sphereEdgeForm (j : ZMod 3) : ∀ z : ℝ × S₃, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) z →L[ℝ]
    TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) z →L[ℝ] ℝ :=
  sphereCylinderForm (toCylinderForm (coneForm (exampleTube j) exampleRadius))

/-- The value of a form on `ℝ × S₃`. -/
theorem sphereCylinderForm_apply (G : ℝ × E₃ → ℝ × E₃ →L[ℝ] ℝ × E₃ →L[ℝ] ℝ) (z : ℝ × S₃)
    (v w : ℝ × E₃) : sphereCylinderForm G z v w =
      cylinderBlend G (z.1, (z.2 : E₄)) (v.1, sphereDiff z.2 v.2) (w.1, sphereDiff z.2 w.2) :=
  congrArg₂ (fun a b : ℝ × E₄ => cylinderBlend G (z.1, (z.2 : E₄)) a b)
    (mfderiv_cylinderInclusion z v) (mfderiv_cylinderInclusion z w)

/-- Where the weight vanishes or the form is the cylinder of a vertex, the form on `ℝ × S₃` is the
cylinder of that vertex. -/
theorem sphereCylinderForm_eq_cylinderForm (G : ℝ × E₃ → ℝ × E₃ →L[ℝ] ℝ × E₃ →L[ℝ] ℝ)
    (k : ZMod 3) (z : ℝ × S₃)
    (h : poleCutoff z.2 = 0 ∨ ∀ v w : ℝ × E₃, G (z.1, Knot.stereoProj z.2) v w =
      v.1 * w.1 + coneForm (exampleSet k) exampleRadius (Knot.stereoProj z.2) v.2 w.2) :
    sphereCylinderForm G z = cylinderForm (M := threeSphere) (sphereVertexForm k) z := by
  have key : ∀ v w : ℝ × E₃,
      cylinderBlend G (z.1, (z.2 : E₄)) (v.1, sphereDiff z.2 v.2) (w.1, sphereDiff z.2 w.2) =
        v.1 * w.1 + vertexBlend k (z.2 : E₄) (sphereDiff z.2 v.2) (sphereDiff z.2 w.2) := by
    intro v w
    rw [cylinderBlend, vertexBlend, blendForm_apply, blendForm_apply, cylinderProjDiff_apply,
      cylinderProjDiff_apply, cylinderDot_apply, dotForm_apply]
    rcases h with h | h
    · rw [h]
      ring
    · rw [h]
      ring
  exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
    (sphereCylinderForm_apply G z v w).trans (key v w)

/-- Where the weight vanishes or the metric of the example is the cylinder of a vertex, the metric
on `ℝ × S₃` is the cylinder of that vertex. -/
theorem sphereEdgeForm_eq_cylinderForm (j k : ZMod 3) (z : ℝ × S₃)
    (h : poleCutoff z.2 = 0 ∨ ∀ v w : ℝ × E₃,
      toCylinderForm (coneForm (exampleTube j) exampleRadius) (z.1, Knot.stereoProj z.2) v w =
        v.1 * w.1 + coneForm (exampleSet k) exampleRadius (Knot.stereoProj z.2) v.2 w.2) :
    sphereEdgeForm j z = cylinderForm (M := threeSphere) (sphereVertexForm k) z :=
  sphereCylinderForm_eq_cylinderForm _ k z h

/-- The differential of `(t, x) ↦ (t, stereoInv x)`. -/
theorem mfderiv_cylinderStereo (x v : ℝ × E₃) :
    (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (Prod.map id Knot.stereoInv) x v : ℝ × E₃) =
      (v.1, stereoDiff x.2 v.2) := by
  rw [mfderiv_prodMap mdifferentiableAt_id (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp)),
    mfderiv_id]
  rfl

/-- The differential of `(t, x) ↦ (t, stereoInv x)` is bijective. -/
theorem bijective_mfderiv_cylinderStereo (x : ℝ × E₃) : Function.Bijective
    (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (Prod.map id Knot.stereoInv) x) := by
  have e : ⇑(mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (Prod.map id Knot.stereoInv) x) = Prod.map id (stereoDiff x.2) :=
    funext fun v => mfderiv_cylinderStereo x v
  rw [e]
  exact Function.bijective_id.prodMap (bijective_stereoDiff x.2)

/-- In the ball of radius three the form on `ℝ × S₃` pulls back to the given one. -/
theorem sphereCylinderForm_pullback (G : ℝ × E₃ → ℝ × E₃ →L[ℝ] ℝ × E₃ →L[ℝ] ℝ) {x : ℝ × E₃}
    (hx : ‖x.2‖ ≤ 3) (a b : ℝ × E₃) :
    sphereCylinderForm G (Prod.map id Knot.stereoInv x)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (Prod.map id Knot.stereoInv) x a)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (Prod.map id Knot.stereoInv) x b) =
        G x a b := by
  refine (sphereCylinderForm_apply G _ _ _).trans ?_
  refine (congrArg₂ (fun a b : ℝ × E₃ => cylinderBlend G (x.1, (Knot.stereoInv x.2 : E₄))
    (a.1, sphereDiff (Knot.stereoInv x.2) a.2) (b.1, sphereDiff (Knot.stereoInv x.2) b.2))
    (mfderiv_cylinderStereo x a) (mfderiv_cylinderStereo x b)).trans ?_
  rw [cylinderBlend, blendForm_apply, cylinderProjDiff_apply, cylinderProjDiff_apply]
  simp only [poleCutoff_stereoInv hx, Knot.stereoProj_stereoInv, fderiv_stereoProj_stereoDiff,
    one_mul, sub_self, zero_mul, add_zero]

/-- A metric of cone angle `π` along a surface in `ℝ × ℝ³` that stays in the ball of radius two
gives one on `ℝ × S₃`. -/
theorem isConeAnglePiMetric_sphereCylinderForm {S : Set (ℝ × E₃)}
    {G : ℝ × E₃ → ℝ × E₃ →L[ℝ] ℝ × E₃ →L[ℝ] ℝ}
    (hg : IsConeAnglePiMetric 2 (𝓘(ℝ, ℝ).prod (𝓡 3)) S G) (hG : ContDiffOn ℝ ∞ G Sᶜ)
    (hS : IsClosed S) (h2 : ∀ x ∈ S, ‖x.2‖ ≤ 2) :
    IsConeAnglePiMetric 2 (𝓘(ℝ, ℝ).prod (𝓡 3)) (Prod.map id Knot.stereoInv '' S)
      (sphereCylinderForm G) := by
  have : Fact (Module.finrank ℝ E₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hoff : ∀ x ∉ S, x ∈ (𝓘(ℝ, ℝ).prod (𝓡 3)).interior (ℝ × E₃) \ S := fun x hx =>
    ⟨by rw [ModelWithCorners.interior_eq_univ]; trivial, hx⟩
  have hsymm : ∀ x ∉ S, ∀ a b : ℝ × E₃, G x a b = G x b a := fun x hx => hg.symm x (hoff x hx)
  have hpos : ∀ x ∉ S, ∀ a : ℝ × E₃, a ≠ 0 → 0 < G x a a := fun x hx => hg.pos x (hoff x hx)
  have hsymm' : ∀ z ∉ Prod.map id Knot.stereoInv '' S, ∀ v w : ℝ × E₃,
      cylinderBlend G (z.1, (z.2 : E₄)) (v.1, sphereDiff z.2 v.2) (w.1, sphereDiff z.2 w.2) =
        cylinderBlend G (z.1, (z.2 : E₄)) (w.1, sphereDiff z.2 w.2)
          (v.1, sphereDiff z.2 v.2) := by
    rintro ⟨t, y⟩ hz v w
    refine Manifold.blendForm_symm (fun h0 => ?_) (by
      rw [cylinderDot_apply, cylinderDot_apply, real_inner_comm, mul_comm])
    obtain ⟨x, rfl⟩ := exists_stereoInv_eq h0
    simp only [Knot.stereoProj_stereoInv]
    exact hsymm _ (fun hm => hz ⟨(t, x), hm, rfl⟩) _ _
  have hpos' : ∀ z ∉ Prod.map id Knot.stereoInv '' S, ∀ v : ℝ × E₃, v ≠ 0 →
      0 < cylinderBlend G (z.1, (z.2 : E₄)) (v.1, sphereDiff z.2 v.2)
        (v.1, sphereDiff z.2 v.2) := by
    rintro ⟨t, y⟩ hz ⟨r, v⟩ hv
    refine Manifold.blendForm_pos (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
      (fun h0 => ?_) ?_
    · obtain ⟨x, rfl⟩ := exists_stereoInv_eq h0
      obtain ⟨a, rfl⟩ := (bijective_stereoDiff x).2 v
      simp only [Knot.stereoProj_stereoInv, cylinderProjDiff_apply, fderiv_stereoProj_stereoDiff]
      refine hpos _ (fun hm => hz ⟨(t, x), hm, rfl⟩) (r, a) fun h => hv ?_
      rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2, map_zero]
      rfl
    · rw [cylinderDot_apply]
      rcases eq_or_ne v 0 with rfl | h2
      · exact add_pos_of_pos_of_nonneg (mul_self_pos.2 fun h : r = 0 => hv (by rw [h]; rfl))
          real_inner_self_nonneg
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _)
          (real_inner_self_pos.2 (sphereDiff_ne_zero y h2))
  refine hg.of_isOpenEmbedding
    (contMDiff_fst.prodMk (Knot.contMDiff_stereoInv.comp contMDiff_snd))
    (Topology.IsOpenEmbedding.id.prodMap Knot.isOpenEmbedding_stereoInv)
    bijective_mfderiv_cylinderStereo (fun z hz => ?_)
    (fun z hz v w => ((sphereCylinderForm_apply G z v w).trans (hsymm' z hz v w)).trans
      (sphereCylinderForm_apply G z w v).symm)
    (fun z hz v hv => lt_of_lt_of_eq (hpos' z hz v hv) (sphereCylinderForm_apply G z v v).symm)
    (O := {x : ℝ × E₃ | ‖x.2‖ < 3}) (isOpen_lt continuous_snd.norm continuous_const)
    (fun x hx => show ‖x.2‖ < 3 by linarith [h2 x hx])
    fun x (hx : ‖x.2‖ < 3) a b => sphereCylinderForm_pullback G hx.le a b
  refine Manifold.contMDiffAt_inducedForm (contMDiff_cylinderInclusion z) ?_
  by_cases h3 : (z.2 : E₄) 3 = 1
  · exact Manifold.contDiffAt_blendForm_of_eventually_eq_zero
      ((continuous_snd.tendsto _).eventually (eventually_poleCutoff_eq_zero h3))
  obtain ⟨hP, hD⟩ := contDiffAt_fderiv_stereoProj h3
  have hP' : ContDiffAt ℝ ∞ (Knot.stereoProj ∘ Prod.snd) (cylinderInclusion z) :=
    ContDiffAt.comp (f := Prod.snd) (cylinderInclusion z) hP contDiffAt_snd
  refine Manifold.contDiffAt_blendForm
    (contDiff_poleCutoff.contDiffAt.comp (cylinderInclusion z) contDiffAt_snd)
    (show ContDiffAt ℝ ∞ (fun y : ℝ × E₄ => (y.1, Knot.stereoProj y.2)) (cylinderInclusion z) from
      contDiffAt_fst.prodMk hP')
    ((contDiffAt_const).add (contDiffAt_const.clm_comp ((ContDiffAt.comp (f := Prod.snd)
      (cylinderInclusion z) hD contDiffAt_snd).clm_comp contDiffAt_const))) ?_
  exact hG.contDiffAt (hS.isOpen_compl.mem_nhds fun hm => hz ⟨_, hm, Prod.ext rfl
    (Subtype.ext (Knot.stereoInv_stereoProj (mem_sphere_zero_iff_norm.1 z.2.2) h3))⟩)

/-- The surface of an edge stays in the ball of radius two. -/
theorem norm_le_two_of_mem_exampleSurface {j : ZMod 3} {x : ℝ × E₃} (hx : x ∈ exampleSurface j) :
    ‖x.2‖ ≤ 2 := by
  rcases hx with hx | hx
  · linarith [hx.1]
  · exact norm_le_two_of_mem_exampleSet (j := j) (Or.inr hx.2)

/-- The metric of an edge has cone angle `π` along the completed surface in `ℝ × S₃`. -/
theorem isConeAnglePiMetric_sphereEdgeForm (j : ZMod 3) :
    IsConeAnglePiMetric 2 (𝓘(ℝ, ℝ).prod (𝓡 3)) (Prod.map id Knot.stereoInv '' exampleSurface j)
      (sphereEdgeForm j) :=
  isConeAnglePiMetric_sphereCylinderForm (isConeAnglePiMetric_edgeForm j) (contDiffOn_edgeForm j)
    (isClosed_exampleSurface j) fun _ => norm_le_two_of_mem_exampleSurface

/-! ### Links and completed surfaces -/

/-- The image in `ℝ × S₃` of a completed surface. -/
theorem image_cylindricalCompletion (S : Set (ℝ × E₃)) (K L : Set E₃) :
    Prod.map id Knot.stereoInv '' cylindricalCompletion S K L =
      cylindricalCompletion (Prod.map id Knot.stereoInv '' S) (Knot.stereoInv '' K)
        (Knot.stereoInv '' L) := by
  simp only [cylindricalCompletion, image_union, prodMap_image_prod, image_id]

/-- Links of `ℝ³` with the carriers of the example have in `S₃` their images as carriers. -/
theorem carrier_toSphere_of_eq {n : (Fin 1 → ZMod 3) → ℕ}
    {K : ∀ w, Knot.Link (𝓡 3) E₃ (n w)} (hK : ∀ w, (K w).carrier = exampleSet (w 0))
    (w : Fin 1 → ZMod 3) : (K w).toSphere.carrier = Knot.stereoInv '' exampleSet (w 0) := by
  rw [← hK]
  exact Knot.Link.carrier_eq_image_of_apply_eq fun _ _ => rfl

end InstantonFloer.CubeExample
