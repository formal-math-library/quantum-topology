/-
Complex conjugation of the closed four-manifold of a triangle of surgeries, cut along a level.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Sides
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.OrbitSpace
import Canon.Lemmas.FurtherProofs.Orbifold.Remodel
import Canon.Lemmas.FurtherProofs.SkeinTriangle.SymmetricLevel

/-!
# Complex conjugation of the four-manifold of a triangle

Let a 3-manifold have an involution which turns the core of a tube.  Together with complex
conjugation of the projective plane it is an involution of the closed four-manifold of the triangle
of surgeries, which keeps the levels.

## Main definitions

* `FurtherProofs.SkeinTriangle.circuitInvolution`: the involution.
* `FurtherProofs.SkeinTriangle.CutCircuit`: the closed four-manifold less one level.
* `FurtherProofs.SkeinTriangle.cutInvolution`: its involution.

## Main results

* `FurtherProofs.SkeinTriangle.preserves_circuitInvolution`: the orientation.
* `FurtherProofs.SkeinTriangle.isConjugation_cutInvolution`: the two sides.
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Set Manifold Kirby
open Kirby.ProjectivePlane (chartFun chartInv chartFun_chartInv chartInv_chartFun)
open FurtherProofs.InstantonKnot FurtherProofs.InstantonKnot.Circuit
open FurtherProofs.Orbifold (ModelChange Remodel SmoothInvolution)

noncomputable section

namespace FurtherProofs.SkeinTriangle

/-- The points which are not real are dense in the plane. -/
theorem dense_conjugate_ne : Dense {p : ProjectivePlane | conjugate p ≠ p} := fun p => by
  obtain ⟨k, hk⟩ := Kirby.ProjectivePlane.exists_mem_affine p
  set x := chartFun k p with hx
  let v : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 1
  let γ (t : ℝ) := chartInv k (x + t • v)
  have hγ : Continuous γ :=
    (Kirby.ProjectivePlane.contMDiff_chartInv k).continuous.comp (by fun_prop)
  have h0 : γ 0 = p := by
    simp only [γ, zero_smul, add_zero, hx]
    exact chartInv_chartFun hk
  rw [← h0]
  refine map_mem_closure hγ (dense_compl_singleton (-x 1) 0) fun t ht h => ht ?_
  have h1 := congrArg (chartFun k) ((conjugate_chartInv _ _).symm.trans h)
  rw [chartFun_chartInv, chartFun_chartInv] at h1
  have h2 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 1) h1
  simp [imagTurn, v] at h2
  rw [mem_singleton_iff]
  linarith

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]
  {σ : Circle × ℂ → Y} (hσ : IsTube σ) {ι : SmoothInvolution (𝓡 3) Y}
  (hι : ∀ z w, ι.toFun (σ (z, w)) = σ (z⁻¹, conj w))

include hι in
private theorem involution_mem_exterior {y : Y} (hy : y ∈ hσ.exterior) :
    ι.toFun y ∈ hσ.exterior := by
  rintro ⟨a, ha⟩
  refine hy ⟨a⁻¹, ?_⟩
  rw [← ι.involutive y]
  refine Eq.trans ?_ (congrArg ι.toFun ha)
  simp [hι]

/-- Complex conjugation of the plane less the torus. -/
private def planeTwist (p : planePart) : planePart :=
  ⟨conjugate p, (imbalance_conjugate p).trans_ne p.2⟩

/-- The involution of the exterior of the tube. -/
private def exteriorTwist (x : Circle × hσ.exterior) : Circle × hσ.exterior :=
  (x.1, ⟨ι.toFun x.2, involution_mem_exterior hσ hι x.2.2⟩)

private theorem contMDiff_planeTwist : ContMDiff (𝓡 4) (𝓡 4) ∞ planeTwist := by
  let e : ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane :=
    ⟨⟨conjugate, conjugate, conjugate_conjugate, conjugate_conjugate⟩, contMDiff_conjugate,
      contMDiff_conjugate⟩
  exact (isLocalDiffeomorph_codRestrict_opens (fun p : planePart =>
    (isLocalDiffeomorph_subtype_val planePart p).comp _ _ (e.isLocalDiffeomorph _)) planePart
      fun p => (planeTwist p).2).contMDiff

private theorem contMDiff_exteriorTwist :
    ContMDiff ((𝓡 1).prod (𝓡 3)) ((𝓡 1).prod (𝓡 3)) ∞ (exteriorTwist hσ hι) := by
  let e : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y :=
    ⟨⟨ι.toFun, ι.toFun, ι.involutive, ι.involutive⟩, ι.contMDiff, ι.contMDiff⟩
  exact contMDiff_id.prodMap (isLocalDiffeomorph_codRestrict_opens (fun y : hσ.exterior =>
    (isLocalDiffeomorph_subtype_val hσ.exterior y).comp _ _ (e.isLocalDiffeomorph _)) hσ.exterior
      fun y => involution_mem_exterior hσ hι y.2).contMDiff

variable [IsManifold (𝓡 3) ∞ Y]

private theorem plane_planeTwist (p : planePart) (hp : p ∈ (gluing hσ).U) :
    plane hσ (planeTwist p) =
      outer hσ (exteriorTwist hσ hι ((toOuter hσ).symm ((gluing hσ).σ p))) := by
  obtain ⟨hU, -, h1, -⟩ := gluing_spec hσ
  obtain ⟨q, rfl⟩ := hU.le hp
  have h2 : tube 0 (conjugate (toPlane q)) = (q.1.2.1⁻¹, conj q.1.2.2) := by
    rw [tube_conjugate, tube_toPlane]
  refine (plane_eq_outer_iff hσ).2 ⟨?_, ?_, ?_⟩
  · show (tube 0 (conjugate (toPlane q))).2 ≠ 0
    rw [h2]
    exact (map_ne_zero _).2 q.2
  · rw [h1]
    exact (angle_conjugate _).trans (angle_toPlane q)
  · rw [h1]
    show σ (tube 0 (conjugate (toPlane q))) = ι.toFun (σ q.1.2)
    rw [h2]
    exact (hι _ _).symm

/-- **Complex conjugation** of the closed four-manifold. -/
private def twist : Circuit hσ → Circuit hσ :=
  (gluing hσ).desc (fun p => plane hσ (planeTwist p))
    fun y => outer hσ (exteriorTwist hσ hι ((toOuter hσ).symm y))

private theorem twist_plane (p : planePart) :
    twist hσ hι (plane hσ p) = plane hσ (planeTwist p) := rfl

private theorem twist_outer (x : Circle × hσ.exterior) :
    twist hσ hι (outer hσ x) = outer hσ (exteriorTwist hσ hι x) :=
  ((gluing hσ).desc_inr (plane_planeTwist hσ hι) _).trans (by rw [(toOuter hσ).symm_apply_apply])

/-- **Complex conjugation** of the closed four-manifold of a triangle of surgeries. -/
def circuitInvolution : SmoothInvolution (𝓡 4) (Circuit hσ) where
  toFun := twist hσ hι
  contMDiff := OpenGluing.contMDiff_desc (gluing_spec hσ).2.2.2 (plane_planeTwist hσ hι)
    ((isLocalDiffeomorph_plane hσ).contMDiff.comp contMDiff_planeTwist)
    ((isLocalDiffeomorph_outer hσ).contMDiff.comp
      ((contMDiff_exteriorTwist hσ hι).comp (toOuter hσ).symm.contMDiff))
  involutive x := by
    obtain ⟨p, rfl⟩ | ⟨y, rfl⟩ := exists_plane_or_outer hσ x
    · rw [twist_plane, twist_plane]
      exact congrArg _ (Subtype.ext (conjugate_conjugate p))
    · rw [twist_outer, twist_outer]
      exact congrArg _ (Prod.ext rfl (Subtype.ext (ι.involutive _)))
  dense x := by
    obtain ⟨p, rfl⟩ | ⟨⟨z, y⟩, rfl⟩ := exists_plane_or_outer hσ x
    · refine map_mem_closure (isLocalDiffeomorph_plane hσ).contMDiff.continuous
        (dense_conjugate_ne.preimage planePart.isOpen.isOpenMap_subtype_val p) fun q hq h => hq ?_
      exact congrArg Subtype.val (injective_plane hσ ((twist_plane hσ hι q).symm.trans h))
    · refine map_mem_closure (f := fun y => outer hσ (z, y))
        ((isLocalDiffeomorph_outer hσ).contMDiff.continuous.comp (Continuous.prodMk_right z))
        (ι.dense.preimage hσ.exterior.isOpen.isOpenMap_subtype_val y) fun y' hy' h => hy' ?_
      exact congrArg (fun x : Circle × hσ.exterior => (x.2 : Y))
        (injective_outer hσ ((twist_outer hσ hι _).symm.trans h))

/-- The levels are kept. -/
theorem height_circuitInvolution (x : Circuit hσ) :
    height hσ ((circuitInvolution hσ hι).toFun x) = height hσ x := by
  obtain ⟨p, rfl⟩ | ⟨y, rfl⟩ := exists_plane_or_outer hσ x
  · exact angle_conjugate p
  · show height hσ (twist hσ hι (outer hσ y)) = _
    rw [twist_outer, height_outer, height_outer]
    rfl

variable {o : Manifold.Orientation (𝓡 3) Y} (ho : o.Preserves o ι.toFun)

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
private theorem preserves_planeTwist (o : Manifold.Orientation (𝓡 4) ProjectivePlane) :
    (o.restrictOpens planePart).Preserves (o.restrictOpens planePart) planeTwist := fun p => by
  let e : ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane :=
    ⟨⟨conjugate, conjugate, conjugate_conjugate, conjugate_conjugate⟩, contMDiff_conjugate,
      contMDiff_conjugate⟩
  have h1 (q : planePart) : MDifferentiableAt (𝓡 4) (𝓡 4) (Subtype.val : planePart → _) q :=
    contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
  have h2 := Orientation.PreservesAt.comp (preserves_diffeomorph o e p)
    (o.restrictOpens_preserves planePart p) (e.contMDiff.mdifferentiableAt (by simp)) (h1 p)
  exact (o.restrictOpens_preserves planePart _).of_comp_left (f := planeTwist) h2 (h1 _)
    (contMDiff_planeTwist.mdifferentiableAt (by simp))

include ho in
private theorem preserves_exteriorTwist :
    (Surface.circleOrientation.prod (o.restrictOpens hσ.exterior)).Preserves
      (Surface.circleOrientation.prod (o.restrictOpens hσ.exterior)) (exteriorTwist hσ hι) :=
  fun y => by
  have h1 (y : hσ.exterior) : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : hσ.exterior → _) y :=
    contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
  have h3 (y : Circle × hσ.exterior) : MDifferentiableAt ((𝓡 1).prod (𝓡 3)) ((𝓡 1).prod (𝓡 3))
      (Prod.map id Subtype.val : Circle × hσ.exterior → Circle × Y) y :=
    mdifferentiableAt_id.prodMap' (h1 y.2)
  have h4 (y : Circle × hσ.exterior) := Orientation.PreservesAt.prodMap (p := y)
    (Surface.circleOrientation.preservesAt_id _) (o.restrictOpens_preserves hσ.exterior _)
      mdifferentiableAt_id (h1 y.2)
  have h2 := Orientation.PreservesAt.comp (Orientation.PreservesAt.prodMap
    (Surface.circleOrientation.preservesAt_id _) (ho y.2) mdifferentiableAt_id
      (ι.contMDiff.mdifferentiableAt (by simp))) (h4 y)
        (mdifferentiableAt_id.prodMap' (ι.contMDiff.mdifferentiableAt (by simp))) (h3 y)
  exact (h4 _).of_comp_left (f := exteriorTwist hσ hι) h2 (h3 _)
    ((contMDiff_exteriorTwist hσ hι).mdifferentiableAt (by simp))

/-- **Complex conjugation keeps the orientation** if the involution of the 3-manifold does so. -/
theorem preserves_circuitInvolution (ho : o.Preserves o ι.toFun)
    {oC : Manifold.Orientation (𝓡 4) (Circuit hσ)}
    (hP : ((-Kirby.ProjectivePlane.orientation).restrictOpens planePart).Preserves oC (plane hσ))
    (hC : (Surface.circleOrientation.prod (o.restrictOpens hσ.exterior)).Preserves oC
      (outer hσ)) : oC.Preserves oC (circuitInvolution hσ hι).toFun := fun x => by
  have h1 (x : Circuit hσ) :
      MDifferentiableAt (𝓡 4) (𝓡 4) (circuitInvolution hσ hι).toFun x :=
    (circuitInvolution hσ hι).contMDiff.mdifferentiableAt (by simp)
  obtain ⟨p, rfl⟩ | ⟨y, rfl⟩ := exists_plane_or_outer hσ x
  · have h2 (q : planePart) := (isLocalDiffeomorph_plane hσ).contMDiff.mdifferentiableAt (x := q)
      (by simp)
    exact (hP p).of_comp_right ((hP _).comp (preserves_planeTwist _ p) (h2 _)
      (contMDiff_planeTwist.mdifferentiableAt (by simp))) (h1 _) (h2 p)
  · have h2 (q : Circle × hσ.exterior) :=
      (isLocalDiffeomorph_outer hσ).contMDiff.mdifferentiableAt (x := q) (by simp)
    have h3 := (hC _).comp (preserves_exteriorTwist hσ hι ho y) (h2 _)
      ((contMDiff_exteriorTwist hσ hι).mdifferentiableAt (by simp))
    exact (hC y).of_comp_right (h3.congr_of_eventuallyEq (.of_forall fun y =>
      (twist_outer hσ hι y).symm)) (h1 _) (h2 y)

/-! ### The manifold less one level -/

/-- Euclidean space as the model of products with the line. -/
def fourChange : ModelChange (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) where
  linear := .ofFinrankEq (by simp)
  space := (ContinuousLinearEquiv.ofFinrankEq (by simp) : EuclideanSpace ℝ (Fin 4) ≃L[ℝ]
    ℝ × EuclideanSpace ℝ (Fin 3)).toHomeomorph
  apply_space _ := rfl

/-- The points off the level `-1`. -/
def offLevel : TopologicalSpace.Opens (Circuit hσ) :=
  ⟨{x | height hσ x ≠ -1}, isOpen_ne.preimage (contMDiff_height hσ).continuous⟩

/-- The closed four-manifold less the level `-1`, with charts in the product of the line and
Euclidean space. -/
abbrev CutCircuit : Type := Remodel fourChange (offLevel hσ)

instance [SecondCountableTopology Y] : SigmaCompactSpace (CutCircuit hσ) :=
  have := Manifold.locallyCompact_of_finiteDimensional (M := offLevel hσ) (𝓡 4)
  inferInstanceAs (SigmaCompactSpace (offLevel hσ))

instance : MeasurableSpace (CutCircuit hσ) := borel _

instance : BorelSpace (CutCircuit hσ) := ⟨rfl⟩

/-- The involution of the points off the level. -/
private def offLevelTwist (x : offLevel hσ) : offLevel hσ :=
  ⟨(circuitInvolution hσ hι).toFun x, (height_circuitInvolution hσ hι x).trans_ne x.2⟩

/-- **Complex conjugation** of the four-manifold less one level. -/
def cutInvolution : SmoothInvolution (𝓘(ℝ, ℝ).prod (𝓡 3)) (CutCircuit hσ) where
  toFun := offLevelTwist hσ hι
  contMDiff := by
    let ι' := circuitInvolution hσ hι
    let e : Circuit hσ ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Circuit hσ :=
      ⟨⟨ι'.toFun, ι'.toFun, ι'.involutive, ι'.involutive⟩, ι'.contMDiff, ι'.contMDiff⟩
    have h1 : ContMDiff (𝓡 4) (𝓡 4) ∞ (offLevelTwist hσ hι) :=
      (isLocalDiffeomorph_codRestrict_opens (fun x : offLevel hσ =>
        (isLocalDiffeomorph_subtype_val (offLevel hσ) x).comp _ _ (e.isLocalDiffeomorph _))
          (offLevel hσ) fun x => (offLevelTwist hσ hι x).2).contMDiff
    exact (Remodel.diffeomorph fourChange _).symm.contMDiff.comp
      (h1.comp (Remodel.diffeomorph fourChange _).contMDiff)
  involutive x := Subtype.ext ((circuitInvolution hσ hι).involutive x.1)
  dense x := by
    refine closure_mono ?_ ((circuitInvolution hσ hι).dense.preimage
      (offLevel hσ).isOpen.isOpenMap_subtype_val x)
    exact fun y hy h => hy (congrArg Subtype.val h)

/-- **The two sides of the involution.** -/
theorem isConjugation_cutInvolution {χ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Y ∞}
    (hχ : ∀ y, χ y = y) : IsConjugation hσ χ σ ι.toFun
      (fun x : CutCircuit hσ => x.1) (cutInvolution hσ hι).toFun where
  involutive := ι.involutive
  apply_tube := hι
  apply_plane {x p q} hp hq := by
    show twist hσ hι x.1 = _
    rw [hp, twist_plane]
    exact congrArg _ (Subtype.ext hq.symm)
  apply_exterior {x y} hy := by
    refine ⟨(exteriorTwist hσ hι y).2, ?_, ?_⟩
    · show twist hσ hι x.1 = _
      rw [hy, twist_outer]
      rfl
    · rw [hχ, hχ]
      rfl

end FurtherProofs.SkeinTriangle
