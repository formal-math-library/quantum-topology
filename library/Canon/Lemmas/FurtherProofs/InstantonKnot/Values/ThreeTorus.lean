/-
The flat three-torus with a torus and a circle across it.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedTorusLink
import Canon.Lemmas.InstantonFloer.TorusAxis
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.OddSurface
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TwistedRotation
import Canon.Lemmas.Surface.TorusType

/-!
# The three-torus

The flat torus `ℝ³ / ℤ³` is the product of the torus where the third coordinate vanishes and the
third coordinate circle, and the bundle dual to this circle is odd on that torus.

## Main definitions

* `FurtherProofs.InstantonKnot.torusCoordinate`: the coordinates, as points of the circle.
* `FurtherProofs.InstantonKnot.threeTorus`: the torus as a marked manifold.

## Main results

* `FurtherProofs.InstantonKnot.isProductOf_threeTorus`: it is a product of a torus with the
  circle.
-/

open scoped Manifold ContDiff
open Set InstantonFloer InstantonFloer.Admissible
open GaugeAnalysis.TwistedTorus (dualCircle mem_dualCircle_proj)
open Manifold (FlatTorus)
open Manifold.FlatTorus (torusPhase proj proj_surjective isLocalDiffeomorph_proj)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A smooth map to the circle, with complex values. -/
theorem isCircleMap_coe {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    {f : Y → Circle} (hf : ContMDiff (𝓡 3) (𝓡 1) ∞ f) :
    PropertyP.IsCircleMap fun y => (f y : ℂ) :=
  ⟨Manifold.contMDiff_circle_coe.comp hf, fun _ => Circle.norm_coe _⟩

/-- A coordinate of the torus, as a point of the circle. -/
def torusCoordinate (i : Fin 3) : C(FlatTorus 3, Circle) :=
  ⟨fun q => AddCircle.toCircle (T := 1) (q i),
    AddCircle.continuous_toCircle.comp (continuous_apply i)⟩

theorem torusCoordinate_proj (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    torusCoordinate i (proj x) = Circle.exp (2 * Real.pi * x i) := by
  change AddCircle.toCircle ((x i : ℝ) : AddCircle (1 : ℝ)) = _
  rw [AddCircle.toCircle_apply_mk, div_one]

namespace ThreeTorus

/-- The third coordinate circle. -/
private abbrev axis : Circle → FlatTorus 3 := TorusAxis.circle 2 0

private theorem coe_angle (q : FlatTorus 3) :
    (torusCoordinate 2 q : ℂ) = torusPhase (Pi.single 2 1) q := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  rw [torusCoordinate_proj, Manifold.FlatTorus.torusPhase_proj, Circle.coe_exp]
  simp [Pi.single_apply]
  ring_nf

private theorem contMDiff_angle : ContMDiff (𝓡 3) (𝓡 1) ∞ (torusCoordinate 2) := by
  refine ((isLocalDiffeomorph_proj ∞).contMDiff_comp_iff proj_surjective).1 ?_
  rw [show torusCoordinate 2 ∘ proj = Circle.exp ∘ fun x => 2 * Real.pi * x 2 from
    funext (torusCoordinate_proj 2)]
  exact contMDiff_circleExp.comp (contDiff_const.mul
    (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff).contMDiff

private theorem angle_eq_one_iff (q : FlatTorus 3) : torusCoordinate 2 q = 1 ↔ q 2 = 0 := by
  rw [← AddCircle.toCircle_zero (T := 1)]
  exact (AddCircle.injective_toCircle one_ne_zero).eq_iff

private theorem axis_exp (t : ℝ) :
    axis (Circle.exp t) = proj ((t / (2 * Real.pi)) • EuclideanSpace.single 2 (1 : ℝ)) := by
  refine (Manifold.circleDescent_exp (TorusAxis.periodic_curve 2 0) t).trans ?_
  rw [TorusAxis.curve, TorusAxis.line, zero_add]

private theorem axis_one : axis 1 = 0 := by
  rw [← Circle.exp_zero, axis_exp, zero_div, zero_smul, Manifold.FlatTorus.proj_zero]

private theorem axis_mul (b c : Circle) : axis (b * c) = axis b + axis c := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective b
  obtain ⟨t, rfl⟩ := Circle.exp_surjective c
  rw [← Circle.exp_add, axis_exp, axis_exp, axis_exp, ← Manifold.FlatTorus.proj_add, ← add_smul,
    add_div]

private theorem angle_axis_add (ζ : Circle) (q : FlatTorus 3) :
    torusCoordinate 2 (axis ζ + q) = ζ * torusCoordinate 2 q := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective ζ
  obtain ⟨x, rfl⟩ := proj_surjective q
  rw [axis_exp, ← Manifold.FlatTorus.proj_add, torusCoordinate_proj, torusCoordinate_proj,
    ← Circle.exp_add]
  congr 1
  simp
  field_simp

private theorem phase_axis_add (ζ : Circle) (q : FlatTorus 3) :
    torusPhase (Pi.single 2 1) (axis ζ + q) = ζ * torusPhase (Pi.single 2 1) q := by
  rw [← coe_angle, ← coe_angle, angle_axis_add, Circle.coe_mul]

private theorem angle_axis (ζ : Circle) : torusCoordinate 2 (axis ζ) = ζ := by
  have h := angle_axis_add ζ 0
  rwa [add_zero, (angle_eq_one_iff 0).2 rfl, mul_one] at h

private theorem contMDiff_axis : ContMDiff (𝓡 1) (𝓡 3) ∞ axis :=
  (TorusAxis.isSmoothEmbedding_circle 2 0).contMDiff

private theorem contMDiff_axis_add : ContMDiff ((𝓡 1).prod (𝓡 3)) (𝓡 3) ∞
    fun p : Circle × FlatTorus 3 => axis p.1 + p.2 := by
  refine (((Manifold.isLocalDiffeomorph_circleExp (n := ∞)).prodMap
    (isLocalDiffeomorph_proj ∞)).contMDiff_comp_iff
      (Circle.exp_surjective.prodMap proj_surjective)).1 ?_
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (p.1 / (2 * Real.pi)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) + p.2 :=
    ((contMDiff_fst.div_const (2 * Real.pi)).smul contMDiff_const).add contMDiff_snd
  exact ((Manifold.FlatTorus.contMDiff_proj ∞).comp h).congr fun p =>
    (congrArg (· + proj p.2) (axis_exp p.1)).trans (Manifold.FlatTorus.proj_add _ _).symm

/-- The torus turns along its third coordinate circle. -/
private theorem isFreeCircleAction : IsFreeCircleAction (fun c q => axis c + q) univ where
  mapsTo _ := mapsTo_univ _ _
  one q _ := by rw [axis_one, zero_add]
  mul b c q _ := by rw [axis_mul, add_assoc]
  free c q _ h := by rw [← angle_axis c, add_eq_right.1 h, ← axis_one, angle_axis]
  contMDiffOn := contMDiff_axis_add.contMDiffOn

/-- The points whose third coordinate vanishes make up a torus. -/
private theorem isOfType : Surface.IsOfType {q | torusCoordinate 2 q = 1} 1 0 0 := by
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  refine Surface.isOfType_torus.of_homeomorph
    { toFun := fun p => ⟨(![e.symm p.1, e.symm p.2, 0] : Fin 3 → AddCircle (1 : ℝ)),
        (angle_eq_one_iff _).2 rfl⟩
      invFun := fun q => (e (q.1 0), e (q.1 1))
      left_inv := fun p => by simp
      right_inv := fun q => Subtype.ext (funext fun i => ?_)
      continuous_toFun := .subtype_mk (continuous_pi fun i => by fin_cases i <;> fun_prop) _
      continuous_invFun := ?_ }
  · have h := (angle_eq_one_iff _).1 q.2
    fin_cases i
    exacts [e.symm_apply_apply _, e.symm_apply_apply _, h.symm]
  · have h (i : Fin 3) : Continuous fun q : {q : FlatTorus 3 | torusCoordinate 2 q = 1} => q.1 i :=
      (continuous_apply i).comp continuous_subtype_val
    exact (e.continuous.comp (h 0)).prodMk (e.continuous.comp (h 1))

private theorem dualCircle_eq_range : dualCircle = range axis := by
  have h (r : ℝ) : (r : AddCircle (1 : ℝ)) = 0 ↔ ∃ n : ℤ, r = n := by
    rw [AddCircle.coe_eq_zero_iff]
    simp [eq_comm]
  ext q
  obtain ⟨x, rfl⟩ := proj_surjective q
  rw [mem_dualCircle_proj, TorusAxis.range_circle]
  simp [Fin.forall_fin_succ, proj, h]

/-- The bundle dual to the third coordinate circle is odd on the torus where the third coordinate
vanishes. -/
private theorem isOddSurface :
    IsOddSurface dualCircle (torusPhase (Pi.single 2 1)) 1 := by
  rw [← funext coe_angle, dualCircle_eq_range]
  refine ⟨isCircleMap_coe contMDiff_angle, fun q hq => ?_,
    setOf_coe_eq_one (torusCoordinate 2) ▸ isOfType,
    isTransverseCurve_range contMDiff_axis contMDiff_angle angle_axis contMDiff_angle (b := 1)
      (n := 1) (fun h => absurd h one_ne_zero) fun ζ => by rw [angle_axis, one_mul, zpow_one], ?_⟩
  · have hq : torusCoordinate 2 q = 1 := Circle.ext hq
    have h1 : ContMDiff (𝓡 1) ((𝓡 1).prod (𝓡 3)) ∞ fun ζ : Circle => (ζ, q) :=
      contMDiff_id.prodMk contMDiff_const
    have h2 := contMDiff_axis_add.comp h1
    have h3 := mfderiv_ne_zero_of_circle h2 contMDiff_angle (b := 1) one_ne_zero
      (fun ζ => by simp [angle_axis_add, hq]) (ζ := 1) (by simp [angle_axis_add, hq])
    change mfderiv (𝓡 3) 𝓘(ℝ, ℂ) _ (axis 1 + q) ≠ 0 at h3
    rwa [axis_one, zero_add] at h3
  · have h : range axis ∩ {q | (torusCoordinate 2 q : ℂ) = 1} = {0} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨1, axis_one⟩, ?_⟩)
      · rintro _ ⟨⟨ζ, rfl⟩, hζ⟩
        have h : torusCoordinate 2 (axis ζ) = 1 := Circle.ext hζ
        rw [mem_singleton_iff, ← axis_one, ← h, angle_axis]
      · exact congrArg _ ((angle_eq_one_iff 0).2 rfl)
    rw [h, ncard_singleton]
    exact odd_one

end ThreeTorus

/-- The three-torus with the torus where the third coordinate vanishes and with the third coordinate
circle. -/
def threeTorus : Marked :=
  have := TorusAxis.connectedSpace
  ThreeTorus.isOddSurface.ungraded (Manifold.FlatTorus.orientation 3)

/-- **The three-torus is the product** of a torus with the circle. -/
theorem isProductOf_threeTorus : threeTorus.IsProductOf 1 :=
  ⟨ThreeTorus.isOddSurface, _, ThreeTorus.isFreeCircleAction,
    fun c q => ThreeTorus.phase_axis_add c q⟩

/-- The surface is given by the third coordinate. -/
theorem surface_threeTorus (q : FlatTorus 3) : threeTorus.surface q = torusCoordinate 2 q :=
  (ThreeTorus.coe_angle q).symm

/-- The curve is the third coordinate circle. -/
theorem curve_threeTorus : threeTorus.curve = range (TorusAxis.circle 2 0) :=
  ThreeTorus.dualCircle_eq_range

/-- The coordinates of the points of the curve. -/
theorem torusCoordinate_circle (i : Fin 3) (ζ : Circle) :
    torusCoordinate i (TorusAxis.circle 2 0 ζ) = if i = 2 then ζ else 1 := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective ζ
  refine (congrArg _ (ThreeTorus.axis_exp t)).trans ((torusCoordinate_proj i _).trans ?_)
  split_ifs with h
  · subst h
    simp
    field_simp
  · simp [h]

end FurtherProofs.InstantonKnot
