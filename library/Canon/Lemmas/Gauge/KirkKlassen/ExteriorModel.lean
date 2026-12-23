/-
Shells that make up the whole exterior of a tube, and tubes that fill their manifold.
-/
import Canon.Lemmas.Gauge.KirkKlassen.ShellModel
import Canon.Lemmas.Knot.SolidTorusWinding

/-!
# The exterior of a tube that fills its manifold

When the parametrisation of a tube reaches every point of the manifold, the shells of radius at
least one make up the exterior.  Every tube fills the open set that it covers.

* `Gauge.CollarModel.range_shellMap`: the range of a shell whose radii fill `[1, ∞)`.
* `Gauge.CollarModel.fillTube T`: the tube `T` in the open set that it covers.
* `Gauge.CollarModel.foldRadius`: a radius filling `[1, ∞)` that is not injective.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Gauge.CollarModel

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {K : Knot.Link (𝓡 3) Y 1}

/-- A shell whose radii fill `[1, ∞)` is the exterior of a tube that fills its manifold. -/
theorem range_shellMap {X : Type*} (T : Knot.Tube K) (hT : range (T 0) = univ) {h : X → ℝ}
    (hh : range h = Ici 1) : range (shellMap T h) = T.exterior := by
  have h1 : ∀ x, 1 ≤ h x := fun x => hh.subset (mem_range_self x)
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨z, rfl⟩
    exact (shellMap_mem_exterior_iff T z (zero_le_one.trans (h1 z.2))).2 (h1 z.2)
  · obtain ⟨⟨t, w⟩, rfl⟩ : y ∈ range (T 0) := hT ▸ mem_univ y
    have hw : 1 ≤ ‖w‖ := T.apply_mem_exterior_iff.1 hy
    obtain ⟨x, hx⟩ := hh.symm.subset (show ‖w‖ ∈ Ici 1 from hw)
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (-t)))
    refine ⟨((Circle.exp (Complex.arg w), Circle.exp (-t)), x), ?_⟩
    simp only [shellMap, hx, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
    rw [← Circle.coe_exp, hk,
      show -(-t + k * (2 * Real.pi)) = t + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      tube_add_int]

/-- The radius `1 + r` fills `[1, ∞)`. -/
theorem range_outerRadius : range outerRadius = Ici 1 := by
  refine Subset.antisymm ?_ fun s hs => ⟨halfOf (s - 1), ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact le_add_of_nonneg_right (halfCoord_nonneg z)
  · simp [outerRadius, halfOf, halfCoord, ray_apply, max_eq_left (sub_nonneg.2 (show 1 ≤ s from hs))]

/-- The radius `1 + r (r - 1)²`, which takes the value `1` at `0` and at `1`. -/
def foldRadius (z : EuclideanHalfSpace 1) : ℝ :=
  1 + halfCoord z * (halfCoord z - 1) ^ 2

/-- The folded radius fills `[1, ∞)`. -/
theorem range_foldRadius : range foldRadius = Ici 1 := by
  refine Subset.antisymm ?_ fun s hs => ?_
  · rintro _ ⟨z, rfl⟩
    exact le_add_of_nonneg_right (mul_nonneg (halfCoord_nonneg z) (sq_nonneg _))
  · have hs' : 1 ≤ s := hs
    obtain ⟨r, hr, hre⟩ := intermediate_value_Icc (show (1 : ℝ) ≤ 1 + s by linarith)
      (Continuous.continuousOn (f := fun r : ℝ => 1 + r * (r - 1) ^ 2) (by fun_prop))
      (show s ∈ Icc (1 + (1 : ℝ) * (1 - 1) ^ 2) (1 + (1 + s) * (1 + s - 1) ^ 2) from
        ⟨by norm_num; exact hs', by nlinarith⟩)
    refine ⟨halfOf r, Eq.trans ?_ hre⟩
    simp [foldRadius, halfOf, halfCoord, ray_apply, max_eq_left (zero_le_one.trans hr.1)]

/-- The open set covered by a tube of a knot. -/
def tubeOpens (T : Knot.Tube K) : TopologicalSpace.Opens Y :=
  ⟨range (T 0), (T.isOpenMap 0).isOpen_range⟩

theorem tube_mem_tubeOpens (T : Knot.Tube K) (i : Fin 1) (p : ℝ × ℂ) : T i p ∈ tubeOpens T :=
  Subsingleton.elim (0 : Fin 1) i ▸ (mem_range_self p : T 0 p ∈ range (T 0))

theorem link_mem_tubeOpens (T : Knot.Tube K) (i : Fin 1) (t : ℝ) : K i t ∈ tubeOpens T :=
  T.core i t ▸ tube_mem_tubeOpens T i (t, 0)

/-- The tube in the open set that it covers. -/
def fillTube (T : Knot.Tube K) :
    Knot.Tube (K.restrict (tubeOpens T) (link_mem_tubeOpens T)) :=
  T.restrict (tubeOpens T) (link_mem_tubeOpens T) (tube_mem_tubeOpens T)

/-- The tube fills the open set that it covers. -/
theorem range_fillTube (T : Knot.Tube K) : range (fillTube T 0) = univ := by
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨p, hp⟩ : (y : Y) ∈ range (T 0) := y.2
  exact ⟨p, Subtype.ext hp⟩

end Gauge.CollarModel
