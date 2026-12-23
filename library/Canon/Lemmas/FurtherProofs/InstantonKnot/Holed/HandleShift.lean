/-
A map of a torus with a hole to a torus.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.HandleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Radius

/-!
# A map of a torus with a hole to a torus

The map of a torus to the circle which is constant near a disc, followed by the inclusion of the
second circle of another torus.  Lines over the latter are translated along this map.

## Main definition

* `FurtherProofs.InstantonKnot.handleShift`: the map.

## Main result

* `FurtherProofs.InstantonKnot.handleShift_map`: it is trivial on the cylinder near the hole.
-/

open scoped Manifold ContDiff
open Set Manifold Metric HeegaardFloer FurtherProofs.PropertyP
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The second circle of the torus. -/
def secondCircle (u : FlatTorus 1) : FlatTorus 2 := fun i => if i = 1 then u 0 else 0

theorem secondCircle_proj (y : EuclideanSpace ℝ (Fin 1)) :
    secondCircle (FlatTorus.proj y) = FlatTorus.proj (.single 1 (y 0)) := by
  funext i
  fin_cases i <;> simp [secondCircle, FlatTorus.proj]

theorem contMDiff_secondCircle : ContMDiff (𝓡 1) (𝓡 2) ∞ secondCircle := by
  refine ((FlatTorus.isLocalDiffeomorph_proj ∞).contMDiff_comp_iff FlatTorus.proj_surjective).1 ?_
  rw [show secondCircle ∘ FlatTorus.proj = _ from funext secondCircle_proj]
  refine (FlatTorus.contMDiff_proj ∞).comp (ContDiff.contMDiff (contDiff_euclidean.2 fun i => ?_))
  by_cases hi : i = 1
  · subst hi
    simp only [PiLp.single_apply, if_true]
    fun_prop
  · simp only [PiLp.single_apply, if_neg hi]
    fun_prop

/-- The map of a torus with a hole along which the line is translated. -/
def handleShift (x : holedSurface originCoordinates 0) : FlatTorus 2 := secondCircle (handleMap x)

theorem contMDiff_handleShift : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ handleShift :=
  contMDiff_secondCircle.comp (contMDiff_handleMap.comp contMDiff_subtype_val)

theorem exp_three_mul_lt {r : ℝ} (hr : r ≤ 1 / 16) : Real.exp (3 * r) < 5 / 4 := by
  have h1 := Real.one_sub_le_exp_neg (3 / 16)
  have h2 : Real.exp (3 / 16) * Real.exp (-(3 / 16)) = 1 := by rw [← Real.exp_add]; simp
  exact (Real.exp_le_exp.2 (by linarith : 3 * r ≤ 3 / 16)).trans_lt
    (by nlinarith [Real.exp_pos (3 / 16)])

theorem exp_mul_holeRadius_lt {r t : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 16) (ht : -2 ≤ t) :
    Real.exp (r * holeRadius t) < 5 / 4 :=
  (Real.exp_le_exp.2 (by nlinarith [holeRadius_lt_three ht])).trans_lt (exp_three_mul_lt hr')

/-- The points near the hole have small coordinates. -/
theorem HoledMetric.exists_torusMap_eq {r ε : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 16)
    (S : HoledMetric originCoordinates 0 r ε) {p : ℝ × FlatTorus 1} (hp : -2 < ε * p.1) :
    ∃ z, torusMap z = S.map p ∧ ‖z‖ < 1 / 3 := by
  obtain ⟨t, y⟩ := p
  obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective y
  refine ⟨_, (originCoord_symm _).symm.trans (S.apply_eq t y hp).symm, ?_⟩
  have h : ‖Complex.exp (r * holeRadius (ε * t) - ε * (2 * Real.pi * y 0) * Complex.I)‖ =
      Real.exp (r * holeRadius (ε * t)) := by simp [Complex.norm_exp]
  rw [norm_div, h, Complex.norm_ofNat]
  linarith [exp_mul_holeRadius_lt hr hr' hp.le]

/-- It is trivial on the cylinder near the hole. -/
theorem handleShift_map {r ε : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 16)
    (S : HoledMetric originCoordinates 0 r ε) {p : ℝ × FlatTorus 1} (hp : -2 < ε * p.1) :
    handleShift (S.map p) = 0 := by
  obtain ⟨z, hz, h⟩ := S.exists_torusMap_eq hr hr' hp
  rw [handleShift, ← hz, handleMap_torusMap,
    staircase_eq_zero ((Complex.abs_im_le_norm z).trans_lt h)]
  exact funext fun _ => ite_self _

end FurtherProofs.InstantonKnot
