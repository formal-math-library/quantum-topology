/-
Coordinates of space over the plane: bounded heights, and the half-turn which exchanges up and down.
-/
import Canon.Geometry.Manifold.MorseTheory.FiberwiseMorse
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Coordinates of space over the plane

Maps of space which take vertical lines to vertical lines, as they occur when a three-manifold is
described by coordinates over a surface.

## Main definitions

* `Published3.SpaceCharts.slab`: the coordinates `(x, y, 2 / π * arctan z)`, with heights between
  `-1` and `1`.
* `Published3.SpaceCharts.turnOver`: the half-turn `(x, y, z) ↦ (y, x, -z)`.
* `Published3.SpaceCharts.planeAndHeight`: the points of space as points of the plane with a height.

## Main results

* `Published3.SpaceCharts.det_eq_of_vertProj_eq`: the determinant of a linear map which takes
  vertical lines to vertical lines.
* `Published3.SpaceCharts.preserves_slab`, `Published3.SpaceCharts.preserves_turnOver`: both maps
  preserve the orientation.
* `Published3.SpaceCharts.isSmoothFiberBundle_vertProj`: space is a bundle of lines over the plane.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.SpaceCharts

open Diagram

/-! ### Linear maps that keep the vertical direction -/

/-- The determinant of a linear map `L` of space over a linear map `D` of the plane is the
determinant of `D` times the vertical stretch of `L`. -/
theorem det_eq_of_vertProj_eq {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (h : ∀ v, vertProj (L v) = D (vertProj v)) :
    LinearMap.det L.toLinearMap =
      planeDet (D !₂[1, 0]) (D !₂[0, 1]) * L !₂[0, 0, 1] 2 := by
  have h0 : ∀ v, L v 0 = D (vertProj v) 0 := fun v => congrFun (congrArg WithLp.ofLp (h v)) 0
  have h1 : ∀ v, L v 1 = D (vertProj v) 1 := fun v => congrFun (congrArg WithLp.ofLp (h v)) 1
  have e0 : EuclideanSpace.single 0 (1 : ℝ) = !₂[(1 : ℝ), 0, 0] := by
    ext i; fin_cases i <;> simp
  have e1 : EuclideanSpace.single 1 (1 : ℝ) = !₂[(0 : ℝ), 1, 0] := by
    ext i; fin_cases i <;> simp
  have e2 : EuclideanSpace.single 2 (1 : ℝ) = !₂[(0 : ℝ), 0, 1] := by
    ext i; fin_cases i <;> simp
  have p0 : vertProj !₂[(1 : ℝ), 0, 0] = !₂[1, 0] := rfl
  have p1 : vertProj !₂[(0 : ℝ), 1, 0] = !₂[0, 1] := rfl
  have p2 : vertProj !₂[(0 : ℝ), 0, 1] = 0 := by ext i; fin_cases i <;> rfl
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe, e0, e1, e2, h0, h1, p0, p1, p2,
    map_zero, PiLp.zero_apply, planeDet]
  ring

/-- A linear map of the plane multiplies the determinant of two vectors by its own determinant. -/
theorem planeDet_map (D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet (D u) (D v) = planeDet (D !₂[1, 0]) (D !₂[0, 1]) * planeDet u v := by
  have hu : ∀ u : EuclideanSpace ℝ (Fin 2), D u = u 0 • D !₂[1, 0] + u 1 • D !₂[0, 1] := by
    intro u
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [hu u, hu v]
  simp only [planeDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-! ### Space as a bundle of lines over the plane -/

/-- A point of space as a point of the plane with a height. -/
def planeAndHeight : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => (vertProj q, q 2)
      invFun := fun r => !₂[r.1 0, r.1 1, r.2]
      map_add' := fun q r => Prod.ext (by ext i; fin_cases i <;> rfl) rfl
      map_smul' := fun a q => Prod.ext (by ext i; fin_cases i <;> rfl) rfl
      left_inv := fun q => by ext i; fin_cases i <;> rfl
      right_inv := fun r => Prod.ext (by ext i; fin_cases i <;> rfl) rfl }

/-- The vertical projection of space to the plane is a smooth fibre bundle. -/
theorem isSmoothFiberBundle_vertProj :
    Manifold.IsSmoothFiberBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 3) ℝ vertProj := fun _ =>
  ⟨univ, Filter.univ_mem, planeAndHeight.toHomeomorph.toOpenPartialHomeomorph,
    ⟨((contDiff_fst.comp planeAndHeight.contDiff).contMDiff.prodMk
      (contDiff_snd.comp planeAndHeight.contDiff).contMDiff).contMDiffOn,
    (planeAndHeight.symm.contDiff.contMDiff.comp
      (contMDiff_fst.prodMk_space contMDiff_snd)).contMDiffOn, fun _ _ => rfl⟩,
    rfl, univ_prod_univ.symm⟩

/-! ### Bounded heights -/

/-- The coordinates `(x, y, 2 / π * arctan z)` of space. -/
def slab : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) where
  toFun q := !₂[q 0, q 1, 2 / Real.pi * Real.arctan (q 2)]
  invFun q := !₂[q 0, q 1, Real.tan (Real.pi / 2 * q 2)]
  source := univ
  target := {q | q 2 ∈ Ioo (-1) 1}
  map_source' q _ := by
    have h1 := Real.arctan_lt_pi_div_two (q 2)
    have h2 := Real.neg_pi_div_two_lt_arctan (q 2)
    have h3 := Real.pi_pos
    constructor
    · change -1 < 2 / Real.pi * Real.arctan (q 2)
      rw [div_mul_eq_mul_div, lt_div_iff₀ h3]
      linarith
    · change 2 / Real.pi * Real.arctan (q 2) < 1
      rw [div_mul_eq_mul_div, div_lt_one h3]
      linarith
  map_target' _ _ := mem_univ _
  left_inv' q _ := by
    have h3 := Real.pi_pos.ne'
    ext i
    fin_cases i
    · rfl
    · rfl
    · change Real.tan (Real.pi / 2 * (2 / Real.pi * Real.arctan (q 2))) = q 2
      rw [← mul_assoc, div_mul_div_comm, mul_comm Real.pi 2, div_self (by positivity), one_mul,
        Real.tan_arctan]
  right_inv' q hq := by
    have h3 := Real.pi_pos
    ext i
    fin_cases i
    · rfl
    · rfl
    · change 2 / Real.pi * Real.arctan (Real.tan (Real.pi / 2 * q 2)) = q 2
      rw [Real.arctan_tan (by nlinarith [hq.1]) (by nlinarith [hq.2])]
      field_simp
  open_source := isOpen_univ
  open_target := isOpen_Ioo.preimage (by fun_prop)
  continuousOn_toFun := by
    have := Real.continuous_arctan
    fun_prop
  continuousOn_invFun := by
    have h3 := Real.pi_pos
    have h1 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 3) => Real.tan (Real.pi / 2 * q 2))
        {q | q 2 ∈ Ioo (-1) 1} := by
      refine Real.continuousOn_tan_Ioo.comp (by fun_prop) fun q hq => ?_
      exact ⟨by nlinarith [hq.1], by nlinarith [hq.2]⟩
    fun_prop

/-- A smooth map of space over the identity of the plane preserves the orientation at a point at
which the height increases. -/
theorem preservesAt_of_vertProj {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiff ℝ ∞ f) (hv : ∀ q, vertProj (f q) = vertProj q) {q : EuclideanSpace ℝ (Fin 3)}
    {a : ℝ} (ha : HasDerivAt (fun u => f !₂[q 0, q 1, u] 2) a (q 2)) (hpos : 0 < a) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) f q := by
  have hd := (hf.differentiable (by simp) q).hasFDerivAt
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  have h1 : ∀ v, vertProj (fderiv ℝ f q v) = ContinuousLinearMap.id ℝ _ (vertProj v) := by
    have h2 := vertProjL.hasFDerivAt.comp q hd
    have h3 : vertProjL ∘ f = vertProjL := funext hv
    rw [h3] at h2
    exact fun v => DFunLike.congr_fun (h2.unique vertProjL.hasFDerivAt) v
  have h2 : HasDerivAt (fun u : ℝ => (!₂[q 0, q 1, u] : EuclideanSpace ℝ (Fin 3)))
      !₂[0, 0, 1] (q 2) := by
    rw [Knot.hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    exacts [hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_id _]
  have h3 : q = !₂[q 0, q 1, q 2] := by ext i; fin_cases i <;> rfl
  have h4 := Knot.hasDerivAt_euclidean_iff.1
    (HasFDerivAt.comp_hasDerivAt (q 2) (h3 ▸ hd : HasFDerivAt f _ !₂[q 0, q 1, q 2]) h2) 2
  change 0 < LinearMap.det (fderiv ℝ f q).toLinearMap
  rw [← h3] at h4
  rw [det_eq_of_vertProj_eq h1, ← ha.unique h4]
  simpa [planeDet] using hpos

theorem contDiff_slab : ContDiff ℝ ∞ slab := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q i := fun i =>
    contDiff_euclidean.1 contDiff_id i
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  exacts [h 0, h 1, contDiff_const.mul (Real.contDiff_arctan.comp (h 2))]

theorem preserves_slab : (Manifold.Orientation.euclidean 3).Preserves
    (Manifold.Orientation.euclidean 3) slab := fun q =>
  preservesAt_of_vertProj contDiff_slab (fun _ => rfl)
    ((Real.hasDerivAt_arctan (q 2)).const_mul (2 / Real.pi)) (by positivity)

/-- Coordinates over the plane map space to the points with heights between `-1` and `1`. -/
theorem slab_domain : slab.source = {q | (𝓡 3).IsInteriorPoint q ∧
      vertProj q ∈ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2))).source} ∧
    slab.target = {q | vertProj q ∈ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2))).target ∧
      q 2 ∈ Ioo (-1) 1} := by
  constructor <;> ext q
  · exact ⟨fun _ => ⟨BoundarylessManifold.isInteriorPoint, mem_univ _⟩, fun _ => mem_univ _⟩
  · exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩

/-- The determinant of the projected velocities of two lines along the first and the second axis. -/
theorem planeDet_axes (a b : ℝ) :
    planeDet (deriv (OpenPartialHomeomorph.refl _ ∘ vertProj ∘ fun u : ℝ => !₂[u, 0, a]) 0)
      (deriv (OpenPartialHomeomorph.refl _ ∘ vertProj ∘ fun u : ℝ => !₂[0, u, b]) 0) = 1 := by
  have h1 : HasDerivAt (fun u : ℝ => vertProj !₂[u, 0, a]) !₂[1, 0] 0 := by
    rw [Knot.hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    exacts [hasDerivAt_id _, hasDerivAt_const _ _]
  have h2 : HasDerivAt (fun u : ℝ => vertProj !₂[0, u, b]) !₂[0, 1] 0 := by
    rw [Knot.hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    exacts [hasDerivAt_const _ _, hasDerivAt_id _]
  change planeDet (deriv (fun u : ℝ => vertProj !₂[u, 0, a]) 0)
    (deriv (fun u : ℝ => vertProj !₂[0, u, b]) 0) = 1
  rw [h1.deriv, h2.deriv]
  simp [planeDet]

/-! ### Turning space over -/

/-- The exchange of the two coordinates of the plane. -/
def planeSwap : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => !₂[q 1, q 0]
      invFun := fun q => !₂[q 1, q 0]
      map_add' := fun q r => by ext i; fin_cases i <;> simp
      map_smul' := fun a q => by ext i; fin_cases i <;> simp
      left_inv := fun q => by ext i; fin_cases i <;> simp
      right_inv := fun q => by ext i; fin_cases i <;> simp }

/-- The half-turn `(x, y, z) ↦ (y, x, -z)` of space, which turns the plane over. -/
def turnOver : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => !₂[q 1, q 0, -q 2]
      invFun := fun q => !₂[q 1, q 0, -q 2]
      map_add' := fun q r => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun a q => by ext i; fin_cases i <;> simp
      left_inv := fun q => by ext i; fin_cases i <;> simp
      right_inv := fun q => by ext i; fin_cases i <;> simp }

theorem preserves_turnOver : (Manifold.Orientation.euclidean 3).Preserves
    (Manifold.Orientation.euclidean 3) turnOver := by
  intro q
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  change 0 < LinearMap.det (fderiv ℝ turnOver q).toLinearMap
  rw [turnOver.fderiv, det_eq_of_vertProj_eq (D := planeSwap) fun v => by
    ext i; fin_cases i <;> rfl]
  simp [planeSwap, turnOver, planeDet]

end Published3.SpaceCharts
