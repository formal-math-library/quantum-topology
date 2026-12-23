/-
The factors of the box of a handle as values on discs.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Square.Periods
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Products.BoundaryPoints
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Products.Boxes

/-!
# Values on the factors of a box

On the box of a handle the first factor of a cup product sees the core of the handle and the second
one the disc across the tube.

## Main results

* `FurtherNotions.QuadraticCorrection.apply_frontMap`: cocycles which vanish off the cocores.
* `FurtherNotions.QuadraticCorrection.apply_backMap`: cocycles which vanish near the boundary.
-/

open Set Metric AlgebraicTopology SingularSimplex
open FloerTheory.NegativeDefinite
open FloerTheory.NegativeDefinite.TraceSquare
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherNotions.QuadraticCorrection

variable {R G : Type} [CommRing R] [AddCommGroup G] [Module R G]

variable (R) in
/-- The value of a coboundary on a disc, with the rim as a segment. -/
theorem discValue_coboundary_seg {X : Type} [TopologicalSpace X] (θ : singularCochain X G 1)
    {D : C(closedBall (0 : ℂ) 1, X)} {l : C(ℝ, X)}
    (h : ∀ t, D (discRim (Circle.exp (2 * π * t))) = l t) :
    discValue (singularCoboundary R X G 1 θ) D = θ (seg l 0 1) := by
  rw [discValue_coboundary, loopValue]
  refine congrArg θ (seg_eq_ofPath l 0 1 _ fun t => ?_).symm
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add]
  rw [← h]
  show D (discRim (Circle.exp _)) = D (discRim (Circle.exp _))
  congr 3
  ring

instance : ContractibleSpace ↥fullHandle :=
  ((convex_closedBall (0 : Plane) 1).prod (convex_closedBall (0 : Plane) 1)).contractibleSpace
    ⟨(0, 0), mem_closedBall_self zero_le_one, mem_closedBall_self zero_le_one⟩

theorem toComplex_circlePoint (t : ℝ) :
    Complex.orthonormalBasisOneI.repr.symm (circlePoint t : Plane) = Circle.exp (2 * π * t) := by
  rw [Complex.orthonormalBasisOneI_repr_symm_apply, coe_circlePoint, Circle.coe_exp,
    Complex.exp_mul_I]
  simp

/-- The first disc of the handle at a point of the rim of the second one. -/
def firstDisc : C(closedBall (0 : ℂ) 1, ↥fullHandle) :=
  ⟨fun c => ⟨(Complex.orthonormalBasisOneI.repr c, unitVector), by
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 c.2, circlePoint_mem_closedBall 0⟩, by fun_prop⟩

theorem firstDisc_rim (t : ℝ) : firstDisc (discRim (Circle.exp (2 * π * t))) = rimLoop t :=
  Subtype.ext (Prod.ext (by
    show Complex.orthonormalBasisOneI.repr (Circle.exp (2 * π * t) : ℂ) = (circlePoint t : Plane)
    rw [← toComplex_circlePoint, LinearIsometryEquiv.apply_symm_apply]) rfl)

/-- The second disc of the handle at a point of the rim of the first one. -/
def secondDisc : C(closedBall (0 : ℂ) 1, ↥fullHandle) :=
  ⟨fun c => ⟨(unitVector, Complex.orthonormalBasisOneI.repr c), circlePoint_mem_closedBall 0, by
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 c.2⟩, by fun_prop⟩

theorem secondDisc_rim (t : ℝ) : secondDisc (discRim (Circle.exp (2 * π * t))) = coreLoop t :=
  Subtype.ext (Prod.ext rfl (by
    show Complex.orthonormalBasisOneI.repr (Circle.exp (2 * π * t) : ℂ) = (circlePoint t : Plane)
    rw [← toComplex_circlePoint, LinearIsometryEquiv.apply_symm_apply]))

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W}

theorem toBidisc_firstDisc (c : closedBall (0 : ℂ) 1) :
    toBidisc (firstDisc c) = (c, ⟨1, by simp⟩) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · exact LinearIsometryEquiv.symm_apply_apply _ _
  · refine (toComplex_circlePoint 0).trans ?_
    simp

theorem toBidisc_secondDisc (c : closedBall (0 : ℂ) 1) :
    toBidisc (secondDisc c) = (⟨1, by simp⟩, c) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · refine (toComplex_circlePoint 0).trans ?_
    simp
  · exact LinearIsometryEquiv.symm_apply_apply _ _

/-- A cochain vanishes on a disc in a set on which it vanishes. -/
theorem discValue_eq_zero {X : Type} [TopologicalSpace X] {y : singularCochain X G 2} {S : Set X}
    (hy : IsVanishingOn y S) {D : C(closedBall (0 : ℂ) 1, X)} (hD : ∀ c, D c ∈ S) :
    discValue y D = 0 := by
  have h : singularCochainMap ℤ G 2 D y = 0 := funext fun σ => by
    rw [singularCochainMap_apply]
    exact hy _ fun _ => hD _
  rw [← ContinuousMap.comp_id D, ← discValue_map ℤ, h, discValue, Finsupp.linearCombination_zero,
    LinearMap.zero_apply]

variable (R) in
/-- The value of a cocycle on a disc does not change in a family whose rims stay where the cocycle
vanishes. -/
theorem discValue_eq_of_rim {X : Type} [TopologicalSpace X] {y : singularCochain X G 2}
    (hy : singularCoboundary R X G 2 y = 0) {S : Set X} (hyS : IsVanishingOn y S)
    (H : C(unitInterval × closedBall (0 : ℂ) 1, X)) (hH : ∀ s z, H (s, discRim z) ∈ S) :
    discValue y (H.comp ⟨fun a => (0, a), by fun_prop⟩) =
      discValue y (H.comp ⟨fun a => (1, a), by fun_prop⟩) := by
  have h0 : singularCoboundary R ↥S G 1 (0 : singularCochain ↥S G 1) =
      singularCochainMap R G 2 (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, X)) y := by
    rw [map_zero]
    refine funext fun σ => (hyS _ fun s => ?_).symm
    exact (toMap σ s).2
  have h := discValue_sub_eq_of_homotopy R hy h0 H
    ⟨fun p => ⟨H (p.1, discRim p.2), hH p.1 p.2⟩, by fun_prop⟩ fun _ _ => rfl
  simpa [loopValue] using h

variable (R) in
/-- The value on a simplex of the bidisc read in a handle. -/
theorem apply_affineSimplex_comp (y : singularCochain W G 2) (e : C(↥fullHandle, W))
    (g : C(Plane, ↥fullHandle)) (P : Fin 3 → Plane) :
    y (affineSimplex (e.comp g) P) = singularCochainMap R G 2 e y (affineSimplex g P) := by
  rw [singularCochainMap_apply]
  exact congrArg y (ext_toMap fun _ => rfl)

variable [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {b : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- The map of the ball. -/
theorem ballMap_apply (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) : ballMap φ p = b p :=
  (hW.1 p).symm

/-- The map of a handle. -/
theorem handleMap_apply (hW : Kirby.IsTwoHandlebodyData oW T φ b η) (i : Fin m)
    (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) : handleMap φ i q = η i (q.1, q.2) :=
  (hW.2.1 i q).symm

theorem handleMap_mem_cocores_iff (hW : Kirby.IsTwoHandlebodyData oW T φ b η) (i : Fin m)
    (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
    handleMap φ i q ∈ SpinSurface.cocores η ↔ (q.1 : ℂ) = 0 := by
  rw [handleMap_apply hW]
  exact SpinSurface.handle_mem_cocores_iff hW ⟨q.1.2, q.2.2⟩

/-- **The first factor of the box.** -/
theorem apply_frontMap (hW : Kirby.IsTwoHandlebodyData oW T φ b η) {w : singularCochain W G 2}
    (hw : singularCoboundary R W G 2 w = 0) (hwC : IsVanishingOn w (SpinSurface.cocores η)ᶜ)
    (i : Fin m) {r : ℝ} (hr : r ∈ Ioo (3 / 4 : ℝ) 1) :
    w (affineSimplex ((planeHandle φ i).comp (frontMap hr)) ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) =
      -capValue φ w i := by
  obtain ⟨θ, hθ⟩ := exists_coboundary_eq R (y := singularCochainMap R G 2 (planeHandle φ i) w)
    (by rw [← singularCochainMap_singularCoboundary, hw, map_zero])
  have hv : IsVanishingOn (singularCoboundary R ↥fullHandle G 1 θ) offDisc := fun σ hσ => by
    rw [hθ, singularCochainMap_apply]
    exact hwC _ fun s hs => hσ s ((planeHandle_mem_cocores_iff hW i _).1 hs)
  rw [apply_affineSimplex_comp R w, ← hθ, singularCoboundary_frontMap hr hv,
    ← discValue_coboundary_seg R θ firstDisc_rim, hθ, discValue_map]
  let H : C(unitInterval × closedBall (0 : ℂ) 1, W) := (handleMap φ i).comp
    ⟨fun p => (p.2, ⟨((p.1 : ℝ) : ℂ), by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg p.1.2.1]
      exact p.1.2.2⟩), by fun_prop⟩
  have h := discValue_eq_of_rim R hw hwC H fun s z hn =>
    z.coe_ne_zero ((handleMap_mem_cocores_iff hW i _).1 hn)
  have h1 : discValue w ((ballMap φ).comp (coneDisc T i 0)) = 0 := discValue_eq_zero hwC fun c => by
    rw [ContinuousMap.comp_apply, ballMap_apply hW]
    exact SpinSurface.ball_notMem_cocores hW (coneDisc T i 0 c).2
  rw [capValue, h1, zero_sub, neg_neg]
  refine Eq.trans (congrArg (discValue w) (ContinuousMap.ext fun c => ?_))
    (h.symm.trans (congrArg (discValue w) (ContinuousMap.ext fun c => ?_)))
  · show handleMap φ i (toBidisc (firstDisc c)) = handleMap φ i _
    rw [toBidisc_firstDisc]
    exact congrArg (handleMap φ i) (Prod.ext rfl (Subtype.ext (by simp)))
  · exact congrArg (handleMap φ i) (Prod.ext rfl (Subtype.ext (by simp)))

variable (R) in
/-- The value on the discs across a tube does not depend on their radius. -/
theorem discValue_crossDisc (hW : Kirby.IsTwoHandlebodyData oW T φ b η) {x : singularCochain W G 2}
    (hx : singularCoboundary R W G 2 x = 0) (hxb : IsVanishingOn x ((𝓡∂ 4).boundary W)) (i : Fin m)
    {r : ℝ} (hr : 1 ≤ r) : discValue x ((ballMap φ).comp (crossDisc T i r)) = crossValue φ x i := by
  let H : C(unitInterval × closedBall (0 : ℂ) 1, W) := (ballMap φ).comp
    ⟨fun p => ⟨T i (0, ((r + p.1 * (2 - r) : ℝ) : ℂ) * p.2), sphere_subset_closedBall
      (T i (0, ((r + p.1 * (2 - r) : ℝ) : ℂ) * p.2)).2⟩, (continuous_subtype_val.comp
        ((T.contMDiff i).continuous.comp (by fun_prop))).subtype_mk _⟩
  have h := discValue_eq_of_rim R hx hxb H fun s z => by
    show ballMap φ _ ∈ _
    rw [ballMap_apply hW]
    refine ball_mem_boundary (SpinSurface.isHandleMaps hW) (T.apply_mem_exterior_iff.2 ?_)
    have h1 : 1 ≤ r + s * (2 - r) := by nlinarith [s.2.1, s.2.2]
    rw [norm_mul, show ‖((discRim z : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 from z.norm_coe, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact h1
  rw [crossValue]
  refine Eq.trans (congrArg (discValue x) (ContinuousMap.ext fun c => ?_))
    (h.trans (congrArg (discValue x) (ContinuousMap.ext fun c => ?_)))
  · refine congrArg (ballMap φ) (Subtype.ext ?_)
    show (T i (0, (r : ℂ) * c) : EuclideanSpace ℝ (Fin 4)) =
      T i (0, ((r + (0 : unitInterval) * (2 - r) : ℝ) : ℂ) * c)
    simp
  · refine congrArg (ballMap φ) (Subtype.ext ?_)
    show (T i (0, ((r + (1 : unitInterval) * (2 - r) : ℝ) : ℂ) * c) : EuclideanSpace ℝ (Fin 4)) =
      T i (0, ((2 : ℝ) : ℂ) * c)
    simp

/-- **The second factor of the box.** -/
theorem apply_backMap (hW : Kirby.IsTwoHandlebodyData oW T φ b η) {x : singularCochain W G 2}
    (hx : singularCoboundary R W G 2 x = 0) {O : Set W} (hbO : (𝓡∂ 4).boundary W ⊆ O)
    (hxO : IsVanishingOn x O) (i : Fin m) {r : ℝ} (hr : r ∈ Ioo (3 / 4 : ℝ) 1)
    (hrO : ∀ q : ↥fullHandle, r ≤ ‖(q : Plane × Plane).2‖ → planeHandle φ i q ∈ O) :
    x (affineSimplex ((planeHandle φ i).comp (backMap hr)) ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) -
        x (affineSimplex ((planeHandle φ i).comp (backMap hr)) ![!₂[0, 0], !₂[0, 1], !₂[1, 1]]) =
      crossValue φ x i := by
  obtain ⟨θ, hθ⟩ := exists_coboundary_eq R (y := singularCochainMap R G 2 (planeHandle φ i) x)
    (by rw [← singularCochainMap_singularCoboundary, hx, map_zero])
  have hv : IsVanishingOn (singularCoboundary R ↥fullHandle G 1 θ) (outerPart r) := fun σ hσ => by
    rw [hθ, singularCochainMap_apply]
    exact hxO _ fun s => hrO _ (hσ s)
  rw [apply_affineSimplex_comp R x, apply_affineSimplex_comp R x, ← hθ,
    singularCoboundary_backMap hr hv, ← discValue_coboundary_seg R θ secondDisc_rim, hθ,
    discValue_map, ← discValue_crossDisc R hW hx (hxO.mono hbO) i le_rfl]
  refine congrArg (discValue x) (ContinuousMap.ext fun c => ?_)
  show handleMap φ i (toBidisc (secondDisc c)) = ballMap φ _
  rw [toBidisc_secondDisc, handleMap_apply hW, ballMap_apply hW]
  have h1 := (SpinSurface.isHandleMaps hW).ball_tube i 0 (mem_closedBall_zero_iff.1 c.2)
  rw [Circle.exp_zero] at h1
  show η i (1, c) = b (T i (0, ((1 : ℝ) : ℂ) * c))
  simpa using h1.symm

end FurtherNotions.QuadraticCorrection

end
