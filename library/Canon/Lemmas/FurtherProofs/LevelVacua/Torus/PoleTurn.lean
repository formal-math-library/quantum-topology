/-
The eigenvalue of the turn of a pole.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.PointTurn
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Basic

/-!
# The turn of a pole

The twist of the sphere by a full turn near the south pole, in the vacua of a level, is the
exponential of the conformal weight of the label there.

## Main definitions and results

* `LevelVacua.poleMotion`: the turns of the sphere from the identity to the twist.
* `LevelVacua.IsVacuaIdentification.map_poleTurn`: the eigenvalue.
-/

noncomputable section

open Filter Topology BordismB BordismB.MarkedSurface BordismB.SphereTorus
open FarTopology.ConformalBlocks
open FarTopology (PoleSphere.UnitSphere PoleSphere.chart PoleSphere.chart_apply)
open FarTopology.PlumbedTorus (rotate rotateVec rotate_rotate contMDiff_rotate sphereCurve)
open FarTopology.RoundSphere (Sign neg)
open scoped Manifold ContDiff

attribute [local instance] FarTopology.RoundSphere.fact_finrank

namespace LevelVacua

/-- In the coordinate at either pole a turn of the sphere is a rotation. -/
theorem chart_rotate (f : ℝ → ℝ) (σ : Sign) (p : PoleSphere.UnitSphere) :
    PoleSphere.chart σ (rotate f p) =
      Complex.exp (((σ * f (p.1 2) : ℝ) : ℂ) * Complex.I) * PoleSphere.chart σ p := by
  rw [PoleSphere.chart_apply, PoleSphere.chart_apply, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← mul_div_assoc]
  show (((rotateVec f p.1 0 : ℝ) : ℂ) + ((σ : ℝ) : ℂ) * (rotateVec f p.1 1 : ℝ) *
    Complex.I) / _ = _
  congr 1
  rcases σ.2 with e | e <;> rw [e] <;>
    simp [rotateVec, Complex.ofReal_sin, Complex.ofReal_cos] <;>
    linear_combination -Complex.sin (f (p.1 2) : ℂ) * (p.1 1 : ℂ) * Complex.I_sq

/-- The angle at the height `x` of the turn at the time `τ`: it vanishes away from the south
pole. -/
def poleAngle (τ x : ℝ) : ℝ :=
  τ * (FarTopology.PlumbedTorus.capAngle neg x - 2 * Real.pi)

/-- The angle is smooth in the time and the height. -/
theorem contDiff_poleAngle : ContDiff ℝ ∞ fun q : ℝ × ℝ => poleAngle q.1 q.2 :=
  contDiff_fst.mul
    (((FarTopology.PlumbedTorus.contDiff_capAngle neg).comp contDiff_snd).sub contDiff_const)

/-- Away from the south pole the angle vanishes. -/
theorem poleAngle_of_ge (τ : ℝ) {x : ℝ} (h : -(4 / 5) ≤ x) : poleAngle τ x = 0 := by
  rw [poleAngle, FarTopology.PlumbedTorus.capAngle, Real.smoothTransition.one_of_one_le,
    Real.smoothTransition.one_of_one_le]
  · ring
  · simp only [neg]; linarith
  · simp only [neg]; linarith

/-- Near the south pole the turn is rigid. -/
theorem poleAngle_of_le (τ : ℝ) {x : ℝ} (h : x ≤ -(9 / 10)) :
    poleAngle τ x = -(2 * Real.pi * τ) := by
  rw [poleAngle, FarTopology.PlumbedTorus.capAngle, Real.smoothTransition.zero_of_nonpos,
    Real.smoothTransition.zero_of_nonpos]
  · ring
  · simp only [neg]; linarith
  · simp only [neg]; linarith

/-- The turns of the sphere from the identity to the twist near the south pole. -/
def poleMotion (τ : ℝ) : PoleSphere.UnitSphere ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ PoleSphere.UnitSphere where
  toFun := rotate (poleAngle τ)
  invFun := rotate fun x => -poleAngle τ x
  left_inv := rotate_rotate _ _ fun _ => rfl
  right_inv := rotate_rotate _ _ fun _ => (neg_neg _).symm
  contMDiff_toFun := contMDiff_rotate (contDiff_poleAngle.comp (contDiff_prodMk_right τ))
  contMDiff_invFun := contMDiff_rotate (contDiff_poleAngle.comp (contDiff_prodMk_right τ)).neg

/-- Away from the south pole nothing moves. -/
theorem poleMotion_of_ge (τ : ℝ) {p : PoleSphere.UnitSphere} (h : -(4 / 5) ≤ p.1 2) :
    poleMotion τ p = p := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  show rotateVec (poleAngle τ) p.1 i = p.1 i
  fin_cases i <;> simp [rotateVec, poleAngle_of_ge τ h]

/-- The motion begins at the identity. -/
theorem poleMotion_zero (p : PoleSphere.UnitSphere) : poleMotion 0 p = p := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  show rotateVec (poleAngle 0) p.1 i = p.1 i
  fin_cases i <;> simp [rotateVec, poleAngle]

/-- The motion ends at the twist. -/
theorem poleMotion_one : poleMotion 1 = poleTurn.1 := by
  refine Diffeomorph.ext fun p => Subtype.ext (PiLp.ext fun i => ?_)
  show rotateVec (poleAngle 1) p.1 i = rotateVec (FarTopology.PlumbedTorus.capAngle neg) p.1 i
  fin_cases i <;> simp [rotateVec, poleAngle]

/-- The turns are smooth in the time and the point. -/
theorem contMDiff_poleMotion : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
    fun q : ℝ × PoleSphere.UnitSphere => poleMotion q.1 q.2 := by
  have h : ∀ i, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 i := fun i =>
    contDiff_euclidean.1 contDiff_snd i
  have ha : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => poleAngle q.1 (q.2 2) :=
    contDiff_poleAngle.comp (contDiff_fst.prodMk (h 2))
  have hr : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      rotateVec (poleAngle q.1) q.2 := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact ((Real.contDiff_cos.comp ha).mul (h 0)).sub ((Real.contDiff_sin.comp ha).mul (h 1))
    · exact ((Real.contDiff_sin.comp ha).mul (h 0)).add ((Real.contDiff_cos.comp ha).mul (h 1))
    · exact h 2
  refine ContMDiff.codRestrict_sphere (hr.contMDiff.comp
    (contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd))) _

/-- The turns preserve the orientation. -/
theorem preserves_poleMotion (τ : ℝ) :
    (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) (poleMotion τ) := by
  have : PreconnectedSpace PoleSphere.UnitSphere := FarTopology.RoundSphere.preconnectedSpace_sphere
  rcases Manifold.Orientation.preserves_or_neg_of_diffeomorph (Manifold.sphereOrientation 2)
    (Manifold.sphereOrientation 2) (poleMotion τ) with h | h
  · exact h
  · have he : poleMotion τ =ᶠ[𝓝 north] id := by
      have hopen : IsOpen {x : PoleSphere.UnitSphere | (0 : ℝ) < x.1 2} :=
        isOpen_lt continuous_const (by fun_prop)
      filter_upwards [hopen.mem_nhds (show (0 : ℝ) < north.1 2 by norm_num [north])] with x hx
        using poleMotion_of_ge τ (by have : (0 : ℝ) < x.1 2 := hx; linarith)
    exact (((Manifold.Orientation.preservesAt_id _ north).congr_of_eventuallyEq he.symm).not_neg
      (h north)).elim

open Classical in
/-- The numbers of turns about the points: one at the south pole. -/
def poleTurns : PointIndex poleSphere 1 → ℤ :=
  Pi.single (Sum.inl (southPoint 0 ∅ _)) 1

/-- At the south pole the number is one. -/
theorem poleTurns_south : poleTurns (.inl (southPoint 0 ∅ _)) = 1 := by
  simp [poleTurns]

/-- At the other points the number is zero. -/
theorem poleTurns_of_ne {i : PointIndex poleSphere 1} (h : i ≠ .inl (southPoint 0 ∅ _)) :
    poleTurns i = 0 := by
  simp [poleTurns, h]

/-- **The turns of the sphere turn the coordinate at the south pole.** -/
theorem isTurning_poleMotion : PointedCurve.IsTurning (S := poleSphere)
    (sphereCurve fun _ => planeRay 0) poleMotion fun i => 2 * Real.pi * poleTurns i := by
  let c : PointedCurve poleSphere 1 := sphereCurve fun _ => planeRay 0
  have hid : ∀ (τ : ℝ) (i), poleTurns i = 0 →
      -(4 / 5 : ℝ) < (c.point i : PoleSphere.UnitSphere).1 2 →
      poleMotion τ (c.point i) = c.point i ∧ ∀ᶠ y in 𝓝 (c.point i), c.coord i (poleMotion τ y) =
        PointedCurve.turnFactor (2 * Real.pi * poleTurns i) τ * c.coord i y := by
    intro τ i h0 h
    refine ⟨poleMotion_of_ge τ h.le, ?_⟩
    have hopen : IsOpen {x : PoleSphere.UnitSphere | (-(4 / 5) : ℝ) < x.1 2} :=
      isOpen_lt continuous_const (by fun_prop)
    filter_upwards [hopen.mem_nhds h] with y hy
    rw [poleMotion_of_ge τ hy.le, h0]
    simp [PointedCurve.turnFactor]
  have key : ∀ (τ : ℝ) (i), poleMotion τ (c.point i) = c.point i ∧
      ∀ᶠ y in 𝓝 (c.point i), c.coord i (poleMotion τ y) =
        PointedCurve.turnFactor (2 * Real.pi * poleTurns i) τ * c.coord i y := by
    rintro τ (p | i)
    · rcases FarTopology.PlumbedTorus.sphere_points_cases _ p with rfl | rfl
      · refine hid τ _ (poleTurns_of_ne fun e => north_ne_south
          (congrArg Subtype.val (Sum.inl_injective e))) ?_
        show -(4 / 5 : ℝ) < north.1 2
        norm_num [north]
      · have hs : c.coord (.inl (southPoint 0 ∅ _)) = PoleSphere.chart neg :=
          congrArg _ (FarTopology.PlumbedTorus.sphereCoord_south _)
        have hopen : IsOpen {x : PoleSphere.UnitSphere | x.1 2 < (-(9 / 10) : ℝ)} :=
          isOpen_lt (by fun_prop) continuous_const
        refine ⟨?_, ?_⟩
        · refine Subtype.ext (PiLp.ext fun i => ?_)
          show rotateVec (poleAngle τ) south.1 i = south.1 i
          fin_cases i <;> simp [rotateVec, south]
        · filter_upwards [hopen.mem_nhds (show south.1 2 < (-(9 / 10) : ℝ) by norm_num [south])]
            with y hy
          rw [hs, poleTurns_south]
          refine (chart_rotate _ neg y).trans ?_
          rw [poleAngle_of_le τ hy.le, PointedCurve.turnFactor]
          simp [neg]
    · refine hid τ _ (poleTurns_of_ne Sum.inr_ne_inl) ?_
      show -(4 / 5 : ℝ) < FarTopology.PlumbedTorus.equatorPoint.1 2
      have h : Real.pi * (2 : ℝ)⁻¹ = Real.pi / 2 := by ring
      simp [FarTopology.PlumbedTorus.equatorPoint, coe_sphPt, h]
  exact ⟨contMDiff_poleMotion, preserves_poleMotion, fun τ i => (key τ i).1,
    fun τ i => (key τ i).2⟩

variable {D : LevelData} {V : BordismB.ModularFunctor D.Label} {e : SectionIdentification V}

/-- **A full turn at the south pole** acts by the exponential of the conformal weight. -/
theorem IsVacuaIdentification.map_poleTurn (hV : IsVacuaIdentification V e)
    (l : poleSphere.points → D.Label) (x : V.obj (Labeled.mk poleSphere l)) :
    V.map (fixHom poleTurn poleTurn_apply l) x =
      Complex.exp (2 * Real.pi * Complex.I * D.conformalWeight (l (southPoint 0 ∅ _))) • x := by
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℤ
      (Labeled.mk poleSphere l).toMarkedSurface.surface.carrier ℤ 1) :=
    subsingleton_cohomology_standardSphere 0
  have h := hV.map_of_isTurning (X := Labeled.mk poleSphere l) isTurning_poleMotion
    (fun x => poleMotion_zero x) (f := poleTurn) poleMotion_one (fixHom poleTurn poleTurn_apply l)
    rfl x
  have hs : ∑ i, poleTurns i * D.conformalWeight (pointWeight D l i) =
      D.conformalWeight (l (southPoint 0 ∅ _)) := by
    refine (Fintype.sum_eq_single (Sum.inl (southPoint 0 ∅ _)) fun i hi => ?_).trans ?_
    · rw [poleTurns_of_ne hi, Int.cast_zero, zero_mul]
    · refine (congrArg (fun n : ℤ => (n : ℝ) * D.conformalWeight (l (southPoint 0 ∅ _)))
        poleTurns_south).trans ?_
      rw [Int.cast_one, one_mul]
  refine h.trans (congrArg (fun r : ℝ => (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * r) *
    Complex.exp (-((Real.pi : ℂ) * Complex.I * D.centralCharge * (0 : ℤ)) / 4)) • x) hs |>.trans ?_)
  simp

end LevelVacua

end
