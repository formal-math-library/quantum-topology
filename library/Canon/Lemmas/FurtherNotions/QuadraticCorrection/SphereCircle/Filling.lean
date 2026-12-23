/-
The product of the 2-sphere and the disc, placed in Euclidean space.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.FlatHalfSpace
import Canon.Lemmas.Kirby.ZeroTraceUnknot
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# `S² × D²` as a 2-handlebody

The product of the 2-sphere and the disc, charted over the half-space of dimension 4, lies in
`ℝ⁴ = ℝ × ℝ³` as the points `(2 + a, (2 + b) y)`, from which it gets its orientation.

## Main definitions

* `FurtherNotions.SphereDisc.Filling`: the manifold.
* `FurtherNotions.SphereDisc.place`: its place in `ℝ⁴`.
* `FurtherNotions.SphereDisc.orientation`: its orientation.
* `FurtherNotions.SphereDisc.fillingHomeomorph`: it is the trace of the unknot with framing zero.
-/

open Metric Set Function Module Kirby Kirby.UnknotZeroTrace
open FloerAnalysis.FlatHalfSpace (imagPart imagPart_apply)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.SphereDisc

/-- The coordinates of `ℝ² × ℝ²` as those of `ℝ⁴`, the first one of the disc in front. -/
def coordEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun := Sum.elim ![1, 2] ![0, 3]
  invFun := ![Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inr 1]
  left_inv := by decide
  right_inv := by decide

/-- The product `S² × D²`, charted over the half-space. -/
abbrev Filling : Type := Manifold.EuclideanProdOverHalfSpace coordEquiv rfl Space

instance : IsManifold (𝓡∂ 4) ∞ Filling :=
  Manifold.EuclideanProdOverHalfSpace.instIsManifold coordEquiv rfl Space

/-- The identity of `S² × D²`. -/
def toFilling : Space ≃ₘ^∞⟮(𝓡 2).prod (𝓡∂ 2), 𝓡∂ 4⟯ Filling :=
  Manifold.EuclideanProdOverHalfSpace.diffeomorph coordEquiv rfl Space ∞

/-- The trace of the great circle with framing zero is `S² × D²`. -/
def fillingHomeomorph : Trace (attachingMap (Knot.SphereTube.tube 0)) ≃ₜ Filling :=
  traceHomeomorph.trans toFilling.toHomeomorph

/-- The point `(2 + a, (2 + b) y)` of `ℝ⁴`. -/
def placeVec (w : R3 × R2) : R4 :=
  !₂[2 + w.2 0, (2 + w.2 1) * w.1 0, (2 + w.2 1) * w.1 1, (2 + w.2 1) * w.1 2]

/-- The coordinates of a point of `ℝ⁴`. -/
def placeBack (x : R4) : R3 × R2 :=
  (‖imagPart x‖⁻¹ • imagPart x, !₂[x 0 - 2, ‖imagPart x‖ - 2])

/-- The place of `S² × D²` in `ℝ⁴`. -/
def place (x : Filling) : R4 := placeVec (coords (toFilling.symm x))

theorem imagPart_placeVec (w : R3 × R2) : imagPart (placeVec w) = (2 + w.2 1) • w.1 := by
  ext i
  fin_cases i <;> simp [placeVec, imagPart_apply]

theorem abs_coord_le (d : Disc) (i : Fin 2) : |d.val i| ≤ 1 := by
  have h := (EuclideanSpace.norm_sq_eq d.val).symm
  have h1 := pow_le_one₀ (n := 2) (norm_nonneg _) d.norm_val_le
  rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h
  refine (sq_le_one_iff_abs_le_one _).1 ?_
  fin_cases i
  · show d.val 0 ^ 2 ≤ 1
    nlinarith [sq_nonneg (d.val 1)]
  · show d.val 1 ^ 2 ≤ 1
    nlinarith [sq_nonneg (d.val 0)]

theorem norm_imagPart_place (x : Space) :
    ‖imagPart (placeVec (coords x))‖ = 2 + x.2.val 1 ∧ 0 < 2 + x.2.val 1 := by
  have h := (abs_le.1 (abs_coord_le x.2 1)).1
  have h0 : 0 < 2 + x.2.val 1 := by linarith
  refine ⟨?_, h0⟩
  rw [imagPart_placeVec, norm_smul, show (coords x).1 = x.1.1 from rfl,
    mem_sphere_zero_iff_norm.1 x.1.2, mul_one]
  exact Real.norm_of_nonneg h0.le

theorem placeBack_placeVec (x : Space) : placeBack (placeVec (coords x)) = coords x := by
  obtain ⟨h, h0⟩ := norm_imagPart_place x
  unfold placeBack
  rw [h]
  refine Prod.ext ?_ ?_
  · show (2 + x.2.val 1)⁻¹ • imagPart (placeVec (coords x)) = _
    rw [imagPart_placeVec]
    exact inv_smul_smul₀ h0.ne' _
  · ext i
    fin_cases i <;> simp [placeVec, coords]

theorem contDiff_placeVec : ContDiff ℝ ∞ placeVec := by
  have h1 : ∀ i : Fin 3, ContDiff ℝ ∞ fun w : R3 × R2 => w.1 i := fun i =>
    (contDiff_piLp_apply (p := 2)).comp contDiff_fst
  have h2 : ∀ i : Fin 2, ContDiff ℝ ∞ fun w : R3 × R2 => w.2 i := fun i =>
    (contDiff_piLp_apply (p := 2)).comp contDiff_snd
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.add (h2 0)
  · exact (contDiff_const.add (h2 1)).mul (h1 0)
  · exact (contDiff_const.add (h2 1)).mul (h1 1)
  · exact (contDiff_const.add (h2 1)).mul (h1 2)

theorem contMDiff_place : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ place :=
  contDiff_placeVec.contMDiff.comp (contMDiff_coords.comp toFilling.symm.contMDiff)

theorem place_injective : Injective place := fun x y h => by
  have h1 := congrArg placeBack h
  rw [place, place, placeBack_placeVec, placeBack_placeVec] at h1
  exact toFilling.symm.injective (Prod.ext (Subtype.ext (congrArg Prod.fst h1))
    (Disc.ext (congrArg Prod.snd h1)))

theorem mfderiv_coords_injective (x : Space) :
    Injective (mfderiv ((𝓡 2).prod (𝓡∂ 2)) 𝓘(ℝ, R3 × R2) coords x) := by
  have : Fact (finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine (injective_iff_map_eq_zero _).2 fun v h0 => ?_
  have hc := (contMDiff_coords.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  have h1 := ((ContinuousLinearMap.fst ℝ R3 R2).hasFDerivAt (x := coords x)).hasMFDerivAt.comp x hc
  have h2 := ((ContinuousLinearMap.snd ℝ R3 R2).hasFDerivAt (x := coords x)).hasMFDerivAt.comp x hc
  have h3 : HasMFDerivAt ((𝓡 2).prod (𝓡∂ 2)) 𝓘(ℝ, R3) (fun y : Space => (y.1 : R3)) x _ :=
    (((contMDiff_coe_sphere (E := R3) (n := 2) (m := ∞)).mdifferentiableAt (x := x.1)
      (by simp)).hasMFDerivAt).comp x (hasMFDerivAt_fst x)
  have hv : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, R2) Disc.val x.2
      (SeifertSurface.GreatCircleDisc.dProj x.2) :=
    SeifertSurface.GreatCircleDisc.hasMFDerivAt_planeProj x.2
  have h4 : HasMFDerivAt ((𝓡 2).prod (𝓡∂ 2)) 𝓘(ℝ, R2) (fun y : Space => y.2.val) x _ :=
    hv.comp x (hasMFDerivAt_snd x)
  have e1 := congrArg (fun D => D v) (hasMFDerivAt_unique h1 h3)
  have e2 := congrArg (fun D => D v) (hasMFDerivAt_unique h2 h4)
  have e1' : mfderiv (𝓡 2) 𝓘(ℝ, R3) ((↑) : sphere (0 : R3) 1 → R3) x.1 v.1 = 0 :=
    e1.symm.trans (congrArg Prod.fst h0)
  have e2' : SeifertSurface.GreatCircleDisc.dProj x.2 v.2 = 0 :=
    e2.symm.trans (congrArg Prod.snd h0)
  refine Prod.ext ?_ ?_
  · exact (injective_iff_map_eq_zero _).1
      (injective_mvfderiv_subtypeVal_sphere (E := R3) (n := 2) x.1) _ e1'
  · exact (injective_iff_map_eq_zero _).1 (SeifertSurface.GreatCircleDisc.dProj_injective x.2) _ e2'

theorem differentiableAt_placeBack {x : R4} (hx : imagPart x ≠ 0) :
    DifferentiableAt ℝ placeBack x := by
  have h1 : DifferentiableAt ℝ (fun x : R4 => ‖imagPart x‖) x :=
    (imagPart.differentiableAt).norm ℝ hx
  refine ((h1.inv (norm_ne_zero_iff.2 hx)).smul imagPart.differentiableAt).prodMk ?_
  rw [differentiableAt_piLp]
  intro i
  fin_cases i
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).differentiableAt).sub_const _
  · exact h1.sub_const _

theorem mfderiv_place_bijective (x : Filling) :
    Bijective (mfderiv (𝓡∂ 4) (𝓡 4) place x) := by
  have hinj : Injective (mfderiv (𝓡∂ 4) (𝓡 4) place x) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h, h0⟩ := norm_imagPart_place (toFilling.symm x)
    have hx : imagPart (place x) ≠ 0 := norm_ne_zero_iff.1 (h.trans_ne h0.ne')
    have h1 := (differentiableAt_placeBack hx).hasFDerivAt.hasMFDerivAt.comp x
      (contMDiff_place.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
    have h2 := (contMDiff_coords.mdifferentiableAt (x := toFilling.symm x)
      (by simp)).hasMFDerivAt.comp x
        (toFilling.symm.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
    rw [show placeBack ∘ place = coords ∘ toFilling.symm from
      funext fun x => placeBack_placeVec _] at h1
    have e := congrArg (fun D => D v) (hasMFDerivAt_unique h1 h2)
    have e' : mfderiv ((𝓡 2).prod (𝓡∂ 2)) 𝓘(ℝ, R3 × R2) coords (toFilling.symm x)
        (mfderiv (𝓡∂ 4) ((𝓡 2).prod (𝓡∂ 2)) toFilling.symm x v) = 0 := by
      refine e.symm.trans ?_
      show fderiv ℝ placeBack (place x) (mfderiv (𝓡∂ 4) (𝓡 4) place x v) = 0
      rw [hv]
      exact map_zero _
    have e3 := (injective_iff_map_eq_zero _).1 (mfderiv_coords_injective _) _ e'
    exact (injective_iff_map_eq_zero _).1
      (toFilling.symm.mfderivToContinuousLinearEquiv (by simp) x).injective _ e3
  let D : R4 →L[ℝ] R4 := mfderiv (𝓡∂ 4) (𝓡 4) place x
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hinj⟩

/-- The orientation of `S² × D²` as a domain of `ℝ⁴`. -/
def orientation : Manifold.Orientation (𝓡∂ 4) Filling :=
  (Manifold.Orientation.euclidean 4).comap place (contMDiff_place.of_le (by simp))
    mfderiv_place_bijective

/-- The place of `S² × D²` in `ℝ⁴` preserves orientation. -/
theorem preserves_place : orientation.Preserves (Manifold.Orientation.euclidean 4) place :=
  Manifold.Orientation.preserves_comap _ _ _ _

end FurtherNotions.SphereDisc

end
