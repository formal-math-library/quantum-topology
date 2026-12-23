/-
The two sheets of a double.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Double.Basic

/-!
# The sheets of a double

A map into the open region that is doubled has two lifts to the double, exchanged by the reflection.
The field of the double is on the upper one a positive multiple of the old field.

## Main definitions and results

* `FurtherProofs.PropertyP.IsFold.lift`
* `FurtherProofs.PropertyP.IsFold.field_lift`
-/

noncomputable section

open Set Filter Topology Complex
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP.IsFold

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {E : N → ℂ} {r : ℝ} (H : IsFold n E r) {W : Type*} {ι : W → N}
  (h : ∀ w, |arg (-E (ι w))| < r)

/-- The lift of a map to the upper sheet. -/
def lift (w : W) : H.Double := H.pointOf (ι w) (√(r ^ 2 - arg (-E (ι w)) ^ 2)) (by
  rw [Real.sq_sqrt (sub_nonneg.2 (sq_le_sq' (neg_le_of_abs_le (h w).le)
    (le_of_abs_le (h w).le))), sub_add_cancel])

/-- The height of the upper sheet is positive. -/
theorem height_lift_pos (w : W) : 0 < H.height (H.lift h w) :=
  Real.sqrt_pos.2 (sub_pos.2 (sq_lt_sq' (neg_lt_of_abs_lt (h w)) (lt_of_abs_lt (h w))))

/-- The lift is injective when the map is. -/
theorem injective_lift (hι : Function.Injective ι) : Function.Injective (H.lift h) :=
  fun _ _ hw => hι (congrArg H.proj hw)

/-- A point of the upper sheet over a value of the map is a value of the lift. -/
theorem lift_eq {p : H.Double} (hp : 0 < H.height p) {w : W} (hw : ι w = H.proj p) :
    H.lift h w = p := by
  refine H.regularZero.ext_double hw ?_
  show √(r ^ 2 - arg (-E (ι w)) ^ 2) = H.height p
  rw [hw, ← H.height_sq p, Real.sqrt_sq hp.le]

variable [IsManifold (𝓡 n) ∞ N] [TopologicalSpace W] {m : ℕ}
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) W]

/-- The lift of a smooth map is smooth. -/
theorem contMDiff_lift (hι : ContMDiff (𝓡 m) (𝓡 n) ∞ ι) :
    ContMDiff (𝓡 m) (𝓡 n) ∞ (H.lift h) := by
  refine contMDiffOn_univ.1 (H.regularZero.contMDiffOn_iff_comp.2
    ⟨hι.contMDiffOn, fun w _ => ContMDiffAt.contMDiffWithinAt ?_⟩)
  have h1 : ContMDiffAt (𝓡 m) 𝓘(ℝ, ℝ) ∞ (fun v => arg (-E (ι v))) w :=
    (Manifold.contDiffAt_arg (neg_mem_slitPlane (H.norm_eq_one _)
      (H.ne_one (h w).le))).contMDiffAt.comp w ((H.contMDiff.comp hι).neg w)
  have h2 : ContMDiffAt (𝓡 m) 𝓘(ℝ, ℝ) ∞ (fun v => r ^ 2 - arg (-E (ι v)) ^ 2) w :=
    contMDiffAt_const.sub (h1.pow 2)
  exact ContMDiffAt.comp (g := Real.sqrt) w (Real.contDiffAt_sqrt (sub_pos.2
    (sq_lt_sq' (neg_lt_of_abs_lt (h w)) (lt_of_abs_lt (h w)))).ne').contMDiffAt h2

/-- The differential of the lift lies over that of the map. -/
theorem mfderiv_proj_lift (hι : ContMDiff (𝓡 m) (𝓡 n) ∞ ι) (w : W) (v : TangentSpace (𝓡 m) w) :
    mfderiv (𝓡 n) (𝓡 n) H.proj (H.lift h w) (mfderiv (𝓡 m) (𝓡 n) (H.lift h) w v) =
      mfderiv (𝓡 m) (𝓡 n) ι w v :=
  (DFunLike.congr_fun (mfderiv_comp w
    (H.regularZero.contMDiff_proj.mdifferentiableAt (by simp) : MDifferentiableAt _ _ _ _)
    ((H.contMDiff_lift h hι).mdifferentiableAt (by simp) : MDifferentiableAt _ _ _ w)) v).symm

/-- **The field on the upper sheet.** Where `X` is the image of a field `V`, the field of the double
is the image of the height times `V`. -/
theorem field_lift (hι : ContMDiff (𝓡 m) (𝓡 n) ∞ ι) {X : (x : N) → TangentSpace (𝓡 n) x}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) N)) {w : W}
    {v : TangentSpace (𝓡 m) w} (hv : X (ι w) = mfderiv (𝓡 m) (𝓡 n) ι w v) :
    H.field hX (H.lift h w) =
      mfderiv (𝓡 m) (𝓡 n) (H.lift h) w (H.height (H.lift h w) • v) := by
  refine H.regularZero.injective_mfderiv_proj (H.height_lift_pos h w).ne' ?_
  refine (H.mfderiv_proj_field hX _).trans (Eq.trans ?_ (H.mfderiv_proj_lift h hι w _).symm)
  rw [map_smul, ← hv]
  rfl

/-- **The field on the lower sheet.** Where `X` is the image of a field `V`, the field of the double
is the image of a negative multiple of `V`. -/
theorem field_reflection_lift (hι : ContMDiff (𝓡 m) (𝓡 n) ∞ ι)
    {X : (x : N) → TangentSpace (𝓡 n) x}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) N)) {w : W}
    {v : TangentSpace (𝓡 m) w} (hv : X (ι w) = mfderiv (𝓡 m) (𝓡 n) ι w v) :
    H.field hX (H.regularZero.reflection (H.lift h w)) =
      mfderiv (𝓡 m) (𝓡 n) (fun w => H.regularZero.reflection (H.lift h w)) w
        (-H.height (H.lift h w) • v) := by
  have h1 := H.mfderiv_reflection_field hX (H.lift h w)
  rw [H.field_lift h hι hX hv] at h1
  have h2 := mfderiv_comp w
    (H.regularZero.reflection.contMDiff.mdifferentiableAt (by simp) :
      MDifferentiableAt _ _ _ (H.lift h w))
    ((H.contMDiff_lift h hι).mdifferentiableAt (by simp) : MDifferentiableAt _ _ _ w)
  let A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡 m) (𝓡 n) (fun w => H.regularZero.reflection (H.lift h w)) w
  have h3 : A (H.height (H.lift h w) • v) =
      -H.field hX (H.regularZero.reflection (H.lift h w)) :=
    (DFunLike.congr_fun h2 (H.height (H.lift h w) • v)).trans h1
  exact (neg_eq_iff_eq_neg.2 h3).symm.trans ((map_neg A _).symm.trans
    (congrArg A (neg_smul (H.height (H.lift h w)) v).symm))

/-- The lift of a local diffeomorphism is one. -/
theorem isLocalDiffeomorph_lift {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) W] [IsManifold (𝓡 n) ∞ W] {ι : W → N}
    (h : ∀ w, |arg (-E (ι w))| < r) (hι : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ ι) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (H.lift h) := fun w => by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun v => H.contMDiff_lift h hι.contMDiff v) ?_
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) (H.lift h) w
  have h1 : Function.Injective A := fun v v' hv => by
    have h2 := H.mfderiv_proj_lift h hι.contMDiff w
    refine (hι.mfderivToContinuousLinearEquiv (by simp) w).injective ?_
    exact ((h2 v).symm.trans (congrArg _ hv)).trans (h2 v')
  exact ⟨h1, LinearMap.injective_iff_surjective (f := A.toLinearMap).1 h1⟩

end FurtherProofs.PropertyP.IsFold
