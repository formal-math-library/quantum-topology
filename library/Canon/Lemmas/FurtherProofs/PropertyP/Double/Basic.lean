/-
The double of a manifold along two levels of a map to the circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Double.Fold
import Canon.Lemmas.FurtherProofs.PropertyP.Double.LevelField
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.PropertyP.Double.Basic.Basic

/-!
# The double of a map to the circle

Let `E` be a map to the circle that can be folded at the angle `r` from `-1`.  The double of the
region where the angle `u` is at most `r` is the manifold of the points `(y, t)` with
`t² + u² = r²`.  It has a map to the circle of its own, `(t + iu) / r`, whose fibres are fibres of
`E`.

## Main results

* `FurtherProofs.PropertyP.IsFold.abs_arg_le`: on the double the angle is at most `r`.
* `FurtherProofs.PropertyP.IsFold.height_sq`: the equation of the double.
* `FurtherProofs.PropertyP.IsFold.norm_angle`: the map of the double to the circle has norm one.
* `FurtherProofs.PropertyP.IsFold.apply_proj`: the map `E` on the double, in terms of that of the
  double.
-/

noncomputable section

open Set Filter Topology Complex Bundle
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {E : N → ℂ} {r : ℝ}

namespace IsFold

variable (H : IsFold n E r)
include H

/-- On the double the angle is at most `r`. -/
theorem abs_arg_le (p : H.Double) : |arg (-E (H.proj p))| ≤ r := by
  rw [← squaredAngle_le_iff H.mem_Ioo (H.norm_eq_one _), ← sub_nonneg]
  exact (H.regularZero.height_sq p).symm ▸ sq_nonneg _

/-- The equation of the double. -/
theorem height_sq (p : H.Double) : H.height p ^ 2 = r ^ 2 - arg (-E (H.proj p)) ^ 2 := by
  rw [H.regularZero.height_sq p, squaredAngle_eq H.mem_Ioo]
  linarith [cos_add_one_pos H.mem_Ioo, (abs_arg_neg_le_iff (Ioo_subset_Icc_self H.mem_Ioo)
    (H.norm_eq_one _)).1 (H.abs_arg_le p)]

/-- The point `(x, t)` of the double. -/
def pointOf (x : N) (t : ℝ) (h : t ^ 2 + arg (-E x) ^ 2 = r ^ 2) : H.Double :=
  H.regularZero.point x t (by
    have hx : |arg (-E x)| ≤ r := abs_le_of_sq_le_sq (h ▸ le_add_of_nonneg_left (sq_nonneg t))
      H.mem_Ioo.1.le
    rw [(H.eventually_squaredAngle_eq hx).self_of_nhds, ← h, add_sub_cancel_right])

/-- The map of the double to the circle has norm one. -/
theorem norm_angle (p : H.Double) : ‖H.angle p‖ = 1 := by
  have hr := H.mem_Ioo.1.ne'
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← normSq_eq_norm_sq, normSq_apply]
  simp only [angle]
  field_simp
  linarith [H.height_sq p]

/-- The map `E` on the double, in terms of that of the double. -/
theorem apply_proj (p : H.Double) : E (H.proj p) = -exp (r * (H.angle p).im * I) := by
  have h1 : (r : ℂ) * (H.angle p).im = (arg (-E (H.proj p)) : ℝ) := by
    rw [← ofReal_mul, angle, mul_div_cancel₀ _ H.mem_Ioo.1.ne']
  have h2 := norm_mul_exp_arg_mul_I (-E (H.proj p))
  rw [norm_neg, H.norm_eq_one, ofReal_one, one_mul] at h2
  rw [h1, h2, neg_neg]

variable [IsManifold (𝓡 n) ∞ N]

/-- The exchange of the sheets reflects the map to the circle. -/
theorem angle_reflection (p : H.Double) :
    H.angle (H.regularZero.reflection p) = -conj (H.angle p) :=
  Complex.ext (by simp [angle, neg_div]) (by simp [angle])

/-- The angle is smooth on the double. -/
theorem contMDiff_arg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun p : H.Double => arg (-E (H.proj p)) :=
  fun p => (Manifold.contDiffAt_arg (neg_mem_slitPlane (H.norm_eq_one _)
    (H.ne_one (H.abs_arg_le p)))).contMDiffAt.comp p
      ((H.contMDiff.comp H.regularZero.contMDiff_proj).neg p)

/-- The map of the double to the circle is smooth. -/
theorem contMDiff_angle : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ H.angle := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (⟨q.1 / r, q.2 / r⟩ : ℂ) :=
    equivRealProdCLM.symm.contDiff.comp ((contDiff_fst.div_const r).prodMk
      (contDiff_snd.div_const r))
  exact h1.contMDiff.comp (H.regularZero.contMDiff_height.prodMk_space H.contMDiff_arg)

/-- A smooth field `X` of the manifold gives a smooth field of the double, `(t X, -u Xu)` in the
coordinates `(y, t)`. -/
theorem exists_field {X : (x : N) → TangentSpace (𝓡 n) x}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) N)) :
    ∃ Y : (p : H.Double) → TangentSpace (𝓡 n) p,
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞
        (fun p => (⟨p, Y p⟩ : TangentBundle (𝓡 n) H.Double)) ∧
      ∀ p, mfderiv (𝓡 n) (𝓡 n) H.proj p (Y p) = H.height p • X (H.proj p) ∧
        mvfderiv (𝓡 n) H.height p (Y p) = -(arg (-E (H.proj p)) *
          mvfderiv (𝓡 n) (fun y => arg (-E y)) (H.proj p) (X (H.proj p))) := by
  obtain ⟨Y, hY, hp⟩ := H.regularZero.exists_field hX
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 n) : N → Type _))
    fun x => map_zero (mvfderiv (𝓡 n) (fun y => r ^ 2 - squaredAngle r (E y)) x)
  refine ⟨Y, hY, fun p => ⟨(hp p).1.trans (add_zero _), (hp p).2.trans ?_⟩⟩
  rw [H.mvfderiv_sub_squaredAngle (H.abs_arg_le p)]
  ring

variable {X : (x : N) → TangentSpace (𝓡 n) x}
  (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) N))

/-- **The field of the double**, `(t X, -u Xu)` in the coordinates `(y, t)`. -/
def field (p : H.Double) : TangentSpace (𝓡 n) p := (H.exists_field hX).choose p

/-- The field of the double is smooth. -/
theorem contMDiff_field : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
    fun p => (⟨p, H.field hX p⟩ : TangentBundle (𝓡 n) H.Double) :=
  (H.exists_field hX).choose_spec.1

/-- The projection of the field of the double. -/
theorem mfderiv_proj_field (p : H.Double) :
    mfderiv (𝓡 n) (𝓡 n) H.proj p (H.field hX p) = H.height p • X (H.proj p) :=
  ((H.exists_field hX).choose_spec.2 p).1

/-- The height along the field of the double. -/
theorem mvfderiv_height_field (p : H.Double) :
    mvfderiv (𝓡 n) H.height p (H.field hX p) = -(arg (-E (H.proj p)) *
      mvfderiv (𝓡 n) (fun y => arg (-E y)) (H.proj p) (X (H.proj p))) :=
  ((H.exists_field hX).choose_spec.2 p).2

/-- The exchange of the sheets reverses the field. -/
theorem mfderiv_reflection_field (p : H.Double) :
    mfderiv (𝓡 n) (𝓡 n) H.regularZero.reflection p (H.field hX p) =
      -H.field hX (H.regularZero.reflection p) := by
  have hρ : MDifferentiableAt (𝓡 n) (𝓡 n) H.regularZero.reflection p :=
    H.regularZero.reflection.contMDiff.mdifferentiableAt (by simp)
  have hp : ∀ q, MDifferentiableAt (𝓡 n) (𝓡 n) H.proj q := fun q =>
    H.regularZero.contMDiff_proj.mdifferentiableAt (by simp)
  have hh : ∀ q, MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) H.height q := fun q =>
    H.regularZero.contMDiff_height.mdifferentiableAt (by simp)
  let D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) H.proj (H.regularZero.reflection p)
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    mvfderiv (𝓡 n) H.height (H.regularZero.reflection p)
  let v : EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 n) (𝓡 n) H.regularZero.reflection p (H.field hX p)
  let w : EuclideanSpace ℝ (Fin n) := H.field hX (H.regularZero.reflection p)
  have h1 : D v = H.height p • X (H.proj p) := by
    have h2 := mfderiv_comp p (hp _) hρ
    rw [← H.mfderiv_proj_field hX p]
    exact (DFunLike.congr_fun h2 (H.field hX p)).symm
  have h2 : T v = arg (-E (H.proj p)) *
      mvfderiv (𝓡 n) (fun y => arg (-E y)) (H.proj p) (X (H.proj p)) := by
    have h3 := mvfderiv_comp p (hh (H.regularZero.reflection p)) hρ
    have h4 : H.height ∘ H.regularZero.reflection = -H.height := rfl
    rw [h4, mvfderiv_neg] at h3
    refine (DFunLike.congr_fun h3 (H.field hX p)).symm.trans ?_
    exact (congrArg Neg.neg (H.mvfderiv_height_field hX p)).trans (neg_neg _)
  have h3 : D w = -(H.height p • X (H.proj p)) := by
    refine (H.mfderiv_proj_field hX _).trans ?_
    exact neg_smul (H.height p) (X (H.proj p))
  have h4 : T w = -(arg (-E (H.proj p)) *
      mvfderiv (𝓡 n) (fun y => arg (-E y)) (H.proj p) (X (H.proj p))) :=
    H.mvfderiv_height_field hX _
  refine H.regularZero.injective_mfderiv_incl _ ?_
  refine (H.regularZero.mfderiv_incl_apply _ v).trans
    (Eq.trans ?_ (H.regularZero.mfderiv_incl_apply _ (-w)).symm)
  exact Prod.ext (h1.trans ((neg_eq_iff_eq_neg.2 h3).symm.trans (map_neg D w).symm))
    (h2.trans ((neg_eq_iff_eq_neg.2 h4).symm.trans (map_neg T w).symm))

end IsFold

end FurtherProofs.PropertyP
