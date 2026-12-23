/-
The angle of an open book in tubes about the binding.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.BookFunction
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.State

/-!
# Tubes of open books

In a tube about the binding of an open book the angle is that of the disc coordinate.  So the disc
coordinate is a coordinate across the binding, and the curves that turn about the core are integral
curves of a turning field.

## Main results

* `FurtherProofs.ContactClass.isAcross_bookFunction`: the coordinate across the binding.
* `FurtherProofs.ContactClass.isBindingVector_core`: the core is positive along the binding.
* `FurtherProofs.ContactClass.isMIntegralCurve_turn`: the integral curves in a tube.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}

/-- In a tube the curves that turn about the core are integral curves of a turning field. -/
theorem isMIntegralCurve_turn {v : (x : M) → TangentSpace (𝓡 3) x}
    (hvT : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
      v (T i p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), Complex.I * p.2))
    (i : Fin n) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    IsMIntegralCurve (fun s : ℝ => T i (t, Complex.exp (s * Complex.I) * w)) v := by
  intro s
  have h1 : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I) * w)
      (Complex.I * (Complex.exp (s * Complex.I) * w)) s :=
    (((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I).cexp.mul_const w).congr_deriv
      (by simp; ring)
  have h2 := HasMFDerivAt.comp (g := T i) s
    ((T.contMDiff_self i).mdifferentiableAt (by simp)).hasMFDerivAt
    ((hasDerivAt_const s t).prodMk h1).hasFDerivAt.hasMFDerivAt
  refine h2.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  refine (congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, Complex.exp (s * Complex.I) * w))
    (one_smul ℝ _)).trans (Eq.trans ?_ (one_smul ℝ _).symm)
  exact (hvT i (t, Complex.exp (s * Complex.I) * w) (by
    rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])).symm

/-- In a tube the angle of an open book does not change along the core. -/
theorem mfderiv_angle_tube (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) (i : Fin n) {x : ℝ × ℂ}
    (hx : x.2 ≠ 0) (y : ℝ × ℂ) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (T i x) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) x y) =
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (T i x) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) x ((0 : ℝ), y.2)) := by
  have h1 := fun y : ℝ × ℂ => mfderiv_comp_apply x
    ((hsm _ (FarFloer.Contact.notMem_iUnion_range_of_ne_zero T i x.1 hx)).mdifferentiableAt
      (by simp)) ((T.contMDiff_self i).mdifferentiableAt (by simp)) y
  have h2 : π ∘ T i =ᶠ[𝓝 x] fun z => z.2 / (‖z.2‖ : ℂ) := by
    filter_upwards [continuous_snd.continuousAt.eventually_ne hx] with z hz
    exact hπ i z.1 z.2 hz
  have hn : DifferentiableAt ℝ (fun w : ℂ => (‖w‖ : ℂ)) x.2 :=
    Complex.ofRealCLM.differentiableAt.comp x.2
      ((contDiffAt_norm ℝ hx).differentiableAt one_ne_zero)
  have h3 : DifferentiableAt ℝ (fun w : ℂ => w / (‖w‖ : ℂ)) x.2 :=
    (differentiableAt_id (𝕜 := ℝ)).mul (hn.inv (by simpa using hx))
  have h4 := (h3.hasFDerivAt.comp x hasFDerivAt_snd).fderiv
  refine (h1 y).symm.trans (Eq.trans ?_ (h1 (0, y.2)))
  rw [h2.mfderiv_eq, mfderiv_eq_fderiv]
  exact (DFunLike.congr_fun h4 y).trans (DFunLike.congr_fun h4 ((0 : ℝ), y.2)).symm

section Across

variable [T2Space M] (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x)
  (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))

include hsm hπ

/-- On the binding the differential of the book function is the disc coordinate of the tube. -/
theorem mfderiv_bookFunction_core (i : Fin n) (t : ℝ) (y : ℝ × ℂ) :
    (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (_root_.ContactClass.bookFunction π T) (T i (t, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0) y)) = y.2 := by
  have h := _root_.ContactClass.mfderiv_bookFunction_apply hsm hπ i (t, 0) y
  rw [_root_.ContactClass.fderiv_radialMap_zero] at h
  exact h

/-- The book function is a coordinate across the binding. -/
theorem isAcross_bookFunction (i : Fin n) (t : ℝ) :
    IsAcross π (_root_.ContactClass.bookFunction π T) (T i (t, 0)) := by
  refine ⟨_root_.ContactClass.contMDiff_bookFunction hsm hπ _, ?_, fun w =>
    ⟨_, mfderiv_bookFunction_core hsm hπ i t (0, w)⟩, ?_⟩
  · rw [_root_.ContactClass.bookFunction_apply, _root_.ContactClass.radialMap, smul_zero]
  · have h1 : ∀ᶠ x : ℝ × ℂ in 𝓝 (t, 0), ‖x.2‖ < 1 / 2 :=
      (continuous_snd.norm.tendsto' _ _ (by simp)).eventually (gt_mem_nhds one_half_pos)
    filter_upwards [(T.isOpenMap i).image_mem_nhds h1]
    rintro _ ⟨x, hx, rfl⟩
    rw [_root_.ContactClass.bookFunction_apply, _root_.ContactClass.radialMap_of_le hx.le]
    rcases eq_or_ne x.2 0 with h0 | h0
    · simp [h0]
    · rw [show π (T i x) = x.2 / ‖x.2‖ from hπ i x.1 x.2 h0,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0))]

/-- In tubes that preserve orientation the vectors along the core are positive. -/
theorem isBindingVector_core [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o) (i : Fin n) (t : ℝ) {a : ℝ} (ha : 0 < a) :
    IsBindingVector o π (T i (t, 0)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0) (a, (0 : ℂ))) := by
  refine ⟨_, isAcross_bookFunction hsm hπ i t, mfderiv_bookFunction_core hsm hπ i t (a, 0), _, _,
    mfderiv_bookFunction_core hsm hπ i t (0, 1),
    mfderiv_bookFunction_core hsm hπ i t (0, Complex.I),
    isPositiveTriple_of_preservesAt (hT i (t, 0)) ?_⟩
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simpa [Module.Basis.toMatrix_apply, Manifold3.realComplexBasis_repr_zero,
    Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two] using ha

end Across

end FurtherProofs.ContactClass
