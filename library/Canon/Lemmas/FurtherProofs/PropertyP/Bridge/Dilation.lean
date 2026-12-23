/-
Dilations of the infinite cyclic covering of a fibration over the circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CyclicCover
import Canon.Lemmas.FurtherProofs.PropertyP.Double.FramePath
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.ValueFlow

/-!
# Dilations of infinite cyclic coverings

If a map of a closed manifold to the circle has no critical point, then the covering on which it has
an angle is the product of a fibre and the line.  We express this by an action of the monoid of real
numbers which multiplies the heights.

## Main definition

* `FurtherProofs.PropertyP.CyclicCover.IsDilation`: the actions.

## Main results

* `FurtherProofs.PropertyP.CyclicCover.IsDilation.carriesFrame`: they carry frames.
* `FurtherProofs.PropertyP.CyclicCover.exists_dilation`: they exist.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.CyclicCover

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {E : C(N, Circle)}

/-- The height has no critical points where the map to the circle has none. -/
theorem mfderiv_height_ne_zero (hE : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => (E y : ℂ)) {p : CyclicCover E}
    (h : mfderiv I 𝓘(ℝ, ℂ) (fun y => (E y : ℂ)) (proj p) ≠ 0) :
    mfderiv I 𝓘(ℝ) (height (E := E)) p ≠ 0 := fun h0 => h <| by
  have h1 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
      (Complex.exp (height p * Complex.I) * Complex.I) (height p) := by
    simpa using ((hasDerivAt_id (height p)).ofReal_comp.mul_const Complex.I).cexp
  have h2 := h1.hasFDerivAt.hasMFDerivAt.comp p
    ((contMDiff_height hE p).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := ((hE (proj p)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    ((contMDiff_proj (I := I) (n := ∞) p).mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 := hasMFDerivAt_unique h3 (h2.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p => (exp_height p).symm))
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := (isInvertible_mfderiv_proj (I := I) p).surjective v
  refine (DFunLike.congr_fun h4 w).trans ?_
  rw [h0]
  exact zero_smul ℝ (Complex.exp (height p * Complex.I) * Complex.I)

variable (I) in
/-- A smooth action of the monoid of real numbers on the covering which multiplies the heights. -/
structure IsDilation (φ : ℝ × CyclicCover E → CyclicCover E) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ).prod I) I ∞ φ
  one_apply (p : CyclicCover E) : φ (1, p) = p
  mul_apply (c d : ℝ) (p : CyclicCover E) : φ (d, φ (c, p)) = φ (d * c, p)
  height_apply (c : ℝ) (p : CyclicCover E) : height (φ (c, p)) = c * height p

namespace IsDilation

variable {φ : ℝ × CyclicCover E → CyclicCover E} (hφ : IsDilation I φ)

include hφ

omit [IsManifold I ∞ N] in
theorem apply_inv_apply {c : ℝ} (hc : c ≠ 0) (p : CyclicCover E) : φ (c, φ (c⁻¹, p)) = p := by
  rw [hφ.mul_apply, mul_inv_cancel₀ hc, hφ.one_apply]

omit [IsManifold I ∞ N] in
theorem inv_apply_apply {c : ℝ} (hc : c ≠ 0) (p : CyclicCover E) : φ (c⁻¹, φ (c, p)) = p := by
  rw [hφ.mul_apply, inv_mul_cancel₀ hc, hφ.one_apply]

/-- Projections of dilations are immersions. -/
theorem injective_mfderiv {c : ℝ} (hc : c ≠ 0) (p : CyclicCover E) :
    Function.Injective (mfderiv I I (fun p => proj (φ (c, p))) p) := by
  have hs : ∀ c, ContMDiff I I ∞ fun p => φ (c, p) := fun c =>
    hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have h1 : Function.LeftInverse (mfderiv I I (fun p => φ (c⁻¹, p)) (φ (c, p)))
      (mfderiv I I (fun p => φ (c, p)) p) := fun v => by
    have h2 := mfderiv_comp_apply p ((hs c⁻¹).mdifferentiableAt (by simp) :
      MDifferentiableAt I I (fun p => φ (c⁻¹, p)) (φ (c, p)))
      ((hs c).mdifferentiableAt (by simp)) v
    rw [show (fun p => φ (c⁻¹, p)) ∘ (fun p => φ (c, p)) = id from
      funext (hφ.inv_apply_apply hc), mfderiv_id] at h2
    exact h2.symm
  intro v w h
  refine h1.injective ((isInvertible_mfderiv_proj (I := I) (φ (c, p))).injective ?_)
  have h2 := mfderiv_comp p ((contMDiff_proj (I := I) (n := ∞)).mdifferentiableAt (by simp) :
    MDifferentiableAt I I proj (φ (c, p))) ((hs c).mdifferentiableAt (by simp))
  have h3 : ∀ v, mfderiv I I (fun p => proj (φ (c, p))) p v =
      mfderiv I I proj (φ (c, p)) (mfderiv I I (fun p => φ (c, p)) p v) := DFunLike.congr_fun h2
  rw [← h3, ← h3, h]

/-- **Projections of dilations carry frames.** -/
theorem carriesFrame [CompleteSpace V] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {e : κ → (y : N) → TangentSpace I y} (he : IsLocalFrameOn I V ∞ e univ) {c : ℝ} (hc : 0 < c) :
    CarriesFrame (fun p => proj (φ (c, p))) (liftFrame E e) e := by
  let σ : ℝ → ℝ := fun t => 1 - Real.smoothTransition t * (1 - c)
  have hσ : ∀ t, σ t ≠ 0 := fun t => ne_of_gt <| by
    have h1 := Real.smoothTransition.nonneg t
    have h2 := Real.smoothTransition.le_one t
    show 0 < 1 - Real.smoothTransition t * (1 - c)
    rcases le_total c 1 with h3 | h3 <;> nlinarith
  have h0 : σ 0 = 1 := by simp [σ]
  have h1 : σ 1 = c := by simp [σ]
  have hσs : ContDiff ℝ ∞ σ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.mul contDiff_const)
  have h2 : ∀ p, φ (σ 0, p) = p := fun p => by rw [h0, hφ.one_apply]
  have key := CarriesFrame.of_isotopy (isLocalFrameOn_liftFrame (E := E) he) he
    (ψ := fun q : ℝ × CyclicCover E => proj (φ (σ q.1, q.2))) (contMDiff_proj.comp
      (hφ.contMDiff.comp ((hσs.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)))
    (fun i p => ?_) fun t p => hφ.injective_mfderiv (hσ t) p
  · simpa only [h1] using key
  · have h3 := ((contMDiff_proj (I := I) (n := ∞) p).mdifferentiableAt (by simp)).hasMFDerivAt
    refine (DFunLike.congr_fun (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p =>
      congrArg proj (h2 p))).mfderiv (liftFrame E e i p)).trans ?_
    exact (mfderiv_proj_liftFrame i p).trans (congrArg (fun p => (e i (proj p) : V)) (h2 p).symm)

end IsDilation

/-- **Dilations** of the covering on which a map without critical points has an angle. -/
theorem exists_dilation [FiniteDimensional ℝ V] [I.Boundaryless] [T2Space N] [CompactSpace N]
    (hE : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => (E y : ℂ))
    (h : ∀ y, mfderiv I 𝓘(ℝ, ℂ) (fun y => (E y : ℂ)) y ≠ 0) :
    ∃ φ : ℝ × CyclicCover E → CyclicCover E, IsDilation I φ := by
  let F : CyclicCover E → ℝ := fun p => Real.arctan (height p)
  have hh : ContMDiff I 𝓘(ℝ) ∞ (height (E := E)) := contMDiff_height hE
  have hF : ContMDiff I 𝓘(ℝ) ∞ F := Real.contDiff_arctan.comp_contMDiff hh
  have hd : ∀ p, mfderiv I 𝓘(ℝ) F p ≠ 0 := fun p h0 => mfderiv_height_ne_zero hE (h (proj p)) <| by
    have h1 := (Real.hasDerivAt_arctan (height p)).hasFDerivAt.hasMFDerivAt.comp p
      ((hh p).mdifferentiableAt (by simp)).hasMFDerivAt
    let D : V →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) height p
    refine ContinuousLinearMap.ext fun v => ?_
    have h2 : D v * (1 / (1 + height p ^ 2)) = 0 := DFunLike.congr_fun (h1.mfderiv.symm.trans h0) v
    exact (mul_eq_zero.1 h2).resolve_right (by positivity)
  have hr : ∀ t, |Real.arctan t| < Real.pi / 2 := fun t =>
    abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t⟩
  obtain ⟨Θ, hΘ, hΘ0, hΘF⟩ := exists_valueFlow hF hd (fun p => hr _) fun a ha => by
    refine (isCompact_slab (E := E) (-Real.tan a) (Real.tan a)).of_isClosed_subset
      (isClosed_le hF.continuous.abs continuous_const) fun p hp => ?_
    have h1 : ∀ t, Real.arctan t ≤ a → t ≤ Real.tan a := fun t ht => by
      rw [← Real.tan_arctan t]
      exact Real.strictMonoOn_tan.monotoneOn ⟨(abs_lt.1 (hr t)).1, (abs_lt.1 (hr t)).2⟩
        ⟨(abs_lt.1 (hr t)).1.trans_le ht, ha⟩ ht
    obtain ⟨h2, h3⟩ := abs_le.1 (show |Real.arctan (height p)| ≤ a from hp)
    refine ⟨neg_le.1 (h1 _ ?_), h1 _ h3⟩
    rw [Real.arctan_neg]
    exact neg_le.1 h2
  have hφ : ∀ c p, F p + (Real.arctan (c * height p) - F p) = Real.arctan (c * height p) :=
    fun c p => add_sub_cancel _ _
  have hφr : ∀ c p, |F p + (Real.arctan (c * height p) - F p)| < Real.pi / 2 := fun c p => by
    rw [hφ]
    exact hr _
  have hφh : ∀ c p, height (Θ (Real.arctan (c * height p) - F p, p)) = c * height p := fun c p =>
    Real.arctan_injective ((hΘF p _ (hφr c p)).1.trans (hφ c p))
  refine ⟨fun q => Θ (Real.arctan (q.1 * height q.2) - F q.2, q.2), ?_, fun p => ?_,
    fun c d p => ?_, hφh⟩
  · exact hΘ.comp_contMDiff (((Real.contDiff_arctan.comp_contMDiff (contMDiff_fst.mul
      (hh.comp contMDiff_snd))).sub (hF.comp contMDiff_snd)).prodMk contMDiff_snd)
        fun q => hφr q.1 q.2
  · simp only [one_mul, F, sub_self, hΘ0]
  · simp only [hφh]
    have h1 : F (Θ (Real.arctan (c * height p) - F p, p)) = Real.arctan (c * height p) :=
      congrArg Real.arctan (hφh c p)
    rw [h1, (hΘF p _ (hφr c p)).2]
    · rw [mul_assoc]
      congr 2
      ring
    · rw [hφ, add_sub_cancel]
      exact hr _

end FurtherProofs.PropertyP.CyclicCover
