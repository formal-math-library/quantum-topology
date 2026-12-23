/-
Closed curves over the middle of the annulus of a closure.
-/
import Canon.InstantonFloer.Admissible.SuturedHomology
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SeifertClosure

/-!
# Curves over the middle of the annulus

In the closure of a knot exterior by an annulus a circle over the middle of the annulus crosses the
surface once.  If it also turns around the annulus, it crosses the capped Seifert surface once.

## Main definitions and results

* `InstantonKnot.middleCircle T p`: the circle that turns around the annulus as `p`.
* `InstantonKnot.disjoint_middleCircle_inclM`: it misses the exterior.
* `InstantonKnot.meetsOddly_middleCircle`: it crosses the surface once.
* `InstantonKnot.IsSeifertMap.isTransverseCurve_diagonal`,
  `InstantonKnot.IsSeifertMap.ncard_diagonal_inter`: the diagonal crosses the capped Seifert surface
  once.
-/

open Set Filter Topology Real Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open GaugeAnalysis GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior InstantonFloer.Admissible

attribute [local instance] finrank_real_complex_fact'

section

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {θ : N → ℂ}
  {γ : ℝ → N} {t : ℝ}

/-- Where the angle of a map to the circle moves, its differential is not zero. -/
theorem mfderiv_ne_zero_of_angularForm_ne_zero {y : N} (h : Manifold.angularForm (𝓡 3) θ y ≠ 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ y ≠ 0 := fun h0 => h <| by
  ext v
  refine (congrArg (fun a : ℂ => (2 * π)⁻¹ * ((starRingEnd ℂ) (θ y) * a).im)
    (DFunLike.congr_fun h0 (v 0))).trans ?_
  exact (congrArg (fun a : ℂ => (2 * π)⁻¹ * a.im) (mul_zero _)).trans (mul_zero _)

/-- The derivative of a function along a curve. -/
private theorem deriv_comp_eq (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t)
    (hθ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) θ (γ t)) :
    (deriv (fun s => θ (γ s)) t : ℂ) =
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)) := by
  refine Eq.trans ?_ (DFunLike.congr_fun (mfderiv_comp t hθ hγ) (1 : ℝ))
  rw [mfderiv_eq_fderiv]
  exact fderiv_apply_one_eq_deriv.symm

/-- A curve along which the imaginary part of a map to the circle moves is transverse to its
fibre. -/
theorem angularForm_ne_zero_of_hasDerivAt_im {r : ℝ} (hr : r ≠ 0)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t) (hθ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) θ (γ t))
    (h1 : θ (γ t) = 1) (h : HasDerivAt (fun s => (θ (γ s)).im) r t) :
    Manifold.angularForm (𝓡 3) θ (γ t) (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)) ≠ 0 := by
  have hd : DifferentiableAt ℝ (fun s => θ (γ s)) t := (hθ.comp t hγ).differentiableAt
  have e : (deriv (fun s => θ (γ s)) t).im = r :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).unique h
  have h2 : (2 * π)⁻¹ * ((starRingEnd ℂ) (θ (γ t)) * deriv (fun s => θ (γ s)) t).im =
      Manifold.angularForm (𝓡 3) θ (γ t) (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)) :=
    congrArg (fun a : ℂ => (2 * π)⁻¹ * ((starRingEnd ℂ) (θ (γ t)) * a).im) (deriv_comp_eq hγ hθ)
  rw [← h2, h1, map_one, one_mul, e]
  exact mul_ne_zero (by positivity) hr

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)
  (p : C^∞⟮𝓡 1, Circle; 𝓡 1, Circle⟯)

/-- A point of the circle over the middle of the annulus. -/
def middlePoint (z : Circle) : piece :=
  ⟨torusPoint (p z) (Circle.exp π) z, mem_piece_of_re_nonpos (by
    rw [torusCoord_one, Circle.coe_exp, Complex.exp_pi_mul_I]
    simp)⟩

/-- The circle over the middle of the annulus that turns around the annulus as `p`. -/
def middleCircle : C^∞⟮𝓡 1, Circle; 𝓡 3, Closed T⟯ :=
  ⟨fun z => (gluing T).inr (middlePoint p z), ((gluing T).contMDiff_inr (isSmooth_gluing T)).comp
    (Manifold.contMDiff_opens_iff.2 fun z =>
      contMDiffAt_torusPoint (p.contMDiff z) contMDiffAt_const contMDiffAt_id)⟩

/-- The dual function turns once along the circle. -/
theorem surfaceDual_middleCircle (z : Circle) : surfaceDual T (middleCircle T p z) = -(z : ℂ) := by
  show surfaceDual T ((gluing T).inr (middlePoint p z)) = _
  have h : (middlePoint p z).1 ∉ openSquare := fun h => by
    have h1 := h.1
    rw [show torusCoord 1 (middlePoint p z).1 = Circle.exp π from torusCoord_one _ _ _,
      Circle.coe_exp, Complex.exp_pi_mul_I] at h1
    simp at h1
    linarith
  rw [surfaceDual, glueFun_inr T fun x hx => innerDual_toPiece T hx, innerDual, if_neg h]
  exact congrArg (fun z : Circle => -(z : ℂ)) (torusCoord_two _ _ _)

/-- The circle is embedded. -/
theorem injective_middleCircle : Injective (middleCircle T p) := fun z z' h => by
  have h1 := congrArg (surfaceDual T) h
  rw [surfaceDual_middleCircle, surfaceDual_middleCircle, neg_inj] at h1
  exact Circle.coe_inj.1 h1

/-- **The circle misses the exterior.** -/
theorem disjoint_middleCircle_inclM :
    Disjoint (range (middleCircle T p)) (range (inclM : Shell T → Closed T)) := by
  rw [disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨x, hx⟩
  have hr : Complex.arg z / π ∈ Icc (-1 : ℝ) 1 :=
    ⟨by rw [le_div_iff₀ pi_pos]; linarith [Complex.neg_pi_lt_arg z],
      by rw [div_le_one pi_pos]; exact Complex.arg_le_pi z⟩
  obtain ⟨i, hi⟩ := eq_sideLevel_of_inclM_eq_inclT (T := T) (x := x)
    (q := (⟨_, hr⟩, p z, ⟨1 / 2, by norm_num⟩)) <| hx.trans <| congrArg (gluing T).inr <|
      Subtype.ext <| by
        show torusPoint _ _ _ = torusPoint _ _ _
        rw [mul_div_cancel₀ _ pi_ne_zero, Circle.exp_arg]
        norm_num
  fin_cases i <;> simpa [sideLevel] using congrArg Subtype.val hi

/-- A point of the circle moves with the speed of its exponent. -/
theorem hasDerivAt_circleExp (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Circle.exp s : ℂ)) (Circle.exp t * Complex.I) t := by
  have h1 := ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · simp [Circle.coe_exp]
  · simp [Circle.coe_exp]

/-- The circle is transverse to the fibre of a map the imaginary part of which moves along it. -/
theorem isTransverseCurve_middleCircle {θ : Closed T → ℂ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ)
    (h : ∀ t, θ (middleCircle T p (Circle.exp t)) = 1 →
      ∃ r ≠ 0, HasDerivAt (fun s => (θ (middleCircle T p (Circle.exp s))).im) r t) :
    IsTransverseCurve (𝓡 3) θ (range (middleCircle T p)) := by
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => middleCircle T p (Circle.exp s) :=
    (middleCircle T p).contMDiff.comp contMDiff_circleExp
  have hd (t : ℝ) := hc.mdifferentiable (by simp) t
  refine ⟨1, fun _ => middleCircle T p, fun _ => ((middleCircle T p).contMDiff.continuous
    |>.isClosedEmbedding (injective_middleCircle T p)).isEmbedding,
    fun i j h => absurd (Subsingleton.elim i j) h, (iUnion_const _).symm, fun _ t =>
    ⟨fun h0 => ?_, fun h1 => ?_⟩⟩
  · have h1 := deriv_comp_eq (hd t) ((contMDiff_surfaceDual T).mdifferentiable (by simp) _)
    simp only [surfaceDual_middleCircle] at h1
    refine mul_ne_zero (Circle.coe_ne_zero (Circle.exp t)) Complex.I_ne_zero (neg_eq_zero.1 ?_)
    refine ((hasDerivAt_circleExp t).neg.deriv.symm.trans h1).trans ?_
    exact (congrArg _ h0).trans (map_zero _)
  · obtain ⟨r, hr, h2⟩ := h t h1
    exact angularForm_ne_zero_of_hasDerivAt_im (γ := fun s => middleCircle T p (Circle.exp s)) hr
      (hd t) (hθ.mdifferentiable (by simp) _) h1 h2

/-- The circle is transverse to the surface of the closure. -/
theorem isTransverseCurve_surfaceDual :
    IsTransverseCurve (𝓡 3) (surfaceDual T) (range (middleCircle T p)) := by
  refine isTransverseCurve_middleCircle T p (contMDiff_surfaceDual T) fun t h =>
    ⟨1, one_ne_zero, ?_⟩
  rw [surfaceDual_middleCircle] at h
  simp only [surfaceDual_middleCircle]
  refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_circleExp t).neg).congr_deriv ?_
  rw [← neg_mul, h]
  simp

/-- The circle crosses a fibre once if one point of it lies there. -/
theorem ncard_range_middleCircle_inter {θ : Closed T → ℂ} {z₀ : Circle}
    (h : ∀ z, θ (middleCircle T p z) = 1 ↔ z = z₀) :
    (range (middleCircle T p) ∩ {y | θ y = 1}).ncard = 1 := by
  refine ncard_eq_one.2 ⟨middleCircle T p z₀, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨z, rfl⟩, hz⟩
    rw [(h z).1 hz]
    rfl
  · rintro _ rfl
    exact ⟨mem_range_self _, (h z₀).2 rfl⟩

/-- **The circle crosses the surface of the closure once.** -/
theorem meetsOddly_middleCircle [CompactSpace M] {oM : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation oM) {oY : Manifold.Orientation (𝓡 3) (Closed T)}
    (hY : (oM.restrictOpens (exteriorInterior T)).Preserves oY (gluing T).inl) :
    MeetsOddly (annulusClosure hT hY).fibreSurface (range (middleCircle T p)) := by
  refine ⟨isTransverseCurve_surfaceDual T p, ?_⟩
  rw [show (annulusClosure hT hY).fibreSurface.carrier = {y | surfaceDual T y = 1} from
    (annulusClosure hT hY).fibreSurface.2.1,
    ncard_range_middleCircle_inter T p (z₀ := Circle.exp π) fun z => ?_]
  · exact odd_one
  · rw [surfaceDual_middleCircle, ← Circle.coe_inj, Circle.coe_exp, Complex.exp_pi_mul_I,
      neg_eq_iff_eq_neg]

namespace IsSeifertMap

variable {T} {oM : Manifold.Orientation (𝓡 3) M} {F : Set M} {δ : ℝ} {θ : M → ℂ}
  (h : IsSeifertMap T F δ θ oM)
include h

/-- The extension of a Seifert map along the diagonal. -/
theorem cappedDual_diagonal (z : Circle) :
    cappedDual T δ θ (middleCircle T .id z) = collapse δ (z : ℂ) :=
  (h.cappedDual_inr _).trans
    (congrArg (fun z : Circle => collapse δ (z : ℂ)) (torusCoord_zero _ _ _))

/-- The diagonal is transverse to the capped Seifert surface. -/
theorem isTransverseCurve_diagonal :
    IsTransverseCurve (𝓡 3) (cappedDual T δ θ) (range (middleCircle T .id)) := by
  refine isTransverseCurve_middleCircle T .id h.contMDiff_cappedDual fun t ht =>
    ⟨1, one_ne_zero, ?_⟩
  rw [h.cappedDual_diagonal, collapse_eq_one_iff h.pos h.le_one (Circle.norm_coe _)] at ht
  simp only [h.cappedDual_diagonal]
  refine (HasFDerivAt.comp_hasDerivAt t (ht ▸ hasFDerivAt_im_collapse h.pos)
    (hasDerivAt_circleExp t)).congr_deriv ?_
  rw [ht]
  simp

/-- The diagonal crosses the capped Seifert surface once. -/
theorem ncard_diagonal_inter :
    (range (middleCircle T .id) ∩ {y | cappedDual T δ θ y = 1}).ncard = 1 :=
  ncard_range_middleCircle_inter T .id (z₀ := 1) fun z => by
    rw [h.cappedDual_diagonal, collapse_eq_one_iff h.pos h.le_one (Circle.norm_coe _),
      Circle.coe_eq_one]

end IsSeifertMap

end FurtherProofs.InstantonKnot

end
