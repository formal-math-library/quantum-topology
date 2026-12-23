/-
Marked curves with a framed height, in the proofs and officially.
-/
import Canon.Lemmas.Links2.FramedFunction.Frame
import Canon.Lemmas.Links2.Morse.NormalForm
import Canon.Lemmas.Links2.Proofs.TangleGeneral.Minimum
import Canon.TangleGeneral.Generation.Proofs.Classes.Filtration

/-!
# Marked curves whose height is a framed function

In the proofs on the general tangle hypothesis the curves of a family carry marks, covectors at
their points. A marked family belongs to `TangleGeneral.Generation.framedCurves` if every horizontal
point is a minimum, a maximum with a mark that does not vanish on the tangent, or a birth with a
mark that is positive where the height rises. Officially, these are the marked families such that
every critical point of the height has a frame, `Published2.FramedFunction.IsFramedPoint`, on which
the mark is positive.

## Main results

* `Published2.Links.FramedCurves.framedPoint_iff`: the condition at one point.
* `Published2.Links.FramedCurves.mem_framedCurves_iff`: the marked families.
-/

open CategoryTheory Opposite Filter TangleGeneral.Generation HigherBord
open Published2.FramedFunction (IsFramedPoint IsFramedMorsePoint)
open scoped Manifold ContDiff Topology Matrix

namespace Published2.Links.FramedCurves

/-- The third derivative of a function on the line in a direction. -/
theorem thirdDerivative_line (f : ℝ → ℝ) (w : ℝ) :
    FramedFunction.thirdDerivative 𝓘(ℝ, ℝ) f 0 w = w ^ 3 * iteratedDeriv 3 f 0 := by
  have h := FramedFunction.thirdDerivative_smul (I := 𝓘(ℝ, ℝ)) (f := f) (p := 0) w (1 : ℝ)
  rw [smul_eq_mul, mul_one] at h
  rw [h, FramedFunction.thirdDerivative]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm, id,
    smul_eq_mul, mul_one, zero_add]

/-- For a smooth function on the line, the point `0` has a frame of vectors `v` with `v a > 0`
exactly if it is a critical point and the second derivative is positive, or negative and `a ≠ 0`, or
zero and the third derivative has the sign of `a`. -/
theorem exists_isFramedPoint_iff {f : ℝ → ℝ} (hf : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ f t) (a : ℝ) :
    (∃ (n : ℕ) (v : Fin n → ℝ), IsFramedPoint 𝓘(ℝ, ℝ) f 0 v ∧ ∀ i, 0 < v i * a) ↔
      deriv f 0 = 0 ∧ (0 < iteratedDeriv 2 f 0 ∨ iteratedDeriv 2 f 0 < 0 ∧ a ≠ 0 ∨
        iteratedDeriv 2 f 0 = 0 ∧ 0 < iteratedDeriv 3 f 0 * a) := by
  have h2 : iteratedDeriv 2 f 0 = deriv (deriv f) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd : DifferentiableAt ℝ f 0 := hf.self_of_nhds.differentiableAt (by simp)
  constructor
  · rintro ⟨n, v, hv, hva⟩
    have hmax : ∀ {n : ℕ} {v : Fin (n + 1) → ℝ}, IsFramedMorsePoint 𝓘(ℝ, ℝ) f 0 v →
        0 < v 0 * a → deriv f 0 = 0 ∧ iteratedDeriv 2 f 0 < 0 ∧ a ≠ 0 := by
      intro n v hv hva
      have h1 := hv.2.2 0 0
      rw [if_pos rfl, Morse.chartHessian_real, ← h2] at h1
      refine ⟨(Morse.isNondegenerateCriticalPointB_real_iff.1 hv.1).2.1, ?_,
        right_ne_zero_of_mul hva.ne'⟩
      nlinarith [mul_self_nonneg (v 0)]
    cases n with
    | zero =>
      have h1 := (HeightMinimum.isNondegenerateMinimum_iff f 0).1 ⟨hv.1, hv.2.1⟩
      exact ⟨h1.1.2, .inl (h2 ▸ h1.2)⟩
    | succ n =>
      rcases hv with hv | hv
      · exact ⟨(hmax hv (hva 0)).1, .inr (.inl (hmax hv (hva 0)).2)⟩
      · have h3 := hv.2.2.2
        rw [thirdDerivative_line] at h3
        have h1 := hv.2.2.1 1
        rw [Morse.chartHessian_real, mul_one, ← h2] at h1
        have h4 := hva (Fin.last n)
        refine ⟨(Morse.isCriticalPoint_real_iff.1 hv.1.exists_ker_eq_span.1).2,
          .inr (.inr ⟨(mul_eq_zero.1 h1).resolve_left (left_ne_zero_of_mul h4.ne'), ?_⟩)⟩
        have h5 : 0 < v (Fin.last n) ^ 4 * (iteratedDeriv 3 f 0 * a) := by
          have := mul_pos h3 h4
          linarith
        exact pos_of_mul_pos_right h5 (by positivity)
  · rintro ⟨h1, h | ⟨h, ha⟩ | ⟨h, ha⟩⟩
    · have hm := (HeightMinimum.isNondegenerateMinimum_iff f 0).2 ⟨⟨hd, h1⟩, h2 ▸ h⟩
      exact ⟨0, ![], ⟨hm.1, hm.2, fun i => i.elim0⟩, fun i => i.elim0⟩
    · have h3 : 0 < 2 / -(iteratedDeriv 2 f 0 * a ^ 2) :=
        div_pos two_pos (neg_pos.2 (mul_neg_of_neg_of_pos h (by positivity)))
      refine ⟨1, fun _ => a * √(2 / -(iteratedDeriv 2 f 0 * a ^ 2)), .inl ⟨?_, ?_, fun i j => ?_⟩,
        fun _ => ?_⟩
      · exact Morse.isNondegenerateCriticalPointB_real_iff.2 ⟨hd, h1, h2 ▸ h.ne⟩
      · refine (Manifold.morseIndex_eq_finrank_of_neg BoundarylessManifold.isInteriorPoint
          fun u hu => ?_).trans (Module.finrank_self ℝ)
        rw [Morse.chartHessian_real, ← h2]
        exact mul_neg_of_pos_of_neg (mul_self_pos.2 hu) h
      · rw [if_pos (Subsingleton.elim (α := Fin 1) i j), Morse.chartHessian_real, ← h2,
          mul_mul_mul_comm, Real.mul_self_sqrt h3.le]
        have := h.ne
        field_simp
      · have := Real.sqrt_pos.2 h3
        have : 0 < a ^ 2 * √(2 / -(iteratedDeriv 2 f 0 * a ^ 2)) := by positivity
        linarith
    · have ha0 : a ≠ 0 := right_ne_zero_of_mul ha.ne'
      refine ⟨1, fun _ => a, .inr ⟨?_, fun i => i.elim0, fun u => ?_, ?_⟩,
        fun _ => mul_self_pos.2 ha0⟩
      · refine (BirthDeath.isSingularity_iff (hf.mono fun t ht => contMDiffAt_iff_contDiffAt.2 ht)
          BoundarylessManifold.isInteriorPoint).2 ⟨Morse.isCriticalPoint_real_iff.2 ⟨hd, h1⟩,
            (HeightMinimum.morseIndexB_eq_zero_iff f 0).2 (h2 ▸ h.ge), a, ha0,
            (Morse.ker_chartHessian_real_eq_span_iff f 0 ha0).2 (h2 ▸ h), ?_⟩
        exact (thirdDerivative_line f a).trans_ne
          (mul_ne_zero (pow_ne_zero 3 ha0) (left_ne_zero_of_mul ha.ne'))
      · rw [Morse.chartHessian_real, ← h2, h, mul_zero]
      · rw [thirdDerivative_line]
        have : 0 < a ^ 2 * (iteratedDeriv 3 f 0 * a) := by positivity
        linarith

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ} (σ : PBordSimplex 0 1 (k + 1) kk l)
  {x : Total 0 (k + 1) l} {c : ℝ → Fin (k + 1) → ℝ}

/-- Every point of a family of curves lies on a smooth regular curve in the member. -/
theorem exists_isCurveAt (hx : x ∈ σ.M) :
    ∃ c, IsCurveAt σ.M x c ∧ ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ c t := by
  obtain ⟨c₀, hc₀, -⟩ := exists_isCurveAt_factor σ hx
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc₀.deriv_ne_zero
  have hv : (⟨_, hc₀.mem_verticalSpace⟩ : verticalSpace σ.M x) ≠ 0 := fun h0 =>
    hc₀.deriv_ne_zero (congrArg Prod.snd (congrArg Subtype.val h0))
  have hsp := (finrank_eq_one_iff_of_nonzero' _ hv).1 (σ.finrank_verticalSpace hx)
  let q : (Fin 0 → ℝ) × (Fin (k + 1) → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  have hq : Function.Bijective (q.toLinearMap.domRestrict (verticalSpace σ.M x)) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun u hu => ?_, fun a =>
      ⟨(a / deriv c₀ 0 i) • ⟨_, hc₀.mem_verticalSpace⟩, div_mul_cancel₀ a hi⟩⟩
    obtain ⟨a, rfl⟩ := hsp u
    rw [(mul_eq_zero.1 hu).resolve_right hi, zero_smul]
  obtain ⟨δ, ε, g, hε, -, hg, hgx, hgb, hgM, -⟩ :=
    TangleGeneral.exists_verticalGraph σ hx q hq
  let b (t : ℝ) : ℝ × (Fin (l + 1) → ℝ) := (x.2.1 i + t, x.2.2.1)
  have hb : ContDiff ℝ ∞ b := by fun_prop
  have hb0 : ∀ᶠ t in 𝓝 (0 : ℝ), b t ∈ Metric.ball (q (x.1, x.2.1), x.2.2.1) ε := by
    have h0 : b 0 = (q (x.1, x.2.1), x.2.2.1) := Prod.ext (add_zero _) rfl
    exact hb.continuous.continuousAt (h0 ▸ Metric.ball_mem_nhds _ hε)
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ (fun t => (g (b t)).2) t := hb0.mono fun t ht =>
    contDiffAt_snd.comp t ((hg.contDiffAt (Metric.isOpen_ball.mem_nhds ht)).comp t hb.contDiffAt)
  refine ⟨_, ⟨hs.self_of_nhds, ?_, fun h => ?_, hb0.mono fun t ht => ?_⟩, hs⟩
  · simp only [b, add_zero]
    exact congrArg Prod.snd hgx
  · have h1 := hasDerivAt_pi.1 (hs.self_of_nhds.differentiableAt (by simp)).hasDerivAt i
    have h2 : (fun t => (g (b t)).2 i) =ᶠ[𝓝 0] fun t => x.2.1 i + t :=
      hb0.mono fun t ht => (hgb _ ht).2
    have h3 := h1.deriv.symm.trans h2.deriv_eq
    simp [h] at h3
  · have := hgM _ x.2.2 ht
    rwa [Subsingleton.elim (g (x.2.1 i + t, x.2.2.1)).1 x.1] at this

/-- A point is horizontal exactly if the derivative of the height is zero there, in any parameter of
the member through the point. -/
theorem isHorizontal_iff (hx : x ∈ σ.M) (hc : IsCurveAt σ.M x c) :
    IsHorizontal σ.M x ↔ deriv (fun t => c t (Fin.last k)) 0 = 0 := by
  refine ⟨fun h => h.deriv_height hc, fun h u hu => ?_⟩
  have hd := hasDerivAt_pi.1 (hc.contDiffAt.differentiableAt (by simp)).hasDerivAt (Fin.last k)
  have hv : (⟨_, hc.mem_verticalSpace⟩ : verticalSpace σ.M x) ≠ 0 := fun h0 =>
    hc.deriv_ne_zero (congrArg Prod.snd (congrArg Subtype.val h0))
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' _ hv).1 (σ.finrank_verticalSpace hx) ⟨u, hu⟩
  obtain rfl := congrArg Subtype.val ha
  exact mul_eq_zero_of_right a (hd.deriv.symm.trans h)

/-- **Framed points of the height.**  A point with a mark is allowed in the proofs exactly if the
height, in any smooth parameter of the member through the point, has a framed critical point there
and the mark is positive on the vectors of the frame. -/
theorem framedPoint_iff (hx : x ∈ σ.M) (hc : IsCurveAt σ.M x c)
    (hs : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ c t) (w : Fin (k + 1) → ℝ) :
    framedPoint σ.M x w ↔ ∃ (n : ℕ) (v : Fin n → ℝ),
      IsFramedPoint 𝓘(ℝ, ℝ) (fun t => c t (Fin.last k)) 0 v ∧
        ∀ i, 0 < w ⬝ᵥ (v i • deriv c 0) := by
  have h := exists_isFramedPoint_iff (hs.mono fun t ht => contDiffAt_pi.1 ht (Fin.last k))
    (w ⬝ᵥ deriv c 0)
  simp only [dotProduct_smul, smul_eq_mul]
  rw [h, ← isHorizontal_iff σ hx hc]
  constructor
  · rintro (h | h | h)
    · exact ⟨h.1, .inl (h.pos σ hx hc)⟩
    · exact ⟨h.1, .inr (.inl (h.neg σ hx hc))⟩
    · exact ⟨h.1, .inr (.inr (h.pos σ hx hc))⟩
  · rintro ⟨h0, h | h | h⟩
    · exact .inl ⟨h0, c, hc, h⟩
    · exact .inr (.inl ⟨h0, c, hc, h⟩)
    · exact .inr (.inr ⟨h0, c, hc, h⟩)

/-- **Marked curves with a framed height.**  A marked family of curves belongs to the class of the
proofs exactly if, in every smooth parameter of a member, every critical point of the height has a
frame on which the mark is positive. -/
theorem mem_framedCurves_iff {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (σ : MarkedSimplex (fun i => (K.unop i).len) l.unop.len) :
    (framedCurves k).Mem (K := K) (l := l) σ ↔ ∀ x (hx : x ∈ σ.M) c, IsCurveAt σ.M x c →
      (∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ c t) → deriv (fun t => c t (Fin.last k)) 0 = 0 →
        ∃ (n : ℕ) (v : Fin n → ℝ), IsFramedPoint 𝓘(ℝ, ℝ) (fun t => c t (Fin.last k)) 0 v ∧
          ∀ i, 0 < σ.markAt hx ⬝ᵥ (v i • deriv c 0) := by
  constructor
  · intro h x hx c hc hs h0
    exact (framedPoint_iff σ.toPBordSimplex hx hc hs _).1
      (h x hx ((isHorizontal_iff σ.toPBordSimplex hx hc).2 h0))
  · intro h x hx h0
    obtain ⟨c, hc, hs⟩ := exists_isCurveAt σ.toPBordSimplex hx
    exact (framedPoint_iff σ.toPBordSimplex hx hc hs _).2 (h x hx c hc hs
      ((isHorizontal_iff σ.toPBordSimplex hx hc).1 h0))

end Published2.Links.FramedCurves
