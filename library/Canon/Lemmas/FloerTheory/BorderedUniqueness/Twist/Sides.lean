/-
The sides of the loop of the vertical axis in a collar.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Reparametrise
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Site

/-!
# The left of the loop in a collar

Read in the chart at a crossing of the loop, turned so that forwards is the positive real axis,
either the positive side of the collar is the upper half disc or the negative one is.  At the
extra point it is the positive one, as the second loop sets out there into it, and the pushed
arcs of the code carry this from each crossing to the next.

## Main definitions

* `FloerTheory.BorderedUniqueness.sideGerm`: a turned chart on the collar coordinates.
* `FloerTheory.BorderedUniqueness.IsLeft`: the positive side is the upper one.

## Main results

* `FloerTheory.BorderedUniqueness.isLeft_of_collar`: it is so at every crossing.
-/

noncomputable section

open Set Filter Topology Function HeegaardFloer BorderedFloer BorderedFloer.CodeGluing
open BorderedFloer.GeometricTwist FloerTheory.BorderedUniqueness.CodeSquare
open scoped Real

namespace FloerTheory.BorderedUniqueness

variable {m g n : ℕ} {M : Type*} [TopologicalSpace M] {bd C U : Set M} {φ : ℝ × ℝ → M}
  {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M} {p₀ : Fin m}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → M}
  {c : Fin m → OpenPartialHomeomorph ↥(C ∩ U) ℂ} {w : M}
  {D : Fin g → Metric.closedBall (0 : ℂ) 1 → M} {G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M} {δ : ℝ}
  (W : AnnulusCollar bd φ C U D G δ)

theorem continuous_collarPoint (x : ℝ) : Continuous (collarPoint x) :=
  (Circle.exp.continuous.comp (by fun_prop)).prodMk
    ((continuous_projIcc.comp Complex.continuous_im).prodMk continuous_const)

theorem collarPoint_injOn (x : ℝ) : InjOn (collarPoint x) (Metric.ball 0 (1 / 4)) := by
  intro z hz z' hz' e
  rw [Metric.mem_ball, dist_zero_right] at hz hz'
  have h1 := Complex.abs_re_le_norm z
  have h2 := Complex.abs_re_le_norm z'
  have h3 := Complex.abs_im_le_norm z
  have h4 := Complex.abs_im_le_norm z'
  simp only [collarPoint, Prod.mk.injEq] at e
  refine Complex.ext ?_ ?_
  · have := eq_of_turn_eq e.1 (by linarith [le_abs_self z.re, neg_abs_le z'.re])
      (by linarith [neg_abs_le z.re, le_abs_self z'.re])
    linarith
  · have hm : ∀ y : ℂ, |y.im| ≤ 1 / 4 → y.im ∈ Icc (-1 : ℝ) 1 := fun y hy =>
      ⟨by linarith [neg_abs_le y.im], by linarith [le_abs_self y.im]⟩
    have := congrArg Subtype.val e.2.1
    rwa [projIcc_of_mem _ (hm z (by linarith)), projIcc_of_mem _ (hm z' (by linarith))] at this

theorem collarPoint_of_im_eq_zero (x : ℝ) {z : ℂ} (hz : z.im = 0) :
    collarPoint x z = (Circle.exp (2 * π * (x + z.re)), midWidth, 0) := by
  simp only [collarPoint, hz]
  rw [projIcc_of_mem _ (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)]
  rfl

/-- The collar coordinates of a point of the inner side as a plane point about an angle. -/
def collarCoord (x : ℝ) (p : CollarDomain) : ℂ :=
  ⟨relAngle x p.1, p.2.1⟩

theorem collarPoint_collarCoord (x : ℝ) {p : CollarDomain} (hp : (p.2.2 : ℝ) = 0) :
    collarPoint x (collarCoord x p) = p := by
  simp only [collarPoint, collarCoord, exp_add_relAngle, projIcc_val]
  exact Prod.ext rfl (Prod.ext rfl (Subtype.ext hp.symm))

theorem tendsto_collarCoord (x : ℝ) :
    Tendsto (collarCoord x) (𝓝 (Circle.exp (2 * π * x), midWidth, 0)) (𝓝 0) := by
  set p₁ : CollarDomain := (Circle.exp (2 * π * x), midWidth, 0)
  have h1 : ((p₁.1 * Circle.exp (-(2 * π * x)) : Circle) : ℂ) = 1 := by
    show ((Circle.exp (2 * π * x) * Circle.exp (-(2 * π * x)) : Circle) : ℂ) = 1
    simp
  have hT : ContinuousAt (fun p : CollarDomain => relAngle x p.1) p₁ :=
    ((Complex.continuousAt_arg (x := ((p₁.1 * Circle.exp (-(2 * π * x)) : Circle) : ℂ))
      (by rw [h1]; exact Complex.one_mem_slitPlane)).comp
        (f := fun p : CollarDomain => ((p.1 * Circle.exp (-(2 * π * x)) : Circle) : ℂ))
        (by fun_prop)).div_const _
  have he : collarCoord x = fun p => (relAngle x p.1 : ℂ) + ((p.2.1 : ℝ) : ℂ) * Complex.I :=
    funext fun p => Complex.ext (by simp [collarCoord]) (by simp [collarCoord])
  have h0 : collarCoord x p₁ = 0 := by
    refine Complex.ext ?_ rfl
    show Complex.arg _ / (2 * π) = 0
    rw [show ((p₁.1 * Circle.exp (-(2 * π * x)) : Circle) : ℂ) = 1 from h1, Complex.arg_one,
      zero_div]
  rw [← h0]
  refine ContinuousAt.tendsto ?_
  rw [he]
  exact (Complex.continuous_ofReal.continuousAt.comp hT).add
    ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_snd))).mul continuous_const).continuousAt

/-- The point of the surface over a plane point about an angle. -/
def sideS (x : ℝ) (z : ℂ) : ↥(C ∩ U) :=
  ⟨W.toFun (collarPoint x z), W.subset (mem_range_self _), (W.mem_U_iff _).2 rfl⟩

/-- The chart at the crossing `q`, turned by the direction `j`, on the collar coordinates. -/
def sideGerm (c : Fin m → OpenPartialHomeomorph ↥(C ∩ U) ℂ) (q : Fin m) (j : ZMod 4) (x : ℝ)
    (z : ℂ) : ℂ :=
  c q (sideS W x z) * (-Complex.I) ^ j.val

/-- At the crossing `q` at the angle `x` the positive side of the collar is on the left of the
direction `j`. -/
def IsLeft (c : Fin m → OpenPartialHomeomorph ↥(C ∩ U) ℂ) (q : Fin m) (j : ZMod 4) (x : ℝ) : Prop :=
  ∀ᶠ z in 𝓝 (0 : ℂ), sideS W x z ∈ (c q).source ∧ (0 < z.im ↔ 0 < (sideGerm W c q j x z).im) ∧
    (z.im < 0 ↔ (sideGerm W c q j x z).im < 0)

variable (hGl : ∀ s u, G s (u, 0) = l s u)

include hGl in
theorem sideS_of_im_eq_zero (x : ℝ) {z : ℂ} (hz : z.im = 0) :
    (sideS W x z : M) = loopPoint l (x + z.re) := by
  show W.toFun (collarPoint x z) = _
  rw [collarPoint_of_im_eq_zero x hz]
  exact (W.apply_zero _ 0).trans (hGl 0 _)

variable [T2Space M] (hd : IsBorderedDiagramOf bd φ g C U a b l)
  (h : IsBorderedCodeAt (C ∩ U) a b l p₀ edge low up P pt c w)

omit [T2Space M] in
include hGl h in
theorem sideS_zero {q : Fin m} {x : ℝ} (hx : pt q = loopPoint l x) :
    sideS W x 0 ∈ (c q).source ∧ c q (sideS W x 0) = 0 := by
  obtain ⟨ht, hc, -⟩ := h.2.2.1 q
  have h0 : (0 : ℂ) ∈ (c q).target := by rw [ht]; exact Metric.mem_ball_self one_pos
  have e : sideS W x 0 = (c q).symm 0 := Subtype.ext (by
    rw [hc, hx, sideS_of_im_eq_zero W hGl x Complex.zero_im, Complex.zero_re, add_zero])
  rw [e]
  exact ⟨(c q).map_target h0, (c q).right_inv h0⟩

omit [T2Space M] in
theorem continuous_sideS (x : ℝ) : Continuous (sideS W x) :=
  Continuous.subtype_mk (W.isEmbedding.continuous.comp (continuous_collarPoint x)) _

omit [T2Space M] in
include hGl h in
/-- The turned chart is a germ of an embedding at the origin, real on the real line. -/
theorem exists_ball_sideGerm {q : Fin m} {x : ℝ} (hx : pt q = loopPoint l x) {j : ZMod 4}
    (hj : IsForward l c q x j) :
    ∃ ε ∈ Ioo (0 : ℝ) (1 / 4), (∀ z ∈ Metric.ball (0 : ℂ) ε, sideS W x z ∈ (c q).source) ∧
      ContinuousOn (sideGerm W c q j x) (Metric.ball 0 ε) ∧
      InjOn (sideGerm W c q j x) (Metric.ball 0 ε) ∧ sideGerm W c q j x 0 = 0 ∧
      ∀ t ∈ Ioo 0 ε, (∃ r ∈ Ioo (0 : ℝ) 1, sideGerm W c q j x (t : ℝ) = (r : ℂ)) ∧
        ∃ r ∈ Ioo (0 : ℝ) 1, sideGerm W c q j x ((-t : ℝ) : ℂ) = -(r : ℂ) := by
  obtain ⟨hs, hs0⟩ := sideS_zero W hGl h hx
  obtain ⟨η, hη, hηs⟩ := Metric.mem_nhds_iff.1
    (((c q).open_source.preimage (continuous_sideS W x)).mem_nhds hs)
  obtain ⟨ν, hν, hj⟩ := hj
  set ε := min (min η ν) (1 / 8) with hεdef
  have hε : 0 < ε := lt_min (lt_min hη hν) (by norm_num)
  have hεη : ε ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hεν : ε ≤ ν := (min_le_left _ _).trans (min_le_right _ _)
  have hsrc : ∀ z ∈ Metric.ball (0 : ℂ) ε, sideS W x z ∈ (c q).source := fun z hz =>
    hηs (Metric.ball_subset_ball hεη hz)
  refine ⟨ε, ⟨hε, (min_le_right _ _).trans_lt (by norm_num)⟩, hsrc,
    ((c q).continuousOn.comp (continuous_sideS W x).continuousOn hsrc).mul continuousOn_const,
    fun z hz z' hz' e => ?_, by rw [sideGerm, hs0, zero_mul], fun t ht => ?_⟩
  · have e' := (c q).injOn (hsrc z hz) (hsrc z' hz')
      (mul_right_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 Complex.I_ne_zero)) e)
    have hsub : Metric.ball (0 : ℂ) ε ⊆ Metric.ball 0 (1 / 4) :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (by norm_num))
    exact collarPoint_injOn x (hsub hz) (hsub hz')
      (W.isEmbedding.injective (congrArg Subtype.val e'))
  · obtain ⟨⟨r, hr, e⟩, r', hr', e'⟩ := hj t ⟨ht.1, ht.2.trans_le hεν⟩
    have key : ∀ (v : ℝ) (k : ZMod 4) (ρ : ℝ), ρ ∈ Ioo (0 : ℝ) 1 →
        loopPoint l (x + v) = radiusPoint c (q, k) ρ →
        sideGerm W c q j x (v : ℂ) = (ρ : ℂ) * Complex.I ^ k.val * (-Complex.I) ^ j.val := by
      intro v k ρ hρ hv
      have he : sideS W x (v : ℂ) = (c q).symm (ρ * Complex.I ^ k.val) := Subtype.ext (by
        rw [sideS_of_im_eq_zero W hGl x (Complex.ofReal_im v), Complex.ofReal_re, hv]
        rfl)
      rw [sideGerm, he, (c q).right_inv (by rw [(h.2.2.1 q).1]; exact mul_I_pow_mem_ball hρ k)]
    have hI : ∀ i : ZMod 4, (Complex.I ^ i.val * (-Complex.I) ^ i.val = 1) ∧
        Complex.I ^ (i + 2).val * (-Complex.I) ^ i.val = -1 := fun i => by
      have h1 : (1 : ZMod 4).val = 1 := rfl
      have h2 : (2 : ZMod 4).val = 2 := rfl
      have h3 : (3 : ZMod 4).val = 3 := rfl
      have a1 : ((1 : ZMod 4) + 2).val = 3 := rfl
      have a2 : ((2 : ZMod 4) + 2).val = 0 := rfl
      have a3 : ((3 : ZMod 4) + 2).val = 1 := rfl
      rcases Manifold3.quarter_cases i with rfl | rfl | rfl | rfl <;>
        simp [h1, h2, h3, a1, a2, a3, pow_succ]
    refine ⟨⟨r, hr, ?_⟩, r', hr', ?_⟩
    · rw [key t j r hr e, mul_assoc, (hI j).1, mul_one]
    · rw [key (-t) (j + 2) r' hr' (by rwa [← sub_eq_add_neg]), mul_assoc, (hI j).2, mul_neg_one]

omit [T2Space M] in
include hGl h in
/-- **One of the two sides is the upper one.** -/
theorem isLeft_or_flipped {q : Fin m} {x : ℝ} (hx : pt q = loopPoint l x) {j : ZMod 4}
    (hj : IsForward l c q x j) :
    IsLeft W c q j x ∨ ∀ᶠ z in 𝓝 (0 : ℂ),
      (0 < z.im → (sideGerm W c q j x z).im < 0) ∧
        (z.im < 0 → 0 < (sideGerm W c q j x z).im) := by
  obtain ⟨ε, hε, hsrc, hc, hi, h0, hreal⟩ := exists_ball_sideGerm W hGl h hx hj
  set f := sideGerm W c q j x with hf
  obtain ⟨⟨r, hr, er⟩, r', hr', er'⟩ := hreal (ε / 2) ⟨by linarith [hε.1], by linarith [hε.1]⟩
  set e := min r r' with hedef
  have he : 0 < e := lt_min hr.1 hr'.1
  obtain ⟨ρ₀, hρ₀, hρ₀f⟩ := Metric.mem_nhds_iff.1
    ((hc.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε.1))).preimage_mem_nhds
      (show Metric.ball (0 : ℂ) e ∈ 𝓝 (f 0) by rw [h0]; exact Metric.ball_mem_nhds _ he))
  set ρ := min ρ₀ ε
  have hρ : 0 < ρ := lt_min hρ₀ hε.1
  have hρε : Metric.ball (0 : ℂ) ρ ⊆ Metric.ball 0 ε := Metric.ball_subset_ball (min_le_right _ _)
  -- the real values come from the real line
  have hline : ∀ z ∈ Metric.ball (0 : ℂ) ρ, (f z).im = 0 → z.im = 0 := by
    intro z hz hz0
    have hg : ContinuousOn (fun t : ℝ => (f (t : ℂ)).re) (Icc (-(ε / 2)) (ε / 2)) :=
      Complex.continuous_re.comp_continuousOn (hc.comp Complex.continuous_ofReal.continuousOn
        fun t ht => by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          constructor <;> linarith [ht.1, ht.2, hε.1])
    have hlt : |(f z).re| < e := (Complex.abs_re_le_norm _).trans_lt
      (by simpa using hρ₀f (Metric.ball_subset_ball (min_le_left _ _) hz))
    have hmem : (f z).re ∈ Icc (f ((-(ε / 2) : ℝ) : ℂ)).re (f ((ε / 2 : ℝ) : ℂ)).re := by
      rw [er, er']
      constructor
      · simp only [Complex.neg_re, Complex.ofReal_re]
        linarith [(abs_lt.1 hlt).1, min_le_right r r']
      · simp only [Complex.ofReal_re]
        linarith [(abs_lt.1 hlt).2, min_le_left r r']
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc (by linarith [hε.1]) hg hmem
    have htb : (t : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [ht.1, ht.2, hε.1]
    have htim : (f (t : ℂ)).im = 0 := by
      rcases lt_trichotomy t 0 with ht0 | ht0 | ht0
      · obtain ⟨-, v, -, ev⟩ := hreal (-t) ⟨by linarith, by linarith [ht.1, hε.1]⟩
        rw [neg_neg] at ev
        rw [ev]
        simp
      · rw [ht0, Complex.ofReal_zero, h0, Complex.zero_im]
      · obtain ⟨⟨v, -, ev⟩, -⟩ := hreal t ⟨ht0, by linarith [ht.2, hε.1]⟩
        rw [ev, Complex.ofReal_im]
    rw [hi (hρε hz) htb (Complex.ext hte.symm (hz0.trans htim.symm)), Complex.ofReal_im]
  have hreal0 : ∀ z ∈ Metric.ball (0 : ℂ) ρ, z.im = 0 → (f z).im = 0 := by
    intro z hz hz0
    have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hz0)
    have hlt : |z.re| < ε := (Complex.abs_re_le_norm z).trans_lt (by simpa using hρε hz)
    rw [hzr]
    rcases lt_trichotomy z.re 0 with ht0 | ht0 | ht0
    · obtain ⟨-, v, -, ev⟩ := hreal (-z.re) ⟨by linarith, by linarith [(abs_lt.1 hlt).1]⟩
      rw [neg_neg] at ev
      rw [ev]
      simp
    · rw [ht0, Complex.ofReal_zero, h0, Complex.zero_im]
    · obtain ⟨⟨v, -, ev⟩, -⟩ := hreal z.re ⟨ht0, by linarith [(abs_lt.1 hlt).2]⟩
      rw [ev, Complex.ofReal_im]
  have hconv : ∀ s : Set ℂ, Convex ℝ s → s ⊆ Metric.ball 0 ρ → (∀ z ∈ s, z.im ≠ 0) →
      (∀ z ∈ s, 0 < (f z).im) ∨ ∀ z ∈ s, (f z).im < 0 := by
    intro s hs hsub hne
    have hK : IsPreconnected ((fun z => (f z).im) '' s) :=
      hs.isPreconnected.image _
        (Complex.continuous_im.comp_continuousOn (hc.mono (hsub.trans hρε)))
    have h0' : (0 : ℝ) ∉ (fun z => (f z).im) '' s := by
      rintro ⟨z, hz, hz0⟩
      exact hne z hz (hline z (hsub hz) hz0)
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨z, hz, hz1⟩, z', hz', hz1'⟩ := hcon
    exact h0' (hK.ordConnected.out (mem_image_of_mem _ hz) (mem_image_of_mem _ hz') ⟨hz1, hz1'⟩)
  set Hu : Set ℂ := Metric.ball 0 ρ ∩ {z | 0 < z.im}
  set Hl : Set ℂ := Metric.ball 0 ρ ∩ {z | z.im < 0}
  have hu := hconv Hu ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)) inter_subset_left
    fun z hz => ne_of_gt hz.2
  have hl := hconv Hl ((convex_ball _ _).inter (convex_halfSpace_im_lt 0)) inter_subset_left
    fun z hz => ne_of_lt hz.2
  have hopen : f '' Metric.ball 0 ρ ∈ 𝓝 (0 : ℂ) :=
    (Complex.isOpen_image_of_continuousOn_of_injOn Metric.isOpen_ball (hc.mono hρε)
      (hi.mono hρε)).mem_nhds ⟨0, Metric.mem_ball_self hρ, h0⟩
  obtain ⟨η, hη, hηf⟩ := Metric.mem_nhds_iff.1 hopen
  have hboth : ∀ σ : ℝ, |σ| = η / 2 → ∃ z ∈ Metric.ball (0 : ℂ) ρ, (f z).im = σ := by
    intro σ hσ
    obtain ⟨z, hz, hze⟩ := hηf (show (σ : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) η by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, hσ]
      linarith)
    exact ⟨z, hz, by simp [hze]⟩
  have hball : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Metric.ball (0 : ℂ) ρ := Metric.ball_mem_nhds _ hρ
  rcases hu with hu | hu <;> rcases hl with hl | hl
  · obtain ⟨z, hz, hze⟩ := hboth (-(η / 2)) (by rw [abs_neg, abs_of_pos (by linarith)])
    rcases lt_trichotomy z.im 0 with hz0 | hz0 | hz0
    · linarith [hl z ⟨hz, hz0⟩]
    · linarith [hreal0 z hz hz0]
    · linarith [hu z ⟨hz, hz0⟩]
  · refine Or.inl (hball.mono fun z hz => ⟨hsrc z (hρε hz), ⟨fun w => hu z ⟨hz, w⟩, fun w => ?_⟩,
      fun w => hl z ⟨hz, w⟩, fun w => ?_⟩)
    · rcases lt_trichotomy z.im 0 with hz0 | hz0 | hz0
      · linarith [hl z ⟨hz, hz0⟩]
      · linarith [hreal0 z hz hz0]
      · exact hz0
    · rcases lt_trichotomy z.im 0 with hz0 | hz0 | hz0
      · exact hz0
      · linarith [hreal0 z hz hz0]
      · linarith [hu z ⟨hz, hz0⟩]
  · exact Or.inr (hball.mono fun z hz => ⟨fun w => hu z ⟨hz, w⟩, fun w => hl z ⟨hz, w⟩⟩)
  · obtain ⟨z, hz, hze⟩ := hboth (η / 2) (abs_of_pos (by linarith))
    rcases lt_trichotomy z.im 0 with hz0 | hz0 | hz0
    · linarith [hl z ⟨hz, hz0⟩]
    · linarith [hreal0 z hz hz0]
    · linarith [hu z ⟨hz, hz0⟩]

omit [T2Space M] in
include hGl h in
/-- At the extra point the positive side is on the left. -/
theorem isLeft_base (hj : IsForward l c p₀ 0 2) : IsLeft W c p₀ 2 0 := by
  have hp : pt p₀ = loopPoint l 0 := by rw [h.1.2.1]; simp [loopPoint]
  refine (isLeft_or_flipped W hGl h hp hj).resolve_right fun hflip => ?_
  obtain ⟨ε, hε, hs⟩ := h.2.2.2.1
  obtain ⟨η, hη, hηs⟩ := Metric.eventually_nhds_iff.1 hflip
  obtain ⟨y, hy0, hy⟩ : ∃ y, 0 < y ∧ y < min (min η (ε / δ)) 1 :=
    exists_between (lt_min (lt_min hη (div_pos hε W.width.1)) one_pos)
  have hy1 : y < η := hy.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hy2 : δ * y < ε := by
    have := hy.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ W.width.1] at this
    linarith
  have hy3 : y < 1 := hy.trans_le (min_le_right _ _)
  set z : ℂ := ⟨0, -y⟩
  have hneg := (hηs (show dist z 0 < η by
    rw [dist_zero_right]
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ = y := by simp [z, abs_of_pos hy0]
      _ < η := hy1)).2 (by simp [z, hy0])
  obtain ⟨-, r, hr, er⟩ := hs (δ * y) ⟨mul_pos W.width.1 hy0, hy2⟩
  have he : sideS W 0 z = (c p₀).symm (r * Complex.I) := by
    refine Subtype.ext ?_
    show W.toFun (collarPoint 0 z) = _
    rw [← er]
    have hm : (-y : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hsp : collarPoint 0 z = (1, ⟨-y, hm⟩, 0) := by
      simp [collarPoint, z, projIcc_of_mem _ hm]
    rw [hsp, ← (W.meet_one (Circle.exp (2 * π * (δ * -y))) 0 (1, ⟨-y, hm⟩, 0)).2 ⟨rfl, rfl, rfl⟩,
      hGl]
    simp [mul_neg]
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have hI : (r : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [abs_of_pos hr.1] using hr.2
  rw [sideGerm, he, (c p₀).right_inv (by rw [(h.2.2.1 p₀).1]; exact hI), h2] at hneg
  simp [pow_two] at hneg
  linarith [hr.1]

include hd h in
/-- An arc along the loop stays on it. -/
theorem mem_range_loop_of_arc {d : Fin m × ZMod 4} (hd0 : d.2 = 0 ∨ d.2 = 2)
    (hl : pt d.1 ∈ range (l 0)) {H : ℝ → M} (hH : ContinuousOn H (Icc 0 1)) (h0 : H 0 = pt d.1)
    (hon : ∀ t ∈ Ioo (0 : ℝ) 1,
      H t ∈ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j) ∧ H t ∉ range pt)
    (hstart : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1, H t = radiusPoint c d r) :
    ∀ t ∈ Icc (0 : ℝ) 1, H t ∈ range (l 0) := by
  have hk := (endKey_eq_iff_of_mem_range hd h hl d.2).2 hd0
  obtain ⟨ρ, hρ, hsub⟩ := CodeSquare.exists_radius h hd.isBorderedDiagram d
  rw [show endKey p₀ low up d = Sum.inl (Sum.inr 0) from hk] at hsub
  have htend : Tendsto H (𝓝[>] (0 : ℝ)) (𝓝 (pt d.1)) := h0 ▸ (hH 0
    (left_mem_Icc.2 zero_le_one)).mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
  obtain ⟨t₀, ⟨r, hr, hrt⟩, ht₀⟩ :=
    ((eventually_radius h d hρ htend hstart).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  set o : (Fin g ⊕ Fin 2) ⊕ Fin (g + 1) := Sum.inl (Sum.inr 0)
  have hcl : IsClosed (⋃ o' ∈ ({o}ᶜ : Set ((Fin g ⊕ Fin 2) ⊕ Fin (g + 1))),
      range (keyCircle a b l o')) :=
    (Set.toFinite _).isClosed_biUnion fun o' _ => isClosed_keyCircle hd.isBorderedDiagram o'
  have hin : H '' Ioo 0 1 ⊆ range (keyCircle a b l o) := by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_Ioo.image _ (hH.mono Ioo_subset_Icc_self)) _ _
      (isClosed_keyCircle hd.isBorderedDiagram o) hcl ?_ ?_).resolve_right fun hv => ?_
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨o', ho'⟩ : ∃ o', H t ∈ range (keyCircle a b l o') := by
        rcases (hon t ht).1 with (h' | h') | h' <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h'
        exacts [⟨Sum.inl (Sum.inl i), hi⟩, ⟨Sum.inl (Sum.inr i), hi⟩, ⟨Sum.inr i, hi⟩]
      by_cases e : o' = o
      · exact Or.inl (e ▸ ho')
      · exact Or.inr (mem_biUnion e ho')
    · refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨t, ht, rfl⟩, hx, hx'⟩
      obtain ⟨o', ho', hx'⟩ := mem_iUnion₂.1 hx'
      exact (hon t ht).2 (keyCircle_inter h hd.isBorderedDiagram ho' hx' hx)
    · obtain ⟨o', ho', hx'⟩ := mem_iUnion₂.1 (hv (mem_image_of_mem H ht₀))
      exact (hon t₀ ht₀).2 (keyCircle_inter h hd.isBorderedDiagram ho' hx' (hrt ▸ hsub r hr))
  intro t ht
  have hcl' := ContinuousOn.image_closure (s := Ioo (0 : ℝ) 1) (f := H)
    (by rwa [closure_Ioo zero_ne_one])
  rw [closure_Ioo zero_ne_one] at hcl'
  exact closure_minimal hin (isClosed_keyCircle hd.isBorderedDiagram o)
    (hcl' (mem_image_of_mem _ ht))

include hGl hd h in
/-- **The arc to the next crossing keeps the left side.** -/
theorem IsLeft.of_edge {q q' : Fin m} {x x' : ℝ} (hx : pt q = loopPoint l x)
    (hx' : pt q' = loopPoint l x') {j j' : ZMod 4} (hj0 : j = 0 ∨ j = 2) (hj0' : j' = 0 ∨ j' = 2)
    (hj' : IsForward l c q' x' j') (he : edge (q, j) = (q', j' + 2))
    (hleft : IsLeft W c q j x) : IsLeft W c q' j' x' := by
  refine (isLeft_or_flipped W hGl h hx' hj').resolve_right fun hflip => ?_
  obtain ⟨-, -, H, hH, h0, h1, hon, ⟨ε, hε, hs⟩, -, hoff⟩ := h.2.2.2.2.2.1 (q, j)
  have hq : ContinuousOn (fun t => H t 0) (Icc 0 1) :=
    hH.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht => ⟨ht, left_mem_Icc.2 zero_le_one⟩
  have hloop := mem_range_loop_of_arc hd h (d := (q, j)) hj0 ⟨_, hx.symm⟩ hq h0 hon
    (by filter_upwards [Ioo_mem_nhdsGT hε] with t ht using hs t ht)
  obtain ⟨O, hO, hOC⟩ := W.exists_isOpen
  have hOl : ∀ u, l 0 u ∈ O := fun u => by
    rw [← hGl, ← W.apply_zero]
    exact (hOC.symm.subset ⟨(u, midWidth, 0), by simp [midWidth], rfl⟩).1
  obtain ⟨σ, hσ, hσ1, hσO⟩ :
      ∃ σ > (0 : ℝ), σ ≤ 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 σ, H t s ∈ O := by
    set K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc 0 1 ∩ uncurry H ⁻¹' Oᶜ with hK
    have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (hH.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) hO.isClosed_compl)
      inter_subset_left
    have h0K : (0 : ℝ) ∉ Prod.snd '' K := by
      rintro ⟨⟨t, s⟩, ⟨⟨ht, -⟩, hmem⟩, rfl⟩
      obtain ⟨u, hu⟩ := hloop t ht
      exact hmem (show H t 0 ∈ O by rw [show H t 0 = l 0 u from hu.symm]; exact hOl u)
    obtain ⟨σ, hσ, hσK⟩ := Metric.mem_nhds_iff.1
      ((hKc.image continuous_snd).isClosed.isOpen_compl.mem_nhds h0K)
    refine ⟨min (σ / 2) 1, by positivity, min_le_right _ _, fun t ht s hs => by_contra fun hn => ?_⟩
    refine hσK (show s ∈ Metric.ball (0 : ℝ) σ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hs.1, hs.2, min_le_left (σ / 2) 1]) ⟨(t, s),
        ⟨⟨ht, hs.1, hs.2.trans (min_le_right _ _)⟩, hn⟩, rfl⟩
  have : Nonempty CollarDomain := ⟨(1, midWidth, 0)⟩
  set p : ℝ → ℝ → CollarDomain := fun t s => invFun W.toFun (H t s)
  have hp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) σ, W.toFun (p t s) = H t s ∧
      ((p t s).2.2 : ℝ) = 0 ∧ (s = 0 ↔ ((p t s).2.1 : ℝ) = 0) := by
    intro t ht s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · obtain ⟨u, hu⟩ := hloop t ht
      have he' : W.toFun (u, midWidth, 0) = H t 0 := (W.apply_zero u 0).trans ((hGl 0 u).trans hu)
      have hpe : p t 0 = (u, midWidth, 0) := by
        show invFun W.toFun (H t 0) = _
        rw [← he']
        exact leftInverse_invFun W.isEmbedding.injective _
      rw [hpe]
      exact ⟨he', rfl, iff_of_true rfl rfl⟩
    · obtain ⟨hS, hAB⟩ := (hoff s ⟨hs0, hs.2.trans hσ1⟩).2.2 t ht
      obtain ⟨y, -, hy⟩ := hOC.subset ⟨hσO t ht s hs, hS.1⟩
      have hpe : p t s = y := by
        show invFun W.toFun (H t s) = y
        rw [← hy]
        exact leftInverse_invFun W.isEmbedding.injective _
      have hr : y.2.2 = 0 := Subtype.ext ((W.mem_U_iff y).1 (hy.symm ▸ hS.2))
      rw [hpe]
      refine ⟨hy, congrArg Subtype.val hr, iff_of_false hs0.ne' fun hx0 => hAB ?_⟩
      refine Or.inl (Or.inr (mem_iUnion.2 ⟨0, y.1, ?_⟩))
      rw [← hGl, ← W.apply_zero, ← hy]
      exact congrArg W.toFun (Prod.ext rfl (Prod.ext (Subtype.ext hx0.symm) hr.symm))
  have hpc : ContinuousOn (uncurry p) (Icc 0 1 ×ˢ Icc 0 σ) :=
    W.isEmbedding.isInducing.continuousOn_iff.2
      ((hH.mono (prod_mono Subset.rfl (Icc_subset_Icc le_rfl hσ1))).congr
        fun q hq => (hp q.1 hq.1 q.2 hq.2).1)
  -- the pushed arc comes to each end from one side of the collar
  have hcorner : ∀ (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ∀ (v : Fin m) (y : ℝ) (i k : ZMod 4),
      H t 0 = pt v → pt v = loopPoint l y →
      (∀ s ∈ Ioc (0 : ℝ) 1, H t s ∈ cornerSet (c v) i) →
      (∀ z ∈ sector i, 0 < (z * (-Complex.I) ^ k.val).im) →
      Tendsto (fun s => collarCoord y (p t s)) (𝓝[>] 0) (𝓝 0) ∧
        ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < (sideGerm W c v k y (collarCoord y (p t s))).im := by
    intro t ht v y i k hv hy hmem hsec
    have hpe : p t 0 = (Circle.exp (2 * π * y), midWidth, 0) := by
      have e : W.toFun (Circle.exp (2 * π * y), midWidth, 0) = H t 0 := by
        rw [hv, hy]
        exact (W.apply_zero _ 0).trans (hGl 0 _)
      show invFun W.toFun (H t 0) = _
      rw [← e]
      exact leftInverse_invFun W.isEmbedding.injective _
    refine ⟨(tendsto_collarCoord y).comp ?_, ?_⟩
    · have hc0 : ContinuousWithinAt (fun s => p t s) (Icc 0 σ) 0 :=
        (hpc (t, 0) ⟨ht, le_rfl, hσ.le⟩).comp (f := fun s => (t, s))
          (continuousWithinAt_const.prodMk continuousWithinAt_id) fun s hs => ⟨ht, hs⟩
      rw [ContinuousWithinAt, hpe] at hc0
      exact hc0.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hσ))
    · filter_upwards [Ioo_mem_nhdsGT hσ] with s hs
      obtain ⟨z, hz, hze⟩ := hmem s ⟨hs.1, hs.2.le.trans hσ1⟩
      obtain ⟨hW, hr, -⟩ := hp t ht s (Ioo_subset_Icc_self hs)
      have hside : sideS W y (collarCoord y (p t s)) = (c v).symm z := Subtype.ext (by
        show W.toFun (collarPoint y (collarCoord y (p t s))) = _
        rw [collarPoint_collarCoord y hr, hW]
        exact hze.symm)
      rw [sideGerm, hside, (c v).right_inv
        (by rw [(h.2.2.1 v).1]; exact Manifold3.sector_subset_ball _ hz)]
      exact hsec z hz
  have hs1 : ∀ s ∈ Ioc (0 : ℝ) 1, H 1 s ∈ cornerSet (c q') (j' + 1) := fun s hs => by
    have h' := (hoff s hs).2.1
    simpa [faceNext, he, show j' + 2 - 1 = j' + 1 by ring] using h'
  have hsec1 : ∀ z ∈ sector (j' + 1), 0 < (z * (-Complex.I) ^ j'.val).im := by
    intro z hz
    have h1 : (1 : ZMod 4).val = 1 := rfl
    have h2 : (2 : ZMod 4).val = 2 := rfl
    have a2 : ((2 : ZMod 4) + 1).val = 3 := rfl
    have h' := hz.2.1
    rcases hj0' with rfl | rfl <;> simp [h1, h2, a2, pow_succ] at h' ⊢ <;> linarith
  obtain ⟨ht0, he0⟩ := hcorner 0 (left_mem_Icc.2 zero_le_one) q x j j h0 hx
    (fun s hs => (hoff s hs).1) fun z hz => hz.2.2
  obtain ⟨ht1, he1⟩ := hcorner 1 (right_mem_Icc.2 zero_le_one) q' x' (j' + 1) j'
    (by rw [h1, he]) hx' hs1 hsec1
  obtain ⟨s, ⟨⟨hp0, hpf0⟩, ⟨hn1, hpf1⟩⟩, hsσ⟩ :=
    (((ht0.eventually hleft).and he0).and ((ht1.eventually hflip).and he1)).and
      (Ioo_mem_nhdsGT hσ) |>.exists
  have hpos : 0 < ((p 0 s).2.1 : ℝ) := hp0.2.1.2 hpf0
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, ((p t s).2.1 : ℝ) ≠ 0 := fun t ht hx0 =>
    hsσ.1.ne' ((hp t ht s (Ioo_subset_Icc_self hsσ)).2.2.2 hx0)
  have hneg : ((p 1 s).2.1 : ℝ) < 0 := by
    rcases lt_or_gt_of_ne (hne 1 (right_mem_Icc.2 zero_le_one)) with w' | w'
    · exact w'
    · exact absurd (hn1.1 w') (not_lt.2 hpf1.le)
  have hcont : ContinuousOn (fun t => ((p t s).2.1 : ℝ)) (Icc 0 1) :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).comp_continuousOn
      (hpc.comp (f := fun t => (t, s)) (continuousOn_id.prodMk continuousOn_const)
        fun t ht => ⟨ht, Ioo_subset_Icc_self hsσ⟩)
  obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc' zero_le_one hcont ⟨hneg.le, hpos.le⟩
  exact hne t ht ht'

include hGl hd h in
/-- **The positive side is on the left at every crossing.** -/
theorem isLeft_of_collar (s : TwistSite p₀ edge low P n) {θ : ℕ → ℝ} (hθ0 : θ 0 = 0)
    (hpt : ∀ k ≤ n + 1, pt (s.pt k) = loopPoint l (θ k))
    (hfwd : ∀ k ≤ n, IsForward l c (s.pt k) (θ k) (s.dir k)) :
    ∀ k ≤ n, IsLeft W c (s.pt k) (s.dir k) (θ k) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [s.pt_zero, s.dir_zero, hθ0]
    have h0 := hfwd 0 (Nat.zero_le n)
    rw [s.pt_zero, s.dir_zero, hθ0] at h0
    exact isLeft_base W hGl h h0
  | succ k ih =>
    intro hk
    exact IsLeft.of_edge W hGl hd h (hpt k (by omega)) (hpt (k + 1) (by omega))
      (s.dir_eq k (by omega)) (s.dir_eq _ hk) (hfwd _ hk) (s.edge_pt k (by omega)) (ih (by omega))

end FloerTheory.BorderedUniqueness
