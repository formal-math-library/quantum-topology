/-
The potential of the two abelian pieces of a model connection of the Hopf link with its arc, on
pairs of complex numbers.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The potential of the Hopf model

The domain `SingularInstanton.twoCone` consists of the pairs `(z, w)` of non-zero complex numbers
of which not both are positive reals: it is the cone over the complement of the Hopf link with its
arc.  The function `SingularInstanton.potential` jumps by `1` across the half hyperplane on which
`w` is a negative real and rises from `0` to `1` inside the band `|Im w| < |w| b(z)` around the
positive reals, whose width `b(z)` shrinks to zero as `z` becomes a positive real.  Its
differential extends to a smooth closed 1-form `SingularInstanton.potentialForm` on the domain,
supported in the half band; the supports for `(z, w)` and for `(w, z)` are disjoint.  The period
of the form around a loop is the winding number of `w`, as `arg w / 2π - potential` is continuous.
-/

open scoped ContDiff Topology
open Filter

noncomputable section

namespace SingularInstanton

/-- The pairs of non-zero complex numbers of which not both are positive reals. -/
def twoCone : Set (ℂ × ℂ) :=
  {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ (p.1.im ≠ 0 ∨ p.1.re < 0 ∨ p.2.im ≠ 0 ∨ p.2.re < 0)}

/-- The width `b(z) = (1 - Re z / |z|) / 4` of the band. -/
def bandWidth (z : ℂ) : ℝ := (1 - z.re / ‖z‖) / 4

/-- The sine `Im w / |w|` of the argument of `w`. -/
def sineArg (w : ℂ) : ℝ := w.im / ‖w‖

/-- The potential: for `Re w > 0` and `|Im w| < |w| b(z)` it is a smooth step of
`Im w / (|w| b(z))` from `0` to `1`, and elsewhere `1` for `Im w ≥ 0` and `0` for `Im w < 0`. -/
def potential (p : ℂ × ℂ) : ℝ :=
  if 0 < p.2.re ∧ |sineArg p.2| < bandWidth p.1 then
    Real.smoothTransition (sineArg p.2 / bandWidth p.1 + 1 / 2)
  else if 0 ≤ p.2.im then 1 else 0

/-- The differential of the potential on `Re w > 0`, extended by zero: the smooth closed 1-form
with the jumps of the potential removed. -/
def potentialForm (p : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℝ :=
  if 0 < p.2.re then fderiv ℝ potential p else 0

/-- The pair lies outside the half band around the positive reals of `w`. -/
def OffBand (p : ℂ × ℂ) : Prop :=
  p.2.re ≤ 0 ∨ bandWidth p.1 / 2 < |sineArg p.2|

variable {p : ℂ × ℂ}

/-- The domain is open. -/
theorem isOpen_twoCone : IsOpen twoCone :=
  (isOpen_compl_singleton.preimage continuous_fst).and <|
    (isOpen_compl_singleton.preimage continuous_snd).and <|
      ((isOpen_ne_fun (Complex.continuous_im.comp continuous_fst) continuous_const).union <|
        (isOpen_lt (Complex.continuous_re.comp continuous_fst) continuous_const).union <|
          (isOpen_ne_fun (Complex.continuous_im.comp continuous_snd) continuous_const).union <|
            isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const)

/-- The domain is symmetric in the two numbers. -/
theorem swap_mem_twoCone (hp : p ∈ twoCone) : p.swap ∈ twoCone := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨h2, h1, ?_⟩
  simp only [Prod.fst_swap, Prod.snd_swap]
  tauto

/-- The domain is a cone: it is stable under the positive dilations. -/
theorem smul_mem_twoCone {c : ℝ} (hc : 0 < c) (hp : p ∈ twoCone) : c • p ∈ twoCone := by
  simp only [twoCone, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, ne_eq, smul_eq_zero,
    Complex.smul_re, Complex.smul_im, smul_eq_mul, mul_eq_zero, hc.ne', false_or,
    mul_neg_iff, hc, true_and, hc.le.not_gt, false_and, or_false] at hp ⊢
  exact hp

/-- The band is no wider than `1/2` and not narrower than zero. -/
theorem bandWidth_mem (z : ℂ) : bandWidth z ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  have h : |z.re / ‖z‖| ≤ 1 := by
    rw [abs_div, abs_norm]
    exact div_le_one_of_le₀ (Complex.abs_re_le_norm z) (norm_nonneg _)
  rw [abs_le] at h
  constructor <;> unfold bandWidth <;> linarith

/-- The band has width zero only at a positive real `z`. -/
theorem bandWidth_pos {z : ℂ} (hz : z ≠ 0) (h : z.im ≠ 0 ∨ z.re < 0) : 0 < bandWidth z := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hlt : z.re < ‖z‖ := by
    rcases h with h | h
    · exact (le_abs_self _).trans_lt (Complex.abs_re_lt_norm.2 h)
    · linarith
  have h1 : z.re / ‖z‖ < 1 := by rwa [div_lt_one hn]
  unfold bandWidth
  linarith

/-- Where the band has width zero, the second number is not a positive real. -/
theorem sineArg_ne_zero_of_bandWidth (hp : p ∈ twoCone) (hre : 0 < p.2.re)
    (hb : bandWidth p.1 = 0) : sineArg p.2 ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := hp
  have him : p.2.im ≠ 0 := by
    rcases h3 with h | h | h | h
    · exact absurd hb (bandWidth_pos h1 (Or.inl h)).ne'
    · exact absurd hb (bandWidth_pos h1 (Or.inr h)).ne'
    · exact h
    · linarith
  exact div_ne_zero him (norm_ne_zero_iff.2 h2)

/-- The width of the band is continuous at a non-zero number. -/
theorem continuousAt_bandWidth {z : ℂ} (hz : z ≠ 0) : ContinuousAt bandWidth z :=
  (continuousAt_const.sub
    (Complex.continuous_re.continuousAt.div continuous_norm.continuousAt
      (norm_ne_zero_iff.2 hz))).div_const 4

/-- The sine of the argument is continuous at a non-zero number. -/
theorem continuousAt_sineArg {w : ℂ} (hw : w ≠ 0) : ContinuousAt sineArg w :=
  Complex.continuous_im.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.2 hw)

/-- Strictly outside the half band the potential is locally one of the constants `0` and `1`. -/
theorem potential_eventuallyEq_of_bandWidth_lt (hp : p ∈ twoCone)
    (h : bandWidth p.1 / 2 < |sineArg p.2|) :
    potential =ᶠ[𝓝 p] fun _ => if 0 ≤ p.2.im then 1 else 0 := by
  have h1 := hp.1
  have h2 := hp.2.1
  have hb : ContinuousAt (fun q : ℂ × ℂ => bandWidth q.1) p :=
    ContinuousAt.comp (continuousAt_bandWidth h1) continuousAt_fst
  have hs : ContinuousAt (fun q : ℂ × ℂ => sineArg q.2) p :=
    ContinuousAt.comp (continuousAt_sineArg h2) continuousAt_snd
  have hne : sineArg p.2 ≠ 0 := fun e => by
    rw [e, abs_zero] at h
    linarith [(bandWidth_mem p.1).1]
  have hn : ∀ {w : ℂ}, w ≠ 0 → (0 < sineArg w ↔ 0 < w.im) ∧ (sineArg w < 0 ↔ w.im < 0) := by
    intro w hw
    exact ⟨div_pos_iff_of_pos_right (norm_pos_iff.2 hw),
      ⟨fun h => by
        contrapose! h
        exact div_nonneg h (norm_nonneg w), fun h => div_neg_of_neg_of_pos h (norm_pos_iff.2 hw)⟩⟩
  have hsign : ∀ᶠ q in 𝓝 p, (0 ≤ q.2.im ↔ 0 ≤ p.2.im) ∧
      (0 ≤ p.2.im → 0 < sineArg q.2) ∧ (¬ 0 ≤ p.2.im → sineArg q.2 < 0) := by
    rcases hne.lt_or_gt with hneg | hpos
    · filter_upwards [hs.eventually_lt continuousAt_const hneg,
        (continuous_snd.tendsto p).eventually (isOpen_compl_singleton.mem_nhds h2)] with q hq hq2
      have hi := (hn h2).2.1 hneg
      exact ⟨iff_of_false ((hn hq2).2.1 hq).not_ge hi.not_ge, fun e => absurd e hi.not_ge,
        fun _ => hq⟩
    · filter_upwards [continuousAt_const.eventually_lt hs hpos,
        (continuous_snd.tendsto p).eventually (isOpen_compl_singleton.mem_nhds h2)] with q hq hq2
      have hi := (hn h2).1.1 hpos
      exact ⟨iff_of_true ((hn hq2).1.1 hq).le hi.le, fun _ => hq, fun e => absurd hi.le e⟩
  filter_upwards [(hb.div_const 2).eventually_lt hs.abs h, hsign] with q hq ⟨hq2, hpos, hneg⟩
  unfold potential
  split_ifs with hA hi hi hi'
  · have hbq : 0 < bandWidth q.1 := (abs_nonneg _).trans_lt hA.2
    refine Real.smoothTransition.one_of_one_le ?_
    have hs' := hpos hi
    rw [abs_of_pos hs'] at hq
    have : 1 / 2 ≤ sineArg q.2 / bandWidth q.1 := by
      rw [le_div_iff₀ hbq]
      linarith
    linarith
  · have hbq : 0 < bandWidth q.1 := (abs_nonneg _).trans_lt hA.2
    refine Real.smoothTransition.zero_of_nonpos ?_
    have hs' := hneg hi
    rw [abs_of_neg hs'] at hq
    have : sineArg q.2 / bandWidth q.1 ≤ -(1 / 2) := by
      rw [div_le_iff₀ hbq]
      linarith
    linarith
  all_goals tauto

/-- Outside the half band the potential takes only the values `0` and `1` nearby and the 1-form
vanishes nearby. -/
theorem OffBand.eventually (hp : p ∈ twoCone) (h : OffBand p) :
    ∀ᶠ q in 𝓝 p, (potential q = 0 ∨ potential q = 1) ∧ potentialForm q = 0 := by
  have h1 := hp.1
  have h2 := hp.2.1
  by_cases hb : bandWidth p.1 / 2 < |sineArg p.2|
  · filter_upwards [eventually_eventually_nhds.2
      (potential_eventuallyEq_of_bandWidth_lt hp hb)] with q hq
    refine ⟨?_, ?_⟩
    · rw [hq.self_of_nhds]
      split_ifs <;> simp
    · unfold potentialForm
      split_ifs with hre
      · rw [EventuallyEq.fderiv_eq hq, fderiv_fun_const, Pi.zero_apply]
      · rfl
  · rcases (h.resolve_right hb).lt_or_eq with hre | hre
    · filter_upwards [((Complex.continuous_re.comp continuous_snd).tendsto p).eventually
        (gt_mem_nhds hre)] with q (hq : q.2.re < 0)
      refine ⟨?_, if_neg hq.not_gt⟩
      rw [potential, if_neg fun e => hq.not_gt e.1]
      split_ifs <;> simp
    · exfalso
      have hi : p.2.im ≠ 0 := fun hi => h2 (Complex.ext hre hi)
      have hs : |sineArg p.2| = 1 := by
        rw [sineArg, abs_div, abs_norm, Complex.abs_im_eq_norm.2 hre,
          div_self (norm_ne_zero_iff.2 h2)]
      linarith [(bandWidth_mem p.1).2]

/-- The potential is smooth at the points with `Re w > 0`. -/
theorem contDiffAt_potential (hp : p ∈ twoCone) (hre : 0 < p.2.re) :
    ContDiffAt ℝ ∞ potential p := by
  have h1 := hp.1
  have h2 := hp.2.1
  rcases (bandWidth_mem p.1).1.eq_or_lt with hb | hb
  · exact contDiffAt_const.congr_of_eventuallyEq (potential_eventuallyEq_of_bandWidth_lt hp
      (by simpa [← hb] using sineArg_ne_zero_of_bandWidth hp hre hb.symm))
  · have hbs : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => bandWidth q.1) p :=
      (contDiffAt_const.sub ((Complex.reCLM.contDiff.contDiffAt.comp p contDiffAt_fst).div
        (contDiffAt_fst.norm ℝ h1) (norm_ne_zero_iff.2 h1))).div_const 4
    have hss : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => sineArg q.2) p :=
      (Complex.imCLM.contDiff.contDiffAt.comp p contDiffAt_snd).div
        (contDiffAt_snd.norm ℝ h2) (norm_ne_zero_iff.2 h2)
    refine ((Real.smoothTransition.contDiff (n := ⊤)).contDiffAt.comp p
      ((hss.div hbs hb.ne').add (contDiffAt_const (c := (1 / 2 : ℝ))))).congr_of_eventuallyEq ?_
    filter_upwards [((Complex.continuous_re.comp continuous_snd).tendsto p).eventually
      (lt_mem_nhds hre), continuousAt_const.eventually_lt hbs.continuousAt hb,
      (continuous_snd.tendsto p).eventually (isOpen_compl_singleton.mem_nhds h2)]
      with q (hq : 0 < q.2.re) hbq hq2
    show potential q = Real.smoothTransition (sineArg q.2 / bandWidth q.1 + 1 / 2)
    unfold potential
    split_ifs with hA hi
    · rfl
    · have hs : bandWidth q.1 ≤ |sineArg q.2| := not_lt.1 fun e => hA ⟨hq, e⟩
      rw [abs_of_nonneg (show 0 ≤ sineArg q.2 from div_nonneg hi (norm_nonneg _)),
        ← one_le_div hbq] at hs
      exact (Real.smoothTransition.one_of_one_le (by linarith)).symm
    · have hs : bandWidth q.1 ≤ |sineArg q.2| := not_lt.1 fun e => hA ⟨hq, e⟩
      rw [abs_of_neg (show sineArg q.2 < 0 from
          div_neg_of_neg_of_pos (not_le.1 hi) (norm_pos_iff.2 hq2)),
        ← one_le_div hbq, neg_div] at hs
      exact (Real.smoothTransition.zero_of_nonpos (by linarith)).symm

/-- The 1-form is smooth on the domain. -/
theorem contDiffAt_potentialForm (hp : p ∈ twoCone) : ContDiffAt ℝ ∞ potentialForm p := by
  by_cases h : OffBand p
  · exact contDiffAt_const.congr_of_eventuallyEq ((h.eventually hp).mono fun q hq => hq.2)
  · have hre : 0 < p.2.re := not_le.1 fun e => h (Or.inl e)
    refine ((contDiffAt_potential hp hre).fderiv_right (m := ∞) (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [((Complex.continuous_re.comp continuous_snd).tendsto p).eventually
      (lt_mem_nhds hre)] with q (hq : 0 < q.2.re)
    exact if_pos hq

/-- Near each point the potential is either differentiable with differential the 1-form, or takes
the values `0` and `1` only while the 1-form vanishes. -/
theorem potential_cases (hp : p ∈ twoCone) :
    (∀ᶠ q in 𝓝 p, (potential q = 0 ∨ potential q = 1) ∧ potentialForm q = 0) ∨
      ∀ᶠ q in 𝓝 p, HasFDerivAt potential (potentialForm q) q := by
  by_cases h : OffBand p
  · exact Or.inl (h.eventually hp)
  · have hre : 0 < p.2.re := not_le.1 fun e => h (Or.inl e)
    refine Or.inr ?_
    filter_upwards [((Complex.continuous_re.comp continuous_snd).tendsto p).eventually
      (lt_mem_nhds hre), isOpen_twoCone.mem_nhds hp] with q (hq : 0 < q.2.re) hqD
    rw [potentialForm, if_pos hq]
    exact ((contDiffAt_potential hqD hq).differentiableAt (by simp)).hasFDerivAt

/-- The half bands for `(z, w)` and for `(w, z)` are disjoint. -/
theorem offBand_or_offBand_swap (hp : p ∈ twoCone) : OffBand p ∨ OffBand p.swap := by
  obtain ⟨h1, h2, h3⟩ := hp
  by_contra h
  simp only [OffBand, Prod.fst_swap, Prod.snd_swap, not_or, not_le, not_lt] at h
  obtain ⟨⟨hw, hs⟩, hz, ht⟩ := h
  have key : ∀ {u : ℂ}, u ≠ 0 → 0 < u.re → bandWidth u ≤ |sineArg u| / 4 := by
    intro u hu hur
    have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
    have hc0 : 0 < u.re / ‖u‖ := div_pos hur hn
    have hsq : (u.re / ‖u‖) ^ 2 + |sineArg u| ^ 2 = 1 := by
      rw [sq_abs, sineArg, div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity),
        Complex.sq_norm, Complex.normSq_apply]
      ring
    unfold bandWidth
    nlinarith [abs_nonneg (sineArg u), sq_nonneg (|sineArg u| - 1)]
  have hb1 := key h1 hz
  have hb2 := key h2 hw
  have e1 : sineArg p.2 = 0 := abs_eq_zero.1 (by linarith [abs_nonneg (sineArg p.2)])
  have e2 : sineArg p.1 = 0 := abs_eq_zero.1 (by linarith [abs_nonneg (sineArg p.1)])
  rw [sineArg, div_eq_zero_iff, or_iff_left (norm_ne_zero_iff.2 h2)] at e1
  rw [sineArg, div_eq_zero_iff, or_iff_left (norm_ne_zero_iff.2 h1)] at e2
  rcases h3 with h | h | h | h
  · exact h e2
  · linarith
  · exact h e1
  · linarith

/-- The function `arg w / 2π - potential` is continuous on the domain, so that the potential
increases by the winding number of `w` around a loop. -/
theorem continuousAt_arg_div_sub_potential (hp : p ∈ twoCone) :
    ContinuousAt (fun q : ℂ × ℂ => q.2.arg / (2 * Real.pi) - potential q) p := by
  have h1 := hp.1
  have h2 := hp.2.1
  by_cases hre : p.2.re < 0
  · have hc : ContinuousAt (fun q : ℂ × ℂ => (-q.2).arg / (2 * Real.pi) - 1 / 2) p :=
      ((ContinuousAt.comp (f := fun q : ℂ × ℂ => -q.2)
        (Complex.continuousAt_arg (x := -p.2) (Or.inl (by simpa using hre)))
        continuousAt_snd.neg).div_const _).sub_const _
    refine hc.congr ?_
    filter_upwards [((Complex.continuous_re.comp continuous_snd).tendsto p).eventually
      (gt_mem_nhds hre)] with q (hq : q.2.re < 0)
    rw [potential, if_neg fun e => hq.not_gt e.1]
    split_ifs with hi
    · rcases hi.eq_or_lt with hi | hi
      · have e1 : (-q.2).arg = 0 := Complex.arg_eq_zero_iff.2
          ⟨by simp [hq.le], by simp [← hi]⟩
        rw [e1, Complex.arg_eq_pi_iff.2 ⟨hq, hi.symm⟩]
        field_simp
        ring
      · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hi]
        field_simp
        ring
    · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (not_le.1 hi)]
      field_simp
      ring
  · have hslit : p.2 ∈ Complex.slitPlane := by
      rcases (not_lt.1 hre).lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr fun hi => h2 (Complex.ext h.symm hi)
    refine ((ContinuousAt.comp (Complex.continuousAt_arg hslit) continuousAt_snd).div_const
      _).sub ?_
    rcases (not_lt.1 hre).lt_or_eq with h | h
    · exact (contDiffAt_potential hp h).continuousAt
    · refine continuousAt_const.congr (potential_eventuallyEq_of_bandWidth_lt hp ?_).symm
      rw [sineArg, abs_div, abs_norm, Complex.abs_im_eq_norm.2 h.symm,
        div_self (norm_ne_zero_iff.2 h2)]
      linarith [(bandWidth_mem p.1).2]

end SingularInstanton
