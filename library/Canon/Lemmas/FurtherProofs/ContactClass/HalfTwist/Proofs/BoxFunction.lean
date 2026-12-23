/-
The angle of an open book as a function with a given form in a chart.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Box
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Chart
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.AdaptedExistence
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A function with the angle of an open book

The angle of an open book is the angle of a smooth complex function with regular zeros.  The
absolute value can be chosen so that the function is `exp (i t) (ζ ^ 2 - 1)` in the chart about an
arc of a page.

## Main results

* `HalfTwist.exists_function_of_chart`: the function.
-/

open Set Function Filter Topology FarFloer.Contact ContactClass
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}

/-- The compact box. -/
def closedBox : Set (ℝ × ℂ) := Icc (-1) 1 ×ˢ Metric.closedBall 0 4

theorem closedBox_subset_largeBox : closedBox ⊆ largeBox := fun p hp =>
  ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
    Metric.closedBall_subset_ball (by norm_num) hp.2⟩

/-- Near the ends of the arc the function is a positive multiple of the disc coordinate. -/
theorem mul_endMap (a b : ℝ) {k : ℝ} (hk : k ≠ 0) (t : ℝ) {ζ : ℂ} (hζ : ζ ≠ -1) :
    ((‖1 + ζ‖ ^ 2 / k : ℝ) : ℂ) * (endMap a b k (t, ζ)).2 =
      Complex.exp (t * Complex.I) * (ζ ^ 2 - 1) := by
  have h1 := add_one_ne_zero hζ
  have h2 : (‖1 + ζ‖ : ℂ) ^ 2 * Complex.exp (((2 * (1 + ζ).arg : ℝ) : ℂ) * Complex.I) =
      (1 + ζ) ^ 2 := by
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (1 + ζ)]
    rw [mul_pow, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  have h3 : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have h4 : ζ + 1 ≠ 0 := by rwa [add_comm]
  rw [endMap, Complex.ofReal_add, add_mul (t : ℂ), Complex.exp_add]
  push_cast at h2 ⊢
  calc _ = (‖1 + ζ‖ : ℂ) ^ 2 * Complex.exp (2 * ((1 + ζ).arg : ℂ) * Complex.I) *
        Complex.exp (t * Complex.I) * ((ζ - 1) / (ζ + 1)) := by
        field_simp
    _ = _ := by
        rw [h2]
        field_simp
        ring

/-- The norm of the disc coordinate near the end of the arc. -/
theorem norm_endMap_lt (a b : ℝ) {k : ℝ} (hk : 0 < k) (t : ℝ) {ζ : ℂ}
    (h : 2 * k * ‖1 - ζ‖ < ‖1 + ζ‖) : ‖(endMap a b k (t, ζ)).2‖ < 1 / 2 := by
  have h1 : 0 < ‖1 + ζ‖ := lt_of_le_of_lt (by positivity) h
  rw [endMap, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, norm_div,
    Complex.norm_real, Real.norm_of_nonneg hk.le, norm_sub_rev, add_comm ζ, ← mul_div_assoc,
    div_lt_iff₀ h1]
  linarith

/-- **A function with the angle of an open book.** -/
theorem exists_function_of_chart (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x)
    (hone : ∀ x ∉ ⋃ i, range (L i), ‖π x‖ = 1)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    {Φ : ℝ × ℂ → M} {j₁ j₀ : Fin n} {t₁ t₀ c₁ c₀ k₁ k₀ : ℝ} (hk₁ : 0 < k₁) (hk₀ : 0 < k₀)
    (hloc : ∀ p ∈ largeBox, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Φ p)
    (hinj : InjOn Φ largeBox)
    (hoff : ∀ p ∈ largeBox, p.2 ≠ 1 → p.2 ≠ -1 → Φ p ∉ (⋃ i, range (L i)) ∧
      π (Φ p) * ‖(1 + p.2) * (1 - p.2)‖ = Complex.exp (p.1 * Complex.I) * (p.2 ^ 2 - 1))
    (h₁ : ∀ p ∈ largeBox, 1 / 4 ≤ (ratio p.2).re → Φ p = T j₁ (endMap t₁ c₁ k₁ p))
    (h₀ : ∀ p ∈ largeBox, (ratio p.2).re ≤ -(1 / 4) →
      Φ p = T j₀ (endMap t₀ c₀ k₀ (p.1, -p.2))) :
    ∃ s : M → ℂ, IsBookFunction L π s ∧
      ∀ p ∈ closedBox, s (Φ p) = Complex.exp (p.1 * Complex.I) * (p.2 ^ 2 - 1) := by
  set B := bookFunction π T with hBdef
  have hBs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ B := contMDiff_bookFunction hsm hπ
  let E : ℝ × ℂ → ℂ := fun p => Complex.exp (p.1 * Complex.I) * (p.2 ^ 2 - 1)
  -- the quotient of the two functions is smooth and positive
  have key : ∀ p ∈ largeBox, ∃ V : Set (ℝ × ℂ), IsOpen V ∧ p ∈ V ∧ V ⊆ largeBox ∧
      ∃ h : ℝ × ℂ → ℝ, ContDiffOn ℝ ∞ h V ∧ ∀ q ∈ V, 0 < h q ∧ (h q : ℂ) * B (Φ q) = E q := by
    intro p hp
    by_cases hp1 : p.2 = 1
    · refine ⟨largeBox ∩ ({q | 4 * ‖1 - q.2‖ < 3 * ‖1 + q.2‖} ∩
        {q | 2 * k₁ * ‖1 - q.2‖ < ‖1 + q.2‖}), isOpen_largeBox.inter
          ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))),
        ⟨hp, by norm_num [hp1], by norm_num [hp1]⟩, inter_subset_left,
        fun q => ‖1 + q.2‖ ^ 2 / k₁, ?_, ?_⟩
      · exact (((contDiff_norm_sq ℝ).comp (contDiff_const.add contDiff_snd)).div_const _).contDiffOn
      · rintro q ⟨hq, hq1, hq2⟩
        have h1 : 0 < ‖1 + q.2‖ := lt_of_le_of_lt (by positivity) hq2
        refine ⟨by positivity, ?_⟩
        rw [h₁ q hq (quarter_le_re_ratio hq1), hBdef, bookFunction_apply,
          radialMap_of_le (norm_endMap_lt t₁ c₁ hk₁ q.1 hq2).le]
        exact mul_endMap t₁ c₁ hk₁.ne' q.1 fun h => by simp [h] at h1
    by_cases hp2 : p.2 = -1
    · refine ⟨largeBox ∩ ({q | 4 * ‖1 + q.2‖ < 3 * ‖1 - q.2‖} ∩
        {q | 2 * k₀ * ‖1 + q.2‖ < ‖1 - q.2‖}), isOpen_largeBox.inter
          ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))),
        ⟨hp, by norm_num [hp2], by norm_num [hp2]⟩, inter_subset_left,
        fun q => ‖1 + -q.2‖ ^ 2 / k₀, ?_, ?_⟩
      · exact (((contDiff_norm_sq ℝ).comp
          (contDiff_const.add contDiff_snd.neg)).div_const _).contDiffOn
      · rintro q ⟨hq, hq1, hq2⟩
        have h1 : 0 < ‖1 - q.2‖ := lt_of_le_of_lt (by positivity) hq2
        have h2 : 2 * k₀ * ‖1 - -q.2‖ < ‖1 + -q.2‖ := by
          simpa [← sub_eq_add_neg] using hq2
        have h3 : 1 / 4 ≤ (ratio (-q.2)).re :=
          quarter_le_re_ratio (by simpa [← sub_eq_add_neg] using hq1)
        rw [ratio_neg, Complex.neg_re] at h3
        have h4 : 0 < ‖1 + -q.2‖ := by rwa [← sub_eq_add_neg]
        refine ⟨by positivity, ?_⟩
        rw [h₀ q hq (by linarith), hBdef, bookFunction_apply,
          radialMap_of_le (norm_endMap_lt t₀ c₀ hk₀ q.1 h2).le,
          mul_endMap t₀ c₀ hk₀.ne' q.1 fun h => by
            rw [neg_inj] at h
            simp [h] at h1]
        simp [E]
    · refine ⟨largeBox ∩ ({q | q.2 ≠ 1} ∩ {q | q.2 ≠ -1}), isOpen_largeBox.inter
        ((isOpen_ne_fun (by fun_prop) (by fun_prop)).inter
          (isOpen_ne_fun (by fun_prop) (by fun_prop))), ⟨hp, hp1, hp2⟩, inter_subset_left,
        fun q => ‖(1 + q.2) * (1 - q.2)‖ / ‖B (Φ q)‖, ?_, ?_⟩
      · rintro q ⟨hq, hq1, hq2⟩
        have h1 := (bookFunction_eq_norm_mul hone hπ (hoff q hq hq1 hq2).1).2
        have h2 : ContDiffAt ℝ ∞ (fun q => B (Φ q)) q :=
          contMDiffAt_iff_contDiffAt.1 ((hBs _).comp q (hloc q hq).contMDiffAt)
        refine ContDiffAt.contDiffWithinAt (((contDiffAt_norm ℝ ?_).comp q
          ((contDiffAt_const.add contDiffAt_snd).mul (contDiffAt_const.sub contDiffAt_snd))).div
          ((contDiffAt_norm ℝ h1).comp q h2) (norm_ne_zero_iff.2 h1))
        exact mul_ne_zero (add_one_ne_zero hq2) (one_sub_ne_zero hq1)
      · rintro q ⟨hq, hq1, hq2⟩
        obtain ⟨h1, h2⟩ := hoff q hq hq1 hq2
        obtain ⟨h3, h4⟩ := bookFunction_eq_norm_mul hone hπ h1
        have h5 := norm_pos_iff.2 h4
        refine ⟨div_pos (norm_pos_iff.2 (mul_ne_zero (add_one_ne_zero hq2)
          (one_sub_ne_zero hq1))) h5, ?_⟩
        have h6 : (‖B (Φ q)‖ : ℂ) ≠ 0 := by exact_mod_cast h5.ne'
        refine (congrArg (fun z : ℂ => ((‖(1 + q.2) * (1 - q.2)‖ / ‖B (Φ q)‖ : ℝ) : ℂ) * z)
          h3).trans (Eq.trans ?_ h2)
        rw [Complex.ofReal_div]
        exact (mul_assoc _ _ _).symm.trans (by rw [div_mul_cancel₀ _ h6, mul_comm])
  -- a global factor
  let t : M → Set ℝ := fun x => {r | 0 < r ∧ ∀ p ∈ closedBox, Φ p = x → (r : ℂ) * B x = E p}
  have ht : ∀ x, Convex ℝ (t x) := by
    rintro x r ⟨hr0, hr⟩ r' ⟨hr0', hr'⟩ a b ha hb hab
    refine ⟨?_, fun p hp he => ?_⟩
    · rcases ha.eq_or_lt with rfl | ha
      · rw [zero_add] at hab
        simpa [hab] using hr0'
      · exact add_pos_of_pos_of_nonneg (mul_pos ha hr0) (mul_nonneg hb hr0'.le)
    · have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
      simp only [smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
      linear_combination (a : ℂ) * hr p hp he + (b : ℂ) * hr' p hp he + E p * hab'
  have hloc' : ∀ x : M, ∃ U ∈ 𝓝 x, ∃ g : M → ℝ, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g U ∧
      ∀ y ∈ U, g y ∈ t y := by
    intro x
    by_cases hx : x ∈ Φ '' closedBox
    · obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨V, hV, hpV, hVb, h, hh, hhE⟩ := key p (closedBox_subset_largeBox hp)
      have hinv : ∀ q ∈ V, invFunOn Φ largeBox (Φ q) = q := fun q hq =>
        hinj.leftInvOn_invFunOn (hVb hq)
      refine ⟨Φ '' V, ?_, h ∘ invFunOn Φ largeBox, ?_, ?_⟩
      · rw [← (hloc p (hVb hpV)).map_nhds_eq']
        exact image_mem_map (hV.mem_nhds hpV)
      · rintro y ⟨q, hq, rfl⟩
        refine ContMDiffAt.contMDiffWithinAt ?_
        refine Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (hloc q (hVb hq)).contMDiffAt
          ((hloc q (hVb hq)).mfderivToContinuousLinearEquiv (by simp)).bijective
          (hh.contDiffAt (hV.mem_nhds hq)).contMDiffAt ?_
        filter_upwards [hV.mem_nhds hq] with z hz
        exact congrArg h (hinv z hz)
      · rintro y ⟨q, hq, rfl⟩
        obtain ⟨h1, h2⟩ := hhE q hq
        rw [comp_apply, hinv q hq]
        refine ⟨h1, fun p hp he => ?_⟩
        rw [hinj (closedBox_subset_largeBox hp) (hVb hq) he]
        exact h2
    · refine ⟨(Φ '' closedBox)ᶜ, ?_, fun _ => 1, contMDiffOn_const, fun y hy =>
        ⟨one_pos, fun p hp he => absurd ⟨p, hp, he⟩ hy⟩⟩
      refine ((isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn
        fun p hp => ?_).isClosed.isOpen_compl.mem_nhds hx
      exact (hloc p
        (closedBox_subset_largeBox hp)).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓡 3) ht hloc'
  have hGs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => (G x : ℂ) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp G.contMDiff
  have hG0 : ∀ x, (G x : ℂ) ≠ 0 := fun x => by exact_mod_cast (hG x).1.ne'
  have hBz : ∀ x, B x = 0 ↔ x ∈ ⋃ i, range (L i) := fun x => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hx
      exact (bookFunction_eq_norm_mul hone hπ hx).2 h
    · obtain ⟨i, u, rfl⟩ := mem_iUnion.1 h
      rw [← T.core, hBdef, bookFunction_apply, radialMap_of_le (by simp)]
  have hz : ∀ x, (G x : ℂ) * B x = 0 ↔ x ∈ ⋃ i, range (L i) := fun x => by
    rw [mul_eq_zero, or_iff_right (hG0 x), hBz]
  refine ⟨fun x => (G x : ℂ) * B x, ⟨?_, hz, fun x hx w => ?_, fun x hx => ?_⟩, fun p hp =>
    (hG (Φ p)).2 p hp rfl⟩
  · exact fun x => ((contDiff_fst (𝕜 := ℝ) (E := ℂ) (F := ℂ) (n := ∞)).mul
      contDiff_snd).contMDiff.contMDiffAt.comp x ((hGs x).prodMk_space (hBs x))
  · have hx' := (hz x).1 hx
    obtain ⟨i, u, hu⟩ := mem_iUnion.1 hx'
    obtain rfl : T i (u, 0) = x := (T.core i u).trans hu
    have h1 := ((hGs.mdifferentiable (by simp) (T i (u, 0))).hasMFDerivAt.mul
      (hBs.mdifferentiable (by simp) (T i (u, 0))).hasMFDerivAt).mfderiv
    let w' : ℂ := w
    let v : ℂ := (G (T i (u, 0)) : ℂ)⁻¹ * w'
    have h2 : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) B (T i (u, 0)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (u, 0) (0, v)) =
        v := by
      refine (mfderiv_bookFunction_apply hsm hπ i (u, 0) (0, v)).trans ?_
      rw [fderiv_radialMap_zero]
      rfl
    refine ⟨mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (u, 0) (0, v), ?_⟩
    refine (DFunLike.congr_fun h1 _).trans ?_
    have h3 : B (T i (u, 0)) = 0 := (hBz _).2 hx'
    show (G (T i (u, 0)) : ℂ) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) B (T i (u, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (u, 0) (0, v))) + B (T i (u, 0)) * _ = w'
    rw [h3, zero_mul, add_zero]
    exact (congrArg _ h2).trans (mul_inv_cancel_left₀ (hG0 _) w')
  · have h1 := (bookFunction_eq_norm_mul hone hπ hx).1
    have h2 : ‖(G x : ℂ) * B x‖ = G x * ‖B x‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hG x).1.le]
    rw [h2, Complex.ofReal_mul, mul_assoc]
    exact congrArg _ h1

end FurtherProofs.ContactClass.HalfTwist
