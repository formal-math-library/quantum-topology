/-
Schwarzian derivatives of first-order equal families of quasiconformal maps.
-/
import Canon.Lemmas.Kleinian.Schwarzian.AffineChange
import Canon.Lemmas.Kleinian.Schwarzian.Calculus
import Canon.Lemmas.Kleinian.Uniformisation.Dilatation
import Canon.Lemmas.MeasurableRiemannMapping.Closure
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz

/-!
# Families with the same first variation have close Schwarzian derivatives

Normalised `1/2`-quasiconformal maps holomorphic on the lower half plane form a compact family,
stable under real affine changes of variable.  Hence for two families of them over the disc of
radius `R`, holomorphic in the parameter at each point and equal to first order at `0`, the
Schwarz lemma gives Schwarzian derivatives differing, for the norm `y² |·|`, by at most
`C (|t| / R)²`.  This replaces differentiability of the Bers embedding.

## Main results

* `Kleinian.Schwarzian.exists_schwarzianOf_sub_le`: the second-order estimate.
-/

open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate
open MeasurableRiemann StableMappingClass.Moduli TopologicalRecursion

noncomputable section

namespace Kleinian.Schwarzian

variable {k : ℝ}

/-- The lower half plane is open. -/
theorem isOpen_im_neg : IsOpen {z : ℂ | z.im < 0} :=
  isOpen_lt continuous_im continuous_const

/-- The derivatives at `-I` of the normalised maps holomorphic below are bounded away from zero. -/
theorem exists_forall_le_norm_deriv (h₀ : 0 ≤ k) (h₁ : k < 1) :
    ∃ c > 0, ∀ F, IsNormalisedQC k F → DifferentiableOn ℂ F {z | z.im < 0} →
      c ≤ ‖deriv F (-I)‖ := by
  by_contra! hc
  choose F hF hFd hsmall using fun n : ℕ => hc ((1 : ℝ) / (n + 1)) Nat.one_div_pos_of_nat
  choose e he hclose using fun n : ℕ => (hF n).exists_isNormalised_near h₀ h₁ (n : ℝ)
    (ε := 1 / (n + 1)) Nat.one_div_pos_of_nat
  obtain ⟨G, φ, hφ, -, -, hG⟩ := exists_subseq_tendsto_homeomorph h₀ h₁ he
  have hunif : ∀ R : ℝ, TendstoUniformlyOn (fun n => ⇑(F (φ n))) G atTop (closedBall 0 R) :=
    fun R => by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hG R).1 (ε / 2) (half_pos hε),
      hφ.tendsto_atTop.eventually (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)),
      hφ.tendsto_atTop.eventually (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
        (Iio_mem_nhds (half_pos hε)))] with n h1 h2 h3 z hz
    refine lt_of_le_of_lt (dist_triangle _ (e (φ n) z) _) ?_
    have h4 := ((hclose (φ n) z ((mem_closedBall_zero_iff.1 hz).trans h2)).1).trans_lt
      (show (1 : ℝ) / ((φ n : ℝ) + 1) < ε / 2 from h3)
    rw [dist_eq_norm (e (φ n) z)]
    linarith [h1 z hz]
  have hloc : TendstoLocallyUniformlyOn (fun n => ⇑(F (φ n))) G atTop {z : ℂ | z.im < 0} := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_im_neg]
    intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    exact (hunif R).mono hR
  have hev : ∀ᶠ n in atTop, DifferentiableOn ℂ (F (φ n)) {z : ℂ | z.im < 0} :=
    Eventually.of_forall fun n => hFd _
  have hne : deriv G (-I) ≠ 0 := deriv_ne_zero_of_injOn isOpen_im_neg
    (hloc.differentiableOn hev isOpen_im_neg) G.injective.injOn (by simp)
  have hd : Tendsto (fun n => deriv (F (φ n)) (-I)) atTop (𝓝 (deriv G (-I))) :=
    (hloc.deriv hev isOpen_im_neg).tendsto_at (by simp)
  refine hne (tendsto_nhds_unique hd (squeeze_zero_norm (fun n => (hsmall (φ n)).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)))

/-- A bounded holomorphic function vanishing to order `n ≤ 2` at the centre of a disc is small
there with that power of the distance. -/
theorem norm_le_mul_pow {g : ℂ → ℂ} {R M : ℝ} {n : ℕ} (hn : n = 1 ∨ n = 2)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hb : ∀ t ∈ ball (0 : ℂ) R, ‖g t‖ ≤ M) (h0 : g 0 = 0)
    (h1 : n = 2 → deriv g 0 = 0) {t : ℂ} (ht : t ∈ ball (0 : ℂ) R) :
    ‖g t‖ ≤ M * (‖t‖ / R) ^ n := by
  rcases eq_or_ne t 0 with rfl | ht0
  · have : n ≠ 0 := by omega
    simp [h0, this]
  have hR : 0 < R := (norm_nonneg t).trans_lt (mem_ball_zero_iff.1 ht)
  have hmaps : MapsTo g (ball 0 R) (closedBall (g 0) M) := fun s hs => by
    simpa [h0, dist_eq_norm] using hb s hs
  have h : ∀ s ∈ ball (0 : ℂ) R, ‖dslope g 0 s‖ ≤ M / R := fun s hs =>
    norm_dslope_le_div_of_mapsTo_ball hg hmaps hs
  rcases hn with rfl | rfl
  · have h2 := h t ht
    rw [dslope_of_ne _ ht0, slope_def_field, h0, sub_zero, sub_zero, norm_div,
      div_le_iff₀ (norm_pos_iff.2 ht0)] at h2
    exact h2.trans_eq (by ring)
  have hd : DifferentiableOn ℂ (dslope g 0) (ball 0 R) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self hR))).2 hg
  have hz : dslope g 0 0 = 0 := by rw [dslope_same, h1 rfl]
  have hmaps' : MapsTo (dslope g 0) (ball 0 R) (closedBall (dslope g 0 0) (M / R)) := fun s hs => by
    rw [mem_closedBall, hz, dist_zero_right]
    exact h s hs
  have h2 := norm_dslope_le_div_of_mapsTo_ball hd hmaps' ht
  rw [dslope_of_ne _ ht0, slope_def_field, hz, dslope_of_ne _ ht0, slope_def_field, h0, sub_zero,
    sub_zero, sub_zero, norm_div, norm_div, div_div,
    div_le_iff₀ (mul_pos (norm_pos_iff.2 ht0) (norm_pos_iff.2 ht0))] at h2
  exact h2.trans_eq (by ring)

/-- The Schwarzian expression is Lipschitz where the first derivative stays away from zero. -/
theorem norm_schwarzian_sub_le {c B δ : ℝ} (hc : 0 < c) {p₁ p₂ q₁ q₂ r₁ r₂ : ℂ}
    (hp₁ : c ≤ ‖p₁‖) (hp₂ : c ≤ ‖p₂‖) (hq₁ : ‖q₁‖ ≤ B) (hq₂ : ‖q₂‖ ≤ B) (hr₂ : ‖r₂‖ ≤ B)
    (hp : ‖p₁ - p₂‖ ≤ δ) (hq : ‖q₁ - q₂‖ ≤ δ) (hr : ‖r₁ - r₂‖ ≤ δ) :
    ‖(r₁ / p₁ - 3 / 2 * (q₁ / p₁) ^ 2) - (r₂ / p₂ - 3 / 2 * (q₂ / p₂) ^ 2)‖ ≤
      δ * ((1 / c + B / c ^ 2) * (1 + 3 * B / c)) := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hp
  have hB : 0 ≤ B := (norm_nonneg _).trans hq₁
  have hn₁ : p₁ ≠ 0 := norm_pos_iff.1 (hc.trans_le hp₁)
  have hn₂ : p₂ ≠ 0 := norm_pos_iff.1 (hc.trans_le hp₂)
  have key : ∀ u v : ℂ, ‖u - v‖ ≤ δ → ‖v‖ ≤ B →
      ‖u / p₁ - v / p₂‖ ≤ δ * (1 / c + B / c ^ 2) := fun u v huv hv => by
    rw [show u / p₁ - v / p₂ = (u - v) / p₁ + v * (p₂ - p₁) / (p₁ * p₂) by field_simp; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_div, norm_mul, norm_mul, norm_sub_rev p₂, mul_add, mul_one_div,
      mul_div_assoc', sq, mul_comm δ B]
    gcongr
  have hq' : ∀ u : ℂ, ‖u‖ ≤ B → ∀ p : ℂ, c ≤ ‖p‖ → ‖u / p‖ ≤ B / c := fun u hu p hp' => by
    rw [norm_div]
    gcongr
  calc _ = ‖(r₁ / p₁ - r₂ / p₂) +
        -(3 / 2) * ((q₁ / p₁ - q₂ / p₂) * (q₁ / p₁ + q₂ / p₂))‖ := by ring_nf
    _ ≤ δ * (1 / c + B / c ^ 2) +
        3 / 2 * (δ * (1 / c + B / c ^ 2) * (B / c + B / c)) := by
      refine (norm_add_le _ _).trans (add_le_add (key _ _ hr hr₂) ?_)
      rw [norm_mul, norm_mul, show ‖-(3 / 2 : ℂ)‖ = 3 / 2 by simp]
      gcongr
      · exact key _ _ hq hq₂
      · exact (norm_add_le _ _).trans (add_le_add (hq' _ hq₁ _ hp₁) (hq' _ hq₂ _ hp₂))
    _ = _ := by ring

/-- **The second-order estimate.**  Two holomorphic families over a disc of normalised maps
holomorphic on the lower half plane, equal to first order at the centre on the closed lower half
plane, have Schwarzian derivatives there closer than `C (|t| / R)²` for the norm `y² |·|`; if only their
values at the centre agree, closer than `C |t| / R`. -/
theorem exists_schwarzianOf_sub_le :
    ∃ C, 0 ≤ C ∧ ∀ {R : ℝ} {G H : ℂ → ℂ ≃ₜ ℂ} {n : ℕ}, n = 1 ∨ n = 2 →
      (∀ t ∈ ball (0 : ℂ) R, IsNormalisedQC (1 / 2) (G t) ∧
        DifferentiableOn ℂ (G t) {z | z.im < 0}) →
      (∀ t ∈ ball (0 : ℂ) R, IsNormalisedQC (1 / 2) (H t) ∧
        DifferentiableOn ℂ (H t) {z | z.im < 0}) →
      (∀ w : ℂ, w.im ≤ 0 → DifferentiableOn ℂ (fun t => G t w) (ball 0 R) ∧
        DifferentiableOn ℂ (fun t => H t w) (ball 0 R) ∧ G 0 w = H 0 w ∧
        (n = 2 → deriv (fun t => G t w) 0 = deriv (fun t => H t w) 0)) →
      ∀ t ∈ ball (0 : ℂ) R, ∀ z : ℂ, z.im < 0 →
        z.im ^ 2 * ‖schwarzianOf (deriv (G t)) z - schwarzianOf (deriv (H t)) z‖ ≤
          C * (‖t‖ / R) ^ n := by
  obtain ⟨M, hM0, hM⟩ := exists_forall_norm_le_of_isNormalisedQC (k := 1 / 2) (by norm_num)
    (by norm_num) 2
  obtain ⟨c, hc, hcd⟩ := exists_forall_le_norm_deriv (k := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨96 * M * ((1 / c + 48 * M / c ^ 2) * (1 + 3 * (48 * M) / c)), by positivity, ?_⟩
  intro R G H n hn hG hH hGH t ht z hz
  have hR : 0 < R := (norm_nonneg t).trans_lt (mem_ball_zero_iff.1 ht)
  -- change variables so that `z` becomes `-I`
  set a := -z.im
  have ha : 0 < a := by simpa [a] using hz
  choose! G' hG' hGe using fun s (hs : s ∈ ball (0 : ℂ) R) =>
    exists_isNormalisedQC_affine (by norm_num) (by norm_num) (hG s hs).1 ha.ne' (z.re : ℂ)
  choose! H' hH' hHe using fun s (hs : s ∈ ball (0 : ℂ) R) =>
    exists_isNormalisedQC_affine (by norm_num) (by norm_num) (hH s hs).1 ha.ne' (z.re : ℂ)
  have him : ∀ w : ℂ, ((a : ℂ) * w + z.re).im = a * w.im := fun w => by simp
  have hzI : (a : ℂ) * -I + z.re = z := Complex.ext (by simp [a]) (by simp [a])
  -- the changed maps at `-I`
  have hchange : ∀ {K K' : ℂ ≃ₜ ℂ}, DifferentiableOn ℂ K {z | z.im < 0} →
      (∀ w, K' w = (K (a * w + z.re) - K z.re) / (K (a + z.re) - K z.re)) →
      DifferentiableOn ℂ K' {w | w.im < 0} ∧
        schwarzianOf (deriv K') (-I) = (a : ℂ) ^ 2 * schwarzianOf (deriv K) z := by
    intro K K' hK hK'
    set d := K (a + z.re) - K z.re
    have hd : d ≠ 0 := sub_ne_zero.2 (K.injective.ne (by simpa using ha.ne'))
    have hmaps : MapsTo (fun w => (a : ℂ) * w + z.re) {w | w.im < 0} {w | w.im < 0} :=
      fun w hw => show ((a : ℂ) * w + z.re).im < 0 by
        rw [him]; exact mul_neg_of_pos_of_neg ha hw
    have hfun : (K' : ℂ → ℂ) = fun w => (1 * K (a * w + z.re) + -K z.re) /
        (0 * K (a * w + z.re) + d) := funext fun w => by rw [hK']; ring
    have hcomp : DifferentiableOn ℂ (fun w => K ((a : ℂ) * w + z.re)) {w | w.im < 0} :=
      hK.comp (by fun_prop) hmaps
    refine ⟨((hcomp.sub_const (K z.re)).div_const d).congr fun w _ => hK' w, ?_⟩
    have hgA : AnalyticAt ℂ (fun w => (a : ℂ) * w + z.re) (-I) := by fun_prop
    have hKA : AnalyticAt ℂ K z := hK.analyticAt (isOpen_im_neg.mem_nhds hz)
    have hKd : deriv K z ≠ 0 := deriv_ne_zero_of_injOn isOpen_im_neg hK K.injective.injOn hz
    have hda : deriv (fun w => (a : ℂ) * w + z.re) (-I) = a := by simp
    have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hS : schwarzianOf (deriv fun w => (a : ℂ) * w + z.re) (-I) = 0 := by
      simpa using schwarzianOf_linearFractional (a := (a : ℂ)) (b := z.re) (c := 0) (d := 1)
        (w := -I) (by simpa using hac) (by simp)
    rw [hfun, schwarzianOf_moebius_comp (by simpa using hd)
      (hcomp.analyticAt (isOpen_im_neg.mem_nhds (by simp))) ?_ (by simpa using hd),
      schwarzianOf_comp (by rwa [hzI]) hgA (by rwa [hzI]) (by rwa [hda]), hzI, hda, hS, add_zero,
      mul_comm]
    rw [show (fun w => K ((a : ℂ) * w + z.re)) = K ∘ fun w => (a : ℂ) * w + z.re from rfl,
      deriv_comp _ (by rw [hzI]; exact hKA.differentiableAt) hgA.differentiableAt, hzI, hda]
    exact mul_ne_zero hKd hac
  obtain ⟨hdG, hSG⟩ := hchange (hG t ht).2 (hGe t ht)
  obtain ⟨hdH, hSH⟩ := hchange (hH t ht).2 (hHe t ht)
  -- the difference of the changed maps near `-I`
  have hsub : closedBall (-I) (1 / 2 : ℝ) ⊆ {w : ℂ | w.im < 0} ∩ closedBall 0 2 := fun w hw => by
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 := abs_le.1 ((abs_im_le_norm (w - -I)).trans hw)
    have h2 := norm_le_norm_add_norm_sub' w (-I)
    rw [sub_im, neg_im, I_im] at h1
    rw [norm_neg, norm_I] at h2
    exact ⟨show w.im < 0 by linarith, mem_closedBall_zero_iff.2 (by linarith)⟩
  have hdiff : ∀ w ∈ closedBall (-I) (1 / 2 : ℝ),
      ‖G' t w - H' t w‖ ≤ 2 * M * (‖t‖ / R) ^ n := fun w hw => by
    obtain ⟨hwi, hwn⟩ := hsub hw
    have hp : ∀ u : ℂ, u.im ≤ 0 →
        DifferentiableAt ℂ (fun s => G s u) 0 ∧ DifferentiableAt ℂ (fun s => H s u) 0 := fun u hu =>
      ⟨(hGH u hu).1.differentiableAt (ball_mem_nhds 0 hR),
        (hGH u hu).2.1.differentiableAt (ball_mem_nhds 0 hR)⟩
    have hw' : ((a : ℂ) * w + z.re).im ≤ 0 := by
      rw [him]; exact mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_lt hwi)
    have hb0 : ((z.re : ℂ)).im ≤ 0 := by simp
    have hb1 : ((a : ℂ) + z.re).im ≤ 0 := by simp
    have hne : ∀ K : ℂ ≃ₜ ℂ, K (a + z.re) - K z.re ≠ 0 := fun K =>
      sub_ne_zero.2 (K.injective.ne (by simpa using ha.ne'))
    set g := fun s => G' s w - H' s w
    have he : EqOn g (fun s => (G s (a * w + z.re) - G s z.re) / (G s (a + z.re) - G s z.re) -
        (H s (a * w + z.re) - H s z.re) / (H s (a + z.re) - H s z.re)) (ball 0 R) := fun s hs => by
      simp [g, hGe s hs, hHe s hs]
    refine norm_le_mul_pow (g := g) hn ?_ (fun s hs => ?_) ?_ (fun h2 => ?_) ht
    · exact ((((hGH _ hw').1.sub (hGH _ hb0).1).div ((hGH _ hb1).1.sub (hGH _ hb0).1)
        fun s _ => hne _).sub (((hGH _ hw').2.1.sub (hGH _ hb0).2.1).div
          ((hGH _ hb1).2.1.sub (hGH _ hb0).2.1) fun s _ => hne _)).congr he
    · refine (norm_sub_le _ _).trans ?_
      linarith [hM _ (hG' s hs) w (mem_closedBall_zero_iff.1 hwn),
        hM _ (hH' s hs) w (mem_closedBall_zero_iff.1 hwn)]
    · rw [he (mem_ball_self hR)]
      simp [(hGH _ hw').2.2.1, (hGH _ hb0).2.2.1, (hGH _ hb1).2.2.1]
    · rw [(he.eventuallyEq_of_mem (ball_mem_nhds 0 hR)).deriv_eq]
      have hD : ∀ {u : ℂ}, u.im ≤ 0 → HasDerivAt (fun s => G s u) (deriv (fun s => H s u) 0) 0 ∧
          HasDerivAt (fun s => H s u) (deriv (fun s => H s u) 0) 0 := fun hu =>
        ⟨(hGH _ hu).2.2.2 h2 ▸ (hp _ hu).1.hasDerivAt, (hp _ hu).2.hasDerivAt⟩
      have hq := ((((hD hw').1.sub (hD hb0).1).div ((hD hb1).1.sub (hD hb0).1) (hne _)).sub
        (((hD hw').2.sub (hD hb0).2).div ((hD hb1).2.sub (hD hb0).2) (hne _))).deriv
      refine hq.trans ?_
      simp [(hGH _ hw').2.2.1, (hGH _ hb0).2.2.1, (hGH _ hb1).2.2.1]
  -- Cauchy estimates
  have hcauchy : ∀ {f : ℂ → ℂ} {B : ℝ}, DifferentiableOn ℂ f {w | w.im < 0} →
      (∀ w ∈ closedBall (-I) (1 / 2 : ℝ), ‖f w‖ ≤ B) → ∀ j ≤ 3,
      ‖iteratedDeriv j f (-I)‖ ≤ 48 * B := fun {f B} hf hb j hj => by
    have hB : 0 ≤ B := (norm_nonneg _).trans (hb _ (mem_closedBall_self (by norm_num)))
    refine (norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j (by norm_num)
      ((hf.mono (hsub.trans inter_subset_left)).diffContOnCl_ball subset_rfl)
      fun w hw => hb w (sphere_subset_closedBall hw)).trans ?_
    interval_cases j <;> norm_num [Nat.factorial] <;> linarith
  have hb : ∀ {K : ℂ ≃ₜ ℂ}, IsNormalisedQC (1 / 2) K →
      ∀ w ∈ closedBall (-I) (1 / 2 : ℝ), ‖K w‖ ≤ M := fun hK w hw =>
    hM _ hK w (mem_closedBall_zero_iff.1 (hsub hw).2)
  have hmem : (-I : ℂ) ∈ {w : ℂ | w.im < 0} := by simp
  have hsubj : ∀ j, iteratedDeriv j (fun w => G' t w - H' t w) (-I) =
      iteratedDeriv j (G' t) (-I) - iteratedDeriv j (H' t) (-I) := fun j =>
    iteratedDeriv_fun_sub (hdG.analyticAt (isOpen_im_neg.mem_nhds hmem)).contDiffAt
      (hdH.analyticAt (isOpen_im_neg.mem_nhds hmem)).contDiffAt
  have hδ : ∀ j ≤ 3, ‖iteratedDeriv j (G' t) (-I) - iteratedDeriv j (H' t) (-I)‖ ≤
      96 * M * (‖t‖ / R) ^ n := fun j hj => by
    rw [← hsubj]
    exact (hcauchy (hdG.sub hdH) hdiff j hj).trans_eq (by ring)
  have key := norm_schwarzian_sub_le hc
    (hcd _ (hG' t ht) hdG) (hcd _ (hH' t ht) hdH)
    (hcauchy hdG (hb (hG' t ht)) 2 (by norm_num)) (hcauchy hdH (hb (hH' t ht)) 2 (by norm_num))
    (hcauchy hdH (hb (hH' t ht)) 3 le_rfl)
    (by simpa only [iteratedDeriv_one] using hδ 1 (by norm_num)) (hδ 2 (by norm_num)) (hδ 3 le_rfl)
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at key
  rw [← schwarzianOf, ← schwarzianOf, hSG, hSH, ← mul_sub, norm_mul, norm_pow, norm_real,
    Real.norm_eq_abs, sq_abs, neg_sq] at key
  exact key.trans_eq (by ring)

end Kleinian.Schwarzian
