/-
Parallel transport over systems of frames along smooth families of curves and potentials.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.InstantonFloer.Closed.HolonomyTimeOne
import Canon.Lemmas.GaugeAnalysis.WebFrameTransport

/-!
# Smooth families of transports

Along a smooth family of curves that runs through a system of frames, and for a smooth family of
potentials, parallel transport from a smooth family of initial frames exists on a slightly larger
interval of times, for all parameters near a given one, and is smooth in time and parameter.

## Main definitions

* `GaugeAnalysis.FrameSystem.IsTransportFamily`.

## Main results

* `GaugeAnalysis.FrameSystem.exists_piece_family`: the family in one piece.
* `GaugeAnalysis.FrameSystem.exists_transportFamily`: existence along the whole interval.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace GaugeAnalysis

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]

/-- A linear equation whose coefficient is smooth in time and parameter has a solution that is
smooth in both and is `1` at a given time. -/
theorem exists_contDiff_solution {a : ℝ × X → 𝔸} (ha : ContDiff ℝ ∞ a) (t₀ : ℝ) :
    ∃ Φ : ℝ × X → 𝔸, ContDiff ℝ ∞ Φ ∧ ∀ x, Φ (t₀, x) = 1 ∧
      ∀ t, HasDerivAt (fun r => Φ (r, x)) (-a (t, x) * Φ (t, x)) t := by
  set β : (ℝ × X) × ℝ → 𝔸 := fun p => -(p.1.1 - t₀) • a (t₀ + p.2 * (p.1.1 - t₀), p.1.2)
  have hm : ContDiff ℝ ∞ fun p : (ℝ × X) × ℝ => (t₀ + p.2 * (p.1.1 - t₀), p.1.2) := by fun_prop
  have hβ : ContDiff ℝ ∞ β :=
    (contDiff_fst.fst.sub contDiff_const).neg.smul (ha.comp hm)
  refine ⟨fun p => LinearTransport.solution β (p, 1),
    LinearTransport.contDiff_solution hβ ⟨zero_le_one, le_rfl⟩, fun x => ?_⟩
  have hc : Continuous fun σ => -a (σ + t₀, x) := (ha.continuous.comp (by fun_prop)).neg
  obtain ⟨G, hG0, hG⟩ := LinearEquationLine.exists_solution hc
  have he : ∀ t, LinearTransport.solution β ((t, x), 1) = G (t - t₀) := fun t => by
    refine Eq.trans (LinearTransport.eq_solution hβ (t, x) (u := fun r => G (r * (t - t₀)))
      (by simpa using hG0) (fun r _ => ?_) 1 ⟨zero_le_one, le_rfl⟩).symm (by simp)
    refine (((hG _).scomp r ((hasDerivAt_id r).mul_const (t - t₀))).congr_deriv ?_).hasDerivWithinAt
    simp only [β, id_eq, one_mul, neg_smul, neg_mul, smul_neg, smul_mul_assoc, add_comm t₀]
  refine ⟨by simp [he, hG0], fun t => ?_⟩
  simp only [he]
  simpa [Function.comp_def] using (hG (t - t₀)).comp_sub_const t t₀

namespace FrameSystem

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {ι : Type*} [StarRing 𝔸] (F : FrameSystem n I M ι 𝔸)
  (α : X → ι → Coord n → Coord n →L[ℝ] 𝔸) (q : ℝ × X → M)

/-- `u` gives for each parameter in `W` a transport over `[a, b]` along a curve through the
system, smoothly in time and parameter in all smooth lifts. -/
def IsTransportFamily (a b : ℝ) (W : Set X) (u : X → ℝ → ι → Coord n → 𝔸) : Prop :=
  (∀ x ∈ W, F.IsTransport (α x) (fun t => q (t, x)) a b (u x) ∧
    ∀ t ∈ Icc a b, ∃ i, ∃ y ∈ F.dom i, F.chart i y = q (t, x)) ∧
  ∀ (i : ι) (γ : ℝ × X → Coord n) (t : ℝ) (x : X), t ∈ Ioo a b → x ∈ W →
    ContDiffAt ℝ ∞ γ (t, x) → (∀ᶠ p in 𝓝 (t, x), γ p ∈ F.dom i ∧ F.chart i (γ p) = q p) →
      ContDiffAt ℝ ∞ (fun p : ℝ × X => u p.2 p.1 i (γ p)) (t, x)

variable {F α q} [FiniteDimensional ℝ 𝔸] (hα : ∀ x, F.IsPotential (α x))
  (hαs : ∀ i, ContDiffOn ℝ ∞ (fun p : X × Coord n => α p.1 i p.2) (univ ×ˢ F.dom i))
  (hq : ContMDiff 𝓘(ℝ, ℝ × X) I ∞ q)

variable [ContinuousStar 𝔸] [StarModule ℝ 𝔸]

include hα hαs hq in
/-- **The family in one piece.** -/
theorem exists_piece_family {i : ι} {V : Set (Coord n)} {τ : M → Coord n} (hVd : V ⊆ F.dom i)
    (hVo : IsOpen V) (himo : IsOpen (F.chart i '' V)) (hτ : ∀ r ∈ V, τ (F.chart i r) = r)
    (hτs : ContMDiffOn I 𝓘(ℝ, Coord n) ∞ τ (F.chart i '' V)) {t₀ t₁ : ℝ} (h01 : t₀ ≤ t₁)
    {x₀ : X} (hpatch : ∀ t ∈ Icc t₀ t₁, q (t, x₀) ∈ F.chart i '' V) {i₀ : ι}
    {y₀ : X → Coord n} {c : X → 𝔸} {W₀ : Set X} (hW₀ : IsOpen W₀) (hx₀ : x₀ ∈ W₀)
    (hy₀ : ContDiffOn ℝ ∞ y₀ W₀) (hc : ContDiffOn ℝ ∞ c W₀)
    (hy₀d : ∀ x ∈ W₀, y₀ x ∈ F.dom i₀ ∧ F.chart i₀ (y₀ x) = q (t₀, x)) :
    ∃ d > 0, ∃ (W : Set X) (u : X → ℝ → ι → Coord n → 𝔸), IsOpen W ∧ x₀ ∈ W ∧ W ⊆ W₀ ∧
      F.IsTransportFamily α q (t₀ - d) (t₁ + d) W u ∧ ∀ x ∈ W, u x t₀ i₀ (y₀ x) = c x := by
  set O : Set (ℝ × X) := q ⁻¹' (F.chart i '' V) with hO
  have hOo : IsOpen O := himo.preimage hq.continuous
  obtain ⟨U, W₁, hU, hW₁, htU, hxW₁, hUW⟩ := generalized_tube_lemma isCompact_Icc
    isCompact_singleton hOo (by rintro ⟨t, x⟩ ⟨ht, rfl⟩; exact hpatch t ht)
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hU.mem_nhds (htU ⟨le_rfl, h01⟩))
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hU.mem_nhds (htU ⟨h01, le_rfl⟩))
  obtain ⟨e, he, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hW₁.inter hW₀).mem_nhds ⟨hxW₁ rfl, hx₀⟩)
  set d := min ε₁ ε₂ / 2 with hd_def
  have hd : 0 < d := half_pos (lt_min hε₁ hε₂)
  have hIU : ∀ t, t₀ - 2 * d ≤ t → t ≤ t₁ + 2 * d → t ∈ U := fun t h h' => by
    rcases lt_or_ge t t₀ with ht | ht
    · refine h₁ ?_
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [min_le_left ε₁ ε₂, hε₁]
    rcases lt_or_ge t₁ t with ht' | ht'
    · refine h₂ ?_
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [min_le_right ε₁ ε₂, hε₂]
    · exact htU ⟨ht, ht'⟩
  let χ₁ : ContDiffBump ((t₀ + t₁) / 2) :=
    ⟨(t₁ - t₀) / 2 + d, (t₁ - t₀) / 2 + 2 * d, by linarith, by linarith⟩
  let χ₂ : ContDiffBump x₀ := ⟨e / 2, e, half_pos he, half_lt_self he⟩
  set δ : ℝ × X → Coord n := fun p => τ (q p) with hδ
  have hδd : ∀ p ∈ O, δ p ∈ F.dom i ∧ F.chart i (δ p) = q p := by
    rintro p ⟨r, hr, hrp⟩
    simp only [hδ, ← hrp, hτ r hr]
    exact ⟨hVd hr, trivial⟩
  have hδs : ∀ p ∈ O, ContDiffAt ℝ ∞ δ p := fun p hp =>
    contMDiffAt_iff_contDiffAt.1 ((hτs.contMDiffAt (himo.mem_nhds hp)).comp p (hq p))
  set a₀ : ℝ × X → 𝔸 := fun p => α p.2 i (δ p) (fderiv ℝ δ p (1, 0))
  have hdomo : IsOpen (F.chart i '' V) := himo
  have ha₀ : ∀ p ∈ O, ContDiffAt ℝ ∞ a₀ p := fun p hp => by
    refine ContDiffAt.clm_apply ?_
      (((hδs p hp).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
    refine ContDiffAt.comp (g := fun p : X × Coord n => α p.1 i p.2) p ?_
      (contDiffAt_snd.prodMk (hδs p hp))
    obtain ⟨r, hr, hrp⟩ := hp
    refine (hαs i).contDiffAt (mem_of_superset ((isOpen_univ.prod hVo).mem_nhds
      ⟨trivial, show δ p ∈ V by simp only [hδ, ← hrp, hτ r hr]; exact hr⟩) ?_)
    exact prod_mono_right hVd
  set a : ℝ × X → 𝔸 := fun p => (χ₁ p.1 * χ₂ p.2) • a₀ p
  have ha : ContDiff ℝ ∞ a := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ Metric.closedBall ((t₀ + t₁) / 2) χ₁.rOut ×ˢ Metric.closedBall x₀ χ₂.rOut
    · have hpO : p ∈ O := hUW ⟨hIU _ ?_ ?_, (hball hp.2).1⟩
      · exact ((χ₁.contDiff.comp contDiff_fst).mul (χ₂.contDiff.comp contDiff_snd)).contDiffAt.smul
          (ha₀ p hpO)
      all_goals
        have := hp.1
        simp only [Metric.mem_closedBall, Real.dist_eq, abs_le, χ₁] at this
        linarith
    · refine (contDiffAt_const (c := (0 : 𝔸))).congr_of_eventuallyEq ?_
      filter_upwards [(Metric.isClosed_closedBall.prod Metric.isClosed_closedBall).isOpen_compl
        |>.mem_nhds hp] with r hr
      rw [mem_compl_iff, mem_prod, not_and_or, Metric.mem_closedBall, Metric.mem_closedBall,
        not_le, not_le] at hr
      rcases hr with hr | hr
      · simp [a, χ₁.zero_of_le_dist hr.le]
      · simp [a, χ₂.zero_of_le_dist hr.le]
  obtain ⟨Φ, hΦs, hΦ⟩ := exists_contDiff_solution ha t₀
  set W := Metric.ball x₀ (e / 2)
  have hWb : ∀ x ∈ W, x ∈ W₁ ∧ x ∈ W₀ := fun x hx =>
    hball (Metric.closedBall_subset_closedBall (half_le_self he.le)
      (Metric.ball_subset_closedBall hx))
  have hO' : ∀ x ∈ W, ∀ t ∈ Icc (t₀ - d) (t₁ + d), (t, x) ∈ O := fun x hx t ht =>
    hUW ⟨hIU t (by linarith [ht.1]) (by linarith [ht.2]), (hWb x hx).1⟩
  set K : X → 𝔸 := fun x => star (F.trans i i₀ (δ (t₀, x)) (y₀ x)) * c x
  refine ⟨d, hd, W, fun x t k z => F.trans i k (δ (t, x)) z * Φ (t, x) * K x, Metric.isOpen_ball,
    Metric.mem_ball_self (half_pos he), fun x hx => (hWb x hx).2,
    ⟨fun x hx => ⟨?_, fun t ht => ⟨i, δ (t, x), hδd _ (hO' x hx t ht)⟩⟩, ?_⟩, fun x hx => ?_⟩
  · refine IsTransport.mul_const (isTransport_piece (v := fun t => Φ (t, x)) (hα x)
      fun t ht => ?_) (K x)
    have hl : HasDerivAt (fun r : ℝ => (r, x)) ((1 : ℝ), (0 : X)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hδt : DifferentiableAt ℝ δ (t, x) :=
      (hδs _ (hO' x hx t ht)).differentiableAt (by simp)
    refine ⟨((hδs _ (hO' x hx t ht)).comp t (f := fun r : ℝ => (r, x))
      (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp), ?_,
      ((hΦ x).2 t).congr_deriv ?_⟩
    · filter_upwards [((continuous_id.prodMk continuous_const).continuousAt
          (x := t)).preimage_mem_nhds
        (hOo.mem_nhds (hO' x hx t ht))] with r hr using hδd _ hr
    · have h1 : a (t, x) = a₀ (t, x) := by
        simp only [a]
        rw [χ₁.one_of_mem_closedBall ?_, χ₂.one_of_mem_closedBall
          (Metric.ball_subset_closedBall hx), mul_one, one_smul]
        simp only [Metric.mem_closedBall, Real.dist_eq, abs_le, χ₁]
        constructor <;> linarith [ht.1, ht.2]
      have hd : HasFDerivAt δ (fderiv ℝ δ (t, x)) (t, x) := hδt.hasFDerivAt
      have e : deriv (fun r => δ (r, x)) t = fderiv ℝ δ (t, x) (1, 0) := by
        have h' := HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, x)) t hd hl
        exact h'.deriv
      rw [h1, e]
  · intro k γ t x ht hx hγ hev
    have hp := hO' x hx t (Ioo_subset_Icc_self ht)
    refine ((contDiffAt_trans (hδs _ hp) hγ ?_).mul hΦs.contDiffAt).mul ?_
    · filter_upwards [hev, hOo.mem_nhds hp] with p hp hpO
      exact ⟨(hδd p hpO).1, hp.1, (hδd p hpO).2.trans hp.2.symm⟩
    refine ContDiffAt.comp (g := K) (t, x) ?_ contDiffAt_snd
    have hxW₀ := (hWb x hx).2
    have h0 := hO' x hx t₀ ⟨by linarith, by linarith⟩
    have hδ0 : ContDiffAt ℝ ∞ (fun r => δ (t₀, r)) x :=
      (hδs _ h0).comp x (contDiffAt_const.prodMk contDiffAt_id)
    refine ContDiffAt.mul ?_ (hc.contDiffAt (hW₀.mem_nhds hxW₀))
    refine (starL' ℝ : 𝔸 ≃L[ℝ] 𝔸).contDiff.contDiffAt.comp x ?_
    refine contDiffAt_trans hδ0 (hy₀.contDiffAt (hW₀.mem_nhds hxW₀)) ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with r hr
    have h := hδd _ (hO' r hr t₀ ⟨by linarith, by linarith⟩)
    exact ⟨h.1, (hy₀d r (hWb r hr).2).1, h.2.trans (hy₀d r (hWb r hr).2).2.symm⟩
  · have h := hδd _ (hO' x hx t₀ ⟨by linarith, by linarith⟩)
    have h' := hy₀d x (hWb x hx).2
    have : IsArtinianRing 𝔸 := IsArtinianRing.of_finite ℝ 𝔸
    simp only [K]
    rw [(hΦ x).1, mul_one, ← mul_assoc,
      mul_eq_one_comm.1 (F.star_mul_trans i i₀ _ h.1 _ h'.1 (h.2.trans h'.2.symm)), one_mul]

include hα hαs hq in
/-- **Transport along a smooth family of curves.** -/
theorem exists_transportFamily {a b : ℝ} (hab : a ≤ b) {x₀ : X}
    (hcov : ∀ t ∈ Icc a b, ∃ i, ∃ y ∈ F.dom i, F.chart i y = q (t, x₀)) {i₀ : ι}
    {y₀ : X → Coord n} {W₀ : Set X} (hW₀ : IsOpen W₀) (hx₀ : x₀ ∈ W₀)
    (hy₀ : ContDiffOn ℝ ∞ y₀ W₀)
    (hy₀d : ∀ x ∈ W₀, y₀ x ∈ F.dom i₀ ∧ F.chart i₀ (y₀ x) = q (a, x)) :
    ∃ a' < a, ∃ b', b < b' ∧ ∃ (W : Set X) (u : X → ℝ → ι → Coord n → 𝔸), IsOpen W ∧ x₀ ∈ W ∧
      W ⊆ W₀ ∧ F.IsTransportFamily α q a' b' W u ∧ ∀ x ∈ W, u x a i₀ (y₀ x) = 1 := by
  set J := {p : ι × Set (Coord n) // ∃ τ : M → Coord n, IsOpen p.2 ∧ p.2 ⊆ F.dom p.1 ∧
    IsOpen (F.chart p.1 '' p.2) ∧ (∀ r ∈ p.2, τ (F.chart p.1 r) = r) ∧
    ContMDiffOn I 𝓘(ℝ, Coord n) ∞ τ (F.chart p.1 '' p.2)}
  have hcont : Continuous fun t => q (t, x₀) := hq.continuous.comp (by fun_prop)
  obtain ⟨ρ, hρ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := a) (b := b))
    (c := fun p : J => (fun t => q (t, x₀)) ⁻¹' (F.chart p.1.1 '' p.1.2))
    (fun ⟨p, τ, hp⟩ => hp.2.2.1.preimage hcont) (fun t ht => by
      obtain ⟨i, y, hy, hiy⟩ := hcov t ht
      obtain ⟨V, τ, hVo, hyV, hVd, himo, hτ, hτs⟩ := F.exists_inverse i y hy
      exact mem_iUnion.2 ⟨⟨(i, V), τ, hVo, hVd, himo, hτ, hτs⟩, y, hyV, hiy⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / ρ)
  have hN0 : (0 : ℝ) < N := (div_nonneg (by linarith) hρ.le).trans_lt hN
  set h := (b - a) / N
  have hh : 0 ≤ h := div_nonneg (by linarith) hN0.le
  have hhρ : h < ρ := by
    rw [div_lt_iff₀ hN0]
    rw [div_lt_iff₀ hρ] at hN
    linarith
  have hNh : (N : ℝ) * h = b - a := by
    simp only [h]
    field_simp
  suffices hP : ∀ m : ℕ, m ≤ N → ∃ a' < a, ∃ b', a + m * h < b' ∧
      ∃ (W : Set X) (u : X → ℝ → ι → Coord n → 𝔸), IsOpen W ∧ x₀ ∈ W ∧ W ⊆ W₀ ∧
        F.IsTransportFamily α q a' b' W u ∧ ∀ x ∈ W, u x a i₀ (y₀ x) = 1 by
    obtain ⟨a', ha', b', hb', r⟩ := hP N le_rfl
    exact ⟨a', ha', b', by linarith, r⟩
  intro m hm
  induction m with
  | zero =>
    obtain ⟨V, τ, hVo, hyV, hVd, himo, hτ, hτs⟩ := F.exists_inverse i₀ _ (hy₀d x₀ hx₀).1
    obtain ⟨d, hd, W, u, hW, hxW, hWW, hu, hu1⟩ := exists_piece_family hα hαs hq hVd hVo himo hτ
      hτs (le_refl a) (fun t ht => ⟨_, hyV, by rw [show t = a by linarith [ht.1, ht.2]]; exact
        (hy₀d x₀ hx₀).2⟩) hW₀ hx₀ hy₀ (c := fun _ => 1) contDiffOn_const hy₀d
    exact ⟨a - d, by linarith, a + d, by simpa using hd, W, u, hW, hxW, hWW, hu, hu1⟩
  | succ m ih =>
    obtain ⟨a', ha', b', hb', W, u, hW, hxW, hWW, hu, hu1⟩ := ih (Nat.le_of_succ_le hm)
    set t₀ := a + m * h
    have hmh : (m : ℝ) * h + h ≤ b - a := by
      rw [← hNh, ← add_one_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hh
    have ht₀a : a ≤ t₀ := le_add_of_nonneg_right (by positivity)
    obtain ⟨⟨⟨i, V⟩, τ, hVo, hVd, himo, hτ, hτs⟩, hball⟩ :=
      hleb t₀ ⟨ht₀a, by simp only [t₀]; linarith⟩
    have hpatch : ∀ t ∈ Icc t₀ (t₀ + h), q (t, x₀) ∈ F.chart i '' V := fun t ht => hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2])
    set W₁ : Set X := W ∩ (fun x => q (t₀, x)) ⁻¹' (F.chart i '' V)
    have hW₁ : IsOpen W₁ := hW.inter (himo.preimage (hq.continuous.comp (by fun_prop)))
    have hyd : ∀ x ∈ W₁, τ (q (t₀, x)) ∈ F.dom i ∧ F.chart i (τ (q (t₀, x))) = q (t₀, x) := by
      rintro x ⟨-, r, hr, hrx⟩
      simp only [← hrx, hτ r hr]
      exact ⟨hVd hr, trivial⟩
    have hys : ∀ p : ℝ × X, q p ∈ F.chart i '' V → ContDiffAt ℝ ∞ (fun p => τ (q p)) p :=
      fun p hp => contMDiffAt_iff_contDiffAt.1 ((hτs.contMDiffAt (himo.mem_nhds hp)).comp p (hq p))
    have hy : ContDiffOn ℝ ∞ (fun x => τ (q (t₀, x))) W₁ := fun x hx =>
      ((hys _ hx.2).comp x (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
    have hc : ContDiffOn ℝ ∞ (fun x => u x t₀ i (τ (q (t₀, x)))) W₁ := fun x hx => by
      have h' := hu.2 i (fun p => τ (q p)) t₀ x ⟨by linarith, hb'⟩ hx.1 (hys _ hx.2) (by
        filter_upwards [(himo.preimage hq.continuous).mem_nhds hx.2] with p ⟨r, hr, hrp⟩
        simp only [← hrp, hτ r hr]
        exact ⟨hVd hr, trivial⟩)
      exact (h'.comp x (f := fun x => (t₀, x))
        (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
    obtain ⟨d, hd, W', v, hW', hxW', hW'W, hv, hv1⟩ := exists_piece_family hα hαs hq hVd hVo himo
      hτ hτs (by linarith : t₀ ≤ t₀ + h) hpatch hW₁ ⟨hxW, hpatch t₀ ⟨le_rfl, by linarith⟩⟩ hy hc hyd
    set m₁ := min b' (t₀ + h + d)
    set a₂ := max a' (t₀ - d)
    have ha₂ : a₂ < t₀ := max_lt (by linarith) (by linarith)
    have hm₁ : t₀ < m₁ := lt_min hb' (by linarith)
    have agree : ∀ x ∈ W', ∀ t ∈ Icc a₂ m₁, ∀ j, ∀ y ∈ F.dom j, F.chart j y = q (t, x) →
        v x t j y = u x t j y := by
      intro x hx t ht j y hy hjy
      have hxW := hW'W hx
      have hu' := (hu.1 x hxW.1).1.mono (le_max_left _ _ : a' ≤ a₂) (min_le_left _ _ : m₁ ≤ b')
      have hv' := (hv.1 x hx).1.mono (le_max_right _ _ : t₀ - d ≤ a₂)
        (min_le_right _ _ : m₁ ≤ t₀ + h + d)
      have hc' : ContMDiff 𝓘(ℝ) I ∞ fun t => q (t, x) :=
        hq.comp (contDiff_id.prodMk contDiff_const).contMDiff
      have hone : star (u x t₀ i (τ (q (t₀, x)))) * u x t₀ i (τ (q (t₀, x))) = 1 := by
        have h0 := hy₀d x (hWW hxW.1)
        rw [(hu.1 x hxW.1).1.star_mul_eq (hu.1 x hxW.1).1 (hα x) hc' (hu.1 x hxW.1).2
          ⟨by linarith, hb'.le⟩ ⟨ha'.le, by linarith⟩ (hyd x hxW).1 h0.1 (hyd x hxW).2 h0.2,
          hu1 x hxW.1, star_one, one_mul]
      rw [hu'.eq_mul hv' (hα x) hc' (fun s hs => (hu.1 x hxW.1).2 s
          ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩)
        ⟨ha₂.le, hm₁.le⟩ ht (hyd x hxW).1 hy (hyd x hxW).2 hjy hone,
        hv1 x hx, hone, mul_one]
    refine ⟨a', ha', t₀ + h + d, by push_cast; simp only [t₀]; linarith, W',
      fun x t => if t ≤ t₀ then u x t else v x t, hW', hxW', fun x hx => hWW (hW'W hx).1,
      ⟨fun x hx => ⟨IsTransport.union (a₂ := a₂) (b₁ := m₁) ?_ ?_ (ha₂.trans hm₁), ?_⟩, ?_⟩,
      fun x hx => ?_⟩
    · refine ((hu.1 x (hW'W hx).1).1.mono le_rfl (min_le_left _ _)).congr fun t ht j y hy hjy => ?_
      dsimp only
      split_ifs with h'
      · rfl
      · exact agree x hx t ⟨ha₂.le.trans (not_le.1 h').le, ht.2⟩ j y hy hjy
    · refine ((hv.1 x hx).1.mono (le_max_right _ _) le_rfl).congr fun t ht j y hy hjy => ?_
      dsimp only
      split_ifs with h'
      · exact (agree x hx t ⟨ht.1, h'.trans hm₁.le⟩ j y hy hjy).symm
      · rfl
    · intro t ht
      rcases le_or_gt t t₀ with h' | h'
      · exact (hu.1 x (hW'W hx).1).2 t ⟨ht.1, h'.trans hb'.le⟩
      · exact (hv.1 x hx).2 t ⟨by linarith, ht.2⟩
    · intro j γ t x ht hx hγ hev
      rcases le_or_gt t t₀ with h' | h'
      · refine (hu.2 j γ t x ⟨ht.1, h'.trans_lt hb'⟩ (hW'W hx).1 hγ hev).congr_of_eventuallyEq ?_
        filter_upwards [hev, continuousAt_fst.preimage_mem_nhds (Iio_mem_nhds (h'.trans_lt hm₁)),
          continuousAt_snd.preimage_mem_nhds (hW'.mem_nhds hx)] with p hp hp1 hp2
        split_ifs with h''
        · rfl
        · exact agree p.2 hp2 p.1 ⟨ha₂.le.trans (not_le.1 h'').le, le_of_lt hp1⟩ j _ hp.1 hp.2
      · refine (hv.2 j γ t x ⟨by linarith, ht.2⟩ hx hγ hev).congr_of_eventuallyEq ?_
        filter_upwards [continuousAt_fst.preimage_mem_nhds (Ioi_mem_nhds h')] with p hp
        rw [if_neg (not_le.2 hp)]
    · simp only [if_pos ht₀a]
      exact hu1 x (hW'W hx).1

end FrameSystem

end GaugeAnalysis

end
