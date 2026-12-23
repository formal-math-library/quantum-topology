/-
Weights at bounded holonomies whose quaternions are given only by lifting them.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.TameLift
import Canon.Lemmas.GaugeAnalysis.CritFinite.TameWeight

/-!
# Weights from lifts of bounded holonomies

The quaternions at which a cylinder datum takes its weights are known only near each point, as
continuous lifts of the rotations.  Weights are therefore bounded of the order of the rotations,
also for quotients of differences by scalars when the quotients of the quaternions are bounded.

## Main definitions

* `GaugeAnalysis.IsLoopLift`.

## Main results

* `GaugeAnalysis.isBoundedFamily_weight_of_lifts`, `GaugeAnalysis.isBoundedFamily_weight_sub_of_lifts`.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb InstantonWeb.FlatModel FarTopology.Excision

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

attribute [local instance] starModule_quaternion_real

namespace IsBoundedFamily

variable {ι : Type*} {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U Y : Set V} {j : ℕ}

/-- Translates of a bounded family into its set are bounded. -/
theorem translates {κ : Type*} {f : ι → V → F} (hf : IsBoundedFamily j f U) (σ : κ → ι)
    (e : κ → V) {O : Set V} (hO : IsOpen O) (hmem : ∀ a, ∀ z ∈ O, e a + z ∈ U) :
    IsBoundedFamily j (fun a z => f (σ a) (e a + z)) O := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_bound
  refine ⟨hO, fun a => (hf.contDiffOn _).comp
    (contDiff_const.add contDiff_id).contDiffOn fun z hz => hmem a z hz,
    C, hC0, fun a l hl z hz => ?_⟩
  rw [iteratedFDeriv_comp_add_left]
  exact hC _ l hl _ (hmem a z hz)

/-- A family that near each point is a translate of a member of a bounded family. -/
theorem of_translates {κ : Type*} {f : κ → V → F} {O : Set V} (hf : IsBoundedFamily j f O)
    (h0 : (0 : V) ∈ O) {g : ι → V → F} (hY : IsOpen Y)
    (hg : ∀ t, ∀ y ∈ Y, ∃ a, (fun z => g t (y + z)) =ᶠ[𝓝 0] f a) :
    IsBoundedFamily j g Y := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_bound
  refine ⟨hY, fun t y hy => ?_, C, hC0, fun t l hl y hy => ?_⟩ <;> obtain ⟨a, ha⟩ := hg t y hy
  · refine ContDiffAt.contDiffWithinAt ?_
    have h0 : ContDiffAt ℝ ∞ (fun z => g t (y + z)) 0 :=
      (hf.contDiffAt a h0).congr_of_eventuallyEq ha
    rw [← sub_self y] at h0
    have h := ContDiffAt.comp (f := fun x => x - y) y h0 (contDiffAt_id.sub contDiffAt_const)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp
  · have h : iteratedFDeriv ℝ l (fun z => g t (y + z)) 0 = iteratedFDeriv ℝ l (f a) 0 :=
      (ha.iteratedFDeriv ℝ l).eq_of_nhds
    rw [iteratedFDeriv_comp_add_left, add_zero] at h
    rw [h]
    exact hC a l hl 0 h0

/-- A family in a finite product from its components. -/
theorem pi {σ : Type} [Fintype σ] {f : ι → V → σ → F} (hU : IsOpen U)
    (h : ∀ k, IsBoundedFamily j (fun a x => f a x k) U) : IsBoundedFamily j f U := by
  classical
  exact (sum Finset.univ hU fun k _ => (h k).clm
    (ContinuousLinearMap.single ℝ (fun _ : σ => F) k)).congr fun a x _ => by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]

/-- A family of pairs from its components. -/
theorem prodMk {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ι → V → F}
    {g : ι → V → G} (hf : IsBoundedFamily j f U) (hg : IsBoundedFamily j g U) :
    IsBoundedFamily j (fun a x => (f a x, g a x)) U :=
  ((hf.clm (ContinuousLinearMap.inl ℝ F G)).add (hg.clm (ContinuousLinearMap.inr ℝ F G))).congr
    fun a x _ => by simp

end IsBoundedFamily

/-- Two lifts of one rotation are equal or opposite. -/
theorem eq_or_eq_neg_of_liftsRotation {q q' : ℍ[ℝ]} {S : End3} (h : LiftsRotation q S)
    (h' : LiftsRotation q' S) : q' = q ∨ q' = -q := by
  have he := ParallelFrame.lifts_mul (ParallelFrame.lifts_star h).1 h'
  rw [ParallelFrame.star_mul_self_of_lifts h] at he
  have h1 : (1 : ℍ[ℝ]) = (star q * q').re • (star q * q') := by
    rw [← quaternionPart_eq he, quaternionPart_eq (q := 1) ⟨norm_one, fun v => by simp⟩,
      Quaternion.re_one, one_smul]
  have hn : |(star q * q').re| = 1 := by
    have := congrArg norm h1
    rwa [norm_one, norm_smul, he.1, mul_one, Real.norm_eq_abs, eq_comm] at this
  have hq : q' = q * (star q * q') := by
    rw [← mul_assoc, (ParallelFrame.unit_mul_star h.1).1, one_mul]
  rcases (abs_eq zero_le_one).1 hn with hr | hr <;> rw [hr] at h1
  · exact Or.inl (by rw [hq, ← one_smul ℝ (star q * q'), ← h1, mul_one])
  · rw [neg_one_smul, eq_comm, neg_eq_iff_eq_neg] at h1
    exact Or.inr (by rw [hq, h1, mul_neg, mul_one])

/-- Two lifts of one rotation at distance less than two are equal. -/
theorem eq_of_liftsRotation_of_norm_sub_lt {q q' : ℍ[ℝ]} {S : End3} (h : LiftsRotation q S)
    (h' : LiftsRotation q' S) (hd : ‖q' - q‖ < 2) : q' = q := by
  refine (eq_or_eq_neg_of_liftsRotation h h').resolve_right fun he => ?_
  rw [he, ← neg_add', norm_neg, ← two_smul ℝ q, norm_smul, h.1] at hd
  norm_num at hd

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S} (D : CylinderDatum A U w)

/-- Quaternions lifting the rotations of the marked loops, `1` for the others. -/
def IsLoopLift (g : Fin D.l → ℍ[ℝ]) (R : Fin D.l → End3) : Prop :=
  ∀ k, (D.marked k = true → LiftsRotation (g k) (R k)) ∧ (D.marked k = false → g k = 1)

/-- Where the rotations stay within distance one, the lifts near given ones. -/
def loopLiftNear (g₀ : Fin D.l → ℍ[ℝ]) (R₀ R : Fin D.l → End3) (k : Fin D.l) : ℍ[ℝ] :=
  if D.marked k then liftNear (g₀ k) (R₀ k) (R k) else 1

variable {ι : Type*} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Y Y' : Set V} {δ : ℝ} {j : ℕ} {R R' : ι → V → Fin D.l → End3}
  {W W' : ι → V → End3}

omit [FiniteDimensional ℝ V] in
/-- A radius within which the rotations move less than one. -/
theorem exists_radius (hδ : 0 < δ) (hYY' : ∀ y ∈ Y, Metric.closedBall y δ ⊆ Y')
    (hR : IsBoundedFamily (j + 1) R Y') :
    ∃ ρ > 0, ρ ≤ δ ∧ ∀ t, ∀ y ∈ Y, ∀ z ∈ Metric.ball (0 : V) ρ,
      y + z ∈ Y' ∧ ∀ k, ‖R t (y + z) k - R t y k‖ < 1 := by
  obtain ⟨C, hC0, hC⟩ := hR.exists_bound
  refine ⟨min δ (1 / (C + 1)), lt_min hδ (by positivity), min_le_left _ _, fun t y hy z hz => ?_⟩
  rw [mem_ball_zero_iff, lt_min_iff] at hz
  have hmem : ∀ x ∈ Metric.closedBall y ‖z‖, x ∈ Y' := fun x hx =>
    hYY' y hy (Metric.closedBall_subset_closedBall hz.1.le hx)
  have hz' : y + z ∈ Metric.closedBall y ‖z‖ := by simp [dist_eq_norm]
  refine ⟨hmem _ hz', fun k => ?_⟩
  have h := (convex_closedBall y ‖z‖).norm_image_sub_le_of_norm_fderiv_le (f := R t) (C := C)
    (fun x hx => (hR.contDiffAt t (hmem x hx)).differentiableAt (by simp))
    (fun x hx => by
      simpa [norm_iteratedFDeriv_one] using hC t 1 (by omega) x (hmem x hx))
    (Metric.mem_closedBall_self (norm_nonneg z)) hz'
  rw [add_sub_cancel_left] at h
  calc ‖R t (y + z) k - R t y k‖ ≤ ‖R t (y + z) - R t y‖ := norm_le_pi_norm (R t (y + z) - R t y) k
    _ ≤ C * ‖z‖ := h
    _ ≤ C * (1 / (C + 1)) := mul_le_mul_of_nonneg_left hz.2.le hC0
    _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith

variable (hrot : ∀ t, ∀ y ∈ Y', ∀ k, D.marked k = true → ∃ q, LiftsRotation q (R t y k))

include hrot in
omit [FiniteDimensional ℝ V] in
/-- The continuous lifts on a small ball through given ones at its centre. -/
theorem loopLiftNear_spec {t : ι} {y : V} {ρ : ℝ} {g₀ : Fin D.l → ℍ[ℝ]}
    (hR : IsBoundedFamily (j + 1) R Y')
    (hρ : ∀ z ∈ Metric.ball (0 : V) ρ, y + z ∈ Y' ∧ ∀ k, ‖R t (y + z) k - R t y k‖ < 1)
    (hρ0 : 0 < ρ) (hg₀ : IsLoopLift D g₀ (R t y)) :
    loopLiftNear D g₀ (R t y) (R t y) = g₀ ∧
      ∀ k, ContinuousOn (fun z => loopLiftNear D g₀ (R t y) (R t (y + z)) k) (Metric.ball 0 ρ) ∧
        ∀ z ∈ Metric.ball (0 : V) ρ,
          (D.marked k = true →
            LiftsRotation (loopLiftNear D g₀ (R t y) (R t (y + z)) k) (R t (y + z) k)) ∧
          (D.marked k = false → loopLiftNear D g₀ (R t y) (R t (y + z)) k = 1) := by
  have hy : y ∈ Y' := by simpa using (hρ 0 (Metric.mem_ball_self hρ0)).1
  refine ⟨funext fun k => ?_, fun k => ?_⟩ <;> cases hm : D.marked k <;>
    simp only [loopLiftNear, hm, Bool.false_eq_true, if_true, if_false]
  · exact ((hg₀ k).2 hm).symm
  · exact liftNear_self ((hg₀ k).1 hm)
  · exact ⟨continuousOn_const, fun z _ => ⟨False.elim, fun _ => trivial⟩⟩
  · refine ⟨continuousOn_liftNear ((hg₀ k).1 hm) ((continuous_apply k).comp_continuousOn
      ((hR.contDiffOn t).continuousOn.comp (continuous_const.add continuous_id).continuousOn
        fun z hz => (hρ z hz).1)) (fun z hz => hrot t _ (hρ z hz).1 k hm)
      fun z hz => (hρ z hz).2 k,
      fun z hz => ⟨fun _ => ?_, fun h => absurd h (by simp)⟩⟩
    exact liftsRotation_liftNear ((hg₀ k).1 hm) (hrot t _ (hρ z hz).1 k hm).choose_spec
      ((hρ z hz).2 k)

variable (hY : IsOpen Y) (hδ : 0 < δ) (hYY' : ∀ y ∈ Y, Metric.closedBall y δ ⊆ Y')
  (hR : IsBoundedFamily (j + 1) R Y') (k : Fin D.l)

include hrot hY hδ hYY' hR

/-- **Weights at bounded holonomies are bounded of the same order**, the quaternions being
continuous lifts near each point. -/
theorem isBoundedFamily_weight_of_lifts
    (hW : ∀ t, ∀ y ∈ Y, ∃ g : V → Fin D.l → ℍ[ℝ], ContinuousAt g y ∧
      ∀ᶠ x in 𝓝 y, IsLoopLift D (g x) (R t x) ∧ W t x = loopWeight D k (g x, R t x)) :
    IsBoundedFamily (j + 1) W Y := by
  obtain ⟨ρ, hρ0, hρδ, hρ⟩ := exists_radius D hδ hYY' hR
  choose g hgc hg using hW
  set κ := Σ t : ι, Y
  set G : κ → V → Fin D.l → ℍ[ℝ] := fun a z =>
    loopLiftNear D (g a.1 a.2.1 a.2.2 a.2.1) (R a.1 a.2.1) (R a.1 (a.2.1 + z))
  have hspec := fun a : κ => loopLiftNear_spec D hrot hR (hρ a.1 a.2.1 a.2.2) hρ0
    (hg a.1 a.2.1 a.2.2).self_of_nhds.1
  have hRa : IsBoundedFamily (j + 1) (fun (a : κ) z => R a.1 (a.2.1 + z)) (Metric.ball 0 ρ) :=
    hR.translates (fun a : κ => a.1) (fun a => a.2.1) Metric.isOpen_ball
      fun a z hz => (hρ a.1 a.2.1 a.2.2 z hz).1
  have hG : IsBoundedFamily (j + 1) G (Metric.ball 0 ρ) := .pi Metric.isOpen_ball fun k' => by
    cases hm : D.marked k'
    · exact (IsBoundedFamily.const Metric.isOpen_ball 1).congr fun a z hz =>
        (((hspec a).2 k').2 z hz).2 hm
    · exact isBoundedFamily_lift (hRa.clm (ContinuousLinearMap.proj k'))
        (fun a => ((hspec a).2 k').1) fun a z hz => (((hspec a).2 k').2 z hz).1 hm
  refine (isBoundedFamily_loopWeight D k (hG.prodMk hRa)).of_translates
    (Metric.mem_ball_self hρ0) hY fun t y hy => ⟨⟨t, y, hy⟩, ?_⟩
  set a : κ := ⟨t, y, hy⟩
  have hsmall : ∀ k', ∀ᶠ z in 𝓝 (0 : V), ‖g t y hy (y + z) k' - G a z k'‖ < 2 := fun k' => by
    have hc : ContinuousAt (fun z => g t y hy (y + z) k' - G a z k') 0 :=
      ((continuous_apply k').continuousAt.comp
        ((hgc t y hy).comp_of_eq (continuousAt_const.add continuousAt_id) (add_zero y))).sub
          (((hspec a).2 k').1.continuousAt (Metric.ball_mem_nhds 0 hρ0))
    refine hc.norm.eventually_lt_const ?_
    show ‖g t y hy (y + 0) k' - G a 0 k'‖ < 2
    simp only [G, add_zero, (hspec a).1]
    simp [a]
  filter_upwards [eventually_all.2 hsmall, Metric.ball_mem_nhds (0 : V) hρ0,
    ((continuous_const_add y).tendsto' 0 y (add_zero y)).eventually (hg t y hy)] with z hz hzb hgz
  show W t (y + z) = _
  rw [hgz.2]
  congr 2
  funext k'
  cases hm : D.marked k'
  · exact ((hgz.1 k').2 hm).trans ((((hspec a).2 k').2 z hzb).2 hm).symm
  · exact eq_of_liftsRotation_of_norm_sub_lt (((((hspec a).2 k').2 z hzb)).1 hm)
      ((hgz.1 k').1 hm) (hz k')

/-- **The same for quotients of differences by scalars.** -/
theorem isBoundedFamily_weight_sub_of_lifts (hrot' : ∀ t, ∀ y ∈ Y', ∀ k, D.marked k = true → ∃ q, LiftsRotation q (R' t y k))
    (hR' : IsBoundedFamily (j + 1) R' Y') (c : ι → ℝ)
    (hd : IsBoundedFamily (j + 1) (fun t y => c t • (R' t y - R t y)) Y') {C : ℝ}
    (hW : ∀ t, ∀ y ∈ Y, ∃ g g' : V → Fin D.l → ℍ[ℝ], ContinuousAt g y ∧ ContinuousAt g' y ∧
      (∀ᶠ x in 𝓝 y, (IsLoopLift D (g x) (R t x) ∧ W t x = loopWeight D k (g x, R t x)) ∧
        IsLoopLift D (g' x) (R' t x) ∧ W' t x = loopWeight D k (g' x, R' t x)) ∧
      ∀ k', |c t| * ‖g' y k' - g y k'‖ ≤ C) :
    IsBoundedFamily (j + 1) (fun t y => c t • (W' t y - W t y)) Y := by
  obtain ⟨ρ₁, hρ₁0, hρ₁δ, hρ₁⟩ := exists_radius D hδ hYY' hR
  obtain ⟨ρ₂, hρ₂0, hρ₂δ, hρ₂⟩ := exists_radius D hδ hYY' hR'
  set ρ := min ρ₁ ρ₂
  have hρ0 : 0 < ρ := lt_min hρ₁0 hρ₂0
  have hρ := fun t y hy z hz => hρ₁ t y hy z (Metric.ball_subset_ball (min_le_left _ ρ₂) hz)
  have hρ' := fun t y hy z hz => hρ₂ t y hy z (Metric.ball_subset_ball (min_le_right ρ₁ _) hz)
  choose g g' hgc hgc' hg hgd using hW
  set κ := Σ t : ι, Y
  set G : κ → V → Fin D.l → ℍ[ℝ] := fun a z =>
    loopLiftNear D (g a.1 a.2.1 a.2.2 a.2.1) (R a.1 a.2.1) (R a.1 (a.2.1 + z))
  set G' : κ → V → Fin D.l → ℍ[ℝ] := fun a z =>
    loopLiftNear D (g' a.1 a.2.1 a.2.2 a.2.1) (R' a.1 a.2.1) (R' a.1 (a.2.1 + z))
  have hspec := fun a : κ => loopLiftNear_spec D hrot hR (hρ a.1 a.2.1 a.2.2) hρ0
    (hg a.1 a.2.1 a.2.2).self_of_nhds.1.1
  have hspec' := fun a : κ => loopLiftNear_spec D hrot' hR' (hρ' a.1 a.2.1 a.2.2) hρ0
    (hg a.1 a.2.1 a.2.2).self_of_nhds.2.1
  have hRa : IsBoundedFamily (j + 1) (fun (a : κ) z => R a.1 (a.2.1 + z)) (Metric.ball 0 ρ) :=
    hR.translates (fun a : κ => a.1) (fun a => a.2.1) Metric.isOpen_ball
      fun a z hz => (hρ a.1 a.2.1 a.2.2 z hz).1
  have hRa' : IsBoundedFamily (j + 1) (fun (a : κ) z => R' a.1 (a.2.1 + z)) (Metric.ball 0 ρ) :=
    hR'.translates (fun a : κ => a.1) (fun a => a.2.1) Metric.isOpen_ball
      fun a z hz => (hρ a.1 a.2.1 a.2.2 z hz).1
  have hda : IsBoundedFamily (j + 1) (fun (a : κ) z => c a.1 • (R' a.1 (a.2.1 + z) -
      R a.1 (a.2.1 + z))) (Metric.ball 0 ρ) :=
    hd.translates (fun a : κ => a.1) (fun a => a.2.1) Metric.isOpen_ball
      fun a z hz => (hρ a.1 a.2.1 a.2.2 z hz).1
  obtain ⟨Cp, hCp0, hCp⟩ := exists_norm_sub_one_le_of_path
  obtain ⟨E, hE0, hE⟩ := hd.exists_norm_le
  have hG : ∀ k', IsBoundedFamily (j + 1) (fun a z => G a z k') (Metric.ball 0 ρ) ∧
      IsBoundedFamily (j + 1) (fun a z => G' a z k') (Metric.ball 0 ρ) ∧
      IsBoundedFamily (j + 1) (fun a z => c a.1 • (G' a z k' - G a z k'))
        (Metric.ball 0 ρ) := fun k' => by
    cases hm : D.marked k'
    · have h1 : ∀ a z, z ∈ Metric.ball (0 : V) ρ → G a z k' = 1 := fun a z hz =>
        (((hspec a).2 k').2 z hz).2 hm
      have h1' : ∀ a z, z ∈ Metric.ball (0 : V) ρ → G' a z k' = 1 := fun a z hz =>
        (((hspec' a).2 k').2 z hz).2 hm
      exact ⟨(IsBoundedFamily.const Metric.isOpen_ball 1).congr fun a z hz => h1 a z hz,
        (IsBoundedFamily.const Metric.isOpen_ball 1).congr fun a z hz => h1' a z hz,
        (IsBoundedFamily.const Metric.isOpen_ball 0).congr fun a z hz => by
          simp [h1 a z hz, h1' a z hz]⟩
    · have hP := hRa.clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => End3) k')
      have hP' := hRa'.clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => End3) k')
      have hl := fun a z hz => (((hspec a).2 k').2 z hz).1 hm
      have hl' := fun a z hz => (((hspec' a).2 k').2 z hz).1 hm
      have hb := isBoundedFamily_lift hP (fun a => ((hspec a).2 k').1) hl
      have hb' := isBoundedFamily_lift hP' (fun a => ((hspec' a).2 k').1) hl'
      refine ⟨hb, hb', isBoundedFamily_lift_sub hP (fun a => ((hspec a).2 k').1) hl hP'
        (fun a => ((hspec' a).2 k').1) hl' (fun a : κ => c a.1)
        ((hda.clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => End3) k')).congr fun a z _ =>
          by simp) (IsBoundedFamily.of_norm_le Metric.isOpen_ball (fun a =>
            ((hb'.contDiffOn a).sub (hb.contDiffOn a)).const_smul (c a.1))
              (C := Cp * (2 * E) + C) fun a z hz => ?_)⟩
      rcases eq_or_ne (c a.1) 0 with hc0 | hc0
      · have hC0 : 0 ≤ C := (mul_nonneg (abs_nonneg _) (norm_nonneg _)).trans
          (hgd a.1 a.2.1 a.2.2 k')
        simp only [hc0, zero_smul, norm_zero]
        positivity
      set ζ : ℝ → ℍ[ℝ] := fun s => star (star (G a 0 k') * G' a 0 k') *
        (star (G a (s • z) k') * G' a (s • z) k')
      set Sζ : ℝ → End3 := fun s => star (star (R a.1 (a.2.1 + 0) k') * R' a.1 (a.2.1 + 0) k') *
        (star (R a.1 (a.2.1 + s • z) k') * R' a.1 (a.2.1 + s • z) k')
      have hz0 : (0 : V) ∈ Metric.ball (0 : V) ρ := Metric.mem_ball_self hρ0
      have hsz : ∀ s ∈ Icc (0 : ℝ) 1, s • z ∈ Metric.ball (0 : V) ρ := fun s hs =>
        (convex_ball (0 : V) ρ).smul_mem_of_zero_mem hz0 hz hs
      have hlζ : ∀ s ∈ Icc (0 : ℝ) 1, LiftsRotation (ζ s) (Sζ s) := fun s hs =>
        ParallelFrame.lifts_mul (ParallelFrame.lifts_star (ParallelFrame.lifts_mul
          (ParallelFrame.lifts_star (hl a 0 hz0)).1 (hl' a 0 hz0))).1
          (ParallelFrame.lifts_mul (ParallelFrame.lifts_star (hl a _ (hsz s hs))).1
            (hl' a _ (hsz s hs)))
      have hζc : ContinuousOn ζ (Icc 0 1) := continuousOn_const.mul
        (((((hspec a).2 k').1.comp (continuous_id.smul continuous_const).continuousOn hsz).star).mul
          (((hspec' a).2 k').1.comp (continuous_id.smul continuous_const).continuousOn hsz))
      have hu : ∀ {q : ℍ[ℝ]} {T : End3}, LiftsRotation q T → ∀ X : End3,
          ‖star T * X‖ = ‖X‖ := fun h X =>
        CStarRing.norm_mem_unitary_mul X (Unitary.star_mem (Unitary.mem_iff.2
          ⟨ParallelFrame.star_mul_self_of_lifts h, (ParallelFrame.lifts_star h).2⟩))
      have hS : ∀ s ∈ Icc (0 : ℝ) 1, ‖Sζ s - 1‖ ≤ 2 * E / |c a.1| := fun s hs => by
        have hone : ∀ {q : ℍ[ℝ]} {T : End3}, LiftsRotation q T → star T * T = 1 := fun h =>
          ParallelFrame.star_mul_self_of_lifts h
        have hdiff : ∀ w ∈ Metric.ball (0 : V) ρ,
            ‖star (R a.1 (a.2.1 + w) k') * R' a.1 (a.2.1 + w) k' - 1‖ ≤ E / |c a.1| := fun w hw => by
          rw [← hone (hl a w hw), ← mul_sub, hu (hl a w hw), le_div_iff₀ (abs_pos.2 hc0), mul_comm,
            ← Real.norm_eq_abs, ← norm_smul]
          exact (norm_le_pi_norm (c a.1 • (R' a.1 (a.2.1 + w) - R a.1 (a.2.1 + w))) k').trans
            (hE a.1 _ (hρ a.1 a.2.1 a.2.2 w hw).1)
        have hl0 := ParallelFrame.lifts_mul (ParallelFrame.lifts_star (hl a 0 hz0)).1 (hl' a 0 hz0)
        simp only [Sζ]
        rw [← hone hl0, ← mul_sub, hu hl0]
        have h1 := hdiff _ (hsz s hs)
        have h2 := hdiff 0 hz0
        calc _ ≤ ‖star (R a.1 (a.2.1 + s • z) k') * R' a.1 (a.2.1 + s • z) k' - 1‖ +
              ‖(1 : End3) - star (R a.1 (a.2.1 + 0) k') * R' a.1 (a.2.1 + 0) k'‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ E / |c a.1| + E / |c a.1| := add_le_add h1 (by rw [norm_sub_rev]; exact h2)
          _ = 2 * E / |c a.1| := by ring
      have h1 := hCp (Icc 0 1) isPreconnected_Icc ζ Sζ hζc hlζ 0 (left_mem_Icc.2 zero_le_one)
        (by simp only [ζ, zero_smul]; exact (ParallelFrame.unit_mul_star (ParallelFrame.lifts_mul
          (ParallelFrame.lifts_star (hl a 0 hz0)).1 (hl' a 0 hz0)).1).2) _ hS 1
        (right_mem_Icc.2 zero_le_one)
      simp only [ζ, one_smul] at h1
      have hG0 : G a 0 k' = g a.1 a.2.1 a.2.2 a.2.1 k' := by
        simp only [G, add_zero, (hspec a).1]
      have hG'0 : G' a 0 k' = g' a.1 a.2.1 a.2.2 a.2.1 k' := by
        simp only [G', add_zero, (hspec' a).1]
      have key : ∀ {p q : ℍ[ℝ]} {T : End3}, LiftsRotation p T → ‖q - p‖ = ‖star p * q - 1‖ :=
        fun {p q T} h => by
          have hp := ParallelFrame.unit_mul_star h.1
          rw [← hp.2, ← mul_sub, norm_mul, norm_star, h.1, one_mul]
      set z0 := star (G a 0 k') * G' a 0 k'
      have hz0n : ‖z0‖ = 1 := by
        rw [norm_mul, norm_star, show ‖G a 0 k'‖ = 1 from (hl a 0 hz0).1,
          show ‖G' a 0 k'‖ = 1 from (hl' a 0 hz0).1, one_mul]
      have h2 : ‖star (G a z k') * G' a z k' - z0‖ ≤ Cp * (2 * E / |c a.1|) := by
        refine le_of_eq_of_le ?_ h1
        rw [← (ParallelFrame.unit_mul_star hz0n).2, ← mul_sub, norm_mul, norm_star, hz0n, one_mul]
      rw [norm_smul, Real.norm_eq_abs, key (hl a z hz)]
      calc |c a.1| * ‖star (G a z k') * G' a z k' - 1‖
          ≤ |c a.1| * (Cp * (2 * E / |c a.1|) + ‖z0 - 1‖) := by
            gcongr
            exact (norm_sub_le_norm_sub_add_norm_sub _ z0 _).trans (add_le_add h2 le_rfl)
        _ = Cp * (2 * E) + |c a.1| * ‖z0 - 1‖ := by
            have : |c a.1| ≠ 0 := abs_ne_zero.2 hc0
            field_simp
        _ ≤ Cp * (2 * E) + C := by
            gcongr
            rw [← key (show LiftsRotation (G a 0 k') _ from hl a 0 hz0), hG0, hG'0]
            exact hgd a.1 a.2.1 a.2.2 k'
  have hGb : IsBoundedFamily (j + 1) G (Metric.ball 0 ρ) :=
    .pi Metric.isOpen_ball fun k' => (hG k').1
  have hGb' : IsBoundedFamily (j + 1) G' (Metric.ball 0 ρ) :=
    .pi Metric.isOpen_ball fun k' => (hG k').2.1
  have hGd : IsBoundedFamily (j + 1) (fun a z => c a.1 • (G' a z - G a z)) (Metric.ball 0 ρ) :=
    .pi Metric.isOpen_ball fun k' => (hG k').2.2.congr fun a z _ => by simp
  refine (isBoundedFamily_loopWeight_sub D k (hGb.prodMk hRa) (hGb'.prodMk hRa')
    (fun a : κ => c a.1) ((hGd.prodMk hda).congr fun a z _ => by simp)).of_translates
      (Metric.mem_ball_self hρ0) hY fun t y hy => ⟨⟨t, y, hy⟩, ?_⟩
  set a : κ := ⟨t, y, hy⟩
  have hsmall : ∀ k', ∀ᶠ z in 𝓝 (0 : V), ‖g t y hy (y + z) k' - G a z k'‖ < 2 ∧
      ‖g' t y hy (y + z) k' - G' a z k'‖ < 2 := fun k' => by
    have hc : ∀ {f : V → Fin D.l → ℍ[ℝ]} {F : V → ℍ[ℝ]}, ContinuousAt f y →
        ContinuousOn F (Metric.ball 0 ρ) → F 0 = f y k' →
          ∀ᶠ z in 𝓝 (0 : V), ‖f (y + z) k' - F z‖ < 2 := fun {f F} hf hF h0 => by
      refine ((((continuous_apply k').continuousAt.comp (hf.comp_of_eq
        (continuousAt_const.add continuousAt_id) (add_zero y))).sub
          (hF.continuousAt (Metric.ball_mem_nhds 0 hρ0))).norm).eventually_lt_const ?_
      show ‖f (y + 0) k' - F 0‖ < 2
      rw [add_zero, h0, sub_self, norm_zero]
      norm_num
    exact (hc (hgc t y hy) ((hspec a).2 k').1 (by simp only [add_zero, (hspec a).1]; rfl)).and
      (hc (hgc' t y hy) ((hspec' a).2 k').1 (by simp only [G', add_zero, (hspec' a).1]; rfl))
  filter_upwards [eventually_all.2 hsmall, Metric.ball_mem_nhds (0 : V) hρ0,
    ((continuous_const_add y).tendsto' 0 y (add_zero y)).eventually (hg t y hy)] with z hz hzb hgz
  show c t • (W' t (y + z) - W t (y + z)) = _
  rw [hgz.1.2, hgz.2.2]
  have hsame : g t y hy (y + z) = G a z ∧ g' t y hy (y + z) = G' a z := by
    constructor <;> funext k' <;> cases hm : D.marked k'
    · exact ((hgz.1.1 k').2 hm).trans ((((hspec a).2 k').2 z hzb).2 hm).symm
    · exact eq_of_liftsRotation_of_norm_sub_lt (((((hspec a).2 k').2 z hzb)).1 hm)
        ((hgz.1.1 k').1 hm) (hz k').1
    · exact ((hgz.2.1 k').2 hm).trans ((((hspec' a).2 k').2 z hzb).2 hm).symm
    · exact eq_of_liftsRotation_of_norm_sub_lt (((((hspec' a).2 k').2 z hzb)).1 hm)
        ((hgz.2.1 k').1 hm) (hz k').2
  rw [hsame.1, hsame.2]

end GaugeAnalysis

end
