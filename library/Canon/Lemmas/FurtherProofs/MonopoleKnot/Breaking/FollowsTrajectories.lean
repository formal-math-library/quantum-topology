/-
Monopole trajectories for small changes of the perturbation follow trajectories without the change.
-/
import Canon.Lemmas.Analysis.CountableSubsequence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.LoudMarks
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.QuietTimes
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.DiagonalSubsequence
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Trajectories for perturbations that converge

For perturbations that converge, trajectories with bounded energy follow finitely many trajectories
of the limit perturbation, and at all other times they are near stationary pairs.  Nothing is asked
of the stationary pairs, so the trajectories need not have limits at their ends, and there may be
further ones which hardly move.

## Main definitions

* `FurtherProofs.MonopoleKnot.FollowsTrajectories he u q S k ρ I τ z w`: sequences of paths that
  follow trajectories.

## Main results

* `FurtherProofs.MonopoleKnot.IsTameFamily.exists_followsTrajectories`: such trajectories exist.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The paths `z n`, at the times in the intervals `I n`, *follow the trajectories* `w i` for the
perturbation `q`.  Near the times `τ i n`, which move apart and away from the ends of the intervals,
they tend to `w i`, up to gauge transformations, and `w i` moves.  At the other times, farther than
some `R` from `τ i n` and from the ends, they are near pairs in `S`, as in `IsNearPair`. -/
structure FollowsTrajectories (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y)
    (S : Set (MonopoleFloer.Field Y)) (k : ℕ) (ρ : ℝ) {N : ℕ} (I : ℕ → Set ℝ) (τ : Fin N → ℕ → ℝ)
    (z : ℕ → ℝ → MonopoleFloer.Field Y) (w : Fin N → ℝ → MonopoleFloer.Field Y) : Prop where
  isFlowOn (i : Fin N) : IsFlowOn he u (fun _ => q) univ (w i)
  exists_ne (i : Fin N) : ∃ t, w i t ≠ w i 0
  tendsto_sub (i j : Fin N) : i < j → Tendsto (fun n => τ j n - τ i n) atTop atTop
  eventually_subset (i : Fin N) (R : ℝ) : ∀ᶠ n in atTop, Icc (τ i n - R) (τ i n + R) ⊆ I n
  exists_tendsToPath (i : Fin N) : ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧
    TendsToPath e univ (fun n t => gaugeField he u (g n) (z n (τ i n + t))) (w i)
  exists_isNearPair : ∃ R, ∀ᶠ n in atTop, ∀ s, Icc (s - R) (s + R) ⊆ I n →
    (∀ i, R ≤ |s - τ i n|) → ∃ x ∈ S, IsNearPair he u k ρ (z n s) x

variable [T2Space Y] [CompactSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {p : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hp : IsTameFamily he u ⊤ fun n _ => p n) {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hq : IsTame he u q)
  (hpq : ∀ x, IsSmoothField x → Tendsto (fun n => fieldNorm e 0 (p n x - q x)) atTop (𝓝 0))
include hu hu0 hp hq hpq

/-- **Trajectories near longer and longer windows of time** have limits. -/
theorem IsTameFamily.exists_isFlowOn_univ {l : ℕ → ℕ} (hl : Tendsto l atTop atTop) {E : ℝ}
    {z : ℕ → ℝ → MonopoleFloer.Field Y} (hz : ∀ n, IsSmoothFamily (z n)) {τ : ℕ → ℝ}
    (hE : ∀ R ≥ 0, ∀ᶠ n in atTop,
      IsFlowOn he u (fun _ => p (l n)) (Icc (τ n - R) (τ n + R)) (z n) ∧
        ∫ t in (τ n - R)..(τ n + R), fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧
      ∃ w, IsFlowOn he u (fun _ => q) univ w ∧
        (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 w t) ^ 2 ≤ E) ∧
        TendsToPath e univ (fun n t => gaugeField he u (g n) (z (φ n) (τ (φ n) + t))) w := by
  have hc {w : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w) :=
    (continuous_fieldNorm_family he (MonopoleFloer.isSmoothFamily_timeDeriv hw 1) 0).pow 2
  have hvE (a b : ℝ) (hab : a ≤ b) : ∀ᶠ n in atTop,
      IsFlowOn he u (fun _ => p (l n)) (Icc (τ n + a) (τ n + b)) (z n) ∧
        ∫ t in (τ n + a)..(τ n + b), fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E := by
    filter_upwards [hE (max |a| |b|) (le_max_of_le_left (abs_nonneg a))] with n hn
    have ha := (neg_abs_le a).trans' (neg_le_neg (le_max_left |a| |b|))
    have hb := (le_abs_self b).trans (le_max_right |a| |b|)
    exact ⟨hn.1.mono (Icc_subset_Icc (by linarith) (by linarith)),
      (intervalIntegral.integral_mono_interval (by linarith) (add_le_add le_rfl hab)
          (add_le_add le_rfl hb)
        (.of_forall fun _ => sq_nonneg _) ((hc (hz n)).intervalIntegrable _ _)).trans hn.2⟩
  let v (n : ℕ) (t : ℝ) : MonopoleFloer.Field Y := z n (τ n + t)
  have hvτ (n : ℕ) : v n = fun t => z n (t + τ n) := funext fun t => congrArg (z n) (add_comm _ _)
  have hv (n : ℕ) : IsSmoothFamily (v n) := by
    rw [hvτ]
    exact FurtherProofs.MonopoleKnot.isSmoothFamily_shift (hz n) (τ n)
  obtain ⟨φ, hφ, g, hg, w, hw, h⟩ := hp.exists_isFlowOn hu hu0 hq hpq isClosed_univ
    ordConnected_univ nontrivial_univ hl (E := fun _ _ => E) hv fun a _ b _ hab => by
      filter_upwards [hvE (a - 1) (b + 1) (by linarith)] with n hn
      simp only [hvτ, timeDeriv_shift]
      rw [intervalIntegral.integral_comp_add_right
        fun t => fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2, add_comm (a - 1), add_comm (b + 1)]
      refine ⟨(hn.1.shift (τ n)).mono fun t ht => ?_, hn.2⟩
      constructor <;> linarith [ht.1, ht.2]
  refine ⟨φ, hφ, g, hg, w, hw, fun a b hab => ?_, h⟩
  refine (intervalIntegral.integral_mono_interval le_rfl hab (le_add_of_nonneg_right zero_le_one)
    (.of_forall fun _ => sq_nonneg _) ((hc hw.1).intervalIntegrable _ _)).trans
      (le_of_tendsto (h.tendsto_energy_of_gaugeField he hu hu0 hg (fun n => hz (φ n)) hw.1
        (mem_univ a) (mem_univ (b + 1)) (add_le_add hab (by norm_num))) ?_)
  filter_upwards [hφ.tendsto_atTop.eventually (hvE a (b + 1)
      (le_add_of_le_of_nonneg hab zero_le_one))] with n hn
  exact hn.2

/-- **Trajectories for perturbations that converge** follow finitely many trajectories of the limit
perturbation. -/
theorem IsTameFamily.exists_followsTrajectories {S : Set (MonopoleFloer.Field Y)}
    (hS : ∀ x, IsStationary he u q x → ∃ g ∈ gaugeGroup Y, gaugeField he u g x ∈ S)
    {I : ℕ → Set ℝ} {E : ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ n, IsFlowOn he u (fun _ => p n) (I n) (z n)) (hE : ∀ n, ∀ a ∈ I n, ∀ b ∈ I n, a ≤ b →
      ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E) (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (N : ℕ) (τ : Fin N → ℕ → ℝ)
      (w : Fin N → ℝ → MonopoleFloer.Field Y),
        FollowsTrajectories he u q S k ρ (fun n => I (φ n)) τ (fun n => z (φ n)) w ∧
        ∀ i a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (w i) t) ^ 2 ≤ E := by
  obtain ⟨η, hη, hnear⟩ := hp.exists_isNearPair hu hu0 hq hpq hS k hρ
  have hz' (n : ℕ) : IsSmoothFamily (z n) := (hz n).1
  have hc (n : ℕ) := (continuous_fieldNorm_family he
    (MonopoleFloer.isSmoothFamily_timeDeriv (hz' n) 1) 0).pow 2
  obtain ⟨φ, hφ, N, τ, hτ, hτ', R, hloud, hR⟩ := exists_marks_lt hη
    (I := fun n => {t | Icc (t - 2) (t + 3) ⊆ I n})
    (f := fun n t => fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2) (E := E) hc (fun _ _ => sq_nonneg _)
    fun n a ha b hb hab => hE n _ (ha ⟨le_rfl, le_add_of_le_of_nonneg (sub_le_self _ zero_le_two)
        (by norm_num)⟩) _ (hb
        ⟨le_add_of_le_of_nonneg (sub_le_self _ zero_le_two) (by norm_num), le_rfl⟩)
      (by linarith)
  -- some of the times stay near the ends of the intervals, near the others there are limits
  let P (i : Fin N) (χ : ℕ → ℕ) : Prop :=
    (∃ S, ∀ᶠ n in atTop, ¬ Icc (τ i (χ n) - S) (τ i (χ n) + S) ⊆ I (φ (χ n))) ∨
    (∀ S, ∀ᶠ n in atTop, Icc (τ i (χ n) - S) (τ i (χ n) + S) ⊆ I (φ (χ n))) ∧
      ∃ w, IsFlowOn he u (fun _ => q) univ w ∧
        (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 w t) ^ 2 ≤ E) ∧
        ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧ TendsToPath e univ
          (fun n t => gaugeField he u (g n) (z (φ (χ n)) (τ i (χ n) + t))) w
  obtain ⟨χ, hχ, h⟩ : ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ i, P i χ := by
    refine FarTopology.InstantonClosed.exists_subseq_forall (fun i χ χ' ψ h hψ hχ' => ?_)
      fun i χ hχ => ?_
    · refine h.imp (fun ⟨S, hS⟩ => ⟨S, ?_⟩) fun ⟨hS, w, hw, hwE, g, hg, hlim⟩ =>
        ⟨fun S => ?_, w, hw, hwE, fun n => g (ψ n), fun n => hg _, fun a ha b hb k => ?_⟩
      · filter_upwards [hψ.eventually hS, hχ'] with n hn hn'
        rwa [hn']
      · filter_upwards [hψ.eventually (hS S), hχ'] with n hn hn'
        rwa [hn']
      · refine ((hlim a ha b hb k).comp hψ).congr' ?_
        filter_upwards [hχ'] with n hn
        simp only [Function.comp_apply, hn]
    · by_cases H : ∃ S, ∃ᶠ n in atTop, ¬ Icc (τ i (χ n) - S) (τ i (χ n) + S) ⊆ I (φ (χ n))
      · obtain ⟨S, hS⟩ := H
        obtain ⟨ψ, hψ, h⟩ := extraction_of_frequently_atTop hS
        exact ⟨ψ, hψ, .inl ⟨S, .of_forall h⟩⟩
      · simp only [not_exists, not_frequently, not_not] at H
        obtain ⟨ψ, hψ, g, hg, w, hw, hwE, hlim⟩ := hp.exists_isFlowOn_univ hu hu0 hq hpq
          (hφ.comp hχ).tendsto_atTop (E := E) (fun n => hz' (φ (χ n))) (τ := fun n => τ i (χ n))
          fun S hS => by
            filter_upwards [H S] with n hn
            have h1 : τ i (χ n) - S ≤ τ i (χ n) + S := le_add_of_le_of_nonneg (sub_le_self _ hS) hS
            exact ⟨(hz _).mono hn, hE _ _ (hn ⟨le_rfl, h1⟩) _ (hn ⟨h1, le_rfl⟩) h1⟩
        exact ⟨ψ, hψ, .inr ⟨fun S => hψ.tendsto_atTop.eventually (H S), w, hw, hwE, g, hg, hlim⟩⟩
  classical
  let A : Finset (Fin N) := {i | ∀ S, ∀ᶠ n in atTop,
    Icc (τ i (χ n) - S) (τ i (χ n) + S) ⊆ I (φ (χ n))}
  let ι := A.orderEmbOfFin rfl
  have hι (j : Fin A.card) (S : ℝ) : ∀ᶠ n in atTop,
      Icc (τ (ι j) (χ n) - S) (τ (ι j) (χ n) + S) ⊆ I (φ (χ n)) :=
    (Finset.mem_filter.1 (A.orderEmbOfFin_mem rfl j)).2 S
  have hιw (j : Fin A.card) := (h (ι j)).resolve_left fun ⟨S, hS⟩ =>
    let ⟨n, hn, hn'⟩ := (hS.and (hι j S)).exists
    hn hn'
  choose _ w hw hwE g hg hlim using hιw
  have hA (i : Fin N) (hi : i ∉ A) : ∃ S, ∀ᶠ n in atTop,
      ¬ Icc (τ i (χ n) - S) (τ i (χ n) + S) ⊆ I (φ (χ n)) :=
    (h i).resolve_right fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h.1⟩)
  choose! L hL using hA
  refine ⟨φ ∘ χ, hφ.comp hχ, A.card, fun j n => τ (ι j) (χ n), w, ⟨hw, fun j => ?_,
    fun i j hij => (hτ' _ _ (ι.strictMono hij)).comp hχ.tendsto_atTop, hι,
    fun j => ⟨g j, hg j, hlim j⟩, ?_⟩, hwE⟩
  · -- there is energy near the time
    by_contra! hwj
    refine hη.not_ge (le_of_le_of_eq (ge_of_tendsto ((hlim j).tendsto_energy_of_gaugeField he hu hu0
      (hg j) (fun n => hz' (φ (χ n))) (hw j).1 (mem_univ (-(|R| + 3))) (mem_univ (|R| + 3))
        (by linarith [abs_nonneg R])) ?_) ?_)
    · filter_upwards [hχ.tendsto_atTop.eventually (hloud (ι j))] with n ⟨s, hs, h1⟩
      have h2 := abs_lt.1 (hs.trans_le (le_abs_self R))
      refine h1.le.trans (intervalIntegral.integral_mono_interval ?_ ?_ ?_
        (.of_forall fun _ => sq_nonneg _) ((hc _).intervalIntegrable _ _)) <;> linarith
    · have h1 (t : ℝ) : timeDeriv 1 (w j) t = 0 := by
        rw [show w j = fun _ => w j 0 from funext hwj]
        ext1 <;> simp [timeDeriv, Pi.zero_def]
      simp [h1, fieldNorm_zero_sq]
  · refine ⟨|R| + 3 + ∑ i, |L i|, ?_⟩
    have h1 : ∀ᶠ n in atTop, ∀ i ∉ A,
        ¬ Icc (τ i (χ n) - L i) (τ i (χ n) + L i) ⊆ I (φ (χ n)) :=
      eventually_all.2 fun i => by
        by_cases hi : i ∈ A
        · exact .of_forall fun n h => absurd hi h
        · exact (hL i hi).mono fun n hn _ => hn
    filter_upwards [h1, (hφ.comp hχ).tendsto_atTop.eventually hnear] with n h2 h3 s hs hs'
    have hR0 := abs_nonneg R
    have hL0 : 0 ≤ ∑ i, |L i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine h3 (z (φ (χ n))) s ((hz _).mono ((Icc_subset_Icc ?_ ?_).trans hs))
      ((intervalIntegral.integral_mono_interval ?_ ?_ ?_ (.of_forall fun _ => sq_nonneg _)
        ((hc _).intervalIntegrable _ _)).trans (hR (χ n) s ((Icc_subset_Icc ?_ ?_).trans hs)
          fun i => ?_)) <;> try linarith
    by_contra! h7
    have h8 := h7.trans_le (le_abs_self R)
    by_cases hi : i ∈ A
    · obtain ⟨j, rfl⟩ : i ∈ range ι := by
        rw [Finset.range_orderEmbOfFin]
        exact hi
      linarith [hs' j]
    · have h9 := Finset.single_le_sum (f := fun i => |L i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
      have h10 := abs_lt.1 h8
      refine h2 i hi ((Icc_subset_Icc ?_ ?_).trans hs) <;> linarith [le_abs_self (L i)]

end FurtherProofs.MonopoleKnot
