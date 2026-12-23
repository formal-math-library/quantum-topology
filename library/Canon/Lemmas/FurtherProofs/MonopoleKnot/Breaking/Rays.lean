/-
Broken limits of monopole trajectories on rays.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Main
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Moves
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Transform

/-!
# Broken limits on rays

Trajectories with bounded energy, on longer and longer rays of times, which converge near the first
time have a subsequence which tends to a broken path.  No gauge transformations are necessary, and
the pieces of the broken path move, except at the ends of the rays.

## Main result

* `FurtherProofs.MonopoleKnot.IsMorse.exists_tendsToBroken_ray`: broken limits on rays.
-/

open scoped Manifold ContDiff Topology
open Set Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Times at which the pieces of a limit on a ray have to be: the first one, and the last one unless
the ray is infinite. -/
private theorem exists_times {r : ℝ} {b : ℕ → EReal} (hb : Tendsto b atTop (𝓝 ⊤)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (M : ℕ) (m : Fin (M + 1) → ℕ → ℝ), (∀ n, m 0 n = r) ∧
      (∀ i n, r ≤ m i n ∧ (m i n : EReal) ≤ b (ψ n)) ∧
      (∀ i j, i ≠ j → Tendsto (fun n => |m i n - m j n|) atTop atTop) ∧
      ((∀ n, b (ψ n) = ⊤) ∨ ∃ i, ∀ n, (m i n : EReal) = b (ψ n)) := by
  by_cases h : ∃ᶠ n in atTop, b n = ⊤
  · obtain ⟨ψ, hψ, h1⟩ := extraction_of_frequently_atTop h
    exact ⟨ψ, hψ, 0, fun _ _ => r, fun _ => rfl, fun _ n => ⟨le_rfl, by simp [h1 n]⟩,
      fun i j hij => absurd (Fin.ext (by omega)) hij, .inl h1⟩
  · have h1 : ∀ᶠ n in atTop, b n ≠ ⊤ ∧ (r : EReal) ≤ b n :=
      (not_frequently.1 h).and (hb.eventually_const_le (EReal.coe_lt_top r))
    obtain ⟨ψ, hψ, h2⟩ := extraction_of_eventually_atTop h1
    have h3 (n : ℕ) : ((b (ψ n)).toReal : EReal) = b (ψ n) :=
      EReal.coe_toReal (h2 n).1 ((EReal.bot_lt_coe r).trans_le (h2 n).2).ne'
    have h4 : Tendsto (fun n => (b (ψ n)).toReal) atTop atTop :=
      EReal.tendsto_coe_nhds_top_iff.1 ((hb.comp hψ.tendsto_atTop).congr fun n => (h3 n).symm)
    have h5 : Tendsto (fun n => |(b (ψ n)).toReal - r|) atTop atTop :=
      tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right _ (-r) h4)
    refine ⟨ψ, hψ, 1, ![fun _ => r, fun n => (b (ψ n)).toReal], fun _ => rfl, fun i n => ?_,
      fun i j hij => ?_, .inr ⟨1, h3⟩⟩
    · refine Fin.cases ⟨le_rfl, (h2 n).2⟩ (fun i => ?_) i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact ⟨EReal.coe_le_coe_iff.1 ((h2 n).2.trans_eq (h3 n).symm), (h3 n).le⟩
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simpa [abs_sub_comm] using h5
      · simpa using h5
      · exact absurd rfl hij

/-- The first of some times which move apart. -/
private theorem first_le {N : ℕ} {τ : Fin N → ℕ → ℝ}
    (hτ : ∀ i j, i < j → Tendsto (fun n => τ j n - τ i n) atTop atTop) {r : ℝ}
    (hr : ∀ i n, r ≤ τ i n) {i₀ : Fin N} (hi₀ : ∀ n, τ i₀ n = r) (i : Fin N) : i₀ ≤ i := by
  by_contra! h
  obtain ⟨n, hn⟩ := ((hτ i i₀ h).eventually_gt_atTop 0).exists
  linarith [hr i n, hi₀ n]

/-- The times of a broken limit on a ray are at its end or far from it. -/
private theorem eq_or_eventually_le {N : ℕ} {τ : Fin N → ℕ → ℝ}
    (hτ : ∀ i j, i < j → Tendsto (fun n => τ j n - τ i n) atTop atTop) {b : ℕ → EReal}
    (hb : ∀ i n, (τ i n : EReal) ≤ b n)
    (hb' : (∀ n, b n = ⊤) ∨ ∃ i, ∀ n, (τ i n : EReal) = b n) (i : Fin N) :
    (∀ n, (τ i n : EReal) = b n) ∨ ∀ s : ℝ, ∀ᶠ n in atTop, ((τ i n + s : ℝ) : EReal) ≤ b n := by
  rcases hb' with h | ⟨j, hj⟩
  · exact .inr fun s => .of_forall fun n => (h n).symm ▸ le_top
  rcases lt_trichotomy i j with h | rfl | h
  · refine .inr fun s => ((hτ i j h).eventually_ge_atTop s).mono fun n hn => ?_
    rw [← hj n, EReal.coe_le_coe_iff]
    linarith
  · exact .inl hj
  · obtain ⟨n, hn⟩ := ((hτ j i h).eventually_gt_atTop 0).exists
    have := hb i n
    rw [← hj n, EReal.coe_le_coe_iff] at this
    linarith

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {Ω : Set (MonopoleFloer.Field Y)}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  [ConnectedSpace Y] (hM : IsMorse he u q Ω) {σ r E : ℝ} (hσ : σ * σ = 1) {b : ℕ → EReal}
  (hb : Tendsto b atTop (𝓝 ⊤)) {z : ℕ → ℝ → MonopoleFloer.Field Y}
  (hz : ∀ n, IsSmoothFamily (z n))
  (hE : ∀ n a c, a ≤ c → (∀ t ∈ Icc a c, r - 3 ≤ σ * t ∧ ((σ * t : ℝ) : EReal) ≤ b n + 3) →
    IsFlowIn he u q Ω (Icc a c) (z n) ∧
      ∫ t in a..c, fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E)
include hu hu0 hq hM hσ hb hz hE

/-- Broken limits on rays, after gauge transformations. -/
private theorem exists_tendsToBroken_gaugeField :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧
      ∃ (N : ℕ) (τ : Fin N → ℕ → ℝ) (w : Fin N → ℝ → MonopoleFloer.Field Y)
        (x : Fin (N + 1) → MonopoleFloer.Field Y),
        (∀ i, IsSmoothFamily (w i)) ∧ (∀ i, IsSmoothField (x i)) ∧ (∃ i, ∀ n, τ i n = r) ∧
        ((∀ n, b (φ n) = ⊤) ∨ ∃ i, ∀ n, (τ i n : EReal) = b (φ n)) ∧
        TendsToBroken e (fun n => {s : ℝ | r ≤ s ∧ (s : EReal) ≤ b (φ n)}) τ
          (fun n s => gaugeField he u (g n) (z (φ n) (σ * s))) w x := by
  obtain ⟨ψ, hψ, M, m, hm0, hm, hm', hmb⟩ := exists_times (r := r) hb
  have hσσ (s : ℝ) : σ * (σ * s) = s := by rw [← mul_assoc, hσ, one_mul]
  have hσ1 : |σ| = 1 := by
    rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> simp
  have hconv (n : ℕ) : {t | r ≤ σ * t ∧ ((σ * t : ℝ) : EReal) ≤ b (ψ n)}.OrdConnected := by
    refine ⟨fun s hs t ht v hv => ?_⟩
    rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
    · simp only [one_mul, mem_ofPred_eq] at hs ht ⊢
      exact ⟨hs.1.trans hv.1, (EReal.coe_le_coe_iff.2 hv.2).trans ht.2⟩
    · simp only [neg_one_mul, mem_ofPred_eq] at hs ht ⊢
      exact ⟨ht.1.trans (neg_le_neg hv.2), (EReal.coe_le_coe_iff.2 (neg_le_neg hv.1)).trans hs.2⟩
  have hclosed (n : ℕ) : IsClosed {t | r ≤ σ * t ∧ ((σ * t : ℝ) : EReal) ≤ b (ψ n)} := by
    have h1 : Continuous fun t => σ * t := by fun_prop
    exact (isClosed_le continuous_const h1).inter
      (isClosed_le (continuous_coe_real_ereal.comp h1) continuous_const)
  have hmem (i : Fin (M + 1)) (n : ℕ) :
      σ * m i n ∈ {t | r ≤ σ * t ∧ ((σ * t : ℝ) : EReal) ≤ b (ψ n)} := by
    simpa only [mem_ofPred_eq, hσσ] using hm i n
  have hb3 {n : ℕ} {s t : ℝ} (h : (s : EReal) ≤ b (ψ n)) (h1 : t ≤ s + 3) :
      (t : EReal) ≤ b (ψ n) + 3 := by
    refine (EReal.coe_le_coe_iff.2 h1).trans ?_
    rw [EReal.coe_add]
    exact add_le_add_left h _
  obtain ⟨φ, hφ, g, hg, N, τ, w, x, hw, hx, hτ, hlim⟩ := hM.exists_tendsToBroken hu hu0 hq hconv
    hclosed (fun n => ⟨_, hmem 0 n⟩) (z := fun n => z (ψ n)) (E := E) (fun n a ha c hc hac => by
      refine hE (ψ n) _ _ (by linarith) fun t ht => ?_
      rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
      · simp only [one_mul, mem_ofPred_eq] at ha hc ⊢
        exact ⟨by linarith [ht.1], hb3 hc.2 ht.2⟩
      · simp only [neg_one_mul, mem_ofPred_eq] at ha hc ⊢
        exact ⟨by linarith [ht.2], hb3 ha.2 (by linarith [ht.1])⟩) hmem fun i j hij => by
    simpa only [← mul_sub, abs_mul, hσ1, one_mul] using hm' i j hij
  have hs (n : ℕ) : IsSmoothFamily fun s => gaugeField he u (g n) (z (ψ (φ n)) s) :=
    isSmoothFamily_gaugeField he hu hu0 (hz _) (G := fun _ => g n) ((hg n).1.comp contMDiff_snd)
      fun _ => (hg n).2
  obtain ⟨τ', w', x', hw', hx', hτ', hlim'⟩ : ∃ (τ' : Fin N → ℕ → ℝ)
      (w' : Fin N → ℝ → MonopoleFloer.Field Y) (x' : Fin (N + 1) → MonopoleFloer.Field Y),
      (∀ i, IsSmoothFamily (w' i)) ∧ (∀ i, IsSmoothField (x' i)) ∧
      (∀ i, ∃ j, ∀ᶠ n in atTop, τ' j n = m i (φ n)) ∧
      TendsToBroken e (fun n => {s : ℝ | r ≤ s ∧ (s : EReal) ≤ b (ψ (φ n))}) τ'
        (fun n s => gaugeField he u (g n) (z (ψ (φ n)) (σ * s))) w' x' := by
    rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
    · exact ⟨τ, w, x, hw, hx, by simpa only [one_mul] using hτ, by simpa only [one_mul] using hlim⟩
    · refine ⟨fun i n => -τ i.rev n, fun i s => w i.rev (-s), fun i => x i.rev,
        fun i => isSmoothFamily_comp (hw _) contDiff_neg, fun i => hx _, fun i => ?_, ?_⟩
      · obtain ⟨j, hj⟩ := hτ i
        exact ⟨j.rev, hj.mono fun n hn => by simp [hn]⟩
      · simpa only [neg_one_mul, mem_ofPred_eq, neg_neg] using hlim.neg he hs hw
  choose j hj using hτ'
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (eventually_all.2 hj)
  refine ⟨fun n => ψ (φ (n + n₀)), hψ.comp (hφ.comp fun _ _ h => Nat.add_lt_add_right h n₀),
    fun n => g (n + n₀), fun n => hg _, N, fun i n => τ' i (n + n₀), w', x', hw', hx',
    ⟨j 0, fun n => (hn₀ _ (Nat.le_add_left ..) 0).trans (hm0 _)⟩, ?_,
    hlim'.comp (tendsto_add_atTop_nat n₀) fun i s h => ?_⟩
  · exact hmb.imp (fun h n => h _) fun ⟨i, hi⟩ =>
      ⟨j i, fun n => (congrArg _ (hn₀ _ (Nat.le_add_left ..) i)).trans (hi _)⟩
  · rwa [← map_add_atTop_eq_nat n₀]

/-- **Broken limits on rays**, without gauge transformations if the paths converge near the first
time. -/
theorem IsMorse.exists_tendsToBroken_ray {y : ℝ → MonopoleFloer.Field Y} (hy : IsSmoothFamily y)
    (hzy : TendsToPath e (Icc r (r + 1)) (fun n s => z n (σ * s)) y) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (m : ℕ) (τ : Fin (m + 1) → ℕ → ℝ)
      (w : Fin (m + 1) → ℝ → MonopoleFloer.Field Y) (x : Fin (m + 2) → MonopoleFloer.Field Y),
      (∀ i, IsSmoothFamily (w i)) ∧ (∀ i, IsSmoothField (x i)) ∧
      TendsToBroken e (fun n => {s : ℝ | r ≤ s ∧ (s : EReal) ≤ b (ψ n)}) τ
        (fun n s => z (ψ n) (σ * s)) w x ∧
      (∀ n, τ 0 n = r) ∧ ∀ i, i ≠ 0 → (∀ n, (τ i n : EReal) = b (ψ n)) ∨
        (∀ s : ℝ, ∀ᶠ n in atTop, ((τ i n + s : ℝ) : EReal) ≤ b (ψ n)) ∧ ∃ s, w i s ≠ w i 0 := by
  obtain ⟨φ, hφ, g, hg, N, τ, w, x, hw, hx, ⟨i₀, hi₀⟩, hτb, h⟩ :=
    exists_tendsToBroken_gaugeField hu hu0 hq hM hσ hb hz hE
  have hfirst := first_le h.tendsto_sub (fun i n => (h.mem i n).1) hi₀
  have hlast := eq_or_eventually_le h.tendsto_sub (fun i n => (h.mem i n).2) hτb
  have hlow {i : Fin N} (hi : i ≠ i₀) (s : ℝ) : ∀ᶠ n in atTop, r ≤ τ i n + s :=
    ((h.tendsto_sub i₀ i ((hfirst i).lt_of_ne' hi)).eventually_ge_atTop (-s)).mono fun n hn => by
      linarith [hi₀ n]
  have hJ (i : Fin N) (s : ℝ)
      (hs : ∃ᶠ n in atTop, τ i n + s ∈ {s : ℝ | r ≤ s ∧ (s : EReal) ≤ b (φ n)}) :
      ∀ᶠ n in atTop, τ i n + s ∈ {s : ℝ | r ≤ s ∧ (s : EReal) ≤ b (φ n)} := by
    obtain ⟨n, hn⟩ := hs.exists
    refine Eventually.and ?_ ?_
    · rcases eq_or_ne i i₀ with rfl | hi
      · exact .of_forall fun m => by linarith [hn.1, hi₀ n, hi₀ m]
      · exact hlow hi s
    · rcases hlast i with h1 | h1
      · have h2 := hn.2
        rw [← h1, EReal.coe_le_coe_iff] at h2
        exact .of_forall fun m => by
          rw [← h1, EReal.coe_le_coe_iff]
          linarith
      · exact h1 s
  have hz' (n : ℕ) : IsSmoothFamily fun s => z n (σ * s) :=
    isSmoothFamily_comp (hz n) (contDiff_const.mul contDiff_id)
  -- the paths converge near the first time
  have h1 : TendsToPath e (Icc 0 1) (fun n s => z (φ n) (σ * (τ i₀ n + s))) fun s => y (s + r) := by
    have h2 := TendsToPath.shift he (z := fun n s => z (φ n) (σ * s)) (J := Icc r (r + 1))
      (fun a ha b hb k => (hzy a ha b hb k).comp hφ.tendsto_atTop) (fun n => hz' _) hy r
    simpa [hi₀, add_comm r] using h2
  obtain ⟨χ, hχ, k, hk, h'⟩ := exists_tendsToBroken_of_gaugeField he hw hx hu hu0 hg
    (fun n => hz' _) h hJ (i := i₀) zero_lt_one (fun s hs => Eventually.and
      (.of_forall fun n => by linarith [hi₀ n, hs.1]) (by
        simp only [hi₀]
        exact (hb.comp hφ.tendsto_atTop).eventually_const_le (EReal.coe_lt_top _)))
    (isSmoothFamily_shift hy r) h1
  -- pieces which do not move
  obtain ⟨m, ι, y', hι, hy', h2, hmove, hrange⟩ := h'.exists_moves he (fun n => hz' _)
    (fun i => isSmoothFamily_gaugeField he hu hu0 (hw i) (G := fun _ => k)
      (hk.1.comp contMDiff_snd) fun _ => hk.2) fun i =>
    isSmoothField_gaugeField (SeibergWitten.contMDiff_direction he u hu hu0) hk (hx i)
  obtain ⟨i, hi⟩ := hrange i₀ ⟨-1, Frequently.of_forall fun n hn => by
    have h3 : r ≤ τ i₀ (χ n) + -1 := hn.1
    linarith [hi₀ (χ n)]⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) (by
    rintro rfl
    exact i.elim0)
  have h0 : ι 0 = i₀ := le_antisymm ((hι.monotone (Fin.zero_le i)).trans_eq hi) (hfirst _)
  refine ⟨φ ∘ χ, hφ.comp hχ, m, _, _, y', fun i => isSmoothFamily_gaugeField he hu hu0 (hw (ι i))
    (G := fun _ => k) (hk.1.comp contMDiff_snd) fun _ => hk.2, hy', h2,
    fun n => (congrFun (congrArg τ h0) _).trans (hi₀ _), fun i hi' => ?_⟩
  refine (hlast (ι i)).imp (fun h3 n => h3 _) fun h3 => ?_
  have h4 (s : ℝ) := hχ.tendsto_atTop.eventually (h3 s)
  exact ⟨h4, hmove i fun s => (hχ.tendsto_atTop.eventually
    (hlow (h0 ▸ hι.injective.ne hi') s)).and (h4 s)⟩

end FurtherProofs.MonopoleKnot
