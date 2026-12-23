/-
Monopole trajectories that leave a nondegenerate pair, or stay near it.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.FollowsTrajectories
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.NearPairs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FlowLines

/-!
# Trajectories that leave a nondegenerate pair

For perturbations that converge, let trajectories on a ray begin near a nondegenerate stationary
pair.  If they do not stay near it at all early times, then a trajectory of the limit perturbation
leaves the pair.  If they do, then they are near their limit during each interval of bounded length,
up to gauge transformations that do not depend on the time.  The same is true for trajectories that
end near the pair.  The other stationary pairs may be degenerate.

## Main results

* `FurtherProofs.MonopoleKnot.IsMorseAt.forall_isNearPair_or_exists_isFlowOn`: trajectories leave
  the pair or stay near it.
* `FurtherProofs.MonopoleKnot.IsMorseAt.exists_tendsToField_of_forall_isNearPair`: limits of
  trajectories that stay near it.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The times near one end of the line. -/
private theorem times_of_end {σ : ℝ} {l : Filter ℝ}
    (hσ : σ = -1 ∧ l = atBot ∨ σ = 1 ∧ l = atTop) : σ * σ = 1 ∧ (∀ t, |σ * t| = |t|) ∧
      ∀ P : ℝ → Prop, (∀ᶠ t in l, P t) ↔ ∃ T, ∀ t, T ≤ σ * t → P t := by
  rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨by norm_num, fun t => by simp, fun P => ?_⟩
    rw [eventually_atBot]
    exact ⟨fun ⟨a, h⟩ => ⟨-a, fun t ht => h t (by linarith)⟩,
      fun ⟨a, h⟩ => ⟨-a, fun t ht => h t (by linarith)⟩⟩
  · exact ⟨by norm_num, fun t => by simp, fun P => by simp [eventually_atTop]⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {p : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hp : IsTameFamily he u ⊤ fun n _ => p n) {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hq : IsTame he u q)
  (hpq : ∀ x, IsSmoothField x → Tendsto (fun n => fieldNorm e 0 (p n x - q x)) atTop (𝓝 0))
  {x : MonopoleFloer.Field Y} (hx : IsMorseAt he u q x) {σ : ℝ} {l : Filter ℝ}
  (hσ : σ = -1 ∧ l = atBot ∨ σ = 1 ∧ l = atTop) {S E : ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y}
  (hz : ∀ n, IsFlowOn he u (fun _ => p n) {t | S ≤ σ * t} (z n))
  (hE : ∀ᶠ n in atTop, ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E)
include hu hu0 hp hq hpq hx hσ hz hE

/-- **Trajectories that begin near a nondegenerate pair** stay near it at all early times, or a
trajectory of the limit perturbation leaves it. With `σ = 1` the times run backwards. -/
theorem IsMorseAt.forall_isNearPair_or_exists_isFlowOn 
    (hzx : ∀ k r, 0 < r → ∀ᶠ n in atTop, ∀ᶠ t in l, IsNearPair he u k r (z n t) x) :
    (∀ k r, 0 < r → ∃ T, ∀ᶠ n in atTop, ∀ t, T ≤ σ * t → IsNearPair he u k r (z n t) x) ∨
    ∃ (φ : ℕ → ℕ) (τ : ℕ → ℝ) (g : ℕ → Y → ℂ) (v : ℝ → MonopoleFloer.Field Y), StrictMono φ ∧
      Tendsto τ atTop l ∧ (∀ n, g n ∈ gaugeGroup Y) ∧ IsFlowOn he u (fun _ => q) univ v ∧
      (∃ t, v t ≠ v 0) ∧ TendsToField e l v x ∧
      TendsToPath e univ (fun n t => gaugeField he u (g n) (z (φ n) (τ n + t))) v := by
  obtain ⟨hσσ, hσ1, hl⟩ := times_of_end hσ
  have hl' : l = atBot ∨ l = atTop := hσ.imp And.right And.right
  refine or_iff_not_imp_left.2 fun H => ?_
  push Not at H
  obtain ⟨k, r, hr, H⟩ := H
  obtain ⟨ρ₀, hρ₀, h0, hM⟩ := exists_isMorse_nearPairs hu hu0 hq (x := fun _ : Unit => x)
    fun _ => hx
  set s := min r (ρ₀ / 2)
  have hs : 0 < s := lt_min hr (half_pos hρ₀)
  have hs' : s < ρ₀ := (min_le_right _ _).trans_lt (half_lt_self hρ₀)
  -- the times after which the trajectories are not near the pair
  have h1 (j : ℕ) : ∃ᶠ n in atTop, ∃ b : ℝ, j + S - 1 ≤ b ∧ ¬ IsNearPair he u k s (z n (σ * b)) x ∧
      ∀ c, b + 1 / (j + 1 : ℝ) < c → IsNearPair he u k s (z n (σ * c)) x := by
    refine ((H (j + S)).and_eventually (hzx k s hs)).mono fun n ⟨⟨t, ht, ht'⟩, h1⟩ => ?_
    obtain ⟨T, hT⟩ := (hl _).1 h1
    let B : Set ℝ := {c | ¬ IsNearPair he u k s (z n (σ * c)) x}
    have hB : BddAbove B := ⟨T, fun c hc => by
      by_contra! h
      exact hc (hT _ (by rw [← mul_assoc, hσσ, one_mul]; exact h.le))⟩
    have htB : σ * t ∈ B := by
      show ¬ IsNearPair he u k s (z n (σ * (σ * t))) x
      rw [← mul_assoc, hσσ, one_mul]
      exact fun h => ht' (h.mono le_rfl (min_le_left _ _))
    have hj : (0 : ℝ) < 1 / (j + 1 : ℝ) := Nat.one_div_pos_of_nat
    have hj1 : 1 / (j + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    obtain ⟨b, hb, hb'⟩ := exists_lt_of_lt_csSup ⟨_, htB⟩ (sub_lt_self (sSup B) hj)
    refine ⟨b, by linarith [le_csSup hB htB], hb, fun c hc => ?_⟩
    by_contra h
    linarith [le_csSup hB (show c ∈ B from h)]
  obtain ⟨φ, hφ, h2⟩ := extraction_forall_of_frequently h1
  choose b hb hb' hb'' using h2
  have hzs (n : ℕ) := isSmoothField_slice (hz n).1
  have hbt : Tendsto b atTop atTop := by
    refine tendsto_atTop_mono hb ?_
    exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop)
  obtain ⟨ψ, hψ, g, hg, v, hv, hvE, hlim⟩ := hp.exists_isFlowOn_univ hu hu0 hq hpq
    hφ.tendsto_atTop (E := E) (fun n => (hz (φ n)).1) (τ := fun n => σ * b n) fun R hR => by
      filter_upwards [hbt.eventually_ge_atTop (S + R), hφ.tendsto_atTop.eventually hE] with n hn hn'
      refine ⟨(hz _).mono fun t ht => ?_, hn' _ _ (by linarith)⟩
      have h3 : |σ * (t - σ * b n)| ≤ R := by
        rw [hσ1, abs_le]
        constructor <;> linarith [ht.1, ht.2]
      rw [mul_sub, ← mul_assoc, hσσ, one_mul] at h3
      show S ≤ σ * t
      linarith [(abs_le.1 h3).1]
  -- the limit begins near the pair
  have h3 : ∀ᶠ t in l, v t ∈ nearPairs he u (fun _ : Unit => x) s := by
    refine (hl _).2 ⟨1, fun t ht ρ hρ => ⟨(), ?_⟩⟩
    obtain ⟨n, h4, h5⟩ := ((hlim.eventually_isNearPair hu hu0 hg (fun n => (hz _).1) hv.1 0
      (sub_pos.2 hρ) t).and (hψ.tendsto_atTop.eventually (eventually_ge_atTop 1))).exists
    have h6 := hb'' (ψ n) (b (ψ n) + σ * t) (by
      have : 1 / ((ψ n : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith [(Nat.one_le_cast (α := ℝ)).2 h5]
      linarith)
    rw [mul_add, ← mul_assoc σ σ, hσσ, one_mul] at h6
    exact (h4.trans hu hu0 (h6.mono (Nat.zero_le k) le_rfl) (hzs _ _) (isSmoothField_slice hv.1 t)
      hx.smooth).mono le_rfl (by linarith)
  obtain ⟨-, g₁, hg₁, h4⟩ := exists_tendsToField_of_mem_nearPairs hu hu0 hq h0 hs' (hM s hs') hv
    hvE hl' univ_mem h3
  have hn := contMDiff_direction he u hu hu0
  have hg₁' := inv_mem_gaugeGroup hg₁
  have hG {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) {g : Y → ℂ}
      (hg : g ∈ gaugeGroup Y) : IsSmoothFamily fun t => gaugeField he u g (z t) :=
    isSmoothFamily_gaugeField he hu hu0 hz (G := fun _ => g) (hg.1.comp contMDiff_snd) fun _ => hg.2
  have hzb (n : ℕ) : IsSmoothFamily fun t => z (φ n) (σ * b n + t) := by
    simpa only [add_comm] using isSmoothFamily_shift (hz (φ n)).1 (σ * b n)
  have h5 := tendsToPath_gaugeField he hu hu0 (fun _ => hg₁') hg₁'
    (fun _ => isSupClose_refl _ _) (fun n => hG (hzb (ψ n)) (hg n)) hv.1 hlim
  simp only [gaugeField_gaugeField hu0 hg₁' (hg _)] at h5
  have h6 := h4.gaugeField hn hg₁' (isSmoothField_slice hv.1)
    (isSmoothField_gaugeField hn hg₁ hx.smooth)
  rw [gaugeField_inv_gaugeField hu0 hg₁] at h6
  have hgn (n : ℕ) := mul_mem_gaugeGroup (hg n) hg₁'
  refine ⟨φ ∘ ψ, fun n => σ * b (ψ n), _, _, hφ.comp hψ, ?_, hgn,
    hv.gaugeField hu hu0 hg₁' fun _ _ x hx => apply_gaugeField_of_isTame hq hu0 hn hg₁' hx, ?_, h6,
    h5⟩
  · have h7 : Tendsto (fun n => b (ψ n)) atTop atTop := hbt.comp hψ.tendsto_atTop
    rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa using h7
  · -- it moves
    by_contra! h7
    have : l.NeBot := by rcases hl' with rfl | rfl <;> infer_instance
    simp only [h7] at h6
    have h8 : gaugeField he u (fun y => (g₁ y)⁻¹) (v 0) = x :=
      eq_of_fieldNorm_sub_le_zero he (isSmoothField_slice (hG hv.1 hg₁') 0) hx.smooth (k := 0)
        (ge_of_tendsto' ((tendsToField_iff he (fun _ => isSmoothField_slice (hG hv.1 hg₁') 0)
          hx.smooth).1 h6 0) fun _ => le_rfl)
    obtain ⟨n, h9⟩ := ((h5.tendsto_fieldNorm_gaugeField he hu hu0 hgn (fun n => (hz _).1)
      (hG hv.1 hg₁') (mem_univ 0) (mem_univ (0 + 1)) le_rfl ⟨le_rfl, by linarith⟩
        k).eventually_le_const hs).exists
    refine hb' (ψ n) ⟨_, hgn n, ?_⟩
    rwa [h8, add_zero] at h9

/-- **Trajectories that stay near a nondegenerate pair** are near their limit during each interval
of length three, up to gauge transformations that do not depend on the time, and the limit tends to
the pair. With `σ = 1` the times run backwards. -/
theorem IsMorseAt.exists_tendsToField_of_forall_isNearPair 
    (hzx : ∀ r > 0, ∃ T, ∀ᶠ n in atTop, ∀ t, T ≤ σ * t → IsNearPair he u 0 r (z n t) x)
    {g : ℕ → Y → ℂ} (hg : ∀ n, g n ∈ gaugeGroup Y) {w : ℝ → MonopoleFloer.Field Y}
    (hw : IsFlowOn he u (fun _ => q) {t | S ≤ σ * t} w)
    (hwE : ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 w t) ^ 2 ≤ E)
    (hlim : TendsToPath e univ (fun n t => gaugeField he u (g n) (z n t)) w) :
    (∃ h ∈ gaugeGroup Y, TendsToField e l w (gaugeField he u h x)) ∧
      ∀ k r, 0 < r → ∃ T, ∀ᶠ n in atTop, ∀ t, T ≤ σ * t → ∃ h ∈ gaugeGroup Y,
        ∀ s ∈ Icc (t - 1) (t + 2), fieldNorm e k (gaugeField he u h (z n s) - w s) ≤ r := by
  obtain ⟨-, hσ1, hl⟩ := times_of_end hσ
  have hn := contMDiff_direction he u hu hu0
  have hzs (n : ℕ) := isSmoothField_slice (hz n).1
  have hws := isSmoothField_slice hw.1
  obtain ⟨ρ₀, hρ₀, h0, hM⟩ := exists_isMorse_nearPairs hu hu0 hq (x := fun _ : Unit => x)
    fun _ => hx
  -- the limit of the whole sequence
  have h1 : ∀ᶠ t in l, w t ∈ nearPairs he u (fun _ : Unit => x) (ρ₀ / 2) := by
    obtain ⟨T, hT⟩ := hzx _ (half_pos hρ₀)
    refine (hl _).2 ⟨T, fun t ht ρ hρ => ⟨(), ?_⟩⟩
    have h2 : TendsToPath e univ (fun n t => gaugeField he u (g n) (z n ((0 : ℕ → ℝ) n + t)))
        w := by
      simpa only [Pi.zero_apply, zero_add] using hlim
    obtain ⟨n, h3, h4⟩ := ((h2.eventually_isNearPair hu hu0 hg (fun n => (hz n).1) hw.1 0
      (sub_pos.2 hρ) t).and hT).exists
    simp only [Pi.zero_apply, zero_add] at h3
    exact (h3.trans hu hu0 (h4 t ht) (hzs _ _) (hws t) hx.smooth).mono le_rfl (by linarith)
  obtain ⟨-, h, hh, h2⟩ := exists_tendsToField_of_mem_nearPairs hu hu0 hq h0 (half_lt_self hρ₀)
    (hM _ (half_lt_self hρ₀)) hw hwE (hσ.imp And.right And.right) ((hl _).2 ⟨S, fun _ => id⟩) h1
  refine ⟨⟨h, hh, h2⟩, fun k r hr => ?_⟩
  by_contra! H
  obtain ⟨φ, hφ, h3⟩ := extraction_forall_of_frequently fun j : ℕ => H j
  choose τ hτ h3 using h3
  have hτl : Tendsto (fun n => σ * τ n) atTop atTop :=
    tendsto_atTop_mono hτ tendsto_natCast_atTop_atTop
  obtain ⟨ψ, hψ, g', hg', v, hv, hvE, hlim'⟩ := hp.exists_isFlowOn_univ hu hu0 hq hpq
    hφ.tendsto_atTop (E := E) (fun n => (hz (φ n)).1) (τ := τ) fun R hR => by
      filter_upwards [hτl.eventually_ge_atTop (S + R), hφ.tendsto_atTop.eventually hE] with n hn hn'
      refine ⟨(hz _).mono fun t ht => ?_, hn' _ _ (by linarith)⟩
      have h4 : |σ * (t - τ n)| ≤ R := by
        rw [hσ1, abs_le]
        constructor <;> linarith [ht.1, ht.2]
      rw [mul_sub] at h4
      show S ≤ σ * t
      linarith [(abs_le.1 h4).1]
  -- the limits of the translates do not move
  have hvs := isSmoothField_slice hv.1
  have h4 (t : ℝ) : ∃ g ∈ gaugeGroup Y, gaugeField he u g (v t) = x := by
    refine exists_gaugeField_eq_of_forall_isNearPair hu hu0 (hvs t) hx.smooth fun ρ hρ => ?_
    obtain ⟨T, hT⟩ := hzx _ (half_pos hρ)
    obtain ⟨n, h5, h6, h7⟩ := ((hlim'.eventually_isNearPair hu hu0 hg' (fun n => (hz _).1) hv.1 0
      (half_pos hρ) t).and (((hφ.comp hψ).tendsto_atTop.eventually hT).and
        ((hτl.comp hψ.tendsto_atTop).eventually_ge_atTop (T - σ * t)))).exists
    have h8 := h6 (τ (ψ n) + t) (by rw [mul_add]; linarith [show _ ≤ σ * τ (ψ n) from h7])
    exact (h5.trans hu hu0 h8 (hzs _ _) (hvs t) hx.smooth).mono le_rfl (add_halves ρ).le
  have h5 (t : ℝ) : timeDeriv 1 v t = 0 := by
    obtain ⟨g, hg, h5⟩ := h4 t
    have h6 := hx.toIsStationary.gaugeField hq hu0 hn (inv_mem_gaugeGroup hg)
    rw [← h5, gaugeField_inv_gaugeField hu0 hg] at h6
    rw [hv.2 t trivial, h6.gradient_eq_zero, neg_zero]
  have h6 (t : ℝ) : v t = v 0 := by
    have h6 (a b : ℝ) : ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 v t) ^ 2 ≤ 0 := by
      simp [h5, fieldNorm_zero_sq]
    refine eq_of_fieldNorm_sub_le_zero he (hvs t) (hvs 0) (k := 0) ((fieldNorm_sub_le_sqrt he hv.1
      (h6 (-|t|) |t|) (s := 0) (t := t) ⟨by simp, abs_nonneg t⟩ ⟨neg_abs_le t, le_abs_self t⟩).trans
        (by simp))
  -- so the sequence is near its limit there
  obtain ⟨g₁, hg₁, h7⟩ := h4 0
  have hk := mul_mem_gaugeGroup hg₁ hh
  have hG {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) {g : Y → ℂ}
      (hg : g ∈ gaugeGroup Y) : IsSmoothFamily fun t => gaugeField he u g (z t) :=
    isSmoothFamily_gaugeField he hu hu0 hz (G := fun _ => g) (hg.1.comp contMDiff_snd) fun _ => hg.2
  have hzτ (n : ℕ) : IsSmoothFamily fun t => gaugeField he u (g' n) (z (φ (ψ n)) (τ (ψ n) + t)) :=
    hG (by simpa only [add_comm] using isSmoothFamily_shift (hz (φ (ψ n))).1 (τ (ψ n))) (hg' n)
  obtain ⟨T, hT⟩ := (hl _).1 (((tendsToField_iff he hws (isSmoothField_gaugeField hn hh
    hx.smooth)).1 h2 k).eventually_le_const (half_pos hr))
  obtain ⟨n, h8, h9⟩ := (((tendsToPath_gaugeField he hu hu0 (fun _ => hk) hk
    (fun _ => isSupClose_refl _ _) hzτ hv.1 hlim').eventually_fieldNorm_le he
      (fun n => hG (hzτ n) hk) (hG hv.1 hk) (mem_univ (-1)) (mem_univ 2) (by norm_num) k
        (half_pos hr)).and ((hτl.comp hψ.tendsto_atTop).eventually_ge_atTop (T + 2))).exists
  obtain ⟨s, hs, h10⟩ := h3 (ψ n) _ (mul_mem_gaugeGroup (hg' n) hk)
  have h11 := h8 (s - τ (ψ n)) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h12 := hT s (by
    have h12 : |σ * (s - τ (ψ n))| ≤ 2 := by
      rw [hσ1, abs_le]
      constructor <;> linarith [hs.1, hs.2]
    rw [mul_sub] at h12
    linarith [(abs_le.1 h12).1, show T + 2 ≤ σ * τ (ψ n) from h9])
  have h13 := gaugeField_gaugeField (he := he) hu0 hh hg₁ (v 0)
  rw [h7] at h13
  rw [h6, ← h13, gaugeField_gaugeField hu0 hk (hg' n), add_sub_cancel] at h11
  have hx' := isSmoothField_gaugeField (he := he) hn hh hx.smooth
  refine h10.not_ge ((fieldNorm_sub_le he (isSmoothField_gaugeField hn
    (mul_mem_gaugeGroup (hg' n) hk) (hzs _ _)) hx' (hws s) k).trans ?_)
  rw [fieldNorm_sub_comm he hx' (hws s)]
  linarith

end FurtherProofs.MonopoleKnot
