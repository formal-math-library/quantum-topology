/-
The discs of a stack are ordered by their sides.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.LayerTangle

/-!
# The order of the discs of a stack

With a flattening of each disc chosen, a point above a disc is strictly above all lower ones.
A height of a layer increases across either of its discs in each direction in which the flat
height of the disc does.

## Main results

* `FloerLinks.GrigsbyNi.IsLayerStack.lt_flatHeight_of_lt`: the order.
* `FloerLinks.GrigsbyNi.IsLayerStack.eq_of_flatHeight_eq`: a point lies on at most one disc.
* `FloerLinks.GrigsbyNi.IsFlattening.exists_support`: where the flat height is the height.
* `FloerLinks.GrigsbyNi.IsFlattening.fderiv_pos_of_side`: increase across a disc.
-/

open Set Metric Topology Filter Function
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

namespace IsFlattening

variable {h : ℝ} {D : ℂ → ℂ × ℝ} {G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- Near the side and far up and down the flat height is the height, with its differential. -/
theorem exists_support (hG : IsFlattening h D G) :
    ∃ ρ < (1 : ℝ), ∃ M : ℝ, ∀ p : ℂ × ℝ, ρ < ‖p.1‖ ∨ M < |p.2| →
      flatHeight G p = p.2 ∧ fderiv ℝ (flatHeight G) p = ContinuousLinearMap.snd ℝ ℂ ℝ := by
  obtain ⟨K, hK, hKU, hfix⟩ := hG.support
  obtain ⟨ρ, hρ, M, hb⟩ : ∃ ρ < (1 : ℝ), ∃ M : ℝ, ∀ p ∈ K, ‖p.1‖ ≤ ρ ∧ |p.2| ≤ M := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, one_pos, 0, fun p hp => hp.elim⟩
    obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn hne (continuous_norm.comp continuous_fst).continuousOn
    obtain ⟨r, -, hmax'⟩ := hK.exists_isMaxOn hne (continuous_abs.comp continuous_snd).continuousOn
    exact ⟨‖q.1‖, mem_ball_zero_iff.1 (hKU hq).1, |r.2|, fun p hp => ⟨hmax hp, hmax' hp⟩⟩
  refine ⟨ρ, hρ, M, fun p hp => ?_⟩
  have hev : flatHeight G =ᶠ[𝓝 p] Prod.snd := by
    filter_upwards [((isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).union
      (isOpen_lt continuous_const (continuous_abs.comp continuous_snd))).mem_nhds hp] with q hq
    have hqK : q ∉ K := fun hK' => hq.elim (fun h1 => (hb q hK').1.not_gt h1)
      fun h1 => (hb q hK').2.not_gt h1
    show (G.symm q).2 = q.2
    conv_lhs => rw [← hfix q hqK, G.symm_apply_apply]
  exact ⟨hev.self_of_nhds, by rw [hev.fderiv_eq, fderiv_snd]⟩

/-- **Increase across a disc**: a submersive function that takes a value `c` on the disc and
values on one side of it just on that side increases in the directions in which the flat height
does. -/
theorem fderiv_pos_of_side (hG : IsFlattening h D G) (hD : IsLevelDisc h D) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) {F : ℂ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hsub : ∃ v, 0 < fderiv ℝ F (D z) v) {c : ℝ} (hc : ∀ w ∈ ball (0 : ℂ) 1, F (D w) = c)
    (hside : (∀ᶠ q in 𝓝 (D z), h < flatHeight G q → c ≤ F q) ∨
      ∀ᶠ q in 𝓝 (D z), flatHeight G q < h → F q ≤ c)
    {v : ℂ × ℝ} (hv : 0 < fderiv ℝ (flatHeight G) (D z) v) : 0 < fderiv ℝ F (D z) v := by
  have htan : ∀ w, fderiv ℝ F (D z) (fderiv ℝ D z w) = 0 := fun w => by
    have h1 : HasFDerivAt (fun w => F (D w)) ((fderiv ℝ F (D z)).comp (fderiv ℝ D z)) z :=
      (hF.differentiable (by simp) _).hasFDerivAt.comp z
        (hD.contDiff.differentiable (by simp) z).hasFDerivAt
    exact DFunLike.congr_fun (h1.unique ((hasFDerivAt_const c z).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hc))) w
  -- the differential is a nonzero multiple of that of the flat height
  have hne : fderiv ℝ F (D z) v ≠ 0 := fun e => by
    obtain ⟨w, hw⟩ := hsub
    set L := fderiv ℝ (flatHeight G) (D z)
    have hk : L (w - (L w / L v) • v) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv.ne', sub_self]
    obtain ⟨u, hu⟩ := (hG.fderiv_flatHeight hD hz _).1 hk
    have := htan u
    rw [hu, map_sub, map_smul, e, smul_zero, sub_zero] at this
    exact hw.ne' this
  have hlev : flatHeight G (D z) = h :=
    (hG.flatHeight_eq_iff (hD.mapsTo z hz).le).2 ⟨z, ball_subset_closedBall hz, rfl⟩
  have hline : HasDerivAt (fun t : ℝ => D z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (D z)
  have hd : ∀ f : ℂ × ℝ → ℝ, ContDiff ℝ ∞ f →
      HasDerivAt (fun t : ℝ => f (D z + t • v)) (fderiv ℝ f (D z) v) 0 := fun f hf => by
    have hf' := (hf.differentiable (by simp) (D z + (0 : ℝ) • v)).hasFDerivAt
    have := hf'.comp_hasDerivAt (0 : ℝ) hline
    simpa [Function.comp_def] using this
  have ht : Tendsto (fun t : ℝ => D z + t • v) (𝓝 0) (𝓝 (D z)) :=
    (by fun_prop : Continuous fun t : ℝ => D z + t • v).tendsto' 0 _ (by simp)
  have hpos := (hasDerivAt_iff_tendsto_slope.1 (hd _ (contDiff_flatHeight G))).eventually
    (eventually_gt_nhds hv)
  refine lt_of_le_of_ne ?_ hne.symm
  rcases hside with hside | hside
  · refine deriv_nonneg_of_le (hd F hF) (show F (D z + (0 : ℝ) • v) = c by simp [hc z hz]) ?_
    filter_upwards [(ht.eventually hside).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      hpos.filter_mono (nhdsWithin_mono 0 (s := Ioi 0) fun t (h0 : (0 : ℝ) < t) => ne_of_gt h0)]
      with t ht1 (ht0 : 0 < t) ht2
    rw [slope_def_field] at ht2
    simp only [zero_smul, add_zero, hlev, sub_zero] at ht2
    rw [lt_div_iff₀ ht0] at ht2
    exact ht1 (by linarith)
  · refine deriv_nonneg_of_ge (hd F hF) (show F (D z + (0 : ℝ) • v) = c by simp [hc z hz]) ?_
    filter_upwards [(ht.eventually hside).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      hpos.filter_mono (nhdsWithin_mono 0 (s := Iio 0) fun t (h0 : t < (0 : ℝ)) => ne_of_lt h0)]
      with t ht1 (ht0 : t < 0) ht2
    rw [slope_def_field] at ht2
    simp only [zero_smul, add_zero, hlev, sub_zero] at ht2
    rw [lt_div_iff_of_neg ht0] at ht2
    exact ht1 (by linarith)

end IsFlattening

namespace IsLayerStack

variable {ι : Type*} {γ : ι → ℝ → ℂ × ℝ} {τ : ℕ → ℝ} {D : ℕ → ℂ → ℂ × ℝ} {N : ℕ}
  (h : IsLayerStack γ τ D N) {G : ℕ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
  (hG : ∀ j ≤ N, IsFlattening (τ j) (D j) (G j))

include h hG in
/-- **The order**: a point above a disc is strictly above all lower ones. -/
theorem lt_flatHeight_of_lt {i j : ℕ} (hij : i < j) (hj : j ≤ N) {p : ℂ × ℝ}
    (hp : τ j ≤ flatHeight (G j) p) : τ i < flatHeight (G i) p := by
  induction j generalizing p with
  | zero => omega
  | succ k ih =>
    obtain ⟨L, hL₀, hL₁⟩ := exists_layer_flattening (h.lt k (by omega)) (h.disc k (by omega))
      (h.disc (k + 1) hj) (h.disjoint k (k + 1) (Nat.lt_succ_self k) hj)
    have h1 : τ (k + 1) ≤ flatHeight L p := ((hG (k + 1) hj).le_flatHeight_iff hL₁ p).1 hp
    have h2 : τ k < flatHeight (G k) p :=
      ((hG k (by omega)).lt_flatHeight_iff hL₀ p).2 ((h.lt k (by omega)).trans_le h1)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hlt | rfl
    · exact ih hlt (by omega) h2.le
    · exact h2

include h hG in
/-- A point below a disc is strictly below all higher ones. -/
theorem flatHeight_lt_of_lt {i j : ℕ} (hij : i < j) (hj : j ≤ N) {p : ℂ × ℝ}
    (hp : flatHeight (G i) p ≤ τ i) : flatHeight (G j) p < τ j :=
  not_le.1 fun hle => hp.not_gt (h.lt_flatHeight_of_lt hG hij hj hle)

include h hG in
/-- A point lies on at most one disc. -/
theorem eq_of_flatHeight_eq {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) {p : ℂ × ℝ}
    (hpi : flatHeight (G i) p = τ i) (hpj : flatHeight (G j) p = τ j) : i = j := by
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd hpi (h.lt_flatHeight_of_lt hG h1 hj hpj.ge).ne'
  · exact h1
  · exact absurd hpj (h.lt_flatHeight_of_lt hG h1 hi hpi.ge).ne'

include h hG in
/-- A point of a layer is above the discs below and below those above. -/
theorem layer_unique {i j : ℕ} (hij : i < j) (hj : j < N) {p : ℂ × ℝ}
    (hpi : flatHeight (G (i + 1)) p ≤ τ (i + 1)) (hpj : τ j ≤ flatHeight (G j) p) :
    j = i + 1 ∧ flatHeight (G j) p = τ j := by
  rcases (Nat.succ_le_of_lt hij).lt_or_eq with h1 | h1
  · exact absurd hpi (h.lt_flatHeight_of_lt hG h1 hj.le hpj).not_ge
  · exact ⟨h1.symm, le_antisymm (h1 ▸ hpi) hpj⟩

end IsLayerStack

end GrigsbyNi

end FloerLinks
