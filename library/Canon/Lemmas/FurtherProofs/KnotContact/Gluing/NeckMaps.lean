/-
Maps near buildings with long necks.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MarkedDisc

/-!
# Maps near a building

Maps nearer and nearer to a building converge to it, and the lengths of their necks tend to
infinity.  When a map is normalised in another way near each of the discs, the length changes.

## Main results

* `KnotContact.Gluing.tendstoNeck_of_hasNeck`: convergence to a building.
* `KnotContact.Gluing.hasNeckAt_add`: the change of the length.
-/

open Filter Set Topology

noncomputable section

namespace KnotContact.Gluing

variable {ι : Type*} {N : Phase → Phase} {ρ ε ε' : ℝ} {k n : ℕ} {k' n' : ι → ℕ}
  {D : MarkedDisc k n} {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k} {S₀ S₁ : Subgroup ℝˣ}

namespace MarkedDisc

variable {u u' : ℂ → Phase}

/-- Maps near a disc are near for larger bounds. -/
theorem IsNormal.mono (h : D.IsNormal N ρ ε u) (hε : 0 < ε) (hε' : ε ≤ ε') :
    D.IsNormal N ρ ε' u :=
  ⟨fun z hz hz' => (h.1 z (hz.trans (inv_anti₀ hε hε')) (hε'.trans hz')).trans_le hε', h.2⟩

/-- Only the values on the open half plane matter. -/
theorem IsNormal.congr (h : D.IsNormal N ρ ε u) (hD : D.IsSpread) (hε : 0 < ε)
    (hu : EqOn u u' {z | 0 < z.im}) : D.IsNormal N ρ ε u' := by
  obtain ⟨h, v, hv, hv'⟩ := h
  refine ⟨fun z hz hz' => ?_, v, fun j z hz => ⟨(hv j z hz).1, ?_⟩, hv'⟩
  · rw [← hu (hε.trans_le hz')]
    exact h z hz hz'
  · rw [← hu (hD.form_mem j z hz).1]
    exact (hv j z hz).2

/-- Maps nearer and nearer to a disc converge to it. -/
theorem tendstoLocallyUniformlyOn {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝[>] 0)) {u : ℕ → ℂ → Phase}
    (h : ∀ m, D.IsNormal N ρ (ε m) (u m)) :
    TendstoLocallyUniformlyOn u D.map atTop {z | 0 < z.im} := by
  refine Metric.tendstoLocallyUniformlyOn_iff.2 fun r hr x (hx : 0 < x.im) => ?_
  have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < r ∧ δ < x.im ∧ ‖x‖ < δ⁻¹ := by
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hr), nhdsWithin_le_nhds (gt_mem_nhds hx),
      tendsto_inv_nhdsGT_zero.eventually_gt_atTop ‖x‖] with δ h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨δ, ⟨h2, h3, h4⟩, hδ⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨{z | ‖z‖ < δ⁻¹ ∧ δ < z.im}, mem_nhdsWithin_of_mem_nhds
    (((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im)).mem_nhds ⟨h4, h3⟩), ?_⟩
  obtain ⟨hε0, hε1⟩ := tendsto_nhdsWithin_iff.1 hε
  filter_upwards [hε0.eventually_le_const hδ, hε1] with m h5 h6 z hz
  rw [dist_comm, dist_eq_norm]
  exact (((h m).mono h6 h5).1 z hz.1.le hz.2.le).trans h2

end MarkedDisc

/-- Maps near a building are near for larger bounds. -/
theorem HasNeckAt.mono {u : HalfMap} {R a b c : ℝ} {a' b' : ι → ℝ}
    (h : HasNeckAt N ρ D E p S₀ S₁ ε u R a b c a' b') (hε : 0 < ε) (hε' : ε ≤ ε') :
    HasNeckAt N ρ D E p S₀ S₁ ε' u R a b c a' b' where
  __ := h
  inv_lt := (inv_anti₀ hε hε').trans_lt h.inv_lt
  isNormal := h.isNormal.mono hε hε'
  lt_neg_inv i := (h.lt_neg_inv i).trans_le (neg_le_neg (inv_anti₀ hε hε'))
  abs_lt i := (h.abs_lt i).trans_le hε'
  isNormal_lower i := (h.isNormal_lower i).mono hε hε'

theorem HasNeck.mono {u : HalfMap} {R : ℝ} (h : HasNeck N ρ D E p S₀ S₁ ε u R) (hε : 0 < ε)
    (hε' : ε ≤ ε') : HasNeck N ρ D E p S₀ S₁ ε' u R := by
  obtain ⟨a, b, c, a', b', h⟩ := h
  exact ⟨a, b, c, a', b', h.mono hε hε'⟩

/-- The neck of a map near a building is long. -/
theorem HasNeck.inv_lt {u : HalfMap} {R : ℝ} (h : HasNeck N ρ D E p S₀ S₁ ε u R) : ε⁻¹ < R := by
  obtain ⟨a, b, c, a', b', h⟩ := h
  exact h.inv_lt

/-- When maps are nearer and nearer to a building, the parameters of the symmetries converge. -/
theorem tendsto_of_hasNeckAt {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝[>] 0)) {u : ℕ → HalfMap}
    {R a b c : ℕ → ℝ} {a' b' : ℕ → ι → ℝ} (h : ∀ m,
      HasNeckAt N ρ D E p S₀ S₁ (ε m) (u m) (R m) (a m) (b m) (c m) (a' m) (b' m)) :
    Tendsto R atTop atTop ∧
      TendstoLocallyUniformlyOn (fun m => (u m).moved (a m) (b m) (c m)) D.map atTop
        {z | 0 < z.im} ∧
      ∀ i, Tendsto (fun m => a' m i) atTop atBot ∧
        Tendsto (fun m => b' m i) atTop (𝓝 (D.point (p i))) ∧
          TendstoLocallyUniformlyOn (fun m => (u m).moved (a m + a' m i)
            (Real.exp (a m) * b' m i + b m) (c m + R m)) (E i).map atTop {z | 0 < z.im} := by
  obtain ⟨hε0, hε1⟩ := tendsto_nhdsWithin_iff.1 hε
  have hinv : Tendsto (fun m => (ε m)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp hε
  exact ⟨tendsto_atTop_mono (fun m => (h m).inv_lt.le) hinv, MarkedDisc.tendstoLocallyUniformlyOn hε
    fun m => (h m).isNormal, fun i => ⟨tendsto_atBot_mono (fun m => ((h m).lt_neg_inv i).le)
      (tendsto_neg_atTop_atBot.comp hinv), tendsto_iff_dist_tendsto_zero.2 (squeeze_zero
        (fun m => dist_nonneg) (fun m => ((h m).abs_lt i).le) hε0),
          MarkedDisc.tendstoLocallyUniformlyOn hε fun m => (h m).isNormal_lower i⟩⟩

/-- Maps nearer and nearer to a building converge to it. -/
theorem tendstoNeck_of_hasNeck {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝[>] 0)) {u : ℕ → HalfMap}
    {R : ℕ → ℝ} (h : ∀ m, HasNeck N ρ D E p S₀ S₁ (ε m) (u m) (R m)) :
    TendstoNeck S₀ S₁ (fun i => D.point (p i)) D.map (fun i => (E i).map) u := by
  choose a b c a' b' h using h
  obtain ⟨h1, h2, h3⟩ := tendsto_of_hasNeckAt hε h
  exact ⟨R, a, b, c, a', b', h1, fun h0 m => (h m).eq_zero h0, fun h0 m => (h m).add_eq_zero h0,
    h2, h3⟩

/-- Symmetries near each of the discs of a building change the length of the neck. -/
theorem hasNeckAt_add {u : HalfMap} {R a b c α β χ χ' : ℝ} {a' b' α' β' : ι → ℝ}
    (h₀ : S₀ = ⊥ → c + χ = 0) (h₁ : S₁ = ⊥ → c + R + χ' = 0) (hR : ε⁻¹ < R + χ' - χ)
    (ha : ∀ i, a' i + α' i - α < -ε⁻¹)
    (hb : ∀ i, |Real.exp (-α) * (Real.exp (a' i) * β' i + b' i - β) - D.point (p i)| < ε)
    (hD : D.IsNormal N ρ ε (u.moved (a + α) (Real.exp a * β + b) (c + χ)))
    (hE : ∀ i, (E i).IsNormal N ρ ε (u.moved (a + a' i + α' i)
      (Real.exp (a + a' i) * β' i + (Real.exp a * b' i + b)) (c + R + χ'))) :
    HasNeckAt N ρ D E p S₀ S₁ ε u (R + χ' - χ) (a + α) (Real.exp a * β + b) (c + χ)
      (fun i => a' i + α' i - α)
      fun i => Real.exp (-α) * (Real.exp (a' i) * β' i + b' i - β) where
  inv_lt := hR
  eq_zero := h₀
  add_eq_zero h := by
    rw [← h₁ h]
    ring
  isNormal := hD
  lt_neg_inv := ha
  abs_lt := hb
  isNormal_lower i := by
    convert hE i using 2
    · ring
    · rw [Real.exp_add, Real.exp_add, Real.exp_neg]
      field_simp
      ring
    · ring

end KnotContact.Gluing

end
