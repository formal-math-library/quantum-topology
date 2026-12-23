/-
The two strands of a band sum: its crossings with the fixed curves, its census and its jump.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Partners.Rectangle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Partners.RowCrossing
import Canon.Lemmas.FloerAnalysis.HS.Windows

/-!
# The strands of a band sum

The slid circle of a band sum meets the fixed curves where the old circle and the copy do, since
its strands lie in the rectangle.  It crosses the row of a small height of the rectangle at two
times.  Between them it runs on the side of the copy, so the window of these times counts the
points on the copy and none on the old circle, and the values at two points of the row on the two
sides of the rectangle differ by the change of the jumps at these times.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.IsBandSum.mem_range_iff`: the crossings with the fixed
  curves.
* `FloerTheory.BorderedUniqueness.Lower.IsBandSum.exists_census`: the two times.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.HS
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : Type*} {K B : Set S}
  {G : n → ℝ × ℝ → S} {s j : n} {ψ : ℝ × ℝ → S} {u₀ w₀ δ ε η : ℝ}
  {c : n → Circle → S}

/-- A point of a band has an angle in any turn. -/
theorem exists_angle_mem_Ico (hG : Isotopy.IsBandFamily K G) (k : n) (a u y : ℝ) :
    ∃ v ∈ Ico a (a + 2 * π), G k (u, y) = G k (v, y) :=
  (show Periodic (fun x => G k (x, y)) (2 * π) from fun x =>
    (hG.isBand k).periodic x y).exists_mem_Ico Real.two_pi_pos u a

/-- A point of the set on the middle part of the band of the end has an angle off the end of the
rectangle. -/
theorem IsBandPath.exists_angle_end (h : IsBandPath G B s j ψ u₀ w₀ δ)
    (hG : Isotopy.IsBandFamily K G) {u y : ℝ} (hy : y ∈ Icc 0 δ) (hB : G j (u, y) ∈ B) :
    ∃ v ∈ Ioo (w₀ + δ) (w₀ + 2 * π - δ), G j (u, y) = G j (v, y) := by
  obtain ⟨v, ⟨hv1, hv2⟩, he⟩ := exists_angle_mem_Ico hG j (w₀ - δ) u y
  have hδ := h.lt
  refine ⟨v, ⟨lt_of_not_ge fun hv => ?_, by linarith⟩, he⟩
  have e := h.apply_end (w₀ - v) y (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith [hy.1, h.pos], hy.2⟩)
  rw [sub_sub_cancel] at e
  refine h.notMem_of_mem (abs_le.2 ⟨by linarith, by linarith⟩)
    ⟨by linarith [hy.2], by linarith [hy.1]⟩ (e ▸ ?_ : ψ (w₀ - v, 1 - y) ∈ B)
  exact he ▸ hB

/-- **The slid circle meets the set where the old circle and the copy do.** -/
theorem IsBandSum.mem_range_iff (hc : IsBandSum G s j ψ u₀ w₀ ε η c)
    (h : IsBandPath G B s j ψ u₀ w₀ δ) (hG : Isotopy.IsBandFamily K G) (hε : ε ≤ δ) (hη : η ≤ δ)
    {x : S} (hx : x ∈ B) :
    x ∈ range (c s) ↔ x ∈ (range fun u => G s (u, 0)) ∨ x ∈ range fun u => G j (u, η) := by
  obtain ⟨g, -, -, -, hg, -, hr⟩ := hc.range_slid
  obtain ⟨hε0, hη0⟩ := hc.pos
  rw [hr]
  constructor
  · rintro ((⟨u, -, rfl⟩ | ⟨u, -, rfl⟩) | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact Or.inl ⟨u, rfl⟩
    · exact Or.inr ⟨u, rfl⟩
    all_goals
      refine absurd hx (h.notMem_of_mem ?_ ⟨hy.1, hy.2.trans (by linarith)⟩)
      simp only [abs_neg, abs_of_pos (hg y hy).1]
      exact (hg y hy).2.trans hε
  · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · obtain ⟨v, ⟨hv1, hv2⟩, he⟩ := exists_angle_mem_Ico hG s (u₀ - ε) u 0
      refine Or.inl (Or.inl ⟨v, ⟨le_of_not_gt fun hv => ?_, by linarith⟩, he.symm⟩)
      exact h.gap v ⟨by linarith, by linarith [h.start.2]⟩ (he ▸ hx)
    · obtain ⟨v, ⟨hv1, hv2⟩, he⟩ := h.exists_angle_end hG ⟨hη0.le, hη⟩ hx
      exact Or.inl (Or.inr ⟨v, ⟨by linarith, by linarith⟩, he.symm⟩)

/-- On a low row of the rectangle the slid circle has its two strands alone. -/
theorem IsBandSum.eq_or_eq_neg (hc : IsBandSum G s j ψ u₀ w₀ ε η c)
    (h : IsBandPath G B s j ψ u₀ w₀ δ) (hG : Isotopy.IsBandFamily K G) (hε : ε ≤ δ) (hη : η ≤ δ)
    {g : ℝ → ℝ} (hg : ∀ y ∈ Icc 0 (1 - η), 0 < g y ∧ g y ≤ ε)
    (hr : range (c s) = (fun u => G s (u, 0)) '' Icc (u₀ + ε) (u₀ + 2 * π - ε) ∪
      (fun u => G j (u, η)) '' Icc (w₀ + ε) (w₀ + 2 * π - ε) ∪
      ((fun y => ψ (g y, y)) '' Icc 0 (1 - η) ∪ (fun y => ψ (-g y, y)) '' Icc 0 (1 - η)))
    {x y : ℝ} (hx : |x| ≤ δ) (hy : y ∈ Ioc 0 δ) (hm : ψ (x, y) ∈ range (c s)) :
    x = g y ∨ x = -g y := by
  have hδ := h.lt
  obtain ⟨-, hη0⟩ := hc.pos
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, by linarith [hy.2]⟩
  rw [hr] at hm
  rcases hm with (⟨u, -, he⟩ | ⟨u, -, he⟩) | ⟨y', hy₂, he⟩ | ⟨y', hy₂, he⟩
  · exact absurd he.symm (h.apply_ne_core hG hx ⟨hy.1, by linarith [hy.2]⟩ s u)
  · rcases h.band_of_apply_eq hG hx hy' (p := (u, η))
      (show |η| ≤ δ by rwa [abs_of_pos hη0]) he.symm with
      ⟨-, hk, -⟩ | ⟨hy3, -⟩
    · exact absurd hk.symm h.ne
    · linarith [hy.2]
  all_goals
    have hm' : ((g y', y') : ℝ × ℝ) ∈ Icc (-δ) δ ×ˢ Icc (0 : ℝ) 1 ∧
        ((-g y', y') : ℝ × ℝ) ∈ Icc (-δ) δ ×ˢ Icc (0 : ℝ) 1 := by
      obtain ⟨h1, h2⟩ := hg y' hy₂
      refine ⟨⟨⟨?_, ?_⟩, hy₂.1, ?_⟩, ⟨?_, ?_⟩, hy₂.1, ?_⟩ <;> dsimp only <;>
        linarith [hy₂.2]
  · have e := h.injOn hm'.1 (mk_mem_prod (abs_le.1 hx) hy') he
    obtain ⟨e1, rfl⟩ := Prod.mk.injEq .. ▸ e
    exact Or.inl e1.symm
  · have e := h.injOn hm'.2 (mk_mem_prod (abs_le.1 hx) hy') he
    obtain ⟨e1, rfl⟩ := Prod.mk.injEq .. ▸ e
    exact Or.inr e1.symm

/-- A derivative of a function that stays above its value to the right is not negative. -/
theorem nonneg_of_eventually_le {Y : ℝ → ℝ} {v θ : ℝ} (hY : HasDerivAt Y v θ)
    (h : ∀ᶠ t in 𝓝[>] θ, Y θ ≤ Y t) : 0 ≤ v := by
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hY).mono_left
    (nhdsWithin_mono θ (show Ioi θ ⊆ {θ}ᶜ from fun t ht => ne_of_gt ht))) ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht hθt
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 (le_of_lt hθt))

/-- A derivative of a function that stays above its value to the left is not positive. -/
theorem nonpos_of_eventually_le {Y : ℝ → ℝ} {v θ : ℝ} (hY : HasDerivAt Y v θ)
    (h : ∀ᶠ t in 𝓝[<] θ, Y θ ≤ Y t) : v ≤ 0 := by
  refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hY).mono_left
    (nhdsWithin_mono θ (show Iio θ ⊆ {θ}ᶜ from fun t ht => ne_of_lt ht))) ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht hθt
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht) (sub_nonpos.2 (le_of_lt hθt))

variable [RiemannSurface S] {d : ℕ} {G : Fin d → ℝ × ℝ → S} {s j : Fin d}
  {c : Fin d → Circle → S}

/-- The slid circle in band coordinates near a point of a strand. -/
theorem IsBandSum.exists_strandCoordinates (hc : IsBandSum G s j ψ u₀ w₀ ε η c)
    (h : IsBandPath G B s j ψ u₀ w₀ δ) (hG : Isotopy.IsBandFamily K G)
    (hcf : IsCurveFamily c) (hε : ε ≤ δ / 4) (hη : η ≤ δ) {g : ℝ → ℝ}
    (hg : ∀ y ∈ Icc 0 (1 - η), 0 < g y ∧ g y ≤ ε)
    (hgd : ∀ y ∈ Ioo 0 (1 - η), DifferentiableAt ℝ g y)
    (hr : range (c s) = (fun u => G s (u, 0)) '' Icc (u₀ + ε) (u₀ + 2 * π - ε) ∪
      (fun u => G j (u, η)) '' Icc (w₀ + ε) (w₀ + 2 * π - ε) ∪
      ((fun y => ψ (g y, y)) '' Icc 0 (1 - η) ∪ (fun y => ψ (-g y, y)) '' Icc 0 (1 - η)))
    {θ x : ℝ} (hx : x = g (δ / 2) ∨ x = -g (δ / 2))
    (hθ : c s (Circle.exp θ) = ψ (x, δ / 2)) :
    ∃ (q : ℝ → ℝ × ℝ) (v : ℝ × ℝ), HasDerivAt q v θ ∧ q θ = (u₀ + x, δ / 2) ∧ v.2 ≠ 0 ∧
      ∀ᶠ t in 𝓝 θ, c s (Circle.exp t) = G s (q t) ∧
        |(q t).1 - u₀| ≤ δ ∧ (q t).2 ∈ Ioc 0 δ := by
  have hδ := h.pos
  have hδ' := h.lt
  have hmid : δ / 2 ∈ Icc 0 (1 - η) := ⟨by linarith, by linarith⟩
  obtain ⟨hg0, hgε⟩ := hg _ hmid
  have hxabs : |x| = g (δ / 2) := by rcases hx with rfl | rfl <;> simp [abs_of_pos hg0]
  have hp : c s (Circle.exp θ) = G s (u₀ + x, δ / 2) := by
    rw [hθ, h.apply_start x (δ / 2) (by linarith) (by rw [abs_of_pos (half_pos hδ)]; linarith)]
  have hp1 : |((u₀ + x, δ / 2) : ℝ × ℝ).2| < 1 := show |δ / 2| < 1 by
    rw [abs_of_pos (half_pos hδ)]; linarith
  obtain ⟨Φ, hzΦ, hΦ⟩ := (hG.isBand s).isLocalDiffeomorphAt _ hp1
  set P := c s (Circle.exp θ)
  have hPt : P ∈ Φ.target := by rw [hp, hΦ hzΦ]; exact Φ.map_source hzΦ
  set q : ℝ → ℝ × ℝ := fun t => Φ.symm (c s (Circle.exp t)) with hqdef
  have hqθ : q θ = (u₀ + x, δ / 2) := by
    show Φ.symm P = _
    rw [hp, hΦ hzΦ]
    exact Φ.left_inv hzΦ
  have hqm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) q θ :=
    ((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hPt)).mdifferentiableAt
      (by simp)).comp θ ((hcf.contMDiff s θ).mdifferentiableAt one_ne_zero)
  set v := deriv q θ
  have hq : HasDerivAt q v θ :=
    (mdifferentiableAt_iff_differentiableAt.1 hqm).hasDerivAt
  have hcont : ContinuousAt (fun t => c s (Circle.exp t)) θ :=
    (hcf.contMDiff s).continuous.continuousAt
  have hev : ∀ᶠ t in 𝓝 θ, c s (Circle.exp t) = G s (q t) := by
    filter_upwards [hcont.preimage_mem_nhds (Φ.open_target.mem_nhds hPt)] with t ht
    exact ((hΦ (Φ.map_target ht)).trans (Φ.right_inv ht)).symm
  have hbox : ∀ᶠ t in 𝓝 θ, |(q t).1 - u₀| ≤ δ ∧ (q t).2 ∈ Ioc 0 δ ∧
      0 < ((q t).1 - u₀) * x := by
    have h1 := hq.continuousAt.fst
    have h2 := hq.continuousAt.snd
    rw [ContinuousAt, hqθ] at h1 h2
    have hxx : 0 < x * x := mul_self_pos.2 fun e => hg0.ne' (by rw [← hxabs, e, abs_zero])
    filter_upwards [(h1.sub_const u₀).abs.eventually (ge_mem_nhds (show |u₀ + x - u₀| < δ by
        rw [add_sub_cancel_left, hxabs]; linarith)),
      h2.eventually (Ioc_mem_nhds (half_pos hδ) (by linarith : δ / 2 < δ)),
      ((h1.sub_const u₀).mul_const x).eventually
        (lt_mem_nhds (show (0 : ℝ) < (u₀ + x - u₀) * x by rwa [add_sub_cancel_left]))]
      with t e1 e2 e3 using ⟨e1, e2, e3⟩
  -- on the strand the coordinates satisfy its equation
  have hgraph : ∀ᶠ t in 𝓝 θ, (q t).1 = u₀ + x / g (δ / 2) * g (q t).2 := by
    filter_upwards [hev, hbox] with t ht ⟨hx1, hy1, hsgn⟩
    have hψt : ψ ((q t).1 - u₀, (q t).2) = c s (Circle.exp t) := by
      rw [h.apply_start _ _ hx1 (by rw [abs_of_pos hy1.1]; exact hy1.2), add_sub_cancel, ht]
    have hgy := (hg (q t).2 ⟨hy1.1.le, by linarith [hy1.2]⟩).1
    rcases hc.eq_or_eq_neg h hG (by linarith) hη hg hr hx1 hy1 (hψt ▸ mem_range_self _) with
      e | e <;> rcases hx with rfl | rfl
    · rw [div_self hg0.ne']; linarith
    · rw [e] at hsgn; nlinarith
    · rw [e] at hsgn; nlinarith
    · rw [neg_div, div_self hg0.ne']; linarith
  refine ⟨q, v, hq, hqθ, fun hv2 => ?_, hev.and (hbox.mono fun t ht => ⟨ht.1, ht.2.1⟩)⟩
  -- a strand is a graph over the height, so it is transverse to the row
  have hgd' : HasDerivAt g (deriv g (δ / 2)) (δ / 2) :=
    (hgd _ ⟨half_pos hδ, by linarith⟩).hasDerivAt
  have hv1 : v.1 = 0 := by
    have e1 : HasDerivAt (fun t => (q t).1) v.1 θ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ hq
    have e2 : HasDerivAt (fun t => (q t).2) v.2 θ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ hq
    have e3 : HasDerivAt (fun t => u₀ + x / g (δ / 2) * g (q t).2)
        (x / g (δ / 2) * (deriv g (δ / 2) * v.2)) θ :=
      ((hgd'.comp_of_eq θ e2 (by rw [hqθ])).const_mul _).const_add _
    rw [e1.unique (e3.congr_of_eventuallyEq hgraph), hv2, mul_zero, mul_zero]
  refine hcf.velocity_ne_zero s (Circle.exp θ) ?_
  set Γ := fun p => chartAt ℂ P (G s p)
  have hΓ : HasFDerivAt Γ (fderiv ℝ Γ (q θ)) (q θ) :=
    ((HS.contDiffAt_chart_band (hG.isBand s) (by
      rw [hqθ, ← hp]; exact mem_chart_source ℂ P)).differentiableAt one_ne_zero).hasFDerivAt
  rw [(hasDerivAt_velocity (hcf.contMDiff s) θ).unique
    ((hΓ.comp_hasDerivAt θ hq).congr_of_eventuallyEq
      (hev.mono fun t ht => show chartAt ℂ P (c s (Circle.exp t)) = Γ (q t) by rw [ht])),
    show v = 0 from Prod.ext hv1 hv2, map_zero]

end FloerTheory.BorderedUniqueness.Lower

end
