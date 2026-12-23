/-
Gauges pulled back to another height.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Exists
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.MovedChart

/-!
# Gauges of moved chart families

A move of the height pulls a gauge along a section back to a gauge along the moved section of the
moved chart family with the same shift: it keeps the edges and deep in each end it is a translation
of the time in the coordinate of the end.

## Main results

* `FloerTheory.RectangleSigns.IsRectangleGauge.comp_move`: the moved gauge.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.IndexBridge FloerAnalysis.GLUB
open scoped Manifold ContDiff Topology Real Pointwise

noncomputable section

namespace FloerTheory.RectangleSigns

variable {h H : ℝ} {g : ℝ → ℝ}

/-- A move keeps each edge. -/
theorem IsHeightMove.isRectangleEdge_movePoint (hg : IsHeightMove H h g) {i : Fin 4} {p : ℝ × ℝ}
    (hp : IsRectangleEdge H i p) : IsRectangleEdge h i (movePoint g p) := by
  have g0 : g 0 = 0 := hg.low 0 (by norm_num)
  have gH : g H = h := by rw [hg.high H (by simp)]; ring
  obtain ⟨s, t⟩ := p
  fin_cases i <;> simp [IsRectangleEdge, movePoint] at hp ⊢
  · exact hp
  · exact ⟨hp.1, g0 ▸ hg.strictMono hp.2⟩
  · exact ⟨hp.1, g0 ▸ hg.strictMono hp.2.1, gH ▸ hg.strictMono hp.2.2⟩
  · exact ⟨hp.1, gH ▸ hg.strictMono hp.2⟩

/-- Deep in each end a move is a translation of the time in its coordinate. -/
theorem IsHeightMove.exists_endLine_translate (hg : IsHeightMove H h g) (j : Fin 4) :
    ∃ c : ℝ, ∃ U : Set ℝ, IsOpen U ∧ U ∈ rectangleEndFilter j ∧
      Tendsto (fun t => t + c) (rectangleEndFilter j) (rectangleEndFilter j) ∧
      ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U,
        movePoint g (rectangleEndLine H j w) = rectangleEndLine h j (w + (0, c)) := by
  obtain ⟨T, c₀, hfar⟩ := hg.far
  have g0 : g 0 = 0 := hg.low 0 (by norm_num)
  have gH : g H = h := by rw [hg.high H (by simp)]; ring
  have hexp : ∀ t : ℝ, t < -2 → Real.exp (2 * π * t) < (1 / 20 : ℝ) ^ 2 := fun t ht => by
    have h1 : Real.exp (2 * π * t) < Real.exp (-12) :=
      Real.exp_lt_exp.2 (by nlinarith [Real.pi_gt_three])
    refine h1.trans_le ?_
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    calc (((1 : ℝ) / 20) ^ 2)⁻¹ ≤ (2 : ℝ) ^ 12 := by norm_num
      _ ≤ Real.exp 1 ^ 12 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
      _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
  have hid : ∀ {l : Filter ℝ}, Tendsto (fun t : ℝ => t + 0) l l := fun {l} => by
    simp only [add_zero]
    exact tendsto_id
  fin_cases j
  · refine ⟨0, Iio 0, isOpen_Iio, Iio_mem_atBot _, hid, fun w hw => ?_⟩
    ext <;> simp [rectangleEndLine, movePoint, hg.low w.2 (by linarith [show w.2 < 0 from hw.2])]
  · refine ⟨0, Iio (-2), isOpen_Iio, Iio_mem_atBot _, hid, fun w hw => ?_⟩
    have := IsHeightMove.movePoint_cornerInv (g := g) (c := 0)
      (fun s hs => by rw [hg.low s (by linarith [(abs_le.1 hs).2]), g0]; ring) hw.1 (hexp _ hw.2)
    rw [g0] at this
    simpa [rectangleEndLine, show ((0, 0) : ℝ × ℝ) = 0 from rfl] using this
  · refine ⟨0, Iio (-2), isOpen_Iio, Iio_mem_atBot _, hid, fun w hw => ?_⟩
    have := IsHeightMove.movePoint_cornerInv (g := g) (c := H)
      (fun s hs => by rw [gH]; exact hg.high s hs) hw.1 (hexp _ hw.2)
    rw [gH] at this
    simpa [rectangleEndLine, show ((0, 0) : ℝ × ℝ) = 0 from rfl] using this
  · refine ⟨c₀, Ioi T, isOpen_Ioi, Ioi_mem_atTop _, tendsto_atTop_add_const_right _ c₀ tendsto_id,
      fun w hw => ?_⟩
    ext <;> simp [rectangleEndLine, movePoint, hfar w.2 (le_of_lt hw.2)]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X} {x y z v : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {k : ℤ}
  {F : FramedQuadruple (d := d) Ta Tb Tc Td} {f : ℝ × ℝ → Fin d → ℂ}
  {G : ℝ × ℝ → RealLinearMaps d}

/-- **A gauge pulled back by a move** is a gauge of the moved chart family along the moved
section. -/
theorem IsRectangleGauge.comp_move (hG : IsRectangleGauge F h Φ x y z v k f G)
    (hg : IsHeightMove H h g) (hH : 0 < H)
    (hc : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R)
    (hf : ∀ p ∈ rectangleStrip h, f p ∈ ball (0 : Fin d → ℂ) ρ) :
    IsRectangleGauge F H (moveChart g Φ) x y z v k (f ∘ movePoint g)
      (fun p => G (movePoint g p)) := by
  have hmd : ∀ p ∈ rectangleStrip H, ∀ u ∈ ball (0 : Fin d → ℂ) ρ,
      fibreDeriv (moveChart g Φ) (p, u) = fibreDeriv Φ (movePoint g p, u) :=
    fun p hp u hu => hg.fibreDeriv_moveChart (q := (p, u)) ((hc.contMDiffOn.contMDiffAt
      (hc.isOpen_source.mem_nhds (hc.subset_source
        (mk_mem_prod (hg.mapsTo_rectangleStrip hp) hu)))).mdifferentiableAt (by simp))
  refine ⟨hG.contDiffOn.comp hg.contDiff_movePoint.contDiffOn hg.mapsTo_rectangleStrip,
    fun p hp => ?_, fun i p hi => ?_, fun j s hs => ?_⟩
  · have e : chartI (moveChart g Φ) (p, f (movePoint g p)) =
        chartI Φ (movePoint g p, f (movePoint g p)) := by
      rw [chartI_eq, chartI_eq, hmd p hp _ (hf _ (hg.mapsTo_rectangleStrip hp))]
    simp only [Function.comp_apply, e]
    exact hG.frame _ (hg.mapsTo_rectangleStrip hp)
  · have hp := (hi.mem hH).1
    simp only [Function.comp_apply, hmd p hp _ (hf _ (hg.mapsTo_rectangleStrip hp))]
    exact hG.edge i _ (hg.isRectangleEdge_movePoint hi)
  obtain ⟨c, U, hUo, hUl, hct, hUeq⟩ := hg.exists_endLine_translate j
  obtain ⟨M, -, hM⟩ := exists_rectangleEndLine hH 0
  obtain ⟨hMo, hMl, -⟩ := rectangleEndTimes_mem M j
  set U' := U ∩ rectangleEndTimes M j
  set N := fun w => fibreDeriv Φ (rectangleEndLine h j w, 0) * G (rectangleEndLine h j w)
  set NH := fun w => fibreDeriv (moveChart g Φ) (rectangleEndLine H j w, 0) *
    G (movePoint g (rectangleEndLine H j w))
  have hval : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U', NH w = N (w + (0, c)) := fun w hw => by
    simp only [NH, N, hmd _ (hM j w ⟨hw.1, hw.2.2⟩).1 0 (mem_ball_self hc.radius_pos),
      hUeq w ⟨hw.1, hw.2.1⟩]
  have hev : ∀ᶠ w in rectangleEndNhds j s, w ∈ Icc (0 : ℝ) 1 ×ˢ U' :=
    prod_mem_prod self_mem_nhdsWithin (inter_mem hUl hMl)
  have ht : Tendsto (fun w : ℝ × ℝ => w + (0, c)) (rectangleEndNhds j s) (rectangleEndNhds j s) := by
    have h1 := (tendsto_id (x := 𝓝[Icc (0 : ℝ) 1] s)).prodMap hct
    refine h1.congr fun w => ?_
    ext <;> simp
  have hstrip : ((0, c) : ℝ × ℝ) +ᵥ (strip : Set (ℝ × ℝ)) = strip := by
    ext w
    simp [Set.mem_vadd_set_iff_neg_vadd_mem, strip]
  obtain ⟨h₀, h₁⟩ := hG.tendsto j s hs
  refine ⟨(h₀.comp ht).congr' (hev.mono fun w hw => (hval w hw).symm), ?_⟩
  refine (h₁.comp ht).congr' (hev.mono fun w hw => ?_)
  have he : NH =ᶠ[𝓝[strip] w] fun w => N (w + (0, c)) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (((hUo.inter hMo).preimage continuous_snd).mem_nhds hw.2)] with q hq hq'
    exact hval q ⟨hq.1, hq'⟩
  show _ = fderivWithin ℝ NH strip w
  rw [he.fderivWithin_eq (hval w hw), fderivWithin_comp_add_right, hstrip]
  rfl

end FloerTheory.RectangleSigns

end
