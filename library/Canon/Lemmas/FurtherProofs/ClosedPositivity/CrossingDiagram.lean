/-
The link diagram of two transverse systems of curves.
-/
import Canon.Lemmas.FurtherProofs.ClosedPositivity.CornerCharts
import Canon.Lemmas.FurtherProofs.ClosedPositivity.StackedCurves
import Canon.Lemmas.SkeinStructure.Spanning.Switch
import Canon.Lemmas.SurfaceDiagram.BigonCrossing

/-!
# The link diagram of two systems of curves

The shadow of two transverse systems of curves, the first one above the second one, is a link
diagram.  The charts at the crossings are crossing charts of this diagram.

## Main results

* `FurtherProofs.ClosedPositivity.CrossingMap.exists_isShadowDiagram`: the diagram.
* `FurtherProofs.ClosedPositivity.CornerCharts.exists_isCrossingChart`: its crossing charts.
-/

open scoped Manifold ContDiff Topology
open Set Surface Goldman Function Skein Skein.Fibred Filter

noncomputable section

namespace FurtherProofs.ClosedPositivity

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {m n : ℕ} {x : Fin m → ℝ → F} {y : Fin n → ℝ → F}
  {C : Type*} {o : Manifold.Orientation (𝓡∂ 2) F} {M : CrossingMap o x y C}

/-- The cores of the bands over two systems of curves, the first one above the second one. -/
def stackedCore (x : Fin m → ℝ → F) (y : Fin n → ℝ → F) (i : Fin (m + n)) (t : ℝ) : F × ℝ :=
  (Fin.append x y i t, stackHeight m n i t)

/-- In the charts at the crossings the curves are the axes. -/
theorem CornerCharts.exists_eq_chart_iff (K : CornerCharts M) (c : C)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : ∀ k, |q k| ≤ 4) :
    (∃ i s, Fin.append x y i s = K.chart c q) ↔ q 0 = 0 ∨ q 1 = 0 := by
  have hΓ := K.isCrossingChart c
  refine ⟨fun ⟨i, s, heq⟩ => K.axis_of_eq c q i s hq heq, fun h => ?_⟩
  rcases h with h | h
  · refine ⟨_, _, (hΓ.axis_snd _ (hq 1)).trans (congrArg _ ?_)⟩
    ext k; fin_cases k <;> simp [h]
  · refine ⟨_, _, (hΓ.axis_fst _ (hq 0)).trans (congrArg _ ?_)⟩
    ext k; fin_cases k <;> simp [h]

variable [T2Space F]

/-- The two systems of curves, the first one above, have a link diagram; its crossings are the
crossings of the two systems. -/
theorem CrossingMap.exists_isShadowDiagram (M : CrossingMap o x y C) (h : IsTransversePair x y) :
    ∃ D : SurfaceDiagram (∅ : Set F),
      IsShadowDiagram (thickenedOrientation o) Prod.fst (stackedCore x y) D ∧
        D.crossings ⊆ range M.point := by
  have hp := isSmoothlyFibred_of_isSectioned
    (isFibred_fst (E := EuclideanSpace ℝ (Fin 2)) (by simp) o) isSectioned_fst
  have hc : IsCoreSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (stackedCore x y) := by
    have h1 := isCoreSystem_of_isBandFamily (isBandFamily_liftBands (g := stackHeight m n)
      h.isDiagram (fun i => contDiff_const) (fun i t => rfl) h.isGap)
    have h2 : (fun i s => liftBands (Fin.append x y) (stackHeight m n) 1 i (s, 0)) =
        stackedCore x y := by
      funext i s
      simp [stackedCore]
    rwa [h2] at h1
  have hreg := SkeinStructure.Spanning.isRegularOver_of_isDiagram (o := o) hc h.isDiagram
  obtain ⟨D, hD⟩ := Skein.Fibred.exists_isShadowDiagram hp hc hreg
  refine ⟨D, hD, fun p hpD => ?_⟩
  have hcr : SurfaceDiagram.IsCrossingAt D.carrier p (D.mark p) := hpD
  have hmem := hcr.mem
  rw [hD.1] at hmem hcr
  obtain ⟨i, s, rfl⟩ := hmem
  by_cases hs : (stackedCore x y i s).1 ∈ crossingSet Prod.fst (stackedCore x y)
  · obtain ⟨i', j', t, t', h1, h2, h3⟩ := hs
    obtain ⟨c, hc⟩ := M.exists_point_eq h (h1.trans h2.symm) h3
    exact ⟨c, hc.trans h1⟩
  · exact absurd hcr (SurfaceDiagram.not_isCrossingAt_of_isArcAt (hreg.isArcAt_shadow hp hc hs) _)

omit [T2Space F] in
/-- **The charts at the crossings are crossing charts of the link diagram.** -/
theorem CornerCharts.exists_isCrossingChart (K : CornerCharts M) {D : SurfaceDiagram (∅ : Set F)}
    (hD : IsShadowDiagram (thickenedOrientation o) Prod.fst (stackedCore x y) D) (c : C) :
    ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
      SurfaceDiagram.IsCrossingChart D (M.point c) e ∧
        e.source = K.chart c '' {q | ∀ k, |q k| < 3} ∧ ∀ q, e (K.chart c q) = q := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hs := K.scale_pos
  have hΓ := K.isCrossingChart c
  obtain ⟨e₀, he₀⟩ := SkeinStructure.Spanning.exists_isFibreChart_crossingBall hΓ
  have hsymm : ∀ q, e₀.symm q = K.chart c q := fun q => by
    have h1 := he₀.proj !₂[q 0, q 1, 0]
    have h2 : (!₂[q 0, q 1] : EuclideanSpace ℝ (Fin 2)) = q := by
      ext k; fin_cases k <;> simp
    simp only [crossingBall, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    rw [h2] at h1
    exact h1.symm
  have htar : ∀ q, q ∈ e₀.target := fun q => by rw [he₀.target_eq]; exact mem_univ _
  have hinv : ∀ q, e₀ (K.chart c q) = q := fun q => by rw [← hsymm, e₀.right_inv (htar q)]
  have hmem : ∀ q, K.chart c q ∈ e₀.source := fun q => by
    rw [← hsymm]
    exact e₀.map_target (htar q)
  have h0 : K.chart c 0 = M.point c := by
    have h1 := K.chart_axis c 0 0 le_rfl (by norm_num)
    rw [zero_smul, mul_zero, M.ray_zero] at h1
    exact h1
  have hsm := (isSmoothlyFibred_of_isSectioned (isFibred_fst hE o) isSectioned_fst).2 _ _ he₀
  have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 2) | ∀ k, |q k| < 3} := by
    simpa only [Fin.forall_fin_two] using isOpen_plane_box 3
  refine ⟨SurfaceDiagram.restrPreimage e₀ {q | ∀ k, |q k| < 3} hopen,
    ⟨SurfaceDiagram.IsSmoothChart.restrPreimage _ hsm, ?_, ?_, fun q hq => ?_, fun p hp => ?_, ?_⟩,
    ?_, hinv⟩
  · rw [SurfaceDiagram.mem_restrPreimage_source, ← h0, hinv]
    exact ⟨hmem 0, fun k => by simp⟩
  · rw [← h0]
    exact hinv 0
  · refine SurfaceDiagram.mem_restrPreimage_target e₀ hopen (htar q) fun k => ?_
    have h1 := (PiLp.norm_apply_le q k).trans (mem_closedBall_zero_iff.1 hq)
    rw [Real.norm_eq_abs] at h1
    linarith
  · obtain ⟨h1, h2⟩ := (SurfaceDiagram.mem_restrPreimage_source _ _).1 hp
    have h3 : K.chart c (e₀ p) = p := by rw [← hsymm, e₀.left_inv h1]
    rw [hD.1, SurfaceDiagram.restrPreimage_apply, ← K.exists_eq_chart_iff c
      fun k => (h2 k).le.trans (by norm_num), h3]
    rfl
  · set i := Fin.castAdd n (M.upper c).1
    set t := (M.upper c).2
    set j := Fin.natAdd m (M.lower c).1
    set t' := (M.lower c).2
    set σ := M.sign o c
    have hpi : Fin.append x y i t = M.point c := by rw [Fin.append_left]; rfl
    have hpj : Fin.append x y j t' = M.point c := by rw [Fin.append_right]; exact (M.meet c).symm
    have hσσ : σ * σ = 1 := by
      rcases (abs_eq zero_le_one).1 hΓ.abs_sign with h1 | h1 <;> rw [h1] <;> norm_num
    have hheight : ∀ r : ℝ, chartHeight (crossingBall (K.chart c)) (M.point c, r) = r := fun r => by
      have h1 : crossingBall (K.chart c) !₂[0, 0, r] = (M.point c, r) := by
        refine Prod.ext ((congrArg (K.chart c) ?_).trans h0) (by simp [crossingBall])
        ext k; fin_cases k <;> simp
      rw [← h1, chartHeight, leftInverse_invFun he₀.injective]
      simp
    -- the two branches in the chart
    have hγ₁ : ∀ a, |a| ≤ 4 * K.scale →
        e₀ (Fin.append x y i (t + a)) = !₂[a / K.scale, 0] := fun a ha => by
      rw [← hinv !₂[a / K.scale, 0], ← hΓ.axis_fst, mul_div_cancel₀ _ hs.ne']
      rwa [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    have hγ₂ : ∀ a, |a| ≤ 4 * K.scale →
        e₀ (Fin.append x y j (t' + a)) = !₂[0, σ * a / K.scale] := fun a ha => by
      rw [← hinv !₂[0, σ * a / K.scale], ← hΓ.axis_snd]
      · rw [show σ * K.scale * (σ * a / K.scale) = σ * σ * a * (K.scale / K.scale) by ring, hσσ,
          div_self hs.ne', mul_one, one_mul]
      · rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_mul, hΓ.abs_sign, one_mul]
        exact ha
    have hd : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)} {r : ℝ},
        (∀ a, |a| ≤ 4 * K.scale → f (r + a) = a • v) → deriv f r = v := fun {f v r} hf => by
      have h1 : HasDerivAt (fun u => (u - r) • v) ((1 : ℝ) • v) r :=
        ((hasDerivAt_id r).sub_const r).smul_const v
      rw [one_smul] at h1
      refine (h1.congr_of_eventuallyEq ?_).deriv
      filter_upwards [Metric.ball_mem_nhds r (show 0 < 4 * K.scale by linarith)] with u hu
      rw [← hf _ (Metric.mem_ball.1 hu).le, add_sub_cancel]
    have hd₁ : deriv (fun u => e₀ (Fin.append x y i u)) t = !₂[1 / K.scale, 0] := hd fun a ha => by
      rw [hγ₁ a ha]
      ext k; fin_cases k <;> simp [div_eq_mul_inv]
    have hd₂ : deriv (fun u => e₀ (Fin.append x y j u)) t' = !₂[0, σ / K.scale] := hd fun a ha => by
      rw [hγ₂ a ha]
      ext k; fin_cases k <;> simp [div_eq_mul_inv, mul_comm, mul_left_comm]
    have hne : ¬ (i = j ∧ ∃ k : ℤ, t' = t + k) := fun h1 => by
      have h2 := congrArg Fin.val h1.1
      simp only [i, j, Fin.val_castAdd, Fin.val_natAdd] at h2
      omega
    have hlt : chartHeight (crossingBall (K.chart c)) (Fin.append x y j t', stackHeight m n j t') <
        chartHeight (crossingBall (K.chart c)) (Fin.append x y i t, stackHeight m n i t) := by
      rw [hpi, hpj, hheight, hheight, stackHeight, stackHeight, Fin.append_left, Fin.append_right]
      norm_num
    have hsrc : Fin.append x y i t ∈ e₀.source := by
      rw [hpi, ← h0]
      exact hmem 0
    obtain ⟨η₀, h1, h2⟩ := hD.2 e₀ _ he₀ i j t t' (hpi.trans hpj.symm) hsrc hne hlt
    have hη : min (η₀ / 2) K.scale ∈ Ioo 0 η₀ :=
      ⟨lt_min (by linarith) hs, (min_le_left _ _).trans_lt (by linarith)⟩
    have hηs : min (η₀ / 2) K.scale ≤ 4 * K.scale := (min_le_right _ _).trans (by linarith)
    have h3 := h2 _ hη
    set η := min (η₀ / 2) K.scale
    have hzero : e₀ (Fin.append x y i t) = 0 := by rw [hpi, ← h0, hinv]
    have hsum : ∀ a b, |a| < η → |b| < η → e₀ (Fin.append x y i (t + a)) +
        e₀ (Fin.append x y j (t' + b)) - e₀ (Fin.append x y i t) =
          !₂[a / K.scale, σ * b / K.scale] := fun a b ha hb => by
      rw [hγ₁ a (ha.le.trans hηs), hγ₂ b (hb.le.trans hηs), hzero]
      ext k; fin_cases k <;> simp
    have key : ∀ p, Fin.append x y i t = p → D.mark p =
        ((fun q => 0 < e₀ q 0 * e₀ q 1 : F → Prop) : Germ (𝓝 p) Prop) := by
      rintro _ rfl
      refine h3.trans (Germ.coe_eq.2 ?_)
      have hnear : ∀ k, ∀ᶠ q in 𝓝 (Fin.append x y i t), |e₀ q k| < η / K.scale := fun k => by
        have h4 : ContinuousAt (fun q => |e₀ q k|) (Fin.append x y i t) :=
          ((continuous_abs.comp (EuclideanSpace.proj k).continuous).continuousAt (x := e₀ _)).comp
            (e₀.continuousAt hsrc)
        refine h4.eventually_lt continuousAt_const ?_
        simp only [hzero, PiLp.zero_apply, abs_zero]
        exact div_pos hη.1 hs
      filter_upwards [e₀.open_source.mem_nhds hsrc, hnear 0, hnear 1] with q hq hq0 hq1
      have hab : ∀ a b : ℝ, (0 < a * (Diagram.planeDet
          (deriv (fun u => e₀ (Fin.append x y i u)) t)
          (deriv (fun u => e₀ (Fin.append x y j u)) t') * b)) ↔
          0 < (a / K.scale) * (σ * b / K.scale) := fun a b => by
        rw [hd₁, hd₂, Diagram.planeDet]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        refine iff_of_eq (congrArg _ ?_)
        ring
      have ha : |K.scale * e₀ q 0| < η := by
        rw [abs_mul, abs_of_pos hs]
        exact (lt_div_iff₀' hs).1 hq0
      have hb : |σ * K.scale * e₀ q 1| < η := by
        rw [mul_assoc, abs_mul, hΓ.abs_sign, one_mul, abs_mul, abs_of_pos hs]
        exact (lt_div_iff₀' hs).1 hq1
      have ha' : K.scale * e₀ q 0 / K.scale = e₀ q 0 := mul_div_cancel_left₀ _ hs.ne'
      have hb' : σ * (σ * K.scale * e₀ q 1) / K.scale = e₀ q 1 := by
        rw [show σ * (σ * K.scale * e₀ q 1) = σ * σ * (K.scale * e₀ q 1) by ring, hσσ, one_mul,
          mul_div_cancel_left₀ _ hs.ne']
      refine propext ⟨?_, fun hpos => ⟨hq, _, _, ha, hb, (hab _ _).2 ?_, ?_⟩⟩
      · rintro ⟨-, a, b, ha, hb, h4, heq⟩
        have h5 := heq.trans (hsum a b ha hb)
        rw [h5]
        exact (hab a b).1 h4
      · rwa [ha', hb']
      · refine Eq.trans ?_ (hsum _ _ ha hb).symm
        rw [ha', hb']
        ext k; fin_cases k <;> simp
    exact key _ hpi
  · ext p
    rw [SurfaceDiagram.mem_restrPreimage_source]
    constructor
    · exact fun ⟨h1, h2⟩ => ⟨e₀ p, h2, by rw [← hsymm, e₀.left_inv h1]⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hmem q, (hinv q).symm ▸ hq⟩

end FurtherProofs.ClosedPositivity
