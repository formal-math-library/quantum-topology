/-
The gradient of a perturbation as the push forward of the weight fields of its data.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.TameField
import Canon.Lemmas.GaugeAnalysis.WebGradientExists

/-!
# The gradient through the weight fields

On a three-dimensional bifold the weight fields of a cylinder datum, cut off by the density and by
one cut of the time axis, push forward to one-forms, and the gradient of a perturbation is the
combination of these forms with its coefficients.

## Main results

* `GaugeAnalysis.exists_timeBand`: the cut fixed by a datum.
* `GaugeAnalysis.exists_carriedPush`: the push forward of the field.
* `GaugeAnalysis.gradient_eq_sum_push`: the gradient.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S}

/-- A width of cut that suits a datum. -/
theorem exists_timeBand (D : CylinderDatum A U w) :
    ∃ η η₀ : ℝ, 0 < η ∧ η ≤ Real.pi ∧ η < η₀ ∧
      ∀ k k' t y, |t| ≤ η₀ → ‖y‖ ≤ 1 → D.q k t y = D.q k' t y := by
  obtain ⟨η₀, hη₀, h⟩ := exists_near_base D
  exact ⟨min (η₀ / 2) Real.pi, η₀, lt_min (half_pos hη₀) Real.pi_pos, min_le_right _ _,
    (min_le_left _ _).trans_lt (half_lt_self hη₀), h⟩

/-- The cut density is smooth with compact support over the open disc. -/
theorem exists_compact_cut (D : CylinderDatum A U w) {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => timeCut η p.1 * D.μ p.2) ∧
      HasCompactSupport (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => timeCut η p.1 * D.μ p.2) ∧
      tsupport (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => timeCut η p.1 * D.μ p.2) ⊆
        univ ×ˢ Metric.ball 0 1 := by
  obtain ⟨r, hr, hμ⟩ := D.support_μ
  set C : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    Icc (-η) (2 * Real.pi + η) ×ˢ Metric.closedBall 0 r
  have hC : IsCompact C := isCompact_Icc.prod (isCompact_closedBall _ _)
  have h0 : ∀ p ∉ C, timeCut η p.1 * D.μ p.2 = 0 := fun p hp => by
    by_cases h1 : p.1 ∈ Icc (-η) (2 * Real.pi + η)
    · rw [hμ p.2 (le_of_lt (lt_of_not_ge fun hle => hp ⟨h1, mem_closedBall_zero_iff.2 hle⟩)),
        mul_zero]
    · rw [timeCut_eq_zero hη fun h' => h1 (Ioo_subset_Icc_self h'), zero_mul]
  refine ⟨((contDiff_timeCut η).comp contDiff_fst).mul (D.contDiff_μ.comp contDiff_snd),
    HasCompactSupport.intro hC h0, (closure_minimal
      (fun p hp => by_contra fun h => Function.mem_support.1 hp (h0 p h))
      hC.isClosed).trans fun p hp =>
        ⟨trivial, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hp.2).trans_lt hr)⟩⟩

variable [IsManifold I ∞ M] [T2Space M] (g : BifoldMetric A) {P : BifoldBundle A}
  {L : SpinLift P (U \ (S ∪ w))} {B : FrameOneForm A} (hB : P.IsConnection B)

include hB in
/-- **The push forward of the weight field**, and the derivative of the cylinder function. -/
theorem exists_carriedPush (D : CylinderDatum A U w) {η η₀ : ℝ}
    (hη₀ : ∀ k k' t y, |t| ≤ η₀ → ‖y‖ ≤ 1 → D.q k t y = D.q k' t y) (hη : 0 < η)
    (hηπ : η ≤ Real.pi) (hηη₀ : η < η₀) :
    ∃ ν : Fin D.l → FrameOneForm A, (∀ k, P.IsOneForm (ν k)) ∧
      (∀ k, ∀ (i : A.Index) (K : Set (Coord 3)), IsCompact K →
        (∀ x ∈ K, A.IsRegularPoint i x) → InjOn (A.chart i) K → ∀ b, P.IsOneForm b →
          (∀ j y, y ∈ A.domain j → A.chart j y ∉ A.chart i '' K → b j y = 0) →
            ∫ x in K, Perturbation.innerDensity g i (ν k) b x =
              ∫ p, timeCut η p.1 * D.μ p.2 *
                loopPairing (fun t => D.q k t p.2) (carriedField D L B k p) b p.1) ∧
      ∀ (i : A.Index) (K : Set (Coord 3)), IsCompact K →
        (∀ x ∈ K, A.IsRegularPoint i x) → InjOn (A.chart i) K → ∀ b, P.IsOneForm b →
          (∀ j y, y ∈ A.domain j → A.chart j y ∉ A.chart i '' K → b j y = 0) →
            HasDerivAt (fun s : ℝ => D.eval L (B + s • b))
              (∫ x in K, Perturbation.innerDensity g i (∑ k, ν k) b x) 0 := by
  obtain ⟨hρ, hρc, hρO⟩ := exists_compact_cut D hη
  have hb1 : ∀ {p : ℝ × EuclideanSpace ℝ (Fin 2)}, p ∈ univ ×ˢ Metric.ball 0 1 → ‖p.2‖ < 1 :=
    fun hp => mem_ball_zero_iff.1 hp.2
  have hpush : ∀ k, ∃ ν : FrameOneForm A, P.IsOneForm ν ∧
      ∀ (i : A.Index) (K : Set (Coord 3)), IsCompact K → (∀ x ∈ K, A.IsRegularPoint i x) →
        InjOn (A.chart i) K → ∀ b, P.IsOneForm b →
          (∀ j y, y ∈ A.domain j → A.chart j y ∉ A.chart i '' K → b j y = 0) →
            ∫ x in K, Perturbation.innerDensity g i ν b x =
              ∫ p, timeCut η p.1 * D.μ p.2 *
                loopPairing (fun t => D.q k t p.2) (carriedField D L B k p) b p.1 := fun k => by
    obtain ⟨ν, hν, -, hνi⟩ := exists_loopPush g P (q := fun p => D.q k p.1 p.2) (D.contMDiff_q k)
      (isOpen_univ.prod Metric.isOpen_ball) (Z := ℝ) (Z₀ := univ)
      (Φ := fun _ => carriedField D L B k)
      (fun p hp => ⟨D.regular_q k p.1 p.2 (hb1 hp).le, D.immersion_q k p.1 p.2 (hb1 hp).le⟩)
      (fun _ _ p hp i j x y hx hy hix hjy => carriedField_change hB k (hb1 hp) hx hy hix hjy)
      (fun _ _ p _ i x _ _ => star_carriedField D L B k p i x)
      (fun i γ z _ p hp hγ hl => ContDiffAt.comp
        (g := fun r => carriedField D L B k r i (γ r)) (f := Prod.snd) (z, p)
        (contDiffAt_carriedField_const hB k (hb1 hp) hγ hl) contDiffAt_snd)
      hρ hρc hρO
    exact ⟨ν 0, hν 0 trivial, hνi 0 trivial⟩
  choose ν hν hνi using hpush
  refine ⟨ν, hν, hνi, fun i K hK hreg hinj b hb hb0 => ?_⟩
  refine (hasDerivAt_eval_carriedField hB hη₀ hη hηπ hηη₀ hb).congr_deriv ?_
  rw [setIntegral_innerDensity_sum _ g (fun k _ => hν k) hb hK fun x hx => (hreg x hx).1]
  exact Finset.sum_congr rfl fun k _ => (hνi k i K hK hreg hinj b hb hb0).symm

include hB in
/-- **The gradient is the combination of forms that differentiate the cylinder functions.** -/
theorem gradient_eq_sum_push (π : List (ℝ × CylinderDatum A U w))
    (ν : CylinderDatum A U w → FrameOneForm A)
    (hν : ∀ e ∈ π, P.IsOneForm (ν e.2) ∧
      ∀ (i : A.Index) (K : Set (Coord 3)), IsCompact K → (∀ x ∈ K, A.IsRegularPoint i x) →
        InjOn (A.chart i) K → ∀ b, P.IsOneForm b →
          (∀ j y, y ∈ A.domain j → A.chart j y ∉ A.chart i '' K → b j y = 0) →
            HasDerivAt (fun s : ℝ => e.2.eval L (B + s • b))
              (∫ x in K, Perturbation.innerDensity g i (ν e.2) b x) 0) :
    Perturbation.gradient π g L B = (π.map fun e => e.1 • ν e.2).sum := by
  refine gradient_eq_of_isGradient ?_
  induction π with
  | nil =>
    refine ⟨by simpa using isOneForm_sub hB hB, fun i K _ _ _ b _ _ => ?_⟩
    simp only [Perturbation.eval, List.map_nil, List.sum_nil]
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_deriv ?_
    simp [Perturbation.innerDensity, innerEnd]
  | cons t π ih =>
    obtain ⟨h₂, hd₂⟩ := hν t List.mem_cons_self
    have h₁ := ih fun e he => hν e (List.mem_cons_of_mem _ he)
    refine ⟨by simpa using isOneForm_add (isOneForm_smul _ h₂) h₁.1,
      fun i K hK hreg hinj b hb hb0 => ?_⟩
    have hd := ((hd₂ i K hK hreg hinj b hb hb0).const_mul t.1).add
      (h₁.2 i K hK hreg hinj b hb hb0)
    simp only [Perturbation.eval, List.map_cons, List.sum_cons] at hd ⊢
    refine hd.congr_deriv ?_
    have hi := fun {c : FrameOneForm A} (hc : P.IsOneForm c) =>
      integrableOn_innerDensity g hc hb hK fun x hx => (hreg x hx).1
    simp only [innerDensity_add_left, innerDensity_smul_left]
    rw [integral_add ((hi h₂).const_mul _) (hi h₁.1), integral_const_mul]

end GaugeAnalysis

end
