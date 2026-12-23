/-
A criterion for monodromy -1 around the marking set.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexCharts

/-!
# Monodromy around the marking set

A lift is a marking as soon as near each point of the marking set two of its pieces meet on both
sides with different signs.

## Main result

* `GaugeAnalysis.MarkedExamples.isMarking_of_jump`: the criterion for monodromy `-1`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision.ParallelFrame FarTopology.Excision.CircleModel GaugeAnalysis.ConvexCharts

noncomputable section

namespace GaugeAnalysis.MarkedExamples

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}

/-- **Monodromy `-1`.** A lift off a submanifold `w` is a marking when near each point of `w` there
are two pieces in one chart and preconnected parts of them which share two points where the changes
of frames of the lift differ. -/
theorem isMarking_of_jump (L : SpinLift P (U \ (S ∪ w)))
    (hw : ∀ m ∈ (w ∩ U) \ S, IsCodimTwoAt n (U \ S) w m)
    (h : ∀ m ∈ (w ∩ U) \ S, ∃ i, ∃ x₀ ∈ A.domain i, A.chart i x₀ = m ∧ ∀ O, IsOpen O → x₀ ∈ O →
      ∃ p ∈ L.pieces, ∃ p' ∈ L.pieces, p.1 = i ∧ p'.1 = i ∧ ∃ C C' : Set (Coord n),
        IsPreconnected C ∧ IsPreconnected C' ∧ C ⊆ O ∩ p.2 ∧ C' ⊆ O ∩ p'.2 ∧
          ∃ a ∈ C ∩ C', ∃ b ∈ C ∩ C', L.lift p p' a a ≠ L.lift p p' b b) :
    L.IsMarking U w := by
  refine ⟨rfl, fun m hm => ⟨hw m hm, fun N hN hmN _ L' hc => ?_⟩⟩
  obtain ⟨u, hu1, hu2, hu3⟩ := hc
  obtain ⟨i, x₀, hx₀, hx₀m, hjump⟩ := h m hm
  obtain ⟨q, hq, y, hy, hym⟩ := L'.exists_piece m hmN
  have hyr := ((L'.isOpen_piece q hq).2 y hy).1
  have hxr : A.IsRegularPoint i x₀ :=
    ⟨hx₀, not_not.1 fun hf => hm.2 (hx₀m ▸ (A.chart_mem_iff i x₀ hx₀).2 hf)⟩
  obtain ⟨V, χ, hVo, hxV, hVd, hχ₀, hχd, hχs, hχc⟩ :=
    A.exists_lift i q.1 x₀ hx₀ y hyr.1 (hx₀m.trans hym.symm)
  obtain ⟨k, hk, hkP⟩ := P.exists_extension i q.1 V χ ⟨hVo, hVd, hχd, hχs, hχc⟩
  obtain ⟨g, hg⟩ := exists_lifts (P.isRotation i q.1 x₀ y hxr hyr (hx₀m.trans hym.symm))
  have hk₀ : ContinuousAt k x₀ := hk.continuousOn.continuousAt (hVo.mem_nhds hxV)
  have hnear := eventually_near_of_lifts hg (ε := 1 / 2) (by norm_num)
  rw [← hχ₀, ← hkP x₀ hxV hxr.2] at hnear
  have hO : ∀ᶠ x in 𝓝 x₀, x ∈ V ∧ χ x ∈ q.2 ∧ A.chart i x ∈ N ∧
      ∀ v, LiftsRotation v (k x) → v ∈ Metric.ball g (1 / 2) ∨ v ∈ Metric.ball (-g) (1 / 2) :=
    (show ∀ᶠ x in 𝓝 x₀, x ∈ V from hVo.mem_nhds hxV).and
      (((hχs.continuousOn.continuousAt (hVo.mem_nhds hxV)).eventually
        ((L'.isOpen_piece q hq).1.mem_nhds (by rw [hχ₀]; exact hy))).and
      ((((A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds hx₀)).eventually
        (hN.mem_nhds (by rw [hx₀m]; exact hmN))).and (hk₀.eventually hnear)))
  obtain ⟨O, hOs, hOo, hxO⟩ := eventually_nhds_iff.1 hO
  obtain ⟨p, hp, p', hp', hpi, hp'i, C, C', hC, hC', hCs, hC's, a, ha, b, hb, hab⟩ :=
    hjump O hOo hxO
  have hdata : ∀ r ∈ L.pieces, r.1 = i → ∀ x ∈ O ∩ r.2,
      LiftsRotation (u r q x (χ x)) (k x) ∧ A.chart i x ∈ N \ w ∧ x ∈ V ∧ χ x ∈ q.2 := by
    intro r hr hri x hx
    obtain ⟨hxV, hxq, hxN, -⟩ := hOs x hx.1
    obtain ⟨hreg, hR⟩ := (L.isOpen_piece r hr).2 x hx.2
    rw [hri] at hreg hR
    have hT : A.chart i x ∈ N \ w := ⟨hxN, fun e => hR.2 (Or.inr e)⟩
    have h1 := hu1 r hr q hq x hx.2 (χ x) hxq (by rw [hri]; exact (hχc x hxV).symm)
      (by rw [hri]; exact hT)
    rw [hri, mul_one, ← hkP x hxV hreg.2] at h1
    exact ⟨h1, hT, hxV, hxq⟩
  have hside : ∀ r ∈ L.pieces, r.1 = i → ∀ D, IsPreconnected D → D ⊆ O ∩ r.2 → a ∈ D → b ∈ D →
      ‖u r q a (χ a) - u r q b (χ b)‖ < 1 := by
    intro r hr hri D hD hDs haD hbD
    have hc : ContinuousOn (fun x => u r q x (χ x)) D :=
      (hu3 r hr q hq V χ (hri ▸ ⟨hVo, hVd, hχd, hχs, hχc⟩)).mono fun x hx => by
        obtain ⟨-, hT, hxV, hxq⟩ := hdata r hr hri x (hDs hx)
        exact ⟨⟨hxV, (hDs hx).2⟩, hxq, by rw [hri]; exact hT⟩
    have hmaps : (fun x => u r q x (χ x)) '' D ⊆
        Metric.ball g (1 / 2) ∪ Metric.ball (-g) (1 / 2) := by
      rintro _ ⟨x, hx, rfl⟩
      exact (hOs x (hDs hx).1).2.2.2 _ (hdata r hr hri x (hDs hx)).1
    have hdisj : Disjoint (Metric.ball g (1 / 2 : ℝ)) (Metric.ball (-g) (1 / 2)) :=
      Metric.ball_disjoint_ball (by
        rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ g, norm_smul, hg.1]
        norm_num)
    obtain ⟨c, hsub⟩ : ∃ c, (fun x => u r q x (χ x)) '' D ⊆ Metric.ball c (1 / 2) :=
      (IsPreconnected.subset_or_subset Metric.isOpen_ball Metric.isOpen_ball hdisj hmaps
        (hD.image _ hc)).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    have da := Metric.mem_ball.1 (hsub (mem_image_of_mem _ haD))
    have db := Metric.mem_ball.1 (hsub (mem_image_of_mem _ hbD))
    calc ‖u r q a (χ a) - u r q b (χ b)‖ = dist (u r q a (χ a)) (u r q b (χ b)) :=
          (dist_eq_norm _ _).symm
      _ ≤ dist (u r q a (χ a)) c + dist (u r q b (χ b)) c := dist_triangle_right _ _ _
      _ < 1 := by linarith
  have hglue : ∀ z ∈ C ∩ C', u p' q z (χ z) * L.lift p p' z z = u p q z (χ z) ∧
      (L.lift p p' z z = 1 ∨ L.lift p p' z z = -1) := by
    intro z hz
    obtain ⟨-, hT, hzV, hzq⟩ := hdata p hp hpi z (hCs hz.1)
    have e : A.chart p.1 z = A.chart p'.1 z := by rw [hpi, hp'i]
    have e' : A.chart p.1 z = A.chart q.1 (χ z) := by rw [hpi, hχc z hzV]
    refine ⟨?_, ?_⟩
    · rw [hu2 p hp p' hp' q hq q hq z (hCs hz.1).2 z (hC's hz.2).2 (χ z) hzq (χ z) hzq e e' e'
        (by rw [hpi]; exact hT), lift_self L' hq hzq, one_mul]
    · have h1 := L.liftsRotation p hp p' hp' z (hCs hz.1).2 z (hC's hz.2).2 e
      rw [hpi, hp'i, P.transition_self i z
        (by simpa [hpi] using ((L.isOpen_piece p hp).2 z (hCs hz.1).2).1)] at h1
      exact eq_or_neg_of_lifts h1 liftsRotation_one
  obtain ⟨ga, la⟩ := hglue a ha
  obtain ⟨gb, lb⟩ := hglue b hb
  have h1 := hside p hp hpi C hC hCs ha.1 hb.1
  have h2 := hside p' hp' hp'i C' hC' hC's ha.2 hb.2
  have hn := (hdata p' hp' hp'i a (hC's ha.2)).1.1
  have h3 : ‖u p' q a (χ a) + u p' q b (χ b)‖ < 1 := by
    rw [← ga, ← gb] at h1
    rcases la with la | la <;> rcases lb with lb | lb
    · exact absurd (la.trans lb.symm) hab
    · simpa [la, lb] using h1
    · rw [la, lb, mul_neg_one, mul_one, ← neg_add', norm_neg] at h1
      exact h1
    · exact absurd (la.trans lb.symm) hab
  have h4 : ‖(2 : ℝ) • u p' q a (χ a)‖ ≤
      ‖u p' q a (χ a) + u p' q b (χ b)‖ + ‖u p' q a (χ a) - u p' q b (χ b)‖ := by
    refine le_of_eq_of_le (congrArg _ ?_) (norm_add_le _ _)
    rw [two_smul]
    abel
  rw [norm_smul, hn, Real.norm_eq_abs, abs_two, mul_one] at h4
  linarith

end GaugeAnalysis.MarkedExamples

end
