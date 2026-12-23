/-
Gauge transformations of a Sobolev class over bifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Excision.GaugeDerivative
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsSobolevSolutions

/-!
# Gauge transformations of class `L²_{k+1}` over a bifold with ends

The gauge group of the connections in `B₀ + L²_k` consists of the sections `q` of the bundle with
fibre `SU(2)` whose covariant derivative for the smooth connection `B₀` lies in `L²_k`.  All gauge
transformations of class `C¹` between two of these connections belong to it.

## Main definition

* `InstantonWeb.IsSobolevGauge`: the gauge transformations.

## Main result

* `FurtherProofs.Orbifold.Official.BifoldEnds.isSobolevGauge`: those between two connections.
-/

open scoped Manifold ContDiff Quaternion Topology
open Filter Metric Set MeasureTheory InstantonWeb FurtherProofs.Orbifold.Official
open FarTopology.Excision (IsGaugeTransformation IsNormFamily exists_ball_subset_halfCylinder
  exists_bound_of_isCompact gaugeDeriv isCompact_boundedTime normSq normSq_lt_top_of_isCompact)
open FarTopology.Excision.CovariantNorm (exists_bound_timeSpace)
open FarTopology.Excision.ParallelFrame (conjTurn)
open FarTopology.Excision.SobolevLimits (normSq_zero)
open GaugeAnalysis.ExcisionWeights (exists_bound_comp_snd norm_iteratedFDeriv_le_of_apply)

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R}

/-- The gauge transformation `q` is of class `L²_{k+1}`: its covariant derivative for the connection
`B₀` is the limit in `L²_k` of smooth forms with compact support.  These need not agree on the
overlaps of the charts, since functions that vanish outside a chart cut them out. -/
structure InstantonWeb.IsSobolevGauge (P : BifoldBundle A) (𝒮 : A.Index → Set (Coord 4) → Prop)
    (k : ℕ) (B₀ : FrameOneForm A) (q : A.Index → Coord 4 → ℍ[ℝ]) : Prop
    extends IsGaugeTransformation P q where
  exists_tendsto : ∃ η : ℕ → A.Index → Coord 4 → Fin 4 → ℍ[ℝ],
    (∀ n, (∀ i, ContDiffOn ℝ ∞ (η n i) (A.domain i)) ∧ η n ∈ compactForms A _) ∧
      (∀ i z, Tendsto (fun n => η n i z) atTop (𝓝 (gaugeDeriv B₀ q i z))) ∧
        ∀ i C, 𝒮 i C → ∀ j ≤ k, Tendsto (fun n : ℕ × ℕ =>
          eLpNorm (iteratedFDeriv ℝ j (η n.1 i - η n.2 i)) 2 (volume.restrict C)) atTop (𝓝 0)

namespace FurtherProofs.Orbifold.Official.BifoldEnds

variable {κ : Type} {g : BifoldMetric A} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
  {D : BifoldEnds g P N ε ρ} {r : ℝ} {i : A.Index} {C : Set (Coord 4)}

variable (D)

include D in
private theorem abs_sign (e : κ) : |ε e| = 1 := by
  have h := D.sign_mul_self e
  rw [← abs_mul_abs_self] at h
  nlinarith [abs_nonneg (ε e)]

include D in
/-- Half cylinders over compact sets are compact up to a time. -/
private theorem isCompact_inter (e : κ) (a b : ℝ) {K : Set (Coord 3)} (hK : IsCompact K) :
    IsCompact ({z : Coord 4 | a ≤ ε e * z 0 ∧ spacePart z ∈ K} ∩ {z | ε e * z 0 ≤ b}) := by
  have hc : Continuous fun z : Coord 4 => ε e * z 0 := by fun_prop
  convert (isCompact_boundedTime (max |a| |b|) hK).inter_right ((isClosed_le continuous_const
    hc).inter (isClosed_le hc continuous_const)) using 1
  ext z
  refine ⟨fun h => ⟨⟨?_, h.1.2⟩, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, h.1.2⟩, h.2.2⟩⟩
  rw [← one_mul |z 0|, ← D.abs_sign e, ← abs_mul]
  exact abs_le_max_abs_abs h.1.1 h.2

/-- The sets over which norms are taken. -/
theorem isNormFamily_isNormSet (hr : 0 < r) : IsNormFamily A.domain (D.IsNormSet r) where
  isOpen := A.isOpen_domain
  measurableSet h := h.isClosed.measurableSet
  subset h := h.subset hr
  exists_ball_subset := by
    rintro i C (⟨hC, h⟩ | ⟨e, j, K, hK, hKj, rfl, rfl⟩)
    · obtain ⟨C', hC', hCC', hCU⟩ := exists_compact_between hC (A.isOpen_domain i) h
      obtain ⟨δ, hδ, hδC⟩ := hC.exists_thickening_subset_open isOpen_interior hCC'
      exact ⟨δ, hδ, C', C', .inl ⟨hC', hCU⟩, .inl ⟨hC', hCU⟩, fun z hz =>
        (ball_subset_thickening hz δ).trans
          (hδC.trans (interior_subset.trans subset_union_left))⟩
    · obtain ⟨δ, hδ, K', hKU, hK', h1⟩ :=
        exists_ball_subset_halfCylinder ((N e).atlas.isOpen_domain j) hK hKj
      refine ⟨min δ (r / 2), by positivity, _, _, .inr ⟨e, j, K', hK', hKU, rfl, rfl⟩,
        .inl ⟨D.isCompact_inter e (ρ e + r / 2) (ρ e + r) hK', ?_⟩, fun z hz y hy => ?_⟩
      · rintro z ⟨⟨hz, hz'⟩, -⟩
        rw [(D.isPiece e).domain_eq]
        exact ⟨show ρ e < ε e * z 0 by linarith, hKU hz'⟩
      · have h2 := (h1 z hz.2 y (ball_subset_ball (min_le_left _ _) hy)).2
        have h3 : |ε e * (y 0 - z 0)| < r / 2 := by
          rw [abs_mul, D.abs_sign, one_mul]
          exact (PiLp.norm_apply_le (y - z) 0).trans_lt
            (mem_ball_iff_norm.1 (ball_subset_ball (min_le_right _ _) hy))
        have h4 := (abs_lt.1 h3).1
        rw [mul_sub] at h4
        obtain h5 | h5 := le_total (ρ e + r) (ε e * y 0)
        exacts [.inl ⟨h5, h2⟩, .inr ⟨⟨by linarith [hz.1], h2⟩, h5⟩]

variable {D}

/-- Smooth forms with compact support have finite norms. -/
theorem IsNormSet.normSq_lt_top (hC : D.IsNormSet r i C) (hr : 0 < r) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {v : A.Index → Coord 4 → F}
    (hv : ContDiffOn ℝ ∞ (v i) (A.domain i)) (hc : v ∈ compactForms A F) (k : ℕ) :
    normSq 0 k C (v i) < ⊤ := by
  have hm := hC.isClosed.measurableSet
  have hs := hC.subset hr
  obtain ⟨hCc, -⟩ | ⟨e, j, K, hK, hKj, rfl, rfl⟩ := hC
  · exact normSq_lt_top_of_isCompact (A.isOpen_domain i) hm hs (K := univ)
      (by rwa [inter_univ]) hv (fun z _ hz => (hz trivial).elim) k
  obtain ⟨S, hS, h0⟩ := hc
  have h1 : ∃ n : ℕ, S ∩ D.collar e '' {p | ρ e + (n + 1) ≤ ε e * p.1} = ∅ := by
    refine hS.elim_directed_family_closed _ (fun n => D.isClosed e
      (lt_add_of_pos_right _ (by positivity))) (eq_empty_of_forall_notMem ?_)
        (directed_of_isDirected_le fun n m h => image_mono fun p hp => ?_)
    · rintro x ⟨-, hx⟩
      obtain ⟨p, hp, rfl⟩ := mem_iInter.1 hx 0
      obtain ⟨n, hn⟩ := exists_nat_gt (ε e * p.1 - ρ e)
      obtain ⟨q, hq, hqp⟩ := mem_iInter.1 hx n
      have h1 (n : ℕ) {q : ℝ × (N e).Space} (hq : ρ e + (n + 1) ≤ ε e * q.1) :
          q ∈ {t | ρ e < ε e * t} ×ˢ univ :=
        ⟨(lt_add_of_pos_right _ (by positivity)).trans_le hq, mem_univ _⟩
      obtain rfl := (D.isPiece e).injOn (h1 n hq) (h1 0 hp) hqp
      linarith [hq.out]
    · have h1 : (n : ℝ) ≤ m := mod_cast h
      exact le_trans (by linarith) hp.out
  obtain ⟨n, hn⟩ := h1
  have hc : Continuous fun z : Coord 4 => ε e * z 0 := by fun_prop
  refine normSq_lt_top_of_isCompact (A.isOpen_domain _) hm hs
    (D.isCompact_inter e (ρ e + r) (ρ e + (n + 1)) hK) hv (fun z hz hzn => ?_) k
  filter_upwards [(A.isOpen_domain _).mem_nhds (hs hz),
    (isClosed_le hc continuous_const).isOpen_compl.mem_nhds hzn] with y hy hy'
  refine h0 _ y hy fun hS => (eq_empty_iff_forall_notMem.1 hn _ ⟨hS, ?_⟩)
  have hy2 := hy
  rw [(D.isPiece e).domain_eq] at hy2
  exact ⟨(y 0, (N e).atlas.chart j (spacePart y)), (not_le.1 (show ¬ε e * y 0 ≤ _ from hy')).le,
    ((D.isPiece e).chart_timeCons j hy2.1 hy2.2).symm.trans
      (congrArg (A.chart _) (timeEquiv.apply_symm_apply y))⟩

/-- Connections with limits at the ends are bounded with all derivatives. -/
theorem IsNormSet.exists_norm_le (hC : D.IsNormSet r i C) (hr : 0 < r) {B : FrameOneForm A}
    (hB : P.IsConnection B) {α : ∀ e, FrameOneForm (N e).atlas}
    (hα : ∀ e, (N e).bundle.IsConnection (α e)) (h : D.TendsTo B α r) (j : ℕ) :
    ∃ b : ℝ, ∀ z ∈ C, ‖iteratedFDeriv ℝ j (B i) z‖ ≤ b := by
  have hs := hC.subset hr
  have h1 (μ : Fin 4) : ∃ b : ℝ, ∀ z ∈ C, ‖iteratedFDeriv ℝ j (fun z => B i z μ) z‖ ≤ b := by
    obtain ⟨hCc, hCi⟩ | ⟨e, l, K, hK, hKl, rfl, rfl⟩ := hC
    · exact exists_bound_of_isCompact (A.isOpen_domain i) hCi hCc (hB.1 i μ) j
    have hT := (D.isPiece e).isOpen
    have hU := (N e).atlas.isOpen_domain l
    have hT' : {t | ρ e + r ≤ ε e * t} ⊆ {t | ρ e < ε e * t} := fun t ht =>
      (lt_add_of_pos_right _ hr).trans_le ht
    have hB' (μ : Fin 4) : ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => B (D.index e l)
        (timeCons q.1 q.2) μ) ({t | ρ e < ε e * t} ×ˢ (N e).atlas.domain l) :=
      (hB.1 (D.index e l) μ).comp timeEquiv.contDiff.contDiffOn fun q hq =>
        (D.isPiece e).timeCons_mem hq.1 hq.2
    refine exists_bound_timeSpace hT hT' hU hKl (hB' μ) j ?_
    obtain ⟨δ, hδ, hb⟩ := h e
    obtain ⟨b, hb⟩ := hb l K hK hKl j
    have h2 {s t : ℝ} (hs : s ≤ b * Real.exp (-δ * |t|)) : s ≤ |b| :=
      hs.trans ((mul_le_mul_of_nonneg_right (le_abs_self b) (Real.exp_pos _).le).trans
        (mul_le_of_le_one_right (abs_nonneg b) (Real.exp_le_one_iff.2 (by
          have := abs_nonneg t
          nlinarith))))
    cases μ using Fin.cases with
    | zero =>
      refine ⟨|b|, fun p hp => h2 (t := p.1) (Eq.trans_le ?_ (hb p.1 hp.1 p.2 hp.2).1)⟩
      refine congrArg (fun f : ℝ × Coord 3 → End3 => ‖iteratedFDeriv ℝ j f p‖) (funext fun q => ?_)
      exact (sub_zero _).symm
    | succ ν =>
      obtain ⟨b', hb'⟩ := exists_bound_comp_snd {t | ρ e + r ≤ ε e * t} hU hKl hK ((hα e).1 l ν) j
      refine ⟨|b| + b', fun p hp => ?_⟩
      have hn : {t | ρ e < ε e * t} ×ˢ (N e).atlas.domain l ∈ 𝓝 p :=
        (hT.prod hU).mem_nhds ⟨hT' hp.1, hKl hp.2⟩
      have h3 : ContDiffAt ℝ ∞ (fun q : ℝ × Coord 3 => α e l q.2 ν) p :=
        (((hα e).1 l ν).contDiffAt (hU.mem_nhds (hKl hp.2))).comp p contDiff_snd.contDiffAt
      have h4 : (fun q : ℝ × Coord 3 => B (D.index e l) (timeCons q.1 q.2) ν.succ) =
          (fun q => B (D.index e l) (timeCons q.1 q.2) ν.succ - α e l q.2 ν) +
            fun q => α e l q.2 ν := funext fun q => (sub_add_cancel _ _).symm
      rw [h4, iteratedFDeriv_add_apply ((((hB' ν.succ).contDiffAt hn).sub h3).of_le
        (mod_cast le_top)) (h3.of_le (mod_cast le_top))]
      exact (norm_add_le _ _).trans (add_le_add (h2 (t := p.1) ((hb p.1 hp.1 p.2 hp.2).2 ν))
        (hb' p hp))
  choose b hb using h1
  refine ⟨∑ μ, |b μ|, fun z hz => norm_iteratedFDeriv_le_of_apply
    (fun μ => (hB.1 i μ).contDiffAt ((A.isOpen_domain i).mem_nhds (hs hz)))
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun μ => (hb μ z hz).trans ((le_abs_self _).trans
        (Finset.single_le_sum (fun μ _ => abs_nonneg (b μ)) (Finset.mem_univ μ)))⟩

/-- **Gauge transformations between connections of class `L²_k`** are of class `L²_{k+1}`. -/
theorem isSobolevGauge (hr : 0 < r) {k : ℕ} (hk : 3 ≤ k) {B₀ B C : FrameOneForm A}
    (hB₀ : P.IsConnection B₀) {α : ∀ e, FrameOneForm (N e).atlas}
    (hα : ∀ e, (N e).bundle.IsConnection (α e)) (h₀ : D.TendsTo B₀ α r)
    {q : A.Index → Coord 4 → ℍ[ℝ]} (hq : IsGaugeTransformation P q)
    (h : Carries (fun i z => conjTurn (q i z)) B C) {φ ψ : ℕ → FrameOneForm A}
    (hφ : IsSobolevLimit P (D.IsNormSet r) k φ (B - B₀))
    (hψ : IsSobolevLimit P (D.IsNormSet r) k ψ (C - B₀)) :
    IsSobolevGauge P (D.IsNormSet r) k B₀ q := by
  have h1 {φ : ℕ → FrameOneForm A} {u : FrameOneForm A}
      (hφ : IsSobolevLimit P (D.IsNormSet r) k φ u) (n : ℕ) (i : A.Index) (C : Set (Coord 4))
      (hC : D.IsNormSet r i C) : normSq 0 k C (φ n i) < ⊤ :=
    hC.normSq_lt_top hr (contDiffOn_pi.2 fun μ => (hφ.mem n).1.1 i μ) (hφ.mem n).2 k
  have h2 {φ : ℕ → FrameOneForm A} {u : FrameOneForm A}
      (hφ : IsSobolevLimit P (D.IsNormSet r) k φ u) (i : A.Index) (C : Set (Coord 4))
      (hC : D.IsNormSet r i C) :
      Tendsto (fun n : ℕ × ℕ => normSq 0 k C (φ n.1 i - φ n.2 i)) atTop (𝓝 0) := by
    simp only [normSq_zero]
    exact tendsto_sum_iff.2 (hφ.tendsto_sub hC)
  obtain ⟨η, hη, h0, h3, h4⟩ := hq.exists_tendsto_gaugeDeriv (D.isNormFamily_isNormSet hr) hk hB₀
    (fun i C hC j => hC.exists_norm_le hr hB₀ hα h₀ j) h (fun n => (hφ.mem n).1)
      (fun n => (hψ.mem n).1) (h1 hφ) (h1 hψ) hφ.tendsto_apply hψ.tendsto_apply (h2 hφ) (h2 hψ)
  refine ⟨hq, η, fun n => ⟨hη n, ?_⟩, h3, fun i C hC => ?_⟩
  · obtain ⟨K, hK, h5⟩ := (hφ.mem n).2
    obtain ⟨K', hK', h6⟩ := (hψ.mem n).2
    exact ⟨K ∪ K', hK.union hK', fun i z hz hn => h0 n i z (h5 i z hz fun h => hn (.inl h))
      (h6 i z hz fun h => hn (.inr h))⟩
  · have h5 := h4 i C hC
    simp only [normSq_zero] at h5
    exact tendsto_sum_iff.1 h5

end FurtherProofs.Orbifold.Official.BifoldEnds
