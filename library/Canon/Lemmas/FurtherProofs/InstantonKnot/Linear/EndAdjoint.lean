/-
The adjoints of operators which are bounded below on the ends of a manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndBound

/-!
# Lower bounds for adjoints on cylindrical ends

Let `L` be an operator of the form `d/dt + D` on the ends, with a normal operator `D` on the slices
whose symmetric part is bounded below.  On the ends the adjoint of `L` is `-d/dt + D'`, so it is
bounded below on the sections with support far out, too.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_isSmooth`: sections over the ends with compact
  supports as sections over the manifold.
* `FurtherProofs.InstantonKnot.IsEndOperator.mul_norm_jetValue_le_adjoint`: the bound far out.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n : ℕ} {T : MetricFrame I M (n + 1)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} [Finite κ] {τ : M → ℝ} {Φ : κ → T.End J}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {F : MetricBundle T V} {F' : MetricBundle T W} {F₁ : ∀ k, MetricBundle (Φ k).frame S}
  {R c : ℝ} {ρ : V ≃ₗᵢ[ℝ] S} {σ : W ≃ₗᵢ[ℝ] S}

/-- **Sections with compact supports over the ends** are those of a section over the manifold. -/
theorem IsEndSystem.exists_isSmooth (h : IsEndSystem τ Φ)
    (hF : ∀ k, (Φ k).IsSliceBundle F (F₁ k) ρ) (hR : 0 < R) {v : ∀ k, ℝ × (Φ k).Slice → S}
    (hv : ∀ k, (F₁ k).cylinder.IsSmooth (v k)) (hc : ∀ k, HasCompactSupport (v k))
    (hs : ∀ k, tsupport (v k) ⊆ {p | R < (Φ k).sign * p.1}) :
    ∃ u, F.IsSmooth u ∧ HasCompactSupport u ∧ tsupport u ⊆ {x | R < τ x} ∧
      ∀ k p, ρ ((Φ k).pull u p) = v k p := by
  cases nonempty_fintype κ
  have hs' (k : κ) : tsupport (v k) ⊆ (Φ k).map.source := fun p hp =>
    ((Φ k).mem_source_map p).2 (hR.trans (hs k hp))
  choose u hu huc hus huv using fun k => (hF k).exists_isSmooth (hv k) (hc k) (hs' k)
  have h1 : tsupport (∑ k, u k) ⊆ ⋃ k, tsupport (u k) := by
    refine closure_minimal (fun x hx => ?_) (isClosed_iUnion_of_finite fun k => isClosed_tsupport _)
    by_contra h0
    refine hx ((Finset.sum_apply _ _ _).trans (Finset.sum_eq_zero fun k _ => ?_))
    exact image_eq_zero_of_notMem_tsupport fun h1 => h0 (mem_iUnion_of_mem k h1)
  refine ⟨∑ k, u k, Finset.sum_induction _ F.IsSmooth (fun _ _ => MetricBundle.IsSmooth.add)
    MetricBundle.isSmooth_zero fun k _ => hu k,
    (isCompact_iUnion fun k => (huc k).isCompact).of_isClosed_subset (isClosed_tsupport _) h1,
    fun x hx => ?_, fun k p => ?_⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (h1 hx)
    obtain ⟨p, hp, rfl⟩ := hus k hk
    exact (hs k hp).trans_eq (h.apply_map k p (hs' k hp)).symm
  · rw [← huv k p]
    by_cases hp : p ∈ (Φ k).map.source
    · rw [MetricFrame.End.pull_apply _ hp, MetricFrame.End.pull_apply _ hp, Finset.sum_apply,
        Finset.sum_eq_single k (fun l _ hl => ?_) fun h0 => absurd (Finset.mem_univ k) h0]
      refine image_eq_zero_of_notMem_tsupport fun h0 => ?_
      obtain ⟨q, hq, hqp⟩ := hus l h0
      exact disjoint_left.1 (h.disjoint hl) (hqp ▸ (Φ l).map.map_source (hs' l hq))
        ((Φ k).map.map_source hp)
    · rw [MetricFrame.End.pull, MetricFrame.End.pull, indicator_of_notMem hp,
        indicator_of_notMem hp]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless]

namespace IsEndOperator

omit [T2Space M] [Finite κ] in
private theorem inner_eq_sum [Fintype κ] {D : ∀ k, End ℝ (SmoothSection (F₁ k))}
    {L : F.jets →L[ℝ] Lp W 2 T.volume} (hL : IsEndOperator τ Φ D R ρ σ L) (h : IsEndSystem τ Φ)
    (hR : 0 < R) {K : F'.jets} {w : M → W} (hK : F'.IsJet K.1 w) (h0 : ∀ x, τ x ≤ R → w x = 0)
    {K' : F.jets} {u : M → V} (hK' : F.IsJet K'.1 u) (hu : HasCompactSupport u)
    (hs : tsupport u ⊆ {x | R < τ x}) {z : ∀ k, ℝ × (Φ k).Slice → S}
    (hz : ∀ k, (F₁ k).cylinder.IsSmooth (z k)) (huz : ∀ k p, ρ ((Φ k).pull u p) = z k p) :
    ⟪L K', F'.jetValue K⟫ = ∑ k, ∫ p, ⟪(F₁ k).cylinder.deriv 0 (z k) p +
      D k ((hz k).path p.1) p.2, σ ((Φ k).pull w p)⟫ ∂(Φ k).frame.cylinder.volume := by
  have h1 : (fun x => ⟪L K' x, F'.jetValue K x⟫) =ᵐ[T.volume] fun x => ⟪L K' x, w x⟫ := by
    filter_upwards [hK.fst_ae_eq] with x hx using congrArg _ hx
  rw [L2.inner_def, integral_congr_ae h1, h.integral_eq_sum_pull
    ((L2.integrable_inner (L K') (F'.jetValue K)).congr h1) fun x hx => by
      rw [h0 x (hx.trans hR.le), inner_zero_right]]
  refine Finset.sum_congr rfl fun k _ => integral_congr_ae ?_
  have h2 {v : ℝ × (Φ k).Slice → S} (hv : (F₁ k).cylinder.IsSmooth v)
      (hu' : (fun p => ρ ((Φ k).pull u p)) = v) : ∀ᵐ p ∂(Φ k).frame.cylinder.volume,
        R < (Φ k).sign * p.1 →
          σ ((Φ k).pull (L K') p) = (F₁ k).cylinder.deriv 0 v p + D k (hv.path p.1) p.2 := by
    subst hu'
    exact hL K' u hK' hu hs k hv
  filter_upwards [h2 (hz k) (funext (huz k))] with p hp
  by_cases hp' : p ∈ (Φ k).map.source
  · rw [MetricFrame.End.pull_apply _ hp', MetricFrame.End.pull_apply _ hp']
    obtain hpR | hpR := lt_or_ge R ((Φ k).sign * p.1)
    · rw [← hp hpR, MetricFrame.End.pull_apply _ hp', σ.inner_map_map]
    · rw [h0 _ ((h.apply_map k p hp').trans_le hpR), map_zero, inner_zero_right, inner_zero_right]
  · rw [MetricFrame.End.pull, MetricFrame.End.pull, indicator_of_notMem hp',
      indicator_of_notMem hp', map_zero, inner_zero_right]

variable [BoundarylessManifold I M] {D D' : ∀ k, End ℝ (SmoothSection (F₁ k))}
  {L : F.jets →L[ℝ] Lp W 2 T.volume} (hL : IsEndOperator τ Φ D R ρ σ L) (h : IsEndSystem τ Φ)
  (hF : ∀ k, (Φ k).IsSliceBundle F (F₁ k) ρ) (hF' : ∀ k, (Φ k).IsSliceBundle F' (F₁ k) σ)
  (hR : 0 < R) (hD : ∀ k, IsSliceOperator (D k) (D' k) c) (hc : 0 ≤ c)
  {K : F'.jets} {w : M → W} (hK : F'.IsJet K.1 w) (hw : HasCompactSupport w)
  (hs : tsupport w ⊆ {x | R < τ x})
include hL h hF hF' hR hD hc hK hw hs

private theorem exists_jet : ∃ J : F.jets, ⟪L J, F'.jetValue K⟫ = -‖F.jetValue J‖ ^ 2 ∧
    c * ‖F'.jetValue K‖ ≤ ‖F.jetValue J‖ := by
  cases nonempty_fintype κ
  obtain ⟨R', hR', hs'⟩ := hw.isCompact.exists_forall_le' h.contMDiff.continuous.continuousOn hs
  have h0 (x : M) (hx : τ x ≤ R) : w x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hx' => (hs hx').not_ge hx
  have h0' (k : κ) (p : ℝ × (Φ k).Slice) (hp : p ∈ (Φ k).map.source)
      (hpR : (Φ k).sign * p.1 ≤ R) : w ((Φ k).map p) = 0 := h0 _ (h.apply_map k p hp ▸ hpR)
  have hv (k : κ) := (hF' k).isSmooth_pull hK.isSmooth hR (h0' k)
  have hvc (k : κ) : HasCompactSupport fun p => σ ((Φ k).pull w p) :=
    (h.hasCompactSupport_pull hw hR h0 k).comp_left (map_zero σ)
  have hvs (k : κ) : tsupport (fun p => σ ((Φ k).pull w p)) ⊆ {p | R' ≤ (Φ k).sign * p.1} := by
    refine closure_minimal (fun p hp => ?_)
      (isClosed_le continuous_const (continuous_const.mul continuous_fst))
    have hp1 : (Φ k).pull w p ≠ 0 := fun h1 => hp ((congrArg σ h1).trans (map_zero σ))
    have hp2 : p ∈ (Φ k).map.source := mem_of_indicator_ne_zero hp1
    refine (hs' _ (subset_tsupport w fun h1 => hp1 ?_)).trans_eq (h.apply_map k p hp2)
    exact (MetricFrame.End.pull_apply w hp2).trans h1
  have hz (k : κ) := (hv k).cylinder_deriv_zero.add ((hD k).neg_symm.isSmooth (hv k))
  obtain ⟨u, hu, huc, hus, huv⟩ := h.exists_isSmooth hF hR hz
    (fun k => (hv k).hasCompactSupport_deriv_add (hvc k) _) fun k p hp => by
      obtain ⟨q, hq, hqp⟩ := ((hv k).tsupport_deriv_add_subset (hvc k) _ hp).1
      exact hR'.trans_le (hqp ▸ hvs k hq)
  obtain ⟨J, hJ⟩ := hu.exists_isJet huc
  have h1 (x : M) (hx : τ x ≤ 0) : u x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hx' => (hR.trans (hus hx')).not_ge hx
  have h2 := h.norm_sq_jetValue hJ h1
  have h3 := h.norm_sq_jetValue hK fun x hx => h0 x (hx.trans hR.le)
  have h4 (k : κ) := (hD k).neg_symm.mul_integral_le (hv k) (hvc k)
  have h5 (k : κ) (p : ℝ × (Φ k).Slice) :
      ‖(Φ k).pull u p‖ = ‖(F₁ k).cylinder.deriv 0 (fun p => σ ((Φ k).pull w p)) p +
        (-D' k) ((hv k).path p.1) p.2‖ := by
    rw [← huv k p, ρ.norm_map]
  simp only [h5] at h2
  simp only [σ.norm_map] at h4
  refine ⟨J, ?_, (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_⟩
  · rw [inner_eq_sum hL h hR hK h0 hJ huc hus hz huv, h2, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine ((hD k).integral_inner (hz k) (hv k)
      ((hv k).hasCompactSupport_deriv_add (hvc k) _)).trans (congrArg Neg.neg ?_)
    exact integral_congr_ae (ae_of_all _ fun p => (congrArg (fun q : S => ⟪_, q⟫)
      (sub_eq_add_neg _ _)).trans (real_inner_self_eq_norm_sq _))
  · rw [mul_pow, h2, h3, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => h4 k

/-- **The lower bound for the adjoint** on smooth sections with compact support far out. -/
theorem mul_norm_jetValue_le_adjoint {L' : F'.jets →L[ℝ] Lp V 2 T.volume}
    (hLL' : ∀ J K, ⟪L J, F'.jetValue K⟫ = ⟪F.jetValue J, L' K⟫) :
    c * ‖F'.jetValue K‖ ≤ ‖L' K‖ := by
  obtain ⟨J, h1, h2⟩ := exists_jet hL h hF hF' hR hD hc hK hw hs
  refine h2.trans ?_
  obtain h3 | h3 := eq_or_ne ‖F.jetValue J‖ 0
  · rw [h3]
    exact norm_nonneg _
  refine le_of_mul_le_mul_left ?_ ((norm_nonneg _).lt_of_ne' h3)
  rw [← sq, ← neg_neg (‖F.jetValue J‖ ^ 2), ← h1, hLL', ← inner_neg_left, ← norm_neg]
  exact real_inner_le_norm _ _

end IsEndOperator

end FurtherProofs.InstantonKnot
