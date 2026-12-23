/-
Paths of connections with limits on a marked bundle over a closed bifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Trajectory
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.PathsBetween

/-!
# Paths of connections with limits

A smooth path of connections of a marked bundle over a closed bifold may approach two connections
exponentially with all its derivatives in the charts.  Then it is a path between two connections
over the orbifold.

## Main result

* `FurtherProofs.Orbifold.Official.isPathBetween_toForm`
-/

open scoped ContDiff NNReal Quaternion Topology
open Filter GaugeAnalysis InstantonWeb Set
open FurtherProofs.InstantonKnot (IsWeightedOn tendsto_mul_exp)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {K : Set M} {A : BifoldAtlas 3 I M K}
  {P : BifoldBundle A} {B α β γ : FrameOneForm A} {C : ℝ → FrameOneForm A} {J : Set ℝ}

section Bounds

variable (hB : P.IsConnection B)
  (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => C q.1 i q.2 μ) (univ ×ˢ A.domain i))
include hB hs

/-- The derivatives of a path of connections near one of its limits. -/
private theorem derivBoundOn_sub (hγ : P.IsConnection γ)
    (h : IsExpSmall J fun t => ((0 : FrameZeroForm A), C t - γ)) {i : A.Index} (μ : Fin 3)
    {S : Set (Coord 3)} (hS : IsCompact S) (hSi : S ⊆ A.domain i) (m : ℕ) :
    DerivBoundOn m (fun _ => 1) (fun z : ℝ × Coord 3 => (C z.1 - B) i z.2 μ) (J ×ˢ S) := by
  obtain ⟨δ, hδ, h⟩ := h
  have hO : IsOpen ((univ : Set ℝ) ×ˢ A.domain i) := isOpen_univ.prod (A.isOpen_domain i)
  have h0 {γ : FrameOneForm A} (hγ : P.IsConnection γ) :
      ContDiffOn ℝ ∞ (fun z : ℝ × Coord 3 => γ i z.2 μ) (univ ×ˢ A.domain i) :=
    (hγ.1 i μ).comp contDiffOn_snd fun _ hq => hq.2
  have h1 : DerivBoundOn m (fun _ => 1) (fun z : ℝ × Coord 3 => (C z.1 - γ) i z.2 μ) (J ×ˢ S) := by
    refine ⟨fun k _ => ?_⟩
    obtain ⟨c, hc⟩ := h i S hS hSi k
    refine ⟨|c|, fun z hz => ((hc z.1 hz.1 z.2 hz.2).2 μ).trans ?_⟩
    exact mul_le_mul (le_abs_self c) (Real.exp_le_one_iff.2 (by
      nlinarith [abs_nonneg z.1])) (Real.exp_pos _).le (abs_nonneg c)
  have h2 : DerivBoundOn m (fun _ => 1) (fun z : ℝ × Coord 3 => (γ - B) i z.2 μ) (J ×ˢ S) := by
    refine .of_invariant hO ((h0 hγ).sub (h0 hB)) (K := {0} ×ˢ S) (isCompact_singleton.prod hS)
      (fun z hz => ⟨mem_univ _, hSi hz.2⟩) fun z hz => ⟨(z.1, 0), ⟨sub_self _, ?_⟩, fun y => ?_⟩
    · simpa using hz.2
    · simp
  refine ((h1.add hO (prod_mono (subset_univ J) hSi) ((hs i μ).sub (h0 hγ))
    ((h0 hγ).sub (h0 hB)) h2).congr_eventuallyEq fun z _ => .of_forall fun z => ?_)
  exact (sub_add_sub_cancel (C z.1 i z.2 μ) (γ i z.2 μ) (B i z.2 μ)).symm

/-- **The derivatives of a path of connections with limits** are bounded. -/
private theorem isWeightedOn_sub (hα : P.IsConnection α) (hβ : P.IsConnection β)
    (h₀ : IsExpSmall (Iic 0) fun t => ((0 : FrameZeroForm A), C t - α))
    (h₁ : IsExpSmall (Ici 0) fun t => ((0 : FrameZeroForm A), C t - β)) (i : A.Index) (μ : Fin 3) :
    IsWeightedOn (fun _ => 1) (A.domain i) fun z : ℝ × Coord 3 => (C z.1 - B) i z.2 μ := by
  refine ⟨(hs i μ).sub ((hB.1 i μ).comp contDiffOn_snd fun _ hq => hq.2), fun S hS hSi m =>
    ⟨fun k hk => ?_⟩⟩
  obtain ⟨c, hc⟩ := (derivBoundOn_sub hB hs hα h₀ μ hS hSi m).exists_bound k hk
  obtain ⟨d, hd⟩ := (derivBoundOn_sub hB hs hβ h₁ μ hS hSi m).exists_bound k hk
  refine ⟨max c d, fun z hz => ?_⟩
  rw [mul_one]
  rcases le_total z.1 0 with h | h
  · exact (hc z ⟨h, hz.2⟩).trans ((mul_one c).trans_le (le_max_left c d))
  · exact (hd z ⟨h, hz.2⟩).trans ((mul_one d).trans_le (le_max_right c d))

end Bounds

variable [CompactSpace M] [T2Space M] (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i))

include ho in
/-- Paths of connections tend uniformly to their limits. -/
private theorem tendstoUniformly_toForm (hγ : P.IsConnection γ) (hC : ∀ t, P.IsConnection (C t))
    (h : IsExpSmall J fun t => ((0 : FrameZeroForm A), C t - γ)) {l : Filter ℝ} (hJ : J ∈ l)
    (hl : Tendsto (fun t : ℝ => |t|) l atTop) :
    TendstoUniformly (fun t => toForm g hA (C t - B)) (toForm g hA (γ - B)) l := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨c, hc⟩ := exists_norm_toForm_le_mul g ho hA hγ (b := fun t : J => C t - γ)
    (fun t => isOneForm_sub (hC t) hγ) (e := fun t => Real.exp (-δ * |(t : ℝ)|))
    (fun t => (Real.exp_pos _).le) fun i S hS hSi => by
      obtain ⟨c, hc⟩ := h i S hS hSi 0
      refine ⟨c, fun t x hx μ => ?_⟩
      have h2 := (hc t t.2 x hx).2 μ
      rwa [norm_iteratedFDeriv_zero] at h2
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  filter_upwards [hJ, ((tendsto_mul_exp hδ c).comp hl).eventually_lt_const hε] with t ht h1 x
  rw [dist_eq_norm, norm_sub_rev]
  have h2 : toForm g hA (C t - B) x - toForm g hA (γ - B) x = toForm g hA (C t - γ) x := by
    rw [← Pi.sub_apply, ← toForm_sub, sub_sub_sub_cancel_right]
  exact h2 ▸ (hc ⟨t, ht⟩ x).trans_lt h1

/-- **Paths of connections with limits** over the orbifold. -/
theorem isPathBetween_toForm [MeasurableSpace M] [BorelSpace M] (hB : P.IsConnection B)
    (hα : P.IsConnection α) (hβ : P.IsConnection β) (hC : ∀ t, P.IsConnection (C t))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => C q.1 i q.2 μ) (univ ×ˢ A.domain i))
    (h₀ : IsExpSmall (Iic 0) fun t => ((0 : FrameZeroForm A), C t - α))
    (h₁ : IsExpSmall (Ici 0) fun t => ((0 : FrameZeroForm A), C t - β)) :
    (quaternionBundle g ho hA hB).IsPathBetween (toForm g hA (α - B)) (toForm g hA (β - B))
      fun t => toForm g hA (C t - B) where
  isConnectionPath := isConnectionPath_toForm g ho hA hB hC hs
  exists_orderSize_le m := by
    let u (t : ℝ) : pairForms P := ⟨(0, C t - B), (pairForms P).zero_mem.1, isOneForm_sub (hC t) hB⟩
    have h1 := (isReadingPath_pairEquiv_iff g ho hA hB (w := fun _ => 1) (u := u)
      fun _ => zero_le_one).2 fun i => ⟨.zero, isWeightedOn_sub hB hs hα hβ h₀ h₁ i⟩
    obtain ⟨h2, h3⟩ := (MetricBundle.isReadingPath_iff fun _ => zero_le_one).1 h1
    obtain ⟨c, hc⟩ := h3 m
    have h4 := (isParallel_sndL.comp (MetricBundle.isParallel_subtype
      ((quaternionBundle g ho hA hB).isInvariant_imaginary.prod
        (quaternionBundle g ho hA hB).isInvariant_imaginary.forms))).cylinder
    refine ⟨c, fun q => (h4.orderSize_le (fun v => ?_) m h2 q).trans ((hc q).trans_eq ?_)⟩
    · exact WithLp.norm_snd_le _ v.1
    · simp
  isConnection_left := isConnection_toForm g ho hA hB (isOneForm_sub hα hB)
  isConnection_right := isConnection_toForm g ho hA hB (isOneForm_sub hβ hB)
  tendsto_left := tendstoUniformly_toForm g ho hA hα hC h₀ (Iic_mem_atBot 0)
    tendsto_abs_atBot_atTop
  tendsto_right := tendstoUniformly_toForm g ho hA hβ hC h₁ (Ici_mem_atTop 0)
    tendsto_abs_atTop_atTop

end FurtherProofs.Orbifold.Official
