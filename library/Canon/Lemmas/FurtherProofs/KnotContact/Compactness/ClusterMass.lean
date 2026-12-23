/-
The mass of a cluster: its energy and the actions of its small ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LimitSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Stokes

/-!
# The mass of a cluster

The energy between the half circles of a cluster, together with the positive actions of small ends
at their centres, is a measure on the plane.  By Stokes its value on a half disc whose half circle
does not meet the small ones is the action of the half circle minus the negative actions inside, up
to an error that tends to zero.

## Main definitions

* `KnotContact.Compactness.clusterMass`: the measure.
* `KnotContact.Compactness.inflow`: the negative actions in a half disc.
* `KnotContact.Compactness.totalMass`: the limit of the total mass.

## Main results

* `KnotContact.Compactness.IsCluster.exists_mass_error`: the mass of half discs.
* `KnotContact.Compactness.IsCluster.tendsto_mass`: the total mass.
-/

open Set Filter Topology MeasureTheory Metric

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 𝒯₀ : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {κ : Type}
  [Fintype κ] {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x ρ : ℕ → ℝ} {c : ι} {p r : ℕ → κ → ℝ}
  {e : κ → ι} {n : ℕ}

/-- The energy between the half circles, and the positive actions of small ends at their centres. -/
def clusterMass (V : Cylinders ι) (T : ℕ → Target) (u : ℕ → ℂ → Phase) (x ρ : ℕ → ℝ)
    (p r : ℕ → κ → ℝ) (e : κ → ι) (n : ℕ) : Measure ℂ :=
  (volume.restrict ((ball (x n : ℂ) (ρ n) \ ⋃ i, closedBall (p n i : ℂ) (r n i)) ∩
      upperHalf)).withDensity (fun z => ENNReal.ofReal ((T n).density upperHalf (u n) z)) +
    ∑ i, ENNReal.ofReal (V.action (e i)) • Measure.dirac (p n i : ℂ)

theorem clusterMass_apply {s : Set ℂ} (hs : MeasurableSet s) :
    clusterMass V T u x ρ p r e n s = (T n).energy upperHalf
        (s ∩ (ball (x n : ℂ) (ρ n) \ ⋃ i, closedBall (p n i : ℂ) (r n i))) (u n) +
      ∑ i, ENNReal.ofReal (V.action (e i)) * s.indicator 1 (p n i : ℂ) := by
  rw [clusterMass, Measure.add_apply, withDensity_apply _ hs, Measure.restrict_restrict hs,
    Measure.finsetSum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul, Target.energy, inter_assoc]

theorem ofReal_action_le_clusterMass {s : Set ℂ} (hs : MeasurableSet s) {i : κ}
    (hi : (p n i : ℂ) ∈ s) :
    ENNReal.ofReal (V.action (e i)) ≤ clusterMass V T u x ρ p r e n s := by
  rw [clusterMass_apply hs]
  refine le_add_left ((le_of_eq ?_).trans
    (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)))
  simp [hi]

/-- The mass of a point. -/
theorem clusterMass_singleton_lt {m : ℝ} (hp : Function.Injective (p n)) (hm : 0 < m) {a : ℂ}
    (hi : ∀ i, (p n i : ℂ) = a → V.action (e i) < m) :
    clusterMass V T u x ρ p r e n {a} < ENNReal.ofReal m := by
  have h0 : (T n).energy upperHalf
      ({a} ∩ (ball (x n : ℂ) (ρ n) \ ⋃ i, closedBall (p n i : ℂ) (r n i))) (u n) = 0 :=
    setLIntegral_measure_zero _ _ (measure_mono_null
      (inter_subset_left.trans inter_subset_left) (measure_singleton a))
  rw [clusterMass_apply (measurableSet_singleton a), h0, zero_add]
  by_cases h1 : ∃ i, (p n i : ℂ) = a
  · obtain ⟨i, rfl⟩ := h1
    rw [Finset.sum_eq_single i]
    · simpa [ENNReal.ofReal_lt_ofReal_iff hm] using hi i rfl
    · intro j _ hj
      rw [indicator_of_notMem, mul_zero]
      exact fun h => hj (hp (Complex.ofReal_injective h))
    · exact fun h => (h (Finset.mem_univ i)).elim
  · rw [Finset.sum_eq_zero]
    · simpa using hm
    · intro j _
      rw [indicator_of_notMem, mul_zero]
      exact fun h => h1 ⟨j, h⟩

theorem clusterMass_univ (hp : ∀ i, |p n i - x n| < ρ n) : clusterMass V T u x ρ p r e n univ =
    clusterMass V T u x ρ p r e n (ball (x n : ℂ) (ρ n)) := by
  have h1 : ∀ i, (p n i : ℂ) ∈ ball (x n : ℂ) (ρ n) := fun i => by
    rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real]
    exact hp i
  rw [clusterMass_apply .univ, clusterMass_apply measurableSet_ball, univ_inter,
    ← inter_sdiff_assoc, inter_self]
  simp [h1]

/-- The sum of the negative actions of the small ends whose centres `p i` lie in the half disc of
radius `τ` about `b`, with the opposite sign. -/
def inflow (V : Cylinders ι) (p : κ → ℝ) (e : κ → ι) (b τ : ℝ) : ℝ :=
  ∑ i with |p i - b| < τ, (V.action (e i))⁻

/-- The action of the large end of a cluster minus the negative actions of the small ones. -/
def totalMass (V : Cylinders ι) (c : ι) (e : κ → ι) : ℝ :=
  V.action c + ∑ i, (V.action (e i))⁻

/-- If all centres of negative actions lie in the half disc, its inflow is the whole one. -/
theorem inflow_eq {q : κ → ℝ} {b τ : ℝ} (h : ∀ i, V.action (e i) < 0 → |q i - b| < τ) :
    inflow V q e b τ = ∑ i, (V.action (e i))⁻ :=
  Finset.sum_filter_of_ne fun i _ hi => h i (not_le.1 fun h0 => hi (negPart_of_nonneg h0))

/-- If no centre of a negative action lies in the half disc, nothing flows in. -/
theorem inflow_eq_zero {q : κ → ℝ} {b τ : ℝ} (h : ∀ i, V.action (e i) < 0 → τ ≤ |q i - b|) :
    inflow V q e b τ = 0 :=
  Finset.sum_eq_zero fun i hi => negPart_of_nonneg
    (not_lt.1 fun h0 => (h i h0).not_gt (Finset.mem_filter.1 hi).2)

/-- The mass of a half disc is the action of its half circle minus the negative actions inside, up
to the differences between the actions of the small half circles and those of the ends. -/
theorem abs_toReal_clusterMass_sub_le (h : IsFamily 𝒯) (hL : IsLagrangianCone L) (hT : T n ∈ 𝒯)
    (hu : IsCurve (T n).acs L upperHalf
      (ball (x n : ℂ) (2 * ρ n) \ ⋃ i, closedBall (p n i : ℂ) (r n i / 2)) (u n)) (hρ : 0 < ρ n)
    (hr : ∀ i, 0 < r n i) (hap : ∀ i j, i ≠ j → r n i + r n j < |p n i - p n j|) {b τ : ℝ}
    (hτ : 0 < τ) (hb : |b - x n| + τ ≤ ρ n)
    (hoff : ∀ i, |p n i - b| + r n i < τ ∨ τ + r n i < |p n i - b|) :
    clusterMass V T u x ρ p r e n (ball (b : ℂ) τ) ≠ ⊤ ∧
      |(clusterMass V T u x ρ p r e n (ball (b : ℂ) τ)).toReal -
        ((T n).halfAction (u n) b τ + inflow V (p n) e b τ)| ≤
          ∑ i, |V.action (e i) - (T n).halfAction (u n) (p n i) (r n i)| := by
  classical
  have hdist : ∀ a c : ℝ, dist (a : ℂ) c = |a - c| := fun a c => by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  set I := {i // |p n i - b| + r n i < τ}
  have hout : ∀ i, ¬ |p n i - b| + r n i < τ → ∀ z ∈ closedBall (b : ℂ) τ,
      r n i < dist z (p n i) := by
    intro i hi z hz
    have h1 := (hoff i).resolve_left hi
    have h2 := dist_triangle_left (p n i : ℂ) b z
    rw [hdist] at h2
    rw [mem_closedBall] at hz
    linarith
  obtain ⟨h1, h2⟩ := h.energy_eq hL hT hu (κ := I) (x := b) (r := τ) (p := fun i => p n i)
    (s := fun i => r n i) hτ (fun i => hr i) (fun i => i.2)
    (fun i j hij => hap i j fun hh => hij (Subtype.ext hh)) (by
      rintro z ⟨⟨hz, hz'⟩, -⟩
      refine ⟨?_, fun hz2 => ?_⟩
      · have h2 := dist_triangle z b (x n)
        rw [hdist] at h2
        rw [mem_closedBall] at hz
        rw [mem_ball]
        linarith
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hz2
        rw [mem_closedBall] at hi
        by_cases hi2 : |p n i - b| + r n i < τ
        · exact hz' (mem_iUnion.2 ⟨⟨i, hi2⟩, mem_ball.2 (by linarith [hr i])⟩)
        · linarith [hout i hi2 z hz, hr i])
  have hset : ball (b : ℂ) τ ∩ (ball (x n : ℂ) (ρ n) \ ⋃ i, closedBall (p n i : ℂ) (r n i)) =
      ball (b : ℂ) τ \ ⋃ i : I, closedBall (p n i : ℂ) (r n i) := by
    ext z
    simp only [mem_inter_iff, Set.mem_sdiff, mem_iUnion, not_exists]
    refine ⟨fun hz => ⟨hz.1, fun i => hz.2.2 i⟩, fun hz => ⟨hz.1, ?_, fun i => ?_⟩⟩
    · have h3 := dist_triangle z b (x n)
      rw [hdist] at h3
      have h4 := mem_ball.1 hz.1
      rw [mem_ball]
      linarith
    · by_cases hi : |p n i - b| + r n i < τ
      · exact hz.2 ⟨i, hi⟩
      · rw [mem_closedBall, not_le]
        exact hout i hi z (ball_subset_closedBall hz.1)
  have hI : ∀ f : κ → ℝ, ∑ i : I, f i = ∑ i with |p n i - b| + r n i < τ, f i := fun f =>
    (Finset.sum_subtype _ (by simp) f).symm
  have hsum : ∑ i, ENNReal.ofReal (V.action (e i)) * (ball (b : ℂ) τ).indicator 1 (p n i : ℂ) =
      ENNReal.ofReal (∑ i : I, (V.action (e i))⁺) := by
    rw [hI fun i => (V.action (e i))⁺, ENNReal.ofReal_sum_of_nonneg fun i _ => posPart_nonneg _,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [indicator_of_mem (by rw [mem_ball, hdist]; linarith [hr i]), Pi.one_apply, mul_one]
      simp [posPart_def]
    · rw [indicator_of_notMem, mul_zero]
      rw [mem_ball, hdist, not_lt]
      linarith [(hoff i).resolve_left hi, hr i]
  have hin : inflow V (p n) e b τ = ∑ i : I, (V.action (e i))⁻ := by
    rw [hI fun i => (V.action (e i))⁻, inflow]
    refine Finset.sum_congr (Finset.filter_congr fun i _ => ⟨fun hi => ?_, fun hi => ?_⟩)
      fun _ _ => rfl
    · exact (hoff i).resolve_right fun h1 => by linarith [hr i]
    · linarith [hr i]
  have hA : 0 ≤ ∑ i : I, (V.action (e i))⁺ := Finset.sum_nonneg fun i _ => posPart_nonneg _
  rw [clusterMass_apply measurableSet_ball, hset, h2, hsum,
    ← ENNReal.ofReal_add (sub_nonneg.2 h1) hA]
  refine ⟨ENNReal.ofReal_ne_top, ?_⟩
  have h3 : (T n).halfAction (u n) b τ - ∑ i : I, (T n).halfAction (u n) (p n i) (r n i) +
      ∑ i : I, (V.action (e i))⁺ - ((T n).halfAction (u n) b τ + ∑ i : I, (V.action (e i))⁻) =
        ∑ i with |p n i - b| + r n i < τ,
          (V.action (e i) - (T n).halfAction (u n) (p n i) (r n i)) := by
    have h4 : ∑ i : I, (V.action (e i))⁺ - ∑ i : I, (V.action (e i))⁻ =
        ∑ i : I, V.action (e i) := by
      simp only [← Finset.sum_sub_distrib, posPart_sub_negPart]
    rw [← hI fun i => V.action (e i) - (T n).halfAction (u n) (p n i) (r n i),
      Finset.sum_sub_distrib, ← h4]
    ring
  rw [ENNReal.toReal_ofReal (add_nonneg (sub_nonneg.2 h1) hA), hin, h3]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)

namespace IsCluster

theorem eventually_apart (hc : IsCluster 𝒯 L R V T u x ρ c p r e) (Λ : ℝ) :
    ∀ᶠ n in atTop, ∀ i j, i ≠ j → Λ * (r n i + r n j) < |p n i - p n j| := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  by_cases hij : i = j
  · exact .of_forall fun n h => (h hij).elim
  filter_upwards [hc.apart i j hij (Λ + 1)] with n hn _
  linarith [hc.size_pos n i, hc.size_pos n j]

theorem eventually_inside (hc : IsCluster 𝒯 L R V T u x ρ c p r e) (Λ : ℝ) :
    ∀ᶠ n in atTop, ∀ i, Λ * (|p n i - x n| + r n i) < ρ n := by
  refine eventually_all.2 fun i => ?_
  filter_upwards [hc.inside i (Λ + 1)] with n hn
  linarith [hc.size_pos n i, abs_nonneg (p n i - x n)]

/-- **The mass of half discs.**  If a half circle does not meet the small ones, its action minus the
negative actions inside is the mass of its half disc, up to an error that tends to zero. -/
theorem exists_mass_error (h : IsLimitSetting 𝒯 𝒯₀ L R V T)
    (hc : IsCluster 𝒯 L R V T u x ρ c p r e) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ b τ : ℝ, 0 < τ → |b - x n| + τ ≤ ρ n →
      (∀ i, |p n i - b| + r n i < τ ∨ τ + r n i < |p n i - b|) →
        clusterMass V T u x ρ p r e n (ball (b : ℂ) τ) ≠ ⊤ ∧
          |(clusterMass V T u x ρ p r e n (ball (b : ℂ) τ)).toReal -
            ((T n).halfAction (u n) b τ + inflow V (p n) e b τ)| ≤ ε n := by
  refine ⟨fun n => ∑ i, |V.action (e i) - (T n).halfAction (u n) (p n i) (r n i)|, ?_, ?_⟩
  · have h1 : ∀ i, Tendsto (fun n => |V.action (e i) - (T n).halfAction (u n) (p n i) (r n i)|)
        atTop (𝓝 0) := fun i => by
      simpa using ((hc.ends_action i 1 one_pos).const_sub (V.action (e i))).abs
    simpa using tendsto_finsetSum Finset.univ fun i _ => h1 i
  · filter_upwards [hc.isBoundedCurve 2 one_le_two, hc.eventually_apart 1]
      with n hn hn1 b τ hτ hb hoff
    exact abs_toReal_clusterMass_sub_le h.isFamily h.isLagrangianCone (hc.mem n) hn.toIsCurve
      (hc.radius_pos n) (hc.size_pos n) (fun i j hij => by simpa using hn1 i j hij) hτ hb hoff

/-- The limit of the total mass of a cluster. -/
theorem tendsto_mass (h : IsLimitSetting 𝒯 𝒯₀ L R V T) (hc : IsCluster 𝒯 L R V T u x ρ c p r e) :
    (∀ᶠ n in atTop, clusterMass V T u x ρ p r e n univ ≠ ⊤) ∧
      Tendsto (fun n => (clusterMass V T u x ρ p r e n univ).toReal) atTop
        (𝓝 (totalMass V c e)) := by
  obtain ⟨ε, hε, hmass⟩ := hc.exists_mass_error h
  have h1 : ∀ᶠ n in atTop, clusterMass V T u x ρ p r e n univ ≠ ⊤ ∧
      |(clusterMass V T u x ρ p r e n univ).toReal -
        ((T n).halfAction (u n) (x n) (ρ n) + ∑ i, (V.action (e i))⁻)| ≤ ε n := by
    filter_upwards [hmass, hc.eventually_inside 1] with n hn hn1
    have h2 : ∀ i, |p n i - x n| + r n i < ρ n := fun i => by simpa using hn1 i
    have h3 : ∀ i, |p n i - x n| < ρ n := fun i => by linarith [h2 i, hc.size_pos n i]
    rw [clusterMass_univ h3, ← inflow_eq fun i _ => h3 i]
    exact hn _ _ (hc.radius_pos n) (by simp) fun i => Or.inl (h2 i)
  refine ⟨h1.mono fun n hn => hn.1, ?_⟩
  have h2 : Tendsto (fun n => (clusterMass V T u x ρ p r e n univ).toReal -
      ((T n).halfAction (u n) (x n) (ρ n) + ∑ i, (V.action (e i))⁻)) atTop (𝓝 0) :=
    squeeze_zero_norm' (h1.mono fun n hn => hn.2) hε
  have h3 := h2.add ((hc.top_action 1 one_pos).add_const (∑ i, (V.action (e i))⁻))
  simpa only [one_mul, sub_add_cancel, zero_add, totalMass] using h3

end IsCluster

end KnotContact.Compactness
