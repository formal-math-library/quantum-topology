/-
Chains of first exits are what is left of a convergence to a broken trajectory when the paths may
leave the points between the exits.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.ExitChain
import Canon.Published2.BrokenTrajectory
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Chains of first exits and broken trajectories

The proofs find a limit of paths in a metric space as a chain of first exits: the members of the
chain are limits of translates of the paths, each runs from one point to the next and is at a
prescribed distance from its first point at time zero.  A convergence to a broken trajectory asks
in addition that the paths stay near the points between the members of the chain.

## Main results

* `Published2.Links.ExitChain.convergesToBroken_iff`: a sequence converges to the broken trajectory
  with given components exactly when these form a chain of first exits and the paths stay near its
  points between the exits.
* `Published2.Links.ExitChain.eventually_exists_isExitChain`: a sequence that converges to a broken
  trajectory has, for every small radius, a chain of first exits through the same points, with the
  same components up to translation.
-/

open Filter Set Topology

open FloerAnalysis Published2.BrokenTrajectory

namespace Published2.Links.ExitChain

variable {P : Type*} [MetricSpace P]

/-- Paths that converge jointly in their number and in the time have a continuous limit, to which
they converge locally uniformly. -/
theorem tendstoLocallyUniformly_and_continuous {u : ℕ → ℝ → P} {w : ℝ → P}
    (h : ∀ t, Tendsto (fun p : ℕ × ℝ => u p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 (w t))) :
    TendstoLocallyUniformly u w atTop ∧ Continuous w := by
  have hnear : ∀ t, ∀ ε > 0, ∃ V ∈ 𝓝 t, (∀ s ∈ V, dist (w s) (w t) ≤ ε) ∧
      ∀ᶠ n in atTop, ∀ s ∈ V, dist (u n s) (w t) < ε := by
    intro t ε hε
    obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 (Metric.tendsto_nhds.1 (h t) ε hε)
    refine ⟨{s | B s}, hB, fun s hs => ?_, hA.mono fun n hn s hs => hAB hn hs⟩
    have hs' : Tendsto (fun n => u n s) atTop (𝓝 (w s)) :=
      (h s).comp (tendsto_id.prodMk tendsto_const_nhds)
    exact le_of_tendsto (hs'.dist tendsto_const_nhds) (hA.mono fun n hn => (hAB hn hs).le)
  refine ⟨Metric.tendstoLocallyUniformly_iff.2 fun ε hε t => ?_,
    continuous_iff_continuousAt.2 fun t => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  · obtain ⟨V, hV, h1, h2⟩ := hnear t (ε / 2) (half_pos hε)
    refine ⟨V, hV, h2.mono fun n hn s hs => ?_⟩
    linarith [h1 s hs, hn s hs, dist_triangle_right (w s) (u n s) (w t)]
  · obtain ⟨V, hV, h1, -⟩ := hnear t (ε / 2) (half_pos hε)
    filter_upwards [hV] with s hs
    linarith [h1 s hs]

/-- Continuous paths that converge locally uniformly converge jointly in their number and in the
time. -/
theorem tendsto_of_tendstoLocallyUniformly {u : ℕ → ℝ → P} {w : ℝ → P} (hu : ∀ n, Continuous (u n))
    (h : TendstoLocallyUniformly u w atTop) (t : ℝ) :
    Tendsto (fun p : ℕ × ℝ => u p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 (w t)) := by
  have hw := h.continuous (Eventually.of_forall hu).frequently
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨V, hV, h1⟩ := Metric.tendstoLocallyUniformly_iff.1 h (ε / 2) (half_pos hε) t
  refine eventually_prod_iff.2 ⟨_, h1, _, inter_mem hV
    (Metric.tendsto_nhds.1 (hw.tendsto t) (ε / 2) (half_pos hε)), fun {n} hn {s} hs => ?_⟩
  have h2 : dist (w s) (w t) < ε / 2 := hs.2
  linarith [hn s hs.1, dist_triangle_left (u n s) (w t) (w s)]

variable {γ : ℕ → ℝ → P} {E : ℕ → ℝ → ℝ → ℝ} {N : Set (ℝ → P)} {F : (ℝ → P) → ℝ → ℝ → ℝ}
  {m : ℕ} {g : ℕ → P} {v : ℕ → ℝ → P} {ρ : ℝ}

/-- The components of a broken trajectory, translated to be at the distance `ρ` from their first
points at time zero, form a chain of first exits.  The members of the chain are taken from any set
that has these translates, and the energies are any that are lower semicontinuous along translates
of the paths. -/
theorem isExitChain (τ : ℕ → ℕ → ℝ) (s : ℕ → ℝ)
    (hgap : ∀ i, i + 1 < m → Tendsto (fun n => τ (i + 1) n - τ i n) atTop atTop)
    (hlim : ∀ i < m, TendstoLocallyUniformly (fun n t => γ n (τ i n + t)) (v i) atTop)
    (hbot : ∀ i < m, Tendsto (v i) atBot (𝓝 (g i)))
    (htop : ∀ i < m, Tendsto (v i) atTop (𝓝 (g (i + 1))))
    (hN : ∀ i < m, (fun t => v i (s i + t)) ∈ N) (hs : ∀ i < m, dist (v i (s i)) (g i) = ρ)
    (hE : ∀ (τ : ℕ → ℝ) (w : ℝ → P),
      TendstoLocallyUniformly (fun n t => γ n (τ n + t)) w atTop →
        ∀ a b c, a ≤ b → c < F w a b → ∀ᶠ n in atTop, c < E n (τ n + a) (τ n + b)) :
    IsExitChain γ E N F ρ m g (fun i n => τ i n + s i) fun i t => v i (s i + t) := by
  have hlim' : ∀ i < m, TendstoLocallyUniformly (fun n t => γ n (τ i n + s i + t))
      (fun t => v i (s i + t)) atTop := fun i hi => by
    simpa only [Function.comp_def, add_assoc] using
      (hlim i hi).comp (fun t => s i + t) (continuous_const_add (s i))
  exact ⟨fun i hi => by
      simpa only [add_sub_add_comm] using (hgap i hi).atTop_add tendsto_const_nhds, hlim', hN,
    fun i hi => (hbot i hi).comp (tendsto_atBot_add_const_left _ _ tendsto_id),
    fun i hi => (htop i hi).comp (tendsto_atTop_add_const_left _ _ tendsto_id),
    fun i hi => by simpa using hs i hi, fun i hi => hE _ _ (hlim' i hi)⟩

/-- The times along which paths on the line converge to the components of a broken trajectory: they
drift apart, the components are continuous and limits of the translates of the paths, locally
uniformly, and the paths stay near the points between the times. -/
theorem exists_times
    (h : ConvergesToBroken (fun _ => univ) γ (fun i : Fin (m + 1) => g i) fun i : Fin m => v i) :
    ∃ τ : ℕ → ℕ → ℝ, (∀ i, i + 1 < m → Tendsto (fun n => τ (i + 1) n - τ i n) atTop atTop) ∧
      (∀ i < m, TendstoLocallyUniformly (fun n t => γ n (τ i n + t)) (v i) atTop) ∧
      (∀ i < m, Continuous (v i)) ∧
      ∀ i ≤ m, ∀ U ∈ 𝓝 (g i), ∃ T, ∀ᶠ n in atTop, ∀ t, (∀ j < i, τ j n + T ≤ t) →
        (∀ j, i ≤ j → j < m → t ≤ τ j n - T) → γ n t ∈ U := by
  obtain ⟨-, -, τ, hgap, -, hlim, hnear⟩ := h
  have hσ : ∀ (i : ℕ) (hi : i < m) (n : ℕ),
      (if hi : i < m then τ ⟨i, hi⟩ n else 0) = τ ⟨i, hi⟩ n := fun i hi n => dif_pos hi
  have hloc : ∀ i : Fin m, TendstoLocallyUniformly (fun n t => γ n (τ i n + t)) (v i) atTop ∧
      Continuous (v i) := fun i => tendstoLocallyUniformly_and_continuous fun t => by
    simpa only [add_comm] using hlim i t
  refine ⟨fun i n => if hi : i < m then τ ⟨i, hi⟩ n else 0, fun i hi => ?_, fun i hi => ?_,
    fun i hi => (hloc ⟨i, hi⟩).2, fun i hi U hU => ?_⟩
  · simpa only [hσ _ hi, hσ _ (Nat.lt_of_succ_lt hi)] using
      hgap ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ (Nat.lt_succ_self i)
  · simpa only [hσ _ hi] using (hloc ⟨i, hi⟩).1
  · obtain ⟨T, hT⟩ := hnear ⟨i, Nat.lt_succ_of_le hi⟩ U hU
    refine ⟨T, hT.mono fun n hn t h1 h2 => hn t (mem_univ t) (fun j hj => ?_) fun j hj => ?_⟩
    · simpa only [hσ _ j.2] using h1 j hj
    · simpa only [hσ _ j.2] using h2 j hj j.2

/-- Continuous paths on the line converge to the broken trajectory with the components
`v 0, …, v (m - 1)` through the points `g 0, …, g m`, where `v i` is at the positive distance `ρ`
from `g i` at time zero, exactly when these components form a chain of first exits for some times
and the paths stay near the points between these times.  The members of the chain are taken from any
set that has the components, and the energies are any that are lower semicontinuous along
translates. -/
theorem convergesToBroken_iff (hγ : ∀ n, Continuous (γ n)) (hρ : 0 < ρ)
    (hN : ∀ i < m, v i ∈ N) (hv : ∀ i < m, dist (v i 0) (g i) = ρ)
    (hE : ∀ (τ : ℕ → ℝ) (w : ℝ → P),
      TendstoLocallyUniformly (fun n t => γ n (τ n + t)) w atTop →
        ∀ a b c, a ≤ b → c < F w a b → ∀ᶠ n in atTop, c < E n (τ n + a) (τ n + b)) :
    ConvergesToBroken (fun _ => univ) γ (fun i : Fin (m + 1) => g i) (fun i : Fin m => v i) ↔
      ∃ τ, IsExitChain γ E N F ρ m g τ v ∧ ∀ i ≤ m, ∀ U ∈ 𝓝 (g i), ∃ T, ∀ᶠ n in atTop, ∀ t,
        (∀ j < i, τ j n + T ≤ t) → (∀ j, i ≤ j → j < m → t ≤ τ j n - T) → γ n t ∈ U := by
  constructor
  · intro h
    obtain ⟨τ, hgap, hlim, -, hnear⟩ := exists_times h
    have hc := isExitChain τ (fun _ => 0) hgap hlim (fun i hi => (h.2.1 ⟨i, hi⟩).2.1)
      (fun i hi => (h.2.1 ⟨i, hi⟩).2.2) (fun i hi => by simpa using hN i hi) hv hE
    exact ⟨τ, by simpa using hc, hnear⟩
  · rintro ⟨τ, hc, hnear⟩
    refine ⟨fun n => ordConnected_univ, fun i => ⟨?_, hc.tendsto_atBot i i.2,
      hc.tendsto_atTop i i.2⟩, fun i => τ i, fun i j hij => ?_, fun i T => by simp, fun i t => ?_,
      fun i U hU => ?_⟩
    · by_contra! hne
      have h1 : Tendsto (v i) atBot (𝓝 (v i 0)) :=
        tendsto_const_nhds.congr fun t => hne 0 t
      have h2 := hv i i.2
      rw [tendsto_nhds_unique h1 (hc.tendsto_atBot i i.2), dist_self] at h2
      exact hρ.ne h2
    · refine tendsto_atTop_mono' _ ?_ (hc.gap i (by omega))
      filter_upwards [hc.eventually_le (i := i + 1) (j := j) (by omega) j.2] with n hn
      linarith
    · have h1 := tendsto_of_tendstoLocallyUniformly
        (fun n => (hγ n).comp (continuous_const_add (τ i n))) (hc.tendsto i i.2) t
      exact h1.congr fun p => congrArg (γ p.1) (add_comm _ _)
    · obtain ⟨T, hT⟩ := hnear i (Nat.le_of_lt_succ i.2) U hU
      refine ⟨T, hT.mono fun n hn t _ h1 h2 => hn t (fun j hj => ?_) fun j hj hjm => ?_⟩
      · exact h1 ⟨j, by omega⟩ hj
      · exact h2 ⟨j, hjm⟩ hj

/-- Paths on the line that converge to a broken trajectory have, for every small radius `ρ`, a chain
of first exits through the same points, the members of which are translates of the components. -/
theorem eventually_exists_isExitChain
    (h : ConvergesToBroken (fun _ => univ) γ (fun i : Fin (m + 1) => g i) fun i : Fin m => v i)
    (hN : ∀ i < m, ∀ s, (fun t => v i (s + t)) ∈ N)
    (hE : ∀ (τ : ℕ → ℝ) (w : ℝ → P),
      TendstoLocallyUniformly (fun n t => γ n (τ n + t)) w atTop →
        ∀ a b c, a ≤ b → c < F w a b → ∀ᶠ n in atTop, c < E n (τ n + a) (τ n + b)) :
    ∀ᶠ ρ in 𝓝[>] 0, ∃ (τ : ℕ → ℕ → ℝ) (s : ℕ → ℝ),
      IsExitChain γ E N F ρ m g τ fun i t => v i (s i + t) := by
  obtain ⟨τ, hgap, hlim, hcont, -⟩ := exists_times h
  have hfar : ∀ i, ∃ t, i < m → v i t ≠ g i := fun i => by
    by_cases hi : i < m
    · obtain ⟨s, t, hst⟩ := (h.2.1 ⟨i, hi⟩).1
      by_contra! hne
      exact hst ((hne s).2.trans (hne t).2.symm)
    · exact ⟨0, fun h => absurd h hi⟩
  choose t ht using hfar
  filter_upwards [(finite_Iio m).eventually_all.2 fun i hi =>
    Ioo_mem_nhdsGT (dist_pos.2 (ht i hi))] with ρ hρ
  have hs : ∀ i, ∃ s, i < m → dist (v i s) (g i) = ρ := fun i => by
    by_cases hi : i < m
    · obtain ⟨a, hat, ha⟩ := ((eventually_le_atBot (t i)).and
        (Metric.tendsto_nhds.1 (h.2.1 ⟨i, hi⟩).2.1 ρ (hρ i hi).1)).exists
      obtain ⟨s, -, hs⟩ := intermediate_value_Icc hat
        ((hcont i hi).dist (continuous_const (y := g i))).continuousOn ⟨ha.le, (hρ i hi).2.le⟩
      exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose s hs using hs
  exact ⟨_, s, isExitChain τ s hgap hlim (fun i hi => (h.2.1 ⟨i, hi⟩).2.1)
    (fun i hi => (h.2.1 ⟨i, hi⟩).2.2) (fun i hi => hN i hi (s i)) hs hE⟩

end Published2.Links.ExitChain
