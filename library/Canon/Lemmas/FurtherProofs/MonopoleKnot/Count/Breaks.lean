/-
Sequences of monopoles which lose a trajectory at an end.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Clock
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Number
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SliceFunction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.Distance

/-!
# Breaks

A sequence of monopoles on a four-manifold with ends which belong to a family of dimension one
converges after gauge transformations, or one trajectory of dimension one moves off to infinity at
one of the ends.  A function of the slices which is zero near the limit at this end and one near all
other critical classes tells when this happens.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.ofDimension P x d`: the pairs with the limits `x`
  at which the dimension is `d`.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.BreaksAtMostOnce P U x`: the alternative.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.clock`: the clock of an end.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.BreaksAtMostOnce.exists_forall_clock`: clocks tell
  when a trajectory is lost.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Ends

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ} (W : S.Ends N ε)
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  (P : Problem S.theory Λ Φ) (U : Set Λ) (x : ∀ k, (N k).CriticalClass)

/-- The pairs with the limits `x` at which the problem has the dimension `d`. -/
def ofDimension (d : ℤ) : Set (Λ × (M → PairSpace)) :=
  {z | z.2 ∈ withLimits W.toEnd x ∧ P.HasDimension z d}

/-- From the time `R` on the field `v` is near the limit `s` at the end `k`. -/
def IsNearAfter (v : M → PairSpace) (k : κ) (s : (N k).CriticalClass) (δ R : ℝ) : Prop :=
  ∀ t, R ≤ ε k * t → (N k).IsNear δ ((W.toEnd k).slice v t) s

open Classical in
/-- The sequence `z` loses one trajectory at the end `k`, and nothing else: between the times `R`
and `τ n - R` the solutions are near the class `s`, and after `τ n + R` near the limit. -/
structure IsBreaking (z : ℕ → Λ × (M → PairSpace)) (z' : Λ × (M → PairSpace)) (k : κ)
    (s : (N k).CriticalClass) (τ : ℕ → ℝ) : Prop where
  ne : s ≠ x k
  mem : z' ∈ P.solutions (W.ofDimension P (Function.update x k s) 0)
  tendsto : Tendsto τ atTop atTop
  exists_isNear {δ : ℝ} : 0 < δ → ∃ R, ∀ᶠ n in atTop,
    (∀ j ≠ k, W.IsNearAfter (z n).2 j (x j) δ R) ∧ W.IsNearAfter (z n).2 k (x k) δ (τ n + R) ∧
      ∀ t, R ≤ ε k * t → ε k * t ≤ τ n - R → (N k).IsNear δ ((W.toEnd k).slice (z n).2 t) s

/-- The sequence `z` converges to `z'` after gauge transformations, also at the ends. -/
structure IsConverging (z : ℕ → Λ × (M → PairSpace)) (z' : Λ × (M → PairSpace)) : Prop where
  mem : z' ∈ P.solutions (W.ofDimension P x 1)
  exists_distance_le {δ : ℝ≥0∞} : 0 < δ → ∀ᶠ n in atTop, ∃ v, IsGaugeEquivalent T (z n).2 v ∧
    S.distance v z'.2 ≤ δ
  exists_isNear {δ : ℝ} : 0 < δ → ∃ R, ∀ᶠ n in atTop, ∀ k, W.IsNearAfter (z n).2 k (x k) δ R

/-- Each sequence of solutions of dimension one with parameters in `U` has a subsequence which
converges or loses exactly one trajectory. -/
def BreaksAtMostOnce : Prop :=
  ∀ z : ℕ → Λ × (M → PairSpace), (∀ n, z n ∈ P.solutions (W.ofDimension P x 1) ∧ (z n).1 ∈ U) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z', Tendsto (fun n => (z (φ n)).1) atTop (𝓝 z'.1) ∧
      (W.IsConverging P x (z ∘ φ) z' ∨ ∃ k s τ, W.IsBreaking P x (z ∘ φ) z' k s τ)

/-- The clock of the end `k` at the time `R`, for the function `f` of the slices. -/
def clock {k : κ} (f : MonopoleFloer.Field (N k).Slice → ℝ) (ρ R : ℝ) (v : M → PairSpace) : ℝ :=
  InstantonKnot.clock ρ R fun t => f ((W.toEnd k).slice v (ε k * t))

variable {W P U x} {f : ∀ k, MonopoleFloer.Field (N k).Slice → ℝ} {ρ c : ℝ} {φ : Λ → ℝ}

open Classical in
/-- **Clocks tell when a trajectory is lost.**  For windows far out at most one clock is late at a
time, and none near the level `c` of the function `φ` of the parameters; where no clock is late the
solutions are compact. -/
theorem BreaksAtMostOnce.exists_forall_clock [Finite κ]
    (h : W.BreaksAtMostOnce P U x) (hU : IsClosed U) (hf : ∀ k, (N k).IsClock (f k) (x k))
    (hρ : 2 < ρ) (hφ : Continuous φ)
    (h0 : ∀ k s, ∀ z ∈ P.solutions (W.ofDimension P (Function.update x k s) 0), z.1 ∈ U →
      φ z.1 ≠ c) :
    ∃ R₀, ∃ δ > 0, ∀ R ≥ R₀,
      (∀ z ∈ P.solutions (W.ofDimension P x 1), z.1 ∈ U → ∀ k, ρ - 1 ≤ W.clock (f k) ρ R z.2 →
        δ < |φ z.1 - c| ∧ ∀ j ≠ k, W.clock (f j) ρ R z.2 < ρ - 1) ∧
      ∀ z : ℕ → Λ × (M → PairSpace), (∀ n, z n ∈ P.solutions (W.ofDimension P x 1) ∧
          (z n).1 ∈ U ∧ ∀ k, W.clock (f k) ρ R (z n).2 ≤ ρ) →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ z' : Λ × (M → PairSpace),
          Tendsto (fun n => (z (ψ n)).1) atTop (𝓝 z'.1) ∧ W.IsConverging P x (z ∘ ψ) z' := by
  choose d hd hdf using hf
  obtain ⟨δ, hδd, hδ⟩ : ∃ δ, (∀ k, δ ≤ d k) ∧ 0 < δ :=
    ((eventually_all.2 fun k => Ioc_mem_nhdsGT (hd k)).and self_mem_nhdsWithin).exists.imp
      fun δ h => ⟨fun k => (h.1 k).2, h.2⟩
  -- the functions near the critical classes
  have hε (k : κ) (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  have h1 {k v t s} (hv : S.theory.IsField v) (ht : 0 < t)
      (h : (N k).IsNear δ ((W.toEnd k).slice v (ε k * t)) s) :
      (s = x k → f k ((W.toEnd k).slice v (ε k * t)) = 0) ∧
        (s ≠ x k → f k ((W.toEnd k).slice v (ε k * t)) = 1) := by
    have h2 := hdf k _ (SpincBundle.Neck.isSmoothField_slice (N := (W.toEnd k).toNeck) hv.1
      (t := ε k * t) (by
        change 0 < ε k * (ε k * t)
        rwa [hε]))
    obtain ⟨y, hy, g, hg, h⟩ := h
    have h3 : (N k).IsNear (d k) ((W.toEnd k).slice v (ε k * t)) s :=
      ⟨y, hy, g, hg, h.trans (hδd k)⟩
    exact ⟨fun hs => h2.1 (hs ▸ h3), fun hs => h2.2 s hs h3⟩
  let Z := {z : Λ × (M → PairSpace) // z ∈ P.solutions (W.ofDimension P x 1) ∧ z.1 ∈ U}
  have h2 := InstantonKnot.exists_forall_clock (Z := Z)
    (f := fun k z t => f k ((W.toEnd k).slice z.1.2 (ε k * t)))
    (g := fun z => |φ z.1.1 - c|) (C := fun z => ∃ z' : Λ × (M → PairSpace),
      Tendsto (fun n => (z n).1.1) atTop (𝓝 z'.1) ∧ W.IsConverging P x (fun n => (z n).1) z')
    (fun z => ?_) hρ
  · obtain ⟨R₀, η, hη, h2⟩ := h2
    refine ⟨R₀, η, hη, fun R hR => ⟨fun z hz hzU => (h2 R hR).1 ⟨z, hz, hzU⟩, fun z hz => ?_⟩⟩
    exact (h2 R hR).2 (fun n => ⟨z n, (hz n).1, (hz n).2.1⟩) fun n => (hz n).2.2
  · obtain ⟨ψ, hψ, z', hz', h3 | ⟨k, s, τ, h3⟩⟩ := h (fun n => (z n).1) fun n => (z n).2
    · obtain ⟨r, hr⟩ := h3.exists_isNear hδ
      refine ⟨ψ, hψ, .inl ⟨⟨z', hz', h3⟩, max r 1, hr.mono fun n hn k t ht => ?_⟩⟩
      exact (h1 (z (ψ n)).2.1.1.isField (zero_lt_one.trans_le ((le_max_right _ _).trans ht))
        (hn k _ (by rw [hε]; exact (le_max_left _ _).trans ht))).1 rfl
    · obtain ⟨r, hr⟩ := h3.exists_isNear hδ
      have hz'U : z'.1 ∈ U := hU.mem_of_tendsto hz' (.of_forall fun n => (z (ψ n)).2.2)
      have h4 : 0 < |φ z'.1 - c| := abs_pos.2 (sub_ne_zero.2 (h0 k s z' h3.mem hz'U))
      have h5 := (((hφ.sub continuous_const).abs.tendsto _).comp hz').eventually_const_lt
        (half_lt_self h4)
      refine ⟨ψ, hψ, .inr ⟨k, τ, h3.tendsto, max r 1, |φ z'.1 - c| / 2, half_pos h4, ?_⟩⟩
      filter_upwards [hr, h5, h3.tendsto.eventually_ge_atTop 0] with n hn h5 hτ
      have hA : S.theory.IsField (z (ψ n)).1.2 := (z (ψ n)).2.1.1.isField
      refine ⟨h5, fun j hj t ht => ?_, fun t ht => ?_, fun t ht ht' => ?_⟩
      · exact (h1 hA (zero_lt_one.trans_le ((le_max_right _ _).trans ht))
          (hn.1 j hj _ (by rw [hε]; exact (le_max_left _ _).trans ht))).1 rfl
      · exact (h1 hA (by linarith [le_max_right r 1])
          (hn.2.1 _ (by rw [hε]; linarith [le_max_left r 1]))).1 rfl
      · exact (h1 hA (zero_lt_one.trans_le ((le_max_right _ _).trans ht))
          (hn.2.2 _ (by rw [hε]; exact (le_max_left _ _).trans ht)
            (by rw [hε]; linarith [le_max_left r 1]))).2 h3.ne

end FurtherProofs.MonopoleKnot.SpincBundle.Ends
