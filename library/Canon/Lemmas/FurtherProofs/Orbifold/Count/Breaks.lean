/-
Sequences of solutions which lose a trajectory at an end, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Clock
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Number
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndSlices

/-!
# Breaks over orbifolds

A sequence of solutions on a four-orbifold with ends which belong to a family of dimension one
converges after gauge transformations, or one trajectory of dimension one moves off to infinity at
one of the ends.  A function of the slices which is zero near the limit at this end and one near all
other critical classes tells when this happens.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.IsNear`: connections near a critical class.
* `FurtherProofs.Orbifold.SliceDatum.IsClock`: functions which tell the classes apart.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.ofDimension P x d`: the pairs with the limits
  `x` at which the dimension is `d`.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.BreaksAtMostOnce P U x`: the alternative.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.clock`: the clock of an end.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.BreaksAtMostOnce.exists_forall_clock`: clocks
  tell when a trajectory is lost.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (clock)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

namespace SliceDatum

variable (N : SliceDatum J)

/-- The connection `A` has a transform within `δ` of a critical connection of the class `s`. -/
def IsNear [J.Boundaryless] (δ : ℝ) (A : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (s : N.CriticalClass) : Prop :=
  ∃ B, (⟦B⟧ : N.CriticalClass) = s ∧ ∃ g ∈ N.bundle.gaugeGroup,
    ∀ y, ‖N.bundle.gaugeTransform g A y - B.1 y‖ ≤ δ

/-- The function of the slice term `S` is zero near the class `s` and one near all others. -/
def IsClock [J.Boundaryless] (S : SliceTerm N.bundle) (s : N.CriticalClass) : Prop :=
  ∃ δ > 0, ∀ A, N.bundle.IsConnection A →
    (N.IsNear δ A s → S.function A = 0) ∧ ∀ s' ≠ s, N.IsNear δ A s' → S.function A = 1

end SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}

namespace QuaternionBundle.Ends

variable [I.Boundaryless] [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  (W : F.Ends N ε) {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] (P : Problem F.theory Λ Φ) (U : Set Λ) (x : ∀ k, (N k).CriticalClass)

/-- The pairs with the limits `x` at which the problem has the dimension `d`. -/
def ofDimension (d : ℤ) : Set (Λ × (M → FormSpace)) :=
  {z | z.2 ∈ W.withLimits x ∧ P.HasDimension z d}

/-- From the time `R` on the connection `A` is near the limit `s` at the end `k`. -/
def IsNearAfter (A : M → FormSpace) (k : κ) (s : (N k).CriticalClass) (δ R : ℝ) : Prop :=
  ∀ t, R ≤ ε k * t → (N k).IsNear δ ((W.toEnd k).slice A t) s

open Classical in
/-- The sequence `z` loses one trajectory at the end `k`, and nothing else: between the times `R`
and `τ n - R` the solutions are near the class `s`, and after `τ n + R` near the limit. -/
structure IsBreaking (z : ℕ → Λ × (M → FormSpace)) (z' : Λ × (M → FormSpace)) (k : κ)
    (s : (N k).CriticalClass) (τ : ℕ → ℝ) : Prop where
  ne : s ≠ x k
  mem : z' ∈ P.solutions (W.ofDimension P (Function.update x k s) 0)
  tendsto : Tendsto τ atTop atTop
  exists_isNear {δ : ℝ} : 0 < δ → ∃ R, ∀ᶠ n in atTop,
    (∀ j ≠ k, W.IsNearAfter (z n).2 j (x j) δ R) ∧ W.IsNearAfter (z n).2 k (x k) δ (τ n + R) ∧
      ∀ t, R ≤ ε k * t → ε k * t ≤ τ n - R → (N k).IsNear δ ((W.toEnd k).slice (z n).2 t) s

/-- The sequence `z` converges to `z'` after gauge transformations, also at the ends. -/
structure IsConverging (z : ℕ → Λ × (M → FormSpace)) (z' : Λ × (M → FormSpace)) : Prop where
  mem : z' ∈ P.solutions (W.ofDimension P x 1)
  exists_isClose {δ : ℝ≥0∞} : 0 < δ → ∀ᶠ n in atTop, ∃ g ∈ F.gaugeGroup,
    T.IsClose ∅ (F.gaugeTransform g (z n).2) z'.2 δ
  exists_isNear {δ : ℝ} : 0 < δ → ∃ R, ∀ᶠ n in atTop, ∀ k, W.IsNearAfter (z n).2 k (x k) δ R

/-- Each sequence of solutions of dimension one with parameters in `U` has a subsequence which
converges or loses exactly one trajectory. -/
def BreaksAtMostOnce : Prop :=
  ∀ z : ℕ → Λ × (M → FormSpace), (∀ n, z n ∈ P.solutions (W.ofDimension P x 1) ∧ (z n).1 ∈ U) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z', Tendsto (fun n => (z (φ n)).1) atTop (𝓝 z'.1) ∧
      (W.IsConverging P x (z ∘ φ) z' ∨ ∃ k s τ, W.IsBreaking P x (z ∘ φ) z' k s τ)

/-- The clock of the end `k` at the time `R`, for the slice term `S`. -/
def clock {k : κ} (S : SliceTerm (N k).bundle) (ρ R : ℝ) (A : M → FormSpace) : ℝ :=
  InstantonKnot.clock ρ R fun t => S.function ((W.toEnd k).slice A (ε k * t))

variable {W P U x} {S : ∀ k, SliceTerm (N k).bundle} {ρ c : ℝ} {φ : Λ → ℝ}

open Classical in
/-- **Clocks tell when a trajectory is lost.**  For windows far out at most one clock is late at a
time, and none near the level `c` of the function `φ` of the parameters; where no clock is late the
solutions are compact. -/
theorem BreaksAtMostOnce.exists_forall_clock [Finite κ]
    (h : W.BreaksAtMostOnce P U x) (hU : IsClosed U) (hS : ∀ k, (N k).IsClock (S k) (x k))
    (hρ : 2 < ρ) (hφ : Continuous φ)
    (h0 : ∀ k s, ∀ z ∈ P.solutions (W.ofDimension P (Function.update x k s) 0), z.1 ∈ U →
      φ z.1 ≠ c) :
    ∃ R₀, ∃ δ > 0, ∀ R ≥ R₀,
      (∀ z ∈ P.solutions (W.ofDimension P x 1), z.1 ∈ U → ∀ k, ρ - 1 ≤ W.clock (S k) ρ R z.2 →
        δ < |φ z.1 - c| ∧ ∀ j ≠ k, W.clock (S j) ρ R z.2 < ρ - 1) ∧
      ∀ z : ℕ → Λ × (M → FormSpace), (∀ n, z n ∈ P.solutions (W.ofDimension P x 1) ∧ (z n).1 ∈ U ∧
        ∀ k, W.clock (S k) ρ R (z n).2 ≤ ρ) →
          ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ z' : Λ × (M → FormSpace),
            Tendsto (fun n => (z (ψ n)).1) atTop (𝓝 z'.1) ∧ W.IsConverging P x (z ∘ ψ) z' := by
  choose d hd hdS using hS
  obtain ⟨δ, hδd, hδ⟩ : ∃ δ, (∀ k, δ ≤ d k) ∧ 0 < δ :=
    ((eventually_all.2 fun k => Ioc_mem_nhdsGT (hd k)).and self_mem_nhdsWithin).exists.imp
      fun δ h => ⟨fun k => (h.1 k).2, h.2⟩
  -- the functions near the critical classes
  have hε (k : κ) (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  have h1 {k A t s} (hA : F.IsConnection A) (ht : 0 < t)
      (h : (N k).IsNear δ ((W.toEnd k).slice A (ε k * t)) s) :
      (s = x k → (S k).function ((W.toEnd k).slice A (ε k * t)) = 0) ∧
        (s ≠ x k → (S k).function ((W.toEnd k).slice A (ε k * t)) = 1) := by
    have h2 := hdS k _ ((W.toEnd k).isConnection_slice hA (t := ε k * t) (by
      change 0 < ε k * (ε k * t)
      rwa [hε]))
    obtain ⟨B, hB, g, hg, h⟩ := h
    have h3 : (N k).IsNear (d k) ((W.toEnd k).slice A (ε k * t)) s :=
      ⟨B, hB, g, hg, fun y => (h y).trans (hδd k)⟩
    exact ⟨fun hs => h2.1 (hs ▸ h3), fun hs => h2.2 s hs h3⟩
  let Z := {z : Λ × (M → FormSpace) // z ∈ P.solutions (W.ofDimension P x 1) ∧ z.1 ∈ U}
  have h2 := InstantonKnot.exists_forall_clock (Z := Z)
    (f := fun k z t => (S k).function ((W.toEnd k).slice z.1.2 (ε k * t)))
    (g := fun z => |φ z.1.1 - c|) (C := fun z => ∃ z' : Λ × (M → FormSpace),
      Tendsto (fun n => (z n).1.1) atTop (𝓝 z'.1) ∧ W.IsConverging P x (fun n => (z n).1) z')
    (fun z => ?_) hρ
  · obtain ⟨R₀, η, hη, h2⟩ := h2
    refine ⟨R₀, η, hη, fun R hR => ⟨fun z hz hzU => (h2 R hR).1 ⟨z, hz, hzU⟩, fun z hz => ?_⟩⟩
    exact (h2 R hR).2 (fun n => ⟨z n, (hz n).1, (hz n).2.1⟩) fun n => (hz n).2.2
  · obtain ⟨ψ, hψ, z', hz', h3 | ⟨k, s, τ, h3⟩⟩ := h (fun n => (z n).1) fun n => (z n).2
    · obtain ⟨r, hr⟩ := h3.exists_isNear hδ
      refine ⟨ψ, hψ, .inl ⟨⟨z', hz', h3⟩, max r 1, hr.mono fun n hn k t ht => ?_⟩⟩
      exact (h1 (z (ψ n)).2.1.1.isField.1 (zero_lt_one.trans_le ((le_max_right _ _).trans ht))
        (hn k _ (by rw [hε]; exact (le_max_left _ _).trans ht))).1 rfl
    · obtain ⟨r, hr⟩ := h3.exists_isNear hδ
      have hz'U : z'.1 ∈ U := hU.mem_of_tendsto hz' (.of_forall fun n => (z (ψ n)).2.2)
      have h4 : 0 < |φ z'.1 - c| := abs_pos.2 (sub_ne_zero.2 (h0 k s z' h3.mem hz'U))
      have h5 := (((hφ.sub continuous_const).abs.tendsto _).comp hz').eventually_const_lt
        (half_lt_self h4)
      refine ⟨ψ, hψ, .inr ⟨k, τ, h3.tendsto, max r 1, |φ z'.1 - c| / 2, half_pos h4, ?_⟩⟩
      filter_upwards [hr, h5, h3.tendsto.eventually_ge_atTop 0] with n hn h5 hτ
      have hA : F.IsConnection (z (ψ n)).1.2 := (z (ψ n)).2.1.1.isField.1
      refine ⟨h5, fun j hj t ht => ?_, fun t ht => ?_, fun t ht ht' => ?_⟩
      · exact (h1 hA (zero_lt_one.trans_le ((le_max_right _ _).trans ht))
          (hn.1 j hj _ (by rw [hε]; exact (le_max_left _ _).trans ht))).1 rfl
      · exact (h1 hA (by linarith [le_max_right r 1])
          (hn.2.1 _ (by rw [hε]; linarith [le_max_left r 1]))).1 rfl
      · exact (h1 hA (zero_lt_one.trans_le ((le_max_right _ _).trans ht))
          (hn.2.2 _ (by rw [hε]; exact (le_max_left _ _).trans ht)
            (by rw [hε]; linarith [le_max_left r 1]))).2 h3.ne

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
