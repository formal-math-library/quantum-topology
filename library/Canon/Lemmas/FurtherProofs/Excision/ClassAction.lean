/-
The action of classes with coefficients in `ZMod 2` on the gauge classes of marked connections.
-/
import Canon.TopologicalTheories.Excision.TwistedComplex
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Classes
import Canon.Lemmas.GaugeAnalysis.MarkedExamples.Compatible
import Canon.Lemmas.FurtherProofs.Excision.TwistedLifts

/-!
# The quotient of the marked connections by a group of classes

The first cohomology group with coefficients in `ZMod 2` acts on the isomorphism classes of marked
connections: a class twists the marking.  Two marked connections are isomorphic in the gauge group
enlarged by a subgroup `φ` exactly when their classes lie in one orbit of `φ`, and an invariant
perturbation is a function on the classes that is constant on these orbits.

## Main results

* `FarTopology.Excision.exists_addAction_markedClass`
-/

open Set InstantonWeb GaugeAnalysis.BifoldConnection
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)
open FurtherProofs.Orbifold.Official (isOpen_of_spinLift)

noncomputable section

namespace FarTopology.Excision

section Twist

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] {K w : Set M} {A : BifoldAtlas n I M K} {c c' c'' : MarkedConnection A univ w}
  {s t : signClasses M}

/-- Marked connections that are isomorphic except for the class `s`, by which the markings
differ. -/
def IsTwistBy (s : signClasses M) (c c' : MarkedConnection A univ w) : Prop :=
  ∃ τ, c.bundle.IsBundleIso c'.bundle τ ∧ Carries τ c.form c'.form ∧
    HasObstruction c.spin c'.spin τ s

/-- A marking may be twisted by any class. -/
theorem exists_isTwistBy (s : signClasses M) (c : MarkedConnection A univ w) :
    ∃ c', IsTwistBy s c c' := by
  obtain ⟨L, hL⟩ := exists_hasObstruction_one c.spin s
  exact ⟨{ c with
    spin := L
    isMarking := isMarking_of_hasObstruction (isBundleIso_refl _) hL c.isMarking },
    _, isBundleIso_refl _, carries_refl _, hL⟩

/-- The class zero belongs to the isomorphisms. -/
theorem isTwistBy_zero_iff : IsTwistBy 0 c c' ↔ ∃ τ, c.IsIso c' τ :=
  exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => (h _ (isOpen_of_spinLift c.spin) Subset.rfl).2 fun _ _ _ => rfl,
      fun h _ _ hN => iff_of_true (isCompatible_mono hN h) fun _ _ _ => rfl⟩

/-- Every class is its own inverse. -/
theorem IsTwistBy.symm (h : IsTwistBy s c c') : IsTwistBy s c' c := by
  obtain ⟨τ, hτ, hB, hs⟩ := h
  refine ⟨_, isBundleIso_star hτ, carries_symm hτ.1 hτ.2.1 hB, fun N hN hN' => ?_⟩
  rw [← hs N hN hN']
  exact ⟨fun h => by simpa using isCompatible_symm (isBundleIso_star hτ) h, isCompatible_symm hτ⟩

/-- Classes add. -/
theorem IsTwistBy.trans [T2Space M] (h : IsTwistBy s c c') (h' : IsTwistBy t c' c'') :
    IsTwistBy (s + t) c c'' := by
  obtain ⟨τ, hτ, hB, hs⟩ := h
  obtain ⟨ρ, hρ, hB', ht⟩ := h'
  exact ⟨_, isBundleIso_trans hτ hρ, carries_trans hτ.1 hρ.1 hB hB',
    hasObstruction_trans hτ hρ hs ht⟩

/-- Twice a class is zero. -/
theorem add_self_signClasses (s : signClasses M) : s + s = 0 :=
  Subtype.ext (funext fun _ => funext fun _ => CharTwo.add_self_eq_zero _)

/-- Connections that are twists of one connection by the same class are isomorphic. -/
theorem IsTwistBy.unique [T2Space M] (h : IsTwistBy s c c') (h' : IsTwistBy s c c'') :
    ∃ τ, c'.IsIso c'' τ :=
  isTwistBy_zero_iff.1 (add_self_signClasses s ▸ h.symm.trans h')

/-- The isomorphism class of a marked connection. -/
def markedClass (c : MarkedConnection A univ w) : MarkedClass A univ w :=
  Quot.mk _ c

/-- The twist of a class of marked connections by a class with coefficients in `ZMod 2`. -/
def twistClass [T2Space M] (s : signClasses M) : MarkedClass A univ w → MarkedClass A univ w :=
  Quot.lift (fun c => Quot.mk _ (exists_isTwistBy s c).choose) fun c c' h => Quot.sound <| by
    have h₀ := (isTwistBy_zero_iff.2 h).trans (exists_isTwistBy s c').choose_spec
    rw [zero_add] at h₀
    exact (exists_isTwistBy s c).choose_spec.unique h₀

/-- The twist of the class of a marked connection is that of every twist of the connection. -/
theorem twistClass_mk_eq_iff [T2Space M] :
    twistClass s (markedClass c) = markedClass c' ↔ IsTwistBy s c c' := by
  have h := (exists_isTwistBy s c).choose_spec
  refine (GaugeAnalysis.MarkedExamples.equivalence_isIso.quot_mk_eq_iff _ _).trans
    ⟨fun h' => ?_, h.unique⟩
  exact add_zero s ▸ h.trans (isTwistBy_zero_iff.2 h')

end Twist

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace H Y] {K w : Set Y}
  {A : BifoldAtlas 3 I Y K}

/-- **The quotient by `φ`.**  The group `H¹(Y; ℤ/2)` acts on the isomorphism classes of marked
connections.  Two marked connections are isomorphic in the gauge group enlarged by `φ` exactly when
an element of `φ` carries the class of one to that of the other, and a perturbation is `φ`-invariant
exactly when it is a function of the class that `φ` leaves unchanged. -/
theorem exists_addAction_markedClass :
    ∃ _ : AddAction (signClasses Y) (MarkedClass A univ w),
      (∀ φ (c c' : MarkedConnection A univ w), (∃ τ, IsTwistedIso φ c c' τ) ↔
        ∃ s ∈ φ, s +ᵥ markedClass c = markedClass c') ∧
      ∀ φ (π : Perturbation A univ w), IsInvariantPerturbation φ π ↔
        ∃ f : MarkedClass A univ w → ℝ, (∀ c, f (markedClass c) = π.eval c.spin c.form) ∧
          ∀ s ∈ φ, ∀ b, f (s +ᵥ b) = f b := by
  have hφ (φ) (c c' : MarkedConnection A univ w) : (∃ τ, IsTwistedIso φ c c' τ) ↔
      ∃ s ∈ φ, twistClass s (markedClass c) = markedClass c' := by
    simp only [twistClass_mk_eq_iff, IsTwistBy, IsTwistedIso]
    exact ⟨fun ⟨τ, h, h', s, hs, h''⟩ => ⟨s, hs, τ, h, h', h''⟩,
      fun ⟨s, hs, τ, h, h', h''⟩ => ⟨τ, h, h', s, hs, h''⟩⟩
  refine ⟨{
    vadd := twistClass
    zero_vadd := Quot.ind fun c => twistClass_mk_eq_iff.2 (isTwistBy_zero_iff.2 ⟨_, isIso_refl c⟩)
    add_vadd := fun s t => Quot.ind fun c => ?_ }, hφ, fun φ π => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨c', h⟩ := exists_isTwistBy t c
    obtain ⟨c'', h'⟩ := exists_isTwistBy s c'
    exact (twistClass_mk_eq_iff.2 (add_comm t s ▸ h.trans h')).trans
      ((congrArg (twistClass s) (twistClass_mk_eq_iff.2 h)).trans (twistClass_mk_eq_iff.2 h')).symm
  · refine ⟨Quot.lift (fun c => π.eval c.spin c.form) fun c c' hc => ?_, fun _ => rfl,
      fun s hs => Quot.ind fun c => ?_⟩
    · obtain ⟨τ, hτ⟩ := (hφ φ c c').2
        ⟨0, φ.zero_mem, twistClass_mk_eq_iff.2 (isTwistBy_zero_iff.2 hc)⟩
      exact h c c' τ hτ
    · obtain ⟨c', hc⟩ := exists_isTwistBy s c
      obtain ⟨τ, hτ⟩ := (hφ φ c c').2 ⟨s, hs, twistClass_mk_eq_iff.2 hc⟩
      exact (congrArg _ (twistClass_mk_eq_iff.2 hc)).trans (h c c' τ hτ).symm
  · obtain ⟨f, hf, hf'⟩ := h
    intro c c' τ hτ
    obtain ⟨s, hs, h⟩ := (hφ φ c c').1 ⟨τ, hτ⟩
    rw [← hf, ← hf, ← h]
    exact (hf' s hs _).symm

end FarTopology.Excision
