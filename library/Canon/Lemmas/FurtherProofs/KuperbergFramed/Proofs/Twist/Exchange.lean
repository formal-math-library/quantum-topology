/-
Changes of framings with given jumps when the two handlebodies change places.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Duality
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Twist.Basic

/-!
# Changes of framings with given jumps, for the exchanged diagram

When the two handlebodies of a Heegaard diagram change places and the framing makes a half turn
about its first vector, the two phases of a change of the framing change places too. So twists along
the discs of the upper circles come from those of the lower circles, and in the same way for the
spirals at the base points.

## Main results

* `HasJumps.exchange`: the jumps of a change, with the two sides exchanged.
* `HasTwists.exchange`: changes of framings with given jumps from those of the exchanged diagram.
-/

open CategoryTheory MonoidalCategory Set Filter Kuperberg Manifold Manifold3.KKT
open AdditionalLemmas.Hennings
open Supplements.TypedSystem (opSystem)
open scoped Manifold ContDiff Topology Quaternion Real

universe v u

namespace FurtherProofs.KuperbergFramed

/-- The chart turned by a half turn has the same balls in which the fans start. -/
theorem startSet_comp_halfTurn {M : Type*} (χ : VecThree → M) :
    startSet (χ ∘ halfTurn) = startSet χ := by
  have key (σ : ℝ) : halfTurn '' startBall σ = startBall (-σ) := by
    have h1 : halfTurn !₂[0, σ / 2, 0] = !₂[0, -σ / 2, 0] := by
      ext i
      fin_cases i <;> simp [neg_div]
    rw [startBall, startBall, ← h1]
    exact halfTurn.toIsometryEquiv.image_closedBall _ _
  rw [startSet, startSet, image_comp, image_union, key, key, neg_neg, union_comm]

/-- A quaternion seen after the half turn about the first axis. -/
noncomputable def turnQuaternion (q : ℍ[ℝ]) : ℍ[ℝ] :=
  imag (EuclideanSpace.single 0 1) * q * star (imag (EuclideanSpace.single 0 1))

/-- The rotation by the turned quaternion. -/
theorem rotor_turnQuaternion (q : ℍ[ℝ]) (v : VecThree) :
    rotor (turnQuaternion q) v = halfTurn (rotor q (halfTurn v)) := by
  ext i
  fin_cases i <;> simp [rotor_apply, halfTurn_apply, turnQuaternion] <;> ring

/-- The phase of the turned quaternion. -/
theorem phase_turnQuaternion (q : ℍ[ℝ]) (m : VecThree) :
    phase (turnQuaternion q) m = phase q (halfTurn m) := by
  apply Complex.ext <;> simp [phase, halfTurn_apply, turnQuaternion]

/-- The length of the turned quaternion. -/
theorem normSq_turnQuaternion (q : ℍ[ℝ]) :
    Quaternion.normSq (turnQuaternion q) = Quaternion.normSq q := by
  simp [turnQuaternion, Quaternion.normSq_def']

/-- The unit stays. -/
theorem turnQuaternion_one : turnQuaternion 1 = 1 := by
  ext <;> simp [turnQuaternion]

section Jumps

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {g : ℕ}
  {α β : Fin g → Circle → M} {χ : VecThree → M} {a b : Fin g → M → ℝ} {f : M → ℍ[ℝ]}
  {s r l u : Fin g → ℤ}

/-- The unit normal of the surface in the turned frame, when the two sides change places. -/
theorem unitNormal_turnFrame (F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (h : M → ℝ)
    (p : M) : unitNormal (turnFrame F) (fun q => -h q) p = -halfTurn (unitNormal F h p) := by
  have h1 : gradVec (turnFrame F) (fun q => -h q) p = -halfTurn (gradVec F h p) := by
    ext i
    rw [gradVec_apply, frameGradient_turnFrame]
    fin_cases i <;> simp [gradVec_apply]
  rw [unitNormal, unitNormal, h1, norm_neg, halfTurn.norm_map, smul_neg, map_smul]

/-- **The jumps of a change of a framing, with the two sides exchanged.** -/
theorem HasJumps.exchange
    (hf : HasJumps (turnFrame F) (fun p => -h p) β α (χ ∘ halfTurn) b a f r s (-u) (-l) {0}) :
    HasJumps F h α β χ a b (fun p => turnQuaternion (f p)) s r l u {0} := by
  obtain ⟨θ₁, θ₂, ⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := hf
  simp only [unitNormal_turnFrame, neg_eq_zero, PiLp.neg_apply, halfTurn_apply_zero, neg_neg,
    ← map_neg, startSet_comp_halfTurn] at h1 h2 h3 h4 h5
  simp only [ne_eq, neg_eq_iff_eq_neg, neg_neg] at h1 h2 h3 h4
  refine ⟨θ₂, θ₁, ⟨h2, h1, fun p hp hN => ?_, fun p hp hN => ?_⟩, fun p hp h0 => (h5 p hp h0).symm,
    fun i => ?_, fun j => ?_⟩
  · rw [phase_turnQuaternion]
    exact h4 p hp hN
  · rw [phase_turnQuaternion]
    exact h3 p hp hN
  · filter_upwards [h7 i] with τ hτ
    simp only [Pi.neg_apply, Int.cast_neg, mem_singleton_iff] at hτ ⊢
    linarith
  · filter_upwards [h6 j] with τ hτ
    simp only [Pi.neg_apply, Int.cast_neg, mem_singleton_iff] at hτ ⊢
    linarith

end Jumps

variable {g : ℕ} {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L} {w : End (𝟙_ C)}

attribute [local instance] opHopfObj

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {h : M → ℝ} {α β : Fin g → Circle → M} {χ : VecThree → M} {a b : Fin g → M → ℝ}
  {s r l u : Fin g → ℤ}

/-- **Changes of framings with given jumps come from those of the exchanged diagram**, for the dual
Hopf object. So upper twists come from lower ones. -/
theorem HasTwists.exchange
    (hT : HasTwists (opSystem P) o (fun p => -h p) β α (χ ∘ halfTurn) b a r s (-u) (-l)) :
    HasTwists P o h α β χ a b s r l u := by
  intro F w p hF hp
  obtain ⟨T, F₁, e, hT, hT1, hTχ, hF₁, hJ, hw, hn⟩ := hT (turnFrame F) _ p
    (isLooseElement_op_iff.2 hF) (hp.congr (framingHomotopic_turnFrame hp.isFraming))
  refine ⟨fun p => turnQuaternion (T p), turnFrame F₁, e, by unfold turnQuaternion; fun_prop,
    fun p => (normSq_turnQuaternion _).trans (hT1 p), fun p hp => ?_, fun p v => ?_, hJ.exchange,
    isLooseElement_op_iff.1 ?_, hn.congr (framingHomotopic_turnFrame hn.isFraming)⟩
  · change turnQuaternion (T p) = 1
    rw [hTχ p ((startSet_comp_halfTurn χ).symm ▸ hp), turnQuaternion_one]
  · rw [turnFrame_apply, hF₁, turnFrame_apply, rotor_turnQuaternion]
  · rw [turnFrame_turnFrame]
    convert hw using 1
    rw [AdditionalLemmas.Hennings.qUnit_op_zpow P, opEnd_mul]

end FurtherProofs.KuperbergFramed
