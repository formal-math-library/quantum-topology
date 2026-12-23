/-
The discs through which a critical connection has the holonomy - 1.
-/
import Canon.Lemmas.FurtherProofs.SplitCircles.CriticalClasses
import Canon.Lemmas.FurtherProofs.SplitCircles.GaugeTransport

/-!
# The discs with negative holonomy

Let the regular part of a closed orbifold of dimension three be a torus times the line, without the
boundaries of discs in a row, and let the Chern-Simons function be perturbed by the holonomies
through the discs.  The class of a critical connection is determined by the set of the discs through
which the holonomy is `- 1`.

## Main definition

* `FurtherProofs.Orbifold.negativeDiscs T K q U A`: the centres of these discs, in one period.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.negativeDiscs_gaugeTransform`
* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.isGaugeEquivalent_of_negativeDiscs_eq`
-/

open scoped Manifold Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs

namespace SplitCircles.IsRow

variable {K : Set ℝ} {r R : ℝ} (hK : IsRow K r R)
include hK

theorem mem_disc_self (c : ℝ) : (c, 0) ∈ disc c r := by simp [disc, pow_pos hK.pos]

/-- A set of discs in one period is part of a set which repeats after a turn. -/
theorem exists_preimage_eq (N : Set ↥(K ∩ Ico 0 (2 * Real.pi))) : ∃ L ⊆ K,
    (∀ c, c + 2 * Real.pi ∈ L ↔ c ∈ L) ∧ Subtype.val ⁻¹' L = N := by
  refine ⟨{c | c ∈ K ∧ ∃ c' ∈ N, c'.1 = toIcoMod Real.two_pi_pos 0 c}, fun c hc => hc.1,
    fun c => by simp [hK.add_mem_iff], Set.ext fun c => ?_⟩
  have h1 : toIcoMod Real.two_pi_pos 0 c.1 = c :=
    (toIcoMod_eq_self Real.two_pi_pos).2 (by simpa using c.2.2)
  simpa [h1, c.2.1] using fun _ => c.2.2

end SplitCircles.IsRow

namespace Orbifold

open OrbifoldSpace SplitCircles SingularInstanton
open RegularPart (val)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {K : Set ℝ} {r R : ℝ}
  {q : ℝ × ℝ × ℝ → RegularPart I X} {U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {A B : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

variable (T K q U) in
/-- The discs in one period through which the holonomy of the connection is `- 1`. -/
def negativeDiscs (A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : Set ↥(K ∩ Ico 0 (2 * Real.pi)) :=
  {c | angleTransport (T.onRegular.pullForm q U (A ∘ val)) (c, 0) (2 * Real.pi) = -1}

namespace QuaternionBundle.IsSplit

variable [I.Boundaryless] [CompactSpace X] (hK : IsRow K r R) (h : F.IsSplit (discs K r) q U)
include hK h

/-- The discs with negative holonomy are those of a gauge transform. -/
theorem negativeDiscs_gaugeTransform (hA : F.IsConnection A) {u : X → ℍ[ℝ]}
    (hu : u ∈ F.gaugeGroup) :
    negativeDiscs T K q U (F.gaugeTransform u A) = negativeDiscs T K q U A := by
  ext c
  have h1 : ‖U (0, c, 0) (u (val (q (0, c, 0))))‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hu.2]
  have h2 := star_mul_of_norm_eq_one h1
  have h3 := (conjEquiv h2 (mul_star_of_norm_eq_one h1)).injective.eq_iff
    (a := angleTransport (T.onRegular.pullForm q U (A ∘ val)) (c, 0) (2 * Real.pi)) (b := -1)
  rw [map_neg, conjEquiv_apply, conjEquiv_apply, mul_one, h2] at h3
  rw [negativeDiscs, negativeDiscs, mem_ofPred_eq, mem_ofPred_eq, h.angleTransport_gaugeTransform
    (isOpen_discs K r) (fun _ _ => hK.add_mem_discs_iff) hA hu
      (mem_biUnion (t := fun c => disc c r) c.2.1 (hK.mem_disc_self c)), h3]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] {S : SliceTerm F}
  {ψ : ℝ × ℝ → ℝ} (hS : S.IsDiscTerm q U ψ) (hψ : Continuous ψ) (hψD : tsupport ψ ⊆ discs K r)
  (hψ0 : ∀ c ∈ K, ∫ x in disc c r, ψ x ≠ 0 ∧ |∫ x in disc c r, ψ x| < Real.pi)
include hS hψ hψD hψ0

/-- The holonomies of a critical connection through the discs, in a flat frame and without it. -/
private theorem exists_isFlatFrame (hA : S.IsCritical A) :
    ∃ w, IsFlatFrame (discs K r) (T.onRegular.pullForm q U (A ∘ val)) w ∧
      ∀ c ∈ K, ∃ s : ℤˣ, ∀ x ∈ disc c r, holonomy w x = ((s : ℤ) : ℍ[ℝ]) ∧
        angleTransport (T.onRegular.pullForm q U (A ∘ val)) x (2 * Real.pi) = ((s : ℤ) : ℍ[ℝ]) := by
  have hc := h.isCritical hK hS hψD hA
  obtain ⟨w, hw, hs⟩ := hc.exists_isFlatFrame hK hψ hψD (fun c hc => (hψ0 c hc).1)
    fun c hc => (hψ0 c hc).2
  refine ⟨w, hw, fun c hcK => (hs c hcK).imp fun s hs x hx => ⟨hs x hx, ?_⟩⟩
  have h1 := hw.eq_angleTransport_mul hc.toIsConnection (isOpen_discs K r)
    (mem_biUnion (t := fun c => disc c r) hcK hx) (right_mem_Icc.2 Real.two_pi_pos.le)
  rw [hw.eq_mul_holonomy, hs x hx, ← (Int.cast_commute _ _).eq] at h1
  have h2 := congrArg (· * star (w (0, x))) h1
  simpa only [mul_assoc, hw.mul_star_self (left_mem_Icc.2 Real.two_pi_pos.le), mul_one] using
    h2.symm

/-- **Critical connections with the same holonomies** through the discs are gauge equivalent. -/
theorem isGaugeEquivalent_of_negativeDiscs_eq [CompactSpace (Cover I X)]
    (ht : InstantonKnot.IsThin T.cover (regular : Set (Cover I X))ᶜ) (hA : S.IsCritical A)
    (hB : S.IsCritical B) (hAB : negativeDiscs T K q U A = negativeDiscs T K q U B) :
    F.IsGaugeEquivalent A B := by
  have hD := isOpen_discs K r
  have hD' (y z : ℝ) := hK.add_mem_discs_iff (y := y) (z := z)
  obtain ⟨w, hw, hs⟩ := exists_isFlatFrame hK h hS hψ hψD hψ0 hA
  obtain ⟨w', hw', hs'⟩ := exists_isFlatFrame hK h hS hψ hψD hψ0 hB
  obtain ⟨g, hg, hg1, hi⟩ := hw.exists_intertwines hD hD' (h.isConnection hD hD' hA.1)
    (h.isConnection hD hD' hB.1) hw' (hw.eqOn_holonomy hK hw' fun c hc x hx => by
      obtain ⟨s, hs⟩ := hs c hc.1
      obtain ⟨s', hs'⟩ := hs' c hc.1
      have h1 := Set.ext_iff.1 hAB ⟨c, hc⟩
      rw [negativeDiscs, negativeDiscs, mem_ofPred_eq, mem_ofPred_eq,
        (hs _ (hK.mem_disc_self c)).2, (hs' _ (hK.mem_disc_self c)).2] at h1
      have h2 : (1 : ℍ[ℝ]) ≠ -1 := fun h => by
        have := congrArg QuaternionAlgebra.re h
        norm_num at this
      rw [(hs x hx).1, (hs' x hx).1]
      rcases Int.units_eq_one_or s with rfl | rfl <;>
        rcases Int.units_eq_one_or s' with rfl | rfl <;> simp [h2] at h1 ⊢)
  exact h.isGaugeEquivalent hD hD' ht hA.1 hB.1 hg hg1 hi

end QuaternionBundle.IsSplit

end Orbifold

end FurtherProofs
