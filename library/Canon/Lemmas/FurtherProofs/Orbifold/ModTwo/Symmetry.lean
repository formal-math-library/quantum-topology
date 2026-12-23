/-
Symmetries of instanton homology modulo two.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Orbits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedTrajectories
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Composites

/-!
# Symmetries of instanton homology modulo two

The free symmetries of a closed three-orbifold with data permute the generators of its instanton
homology.  Gauge transformations do not move them, and other symmetries have no fixed generators.
Symmetries carry trajectories to trajectories of the same index, so the differential modulo two
commutes with them.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.Symmetries.perm_eq_one`: gauge transformations.
* `FurtherProofs.Orbifold.SliceDatum.Symmetries.perm_ne`: other symmetries.
* `FurtherProofs.Orbifold.SliceDatum.Symmetries.involutive_perm`: symmetries whose squares are
  gauge transformations.
* `FurtherProofs.Orbifold.ModTwoSlice.differential_perm`: **the differential**.
-/

open scoped Manifold Quaternion
open Function Set

noncomputable section

namespace FurtherProofs.Orbifold

variable {Γ : Type*}

namespace SliceDatum

namespace Symmetries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} (u : N.Symmetries Γ) {g : Γ}

/-- **Gauge transformations** do not move the classes. -/
theorem perm_eq_one (h : (u.isTurn g).IsInner) : u.perm g = 1 :=
  Equiv.ext <| Quotient.ind fun B => Quotient.sound (h.isGaugeEquivalent B.2.1).symm

/-- **Symmetries which are not gauge transformations** have no fixed classes. -/
theorem perm_ne (h : ¬(u.isTurn g).IsInner) (s : N.CriticalClass) : u.perm g s ≠ s := by
  induction s using Quotient.ind with | _ B
  exact fun h1 => h ((u.isFreeSymmetry g).isInner B.2 (Quotient.exact h1))

/-- **Symmetries whose squares are gauge transformations.** -/
theorem involutive_perm {v : N.Slice → ℍ[ℝ]} (hv : v ∈ N.bundle.gaugeGroup)
    (h : ∀ x q, u.turn g x (u.turn g x q) = v x * q * (v x)⁻¹) : Involutive (u.perm g) := by
  refine Quotient.ind fun B => Quotient.sound ?_
  have h1 : N.bundle.AreClosed fun _ : Unit => u.turn g := fun _ _ => ⟨v, hv, .inl h⟩
  rcases h1.isGaugeEquivalent (fun _ => u.isTurn g) () () with h2 | ⟨-, h2⟩
  · exact (h2 B.1 B.2.1).symm
  · exact (h2 B.1 B.2.1).symm.trans ((u.isTurn g).isGaugeEquivalent_carry.1 (h2 B.1 B.2.1)).symm

end Symmetries

end SliceDatum

namespace ModTwoSlice

open SliceDatum

variable (N : ModTwoSlice)

private theorem isRegularModTwo : N.datum.IsRegularModTwo where
  connectedSpace := N.connectedSpace
  isSmoothTerm := N.isSmoothTerm_term
  isRegular := N.isRegular
  isRegularTo := N.isRegularTo
  exists_detects := N.exists_isSmoothTerm_detects
  exists_isClock := N.exists_isSmoothTerm_isClock

/-- **The differential** counts the trajectories up to translation. -/
private theorem differential_eq (s t : N.Generator) :
    N.differential s t = (N.datum.orbits s.out t).ncard := by
  obtain rfl | hst := eq_or_ne s t
  · have h1 := N.isRegularModTwo.orbits_self s.out
    rw [s.out_eq] at h1
    rw [h1, ncard_empty, Nat.cast_zero, N.differential_self]
  obtain ⟨S, -, hS⟩ := N.exists_isSmoothTerm_isClock t
  obtain ⟨ρ, h1, h2⟩ := ((N.isCount.outgoing hS.isIndicator).and
    (N.isRegularModTwo.isCountModTwo.outgoing hS.isIndicator)).exists
  have hρ : ρ ∈ Icc (ρ - 1) (ρ + 1) := ⟨by simp, by simp⟩
  simpa [hst] using (h1 ρ hρ _ (lt_add_one ρ) s t).2.symm.trans (h2 ρ hρ _ (lt_add_one ρ) s t).2

/-- **The differential** commutes with automorphisms which commute with the term. -/
theorem differential_carry {u : N.datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {c : N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {h : N.datum.bundle.IsTurn N.datum.bundle u c} (hu : h.Keeps N.datum.term.toFun)
    (A B : {B // N.datum.term.IsCritical B}) :
    N.differential ⟦⟨h.carry A.1, (isCritical_carry_iff hu).2 A.2⟩⟧
      ⟦⟨h.carry B.1, (isCritical_carry_iff hu).2 B.2⟩⟧ = N.differential ⟦A⟧ ⟦B⟧ := by
  let e (B : {B // N.datum.term.IsCritical B}) : {B // N.datum.term.IsCritical B} :=
    ⟨h.carry B.1, (isCritical_carry_iff hu).2 B.2⟩
  let p : Equiv.Perm N.Generator := Quotient.congr (h.carry.subtypeEquiv fun _ =>
    (isCritical_carry_iff hu).symm) fun _ _ => h.isGaugeEquivalent_carry.symm
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have h1 (q : N.Generator × N.Generator) : (N.datum.orbits q.1.out q.2).ncard ≤
      (N.datum.orbits (p q.1).out (p q.2)).ncard := by
    have h2 := N.isRegularModTwo.finite_orbits (e q.1.out) (p q.2)
    rw [h2.2 _ ((p q.1).out_eq.trans (congrArg p q.1.out_eq.symm)),
      ← ncard_image_of_injective _ h.carry.injective.comp_left.image_injective]
    refine ncard_le_ncard ?_ h2.1
    rintro _ ⟨_, ⟨a, ⟨h3, Y, hY, ha⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨(index_operator_carry hu hE N.isRegular ha).trans h3, e Y, congrArg p hY,
      isTrajectory_carry hu ha⟩, range_comp (h.carry ∘ ·) fun c r => a (r + c)⟩
  have h2 := (Finset.sum_eq_sum_iff_of_le fun q _ => h1 q).1 (Equiv.sum_comp (p.prodCongr p)
    fun q => (N.datum.orbits q.1.out q.2).ncard).symm (⟦A⟧, ⟦B⟧) (Finset.mem_univ _)
  rw [differential_eq, differential_eq]
  exact congrArg Nat.cast h2.symm

/-- **The differential** commutes with symmetries. -/
theorem differential_perm (u : N.datum.Symmetries Γ) (g : Γ) (s t : N.Generator) :
    N.differential (u.perm g s) (u.perm g t) = N.differential s t := by
  induction s, t using Quotient.inductionOn₂ with | _ A B
  exact N.differential_carry (u.isFreeSymmetry g).keeps A B

end ModTwoSlice

end FurtherProofs.Orbifold
