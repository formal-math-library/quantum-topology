/-
The classes of critical connections off split circles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.GaugeEquivalence
import Canon.Lemmas.FurtherProofs.SplitCircles.Classes
import Canon.Lemmas.FurtherProofs.SplitCircles.Coordinates
import Canon.Lemmas.FurtherProofs.SplitCircles.Descent
import Canon.Lemmas.FurtherProofs.SplitCircles.Flat
import Canon.Lemmas.FurtherProofs.SplitCircles.Plane

/-!
# Critical connections off split circles

Let the regular part of a closed orbifold of dimension three be a torus times the line, without the
boundaries of discs in a row, and let the Chern-Simons function be perturbed by the holonomies
through the discs.  The critical connections are flat, and the signs of their holonomies through the
discs determine their classes.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.card_criticalClass_le`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs

namespace SplitCircles

variable {K : Set ℝ} {r R : ℝ} {D : Set (ℝ × ℝ)} {A B : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]}
  {u w : ℝ × ℝ × ℝ → ℍ[ℝ]}

/-- There are finitely many discs up to turns. -/
theorem IsRow.finite_inter_Ico (hK : IsRow K r R) (a b : ℝ) : (K ∩ Ico a b).Finite := by
  have : DiscreteTopology K := .of_forall_le_dist (r := 2 * R) (by linarith [hK.pos, hK.lt])
    fun c c' h => hK.le c.2 c'.2 (Subtype.coe_injective.ne h)
  rw [inter_comm]
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
    (Metric.isBounded_Ico a b) hK.isClosed

/-- The holonomies of a flat frame after a turn of the second angle. -/
theorem IsFlatFrame.holonomy_add (hu : IsFlatFrame D A u) (y z : ℝ) :
    holonomy u (y + 2 * Real.pi, z) = star unitJ * holonomy u (y, z) * unitJ := by
  have h1 : u (0, y + 2 * Real.pi, z) = star unitJ * u (0, y, z) * unitJ :=
    hu.turn y z (left_mem_Icc.2 Real.two_pi_pos.le)
  have h2 : u (2 * Real.pi, y + 2 * Real.pi, z) = star unitJ * u (2 * Real.pi, y, z) * unitJ :=
    hu.turn y z (right_mem_Icc.2 Real.two_pi_pos.le)
  rw [holonomy, h1, h2, holonomy]
  simp only [star_mul, star_star, mul_assoc]
  rw [← mul_assoc unitJ (star unitJ), unitJ_mul_star, one_mul]

/-- The holonomies of flat frames through the discs agree if they agree in one period. -/
theorem IsFlatFrame.eqOn_holonomy (hK : IsRow K r R) (hu : IsFlatFrame (discs K r) A u)
    (hw : IsFlatFrame (discs K r) B w)
    (h : ∀ c ∈ K ∩ Ico 0 (2 * Real.pi), EqOn (holonomy u) (holonomy w) (disc c r)) :
    EqOn (holonomy u) (holonomy w) (discs K r) := by
  have h1 (y z : ℝ) : holonomy u (y + 2 * Real.pi, z) = holonomy w (y + 2 * Real.pi, z) ↔
      holonomy u (y, z) = holonomy w (y, z) := by
    rw [hu.holonomy_add, hw.holonomy_add, ← conjEquiv_apply star_unitJ_mul unitJ_mul_star,
      ← conjEquiv_apply star_unitJ_mul unitJ_mul_star, (conjEquiv _ _).injective.eq_iff]
  have h2 : Function.Periodic (fun c => c ∈ K → EqOn (holonomy u) (holonomy w) (disc c r))
      (2 * Real.pi) := fun c => propext (imp_congr hK.add_mem_iff
    ⟨fun h x hx => (h1 x.1 x.2).1 (h ?_), fun h x hx => ?_⟩)
  · intro x hx
    obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 hx
    obtain ⟨c', hc', h3⟩ := h2.exists_mem_Ico₀ Real.two_pi_pos c
    exact h3.mpr (fun hcK => h c' ⟨hcK, hc'⟩) hc hx
  · simpa [disc] using hx
  · have h3 := (h1 (x.1 - 2 * Real.pi) x.2).2 (h ?_)
    · simpa using h3
    · simp only [disc, mem_ofPred_eq] at hx ⊢
      convert hx using 3
      ring

end SplitCircles

namespace Orbifold

open OrbifoldSpace SplitCircles
open RegularPart (val)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T} {D : Set (ℝ × ℝ)} {q : ℝ × ℝ × ℝ → RegularPart I X}
  {U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {A B : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- Connections which are isomorphic in split coordinates are gauge equivalent. -/
theorem QuaternionBundle.IsSplit.isGaugeEquivalent [CompactSpace (Cover I X)] (h : F.IsSplit D q U)
    (hD : IsOpen D) (hD' : ∀ y z, (y + 2 * Real.pi, z) ∈ D ↔ (y, z) ∈ D)
    (ht : InstantonKnot.IsThin T.cover (regular : Set (Cover I X))ᶜ) (hA : F.IsConnection A)
    (hB : F.IsConnection B) {g : ℝ × ℝ × ℝ → ℍ[ℝ]} (hg : IsTwisted D g)
    (hg1 : ∀ p ∈ wide D, ‖g p‖ = 1) (hAB : Intertwines (wide D)
      (T.onRegular.pullForm q U (A ∘ val)) (T.onRegular.pullForm q U (B ∘ val)) g) :
    F.IsGaugeEquivalent A B := by
  obtain ⟨u, hu, hug, hdu⟩ := h.exists_isSmooth hD hD' hg
  refine hA.isGaugeEquivalent_of_onRegular hB ht hu (fun x => ?_) fun i x => ?_
  · obtain ⟨p, hp, rfl⟩ := h.exists_eq x
    rw [← (U p).norm_map, hug p hp, hg1 p hp]
  · obtain ⟨p, hp, rfl⟩ := h.exists_eq x
    obtain ⟨v, hv⟩ := h.exists_pullForm_eq hp i
    have h1 := (hdu p hp v).trans ((hAB p hp).2 v)
    rw [hv, hv, hv, ← hug p hp, ← h.map_mul _ _ hp, ← h.map_mul _ _ hp, ← map_sub] at h1
    exact (U p).injective h1

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {K : Set ℝ} {r R : ℝ}
  {S : SliceTerm F} {ψ : ℝ × ℝ → ℝ}

/-- **At most `2 ^ n` classes.** -/
theorem QuaternionBundle.IsSplit.card_criticalClass_le [CompactSpace (Cover I X)]
    (hK : IsRow K r R) (h : F.IsSplit (discs K r) q U)
    (ht : InstantonKnot.IsThin T.cover (regular : Set (Cover I X))ᶜ) (hS : S.IsDiscTerm q U ψ)
    (hψ : Continuous ψ) (hψD : tsupport ψ ⊆ discs K r)
    (hψ0 : ∀ c ∈ K, ∫ x in disc c r, ψ x ≠ 0 ∧ |∫ x in disc c r, ψ x| < Real.pi) :
    Finite S.CriticalClass ∧ Nat.card S.CriticalClass ≤ 2 ^ (K ∩ Ico 0 (2 * Real.pi)).ncard := by
  have hD : IsOpen (discs K r) := isOpen_discs K r
  have hA (A : {A // S.IsCritical A}) := (h.isCritical hK hS hψD A.2).exists_isFlatFrame hK hψ hψD
    (fun c hc => (hψ0 c hc).1) fun c hc => (hψ0 c hc).2
  choose w hw s hs using hA
  let Φ (ξ : S.CriticalClass) (c : ↥(K ∩ Ico 0 (2 * Real.pi))) : ℤˣ := s ξ.out c c.2.1
  have hΦ : Function.Injective Φ := fun ξ η hξη => by
    rw [← Quotient.out_eq ξ, ← Quotient.out_eq η]
    refine Quotient.sound ?_
    obtain ⟨g, hg, hg1, hAB⟩ := (hw ξ.out).exists_intertwines hD (fun _ _ => hK.add_mem_discs_iff)
      (h.isConnection hD (fun _ _ => hK.add_mem_discs_iff) ξ.out.2.1)
      (h.isConnection hD (fun _ _ => hK.add_mem_discs_iff) η.out.2.1) (hw η.out)
      ((hw ξ.out).eqOn_holonomy hK (hw η.out) fun c hc x hx => by
        rw [hs ξ.out c hc.1 x hx, hs η.out c hc.1 x hx]
        exact congrArg (fun s : ℤˣ => ((s : ℤ) : ℍ[ℝ])) (congrFun hξη ⟨c, hc⟩))
    exact h.isGaugeEquivalent hD (fun _ _ => hK.add_mem_discs_iff) ht ξ.out.2.1 η.out.2.1 hg hg1 hAB
  have : Finite ↥(K ∩ Ico 0 (2 * Real.pi)) := hK.finite_inter_Ico _ _
  refine ⟨.of_injective Φ hΦ, (Nat.card_le_card_of_injective Φ hΦ).trans_eq ?_⟩
  rw [Nat.card_fun, Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_units_int]

end Orbifold

end FurtherProofs
