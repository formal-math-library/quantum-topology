/-
The weight of the framed Kontsevich integral is the Reshetikhin–Turaev value.
-/
import Canon.Lemmas.Kontsevich.ClosedBraid.WeightValue
import Canon.Lemmas.Lie.DualCharacter
import Canon.Lemmas.QuantumGroup.UhTwistAssociator
import Canon.Lemmas.StrandChord.LieWeight.Reversal
import Canon.Lemmas.StrandChord.LieWeight.TraceSwap
import Canon.Lemmas.KZAssociator.Rescale
import Canon.Lemmas.StrandChord.KohnoDrinfeld
import Canon.Lemmas.QuantumInvariant.KillingLinkTrace
import Mathlib.Algebra.Lie.CartanCriterion

/-!
# The Lie algebra weight of the framed integral and the values of `τ_{g,ρ}`

* `Kontsevich.lieWeightSeries_framedLinkIntegral_eq_of_isKillingWordValue`: for a simple Lie
  algebra with an orthonormal basis of its Killing form the weight of the framed Kontsevich
  integral of a framed link is every value of the invariant `τ_{g,ρ}` of the link.
-/

open scoped TensorProduct Manifold
open UniversalEnvelopingAlgebra Braid Braid.BraidGroup StrandChord

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The brackets of a simple Lie algebra span it. -/
theorem LieAlgebra.IsSimple.span_lie_eq_top (k g : Type*) [CommRing k] [LieRing g]
    [LieAlgebra k g] [LieAlgebra.IsSimple k g] :
    Submodule.span k (Set.range fun p : g × g => ⁅p.1, p.2⁆) = ⊤ := by
  have hne : ¬ ∀ x y : g, ⁅x, y⁆ = 0 := fun h =>
    (LieAlgebra.IsSimple.non_abelian k (L := g)) ⟨h⟩
  let I : LieIdeal k g :=
    { Submodule.span k (Set.range fun p : g × g => ⁅p.1, p.2⁆) with
      lie_mem := fun {x y} _ => Submodule.subset_span ⟨(x, y), rfl⟩ }
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (R := k) I with h | h
  · refine absurd (fun x y => ?_) hne
    have hmem : ⁅x, y⁆ ∈ I := Submodule.subset_span ⟨(x, y), rfl⟩
    rwa [h, LieSubmodule.mem_bot] at hmem
  · rw [eq_top_iff]
    intro x _
    have : x ∈ I := h ▸ LieSubmodule.mem_top x
    exact this

namespace Kontsevich

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsSimple ℂ g]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {N : ℕ}

/-- **The weight of the framed integral is the Reshetikhin–Turaev value.**  For a simple Lie
algebra and an orthonormal basis of its Killing form, the weight of the framed Kontsevich
integral of a framed link in space is each value of `τ_{g,ρ}` of the link in the sphere. -/
theorem lieWeightSeries_framedLinkIntegral_eq_of_isKillingWordValue
    (b : Module.Basis (Fin N) ℂ g)
    (hb : ∀ i j, killingForm ℂ g (b i) (b j) = if i = j then 1 else 0)
    (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) {x : PowerSeries ℂ}
    (hL : QuantumInvariant.IsKillingWordValue ρ L.toSphere x) :
    ChordDiagram.lieWeightSeries (killingForm ℂ g) (LieModule.traceForm_lieInvariant ℂ g g) b hb ρ m
      (framedLinkIntegral L) = x := by
  obtain ⟨φ, hφ⟩ := Associator.exists_isDrinfeldAssociator_one
  have hB := LieModule.traceForm_lieInvariant ℂ g g
  have hfam : Raw.IsInvariantFamily ℂ fun a => UniversalEnvelopingAlgebra.ι ℂ (b a) :=
    Raw.isInvariantFamily_orthonormal (killingForm ℂ g) hB b hb (UniversalEnvelopingAlgebra.ι ℂ)
  obtain ⟨n, w, c, v, hw, hv0, hεv, hv, hxv⟩ :=
    QuantumInvariant.IsKillingWordValue.exists_trace_weightOperator b hb hfam hφ ρ L.toSphere hL
  have hτ := QuantumGroup.UhB.isSymmInvariantTensor_sum_tmul_self b hb
  have hW : ∀ i, PowerSeries.coeff i (CompletedChordAlgebra.lieWeightSeries ℂ hfam
      (CompletedChordAlgebra.evalChords ℂ 1 φ)) ∈ invariants ℂ g 3 := fun i => by
    rw [CompletedChordAlgebra.lieWeightSeries_evalChords]
    exact (Associator.IsDrinfeldAssociator.isAlgAssociator_eval hφ hτ).invariant i
  obtain ⟨θ, hθ⟩ := LieAlgebra.IsSimple.exists_lieEquiv_forall_trace_eq ℂ g
  rw [lieWeightSystem_framedLinkIntegral_eq_trace hfam
    kzAssociator_isAssociator hφ (killingForm ℂ g) hB hb ρ
    (fun ho hnd X => StrandChord.ChordAlgebra.lieWeightSystem_closures_reverse (killingForm ℂ g) hB
      b hb θ.toLieHom (fun y z => LieAlgebra.killingForm_of_equiv_apply θ y z) ρ
      (fun l => hθ V ρ l) ho hnd X) L hw, hxv]
  exact mapCoeffs_trace_eq_of_coil hfam (killingForm ℂ g) hB hb hτ.2
    (LieAlgebra.IsSimple.span_lie_eq_top ℂ g) (isAssociator_evalChords hφ) hW v hv0 hεv hv
    (lift ℂ ρ) _

end Kontsevich

end
