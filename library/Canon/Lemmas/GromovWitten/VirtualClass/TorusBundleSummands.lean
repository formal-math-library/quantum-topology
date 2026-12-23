/-
Some summands of a torus bundle.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.TorusBundleIso

/-!
# The vectors of some summands of a torus bundle

A torus bundle over a product of moduli spaces of stable curves is a sum of curve bundles.  The
vectors of some of the summands form a subbundle.  This file shows that the inclusion of its total
space is continuous.

## Main definition

* `GromovWitten.FixedMaps.TorusBundle.inclusion`: the inclusion of some summands.

## Main results

* `GromovWitten.FixedMaps.TorusBundle.inclusion_smul`: it respects the action of the scalars.
* `GromovWitten.FixedMaps.TorusBundle.injective_inclusion`.
-/

open Filter StableMappingClass.Moduli Topology

noncomputable section

namespace GromovWitten.FixedMaps.TorusBundle

open StableNodalCurve (Moduli)

variable {V : Type} [Finite V] {g n : V → ℕ} (B : TorusBundle g n) (p : B.index → Prop)
  {C : ∀ v, StableNodalCurve (g v) (n v)}

/-- The inclusion of some summands. -/
def inclusion : C((B.restrict p).Total, B.Total) where
  toFun := Quotient.map (fun x => ⟨x.1, B.extend x.1 p x.2⟩) fun x y ⟨e, he, h⟩ =>
    ⟨e, he, by rw [← h, extend_map]⟩
  continuous_toFun := by
    classical
    have : FirstCountableTopology (B.restrict p).Total :=
      (B.restrict p).partsHomeomorph.isInducing.firstCountableTopology
    refine continuous_iff_seqContinuous.2 fun X X₀ hX => ?_
    obtain ⟨C, D, h, x, x₀, H, hx, hk, rfl⟩ := exists_tendsToVector hX
    exact ((tendsToVector_extend_iff.2 hx).tendsto_mk H).congr'
      (hk.mono fun k hk => congrArg (Quotient.map _ _) hk)

theorem inclusion_mk (x : (B.restrict p).fibre C) :
    B.inclusion p (.mk x) = .mk (B.extend C p x) :=
  rfl

/-- The inclusion respects the action of the scalars. -/
theorem inclusion_smul (a : ℂ) (x : (B.restrict p).Total) :
    B.inclusion p (a • x) = a • B.inclusion p x :=
  Quotient.inductionOn x fun x => congrArg Total.mk ((B.extend x.1 p).map_smul a x.2)

/-- The inclusion is injective. -/
theorem injective_inclusion : Function.Injective (B.inclusion p) := fun x y =>
  Quotient.inductionOn₂ x y fun x y h => by
    obtain ⟨e, he, h⟩ := Quotient.exact h
    refine Quotient.sound ⟨e, he, ?_⟩
    rw [← project_extend y.2, ← project_extend ((B.restrict p).map e he x.2), extend_map]
    exact congrArg _ h

end GromovWitten.FixedMaps.TorusBundle
