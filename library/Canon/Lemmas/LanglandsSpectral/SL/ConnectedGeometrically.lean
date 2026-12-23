import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.Extension
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Connected schemes over an algebraically closed field

An extension of an algebraically closed field is geometrically connected, tensor products of
fields over such a field being domains.  Base change along it is flat, surjective and
quasi-compact, so a quotient map, and keeps connectedness: connected schemes over an algebraically
closed field are geometrically connected.

## Main results

* `LanglandsSpectral.geometricallyConnected_of_isAlgClosed`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- A field over an algebraically closed field is geometrically connected over it. -/
theorem geometricallyConnected_specMap (K : Type u) [Field K] [Algebra k K] :
    GeometricallyConnected (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
  refine ⟨geometrically_iff_of_commRing.2 fun L _ _ Z fst snd h => ?_⟩
  have := CurveField.Descent.isDomain_tensorProduct k L K
  have : IrreducibleSpace (PrimeSpectrum (K ⊗[k] L)) := inferInstance
  exact (h.isoPullback ≪≫ pullbackSpecIso k K L).hom.homeomorph.connectedSpace_iff.2
    (inferInstanceAs (ConnectedSpace (PrimeSpectrum (K ⊗[k] L))))

/-- **A connected scheme over an algebraically closed field is geometrically connected.** -/
theorem geometricallyConnected_of_isAlgClosed {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [ConnectedSpace X] : GeometricallyConnected f := by
  refine ⟨geometrically_iff_of_commRing.2 fun K _ _ Z fst snd h => ?_⟩
  let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have := geometricallyConnected_specMap (k := k) K
  have : Flat g := (Flat.SpecMap_iff).2 (RingHom.flat_algebraMap_iff.2 inferInstance)
  let p := pullback.fst f g
  have hq : Topology.IsQuotientMap p := Flat.isQuotientMap_of_surjective p
  have hc : _root_.IsConnected (p ⁻¹' (Set.univ : Set X)) :=
    Topology.IsCoinducing.isConnected_preimage_of_isClosed p.isConnected_preimage_singleton
      hq.isCoinducing isClosed_univ isConnected_univ
  rw [Set.preimage_univ, ← connectedSpace_iff_univ] at hc
  exact h.isoPullback.hom.homeomorph.connectedSpace_iff.2 hc

end LanglandsSpectral

end
