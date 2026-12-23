/-
Fusion 2-categories along monoidal equivalences.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.MonoidalEquivalenceSymm
import Canon.Lemmas.FurtherNotions.Presemisimple.SimpleIdentity
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.InvertibleCover
import Canon.Lemmas.ShortProofs.HigherFusion.FiniteSemisimpleTransfer

/-!
# Fusion 2-categories along monoidal equivalences

* `HigherFusion.isFusionTwoCategory_of_areMonoidallyEquivalent`: a linear monoidal 2-category that
  is monoidally equivalent to a fusion 2-category is one.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory FurtherProofs.EmergentFermions

namespace HigherFusion

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {B : Type u₁} [Bicategory.{w₁, v₁} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  [∀ a b : B', Preadditive (a ⟶ b)] [∀ a b : B', Linear k (a ⟶ b)] {MB : MonoidalBicategory B}
  {MB' : MonoidalBicategory B'}

/-- **Fusion 2-categories pass along monoidal equivalences.** -/
theorem isFusionTwoCategory_of_areMonoidallyEquivalent (h : AreMonoidallyEquivalent k MB MB')
    (hB : MB.IsLinear k) (hB' : IsFusionTwoCategory k MB') : IsFusionTwoCategory k MB := by
  have := hB.toLocallyLinear
  have := hB'.isLinear.toLocallyLinear
  obtain ⟨G, -, hG⟩ := areMonoidallyEquivalent_symm k h
  have hG := hG.isBiequivalence
  obtain ⟨H, hl, hH⟩ := h
  have hH := hH.isBiequivalence
  have := hl.additive
  have := hl.linear
  have hf := ShortProofs.HigherFusion.isFiniteSemisimpleTwoCategory_of_equivalence H.toPseudofunctor
    hH.2 hH.1 hB'.isFiniteSemisimpleTwoCategory
  refine isFusionTwoCategory_of_dualPair hB hf ?_ (R := G.obj) (fun X => ?_)
    (exists_cover_of_simple hf fun X _ => ?_)
  · have := hG.2 MB'.tensorUnit.unit MB'.tensorUnit.unit
    have := hB'.simple_unit
    have : Simple (G.map (𝟙 MB'.tensorUnit.unit)) := simple_obj (G.mapFunctor _ _) (𝟙 _)
    exact (FurtherNotions.Presemisimple.simple_id_iff_of_equivalent
      ⟨G.ι.hom, G.ι.inv, ⟨G.ι.unit⟩, ⟨G.ι.counit⟩⟩).2 (.of_iso (G.mapId _).symm)
  · obtain ⟨P, rfl⟩ := hB'.exists_rightDual X
    exact ⟨G.mapDualPair P, rfl⟩
  · obtain ⟨b, ⟨e⟩⟩ := hG.1 X
    exact ⟨b, ⟨.mkOfAdjointifyCounit e.counit.symm e.unit.symm⟩⟩

end HigherFusion
