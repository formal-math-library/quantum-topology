import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.Forget
import Canon.Lemmas.LanglandsSpectral.HK.ChainPointPush

/-!
# Chains on discs are cofibred over operations and algebras

A chain has an image along every map of operations and algebras and every morphism of chains
factors uniquely those out of its source: the hypotheses on `chainBase` of the transports of
chains with roots.

## Main results

* `LanglandsTheory.Hecke.chainBase_exists_lift`, `LanglandsTheory.Hecke.chainBase_existsUnique_factor`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- A chain has images over all maps of operations and algebras. -/
theorem chainBase_exists_lift (a : ChainPoint.{u, u + 1} X (hopfGroup k H))
    {d : OperationWithAlgebra k} (f : (chainBase k H X).obj a ⟶ d) :
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (chainBase k H X).IsHomLift f φ :=
  ⟨LanglandsSpectral.ChainPoint.push a f.1 f.2, LanglandsSpectral.ChainPoint.toPush a f.1 f.2,
    IsHomLift.of_fac' _ _ _ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

/-- Every morphism of chains is cocartesian. -/
theorem chainBase_existsUnique_factor {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    (φ : a ⟶ b) (g : a ⟶ c) (w : (chainBase k H X).obj b ⟶ (chainBase k H X).obj c)
    (h : (chainBase k H X).map φ ≫ w = (chainBase k H X).map g) :
    ∃! χ : b ⟶ c, (chainBase k H X).map χ = w ∧ φ ≫ χ = g := by
  obtain ⟨χ, ⟨h₁, h₂, h₃⟩, hu⟩ := LanglandsSpectral.ChainPoint.existsUnique_factor φ g w.1 w.2
    (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact ⟨χ, ⟨Prod.ext h₁ h₂, h₃⟩,
    fun χ' h' => hu χ' ⟨congrArg Prod.fst h'.1, congrArg Prod.snd h'.1, h'.2⟩⟩

end LanglandsTheory.Hecke
