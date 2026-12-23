/-
2-dualizable 1-morphisms of the Morita 3-category of finitely cocomplete categories are twice
adjunctible.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgCatC.Proofs.Adjunction
import Canon.Lemmas.HigherFusion.GappedBoundary.TwoDualizableAdjoints

/-!
# 2-dualizable 1-morphisms are twice adjunctible

Let a 1-morphism of `Alg₁(Cat_k)` have a right adjoint, with a unit and a counit that have adjoints
on both sides. These adjoints are the units and the counits of adjunctions the other way round. They
differ by equivalences, so the adjoints go on for ever.

* `HigherFusion.BimodCatC.isTwoDualizable_iff_adjunctionChain`: a 1-morphism is 2-dualizable if and
  only if it lies in an infinite chain of adjunctions whose units and counits do so, too.
* `HigherFusion.BimodCatC.isTwoDualizable_iff_exists_right`: a right adjoint is enough.
-/

open CategoryTheory Bicategory

open StatementNotions.HomotopyOneCategory (homMk homMk_eq_iff exists_equivalence
  isLeftAdjointTo_homMk_iff)

universe w

namespace HigherFusion.BimodCatC

variable {k : Type w} [Field k] {A B : TensorCatC k} {F : BimodCatC k A B}

/-- A right adjoint whose unit and counit have adjoints on both sides gives an infinite chain. -/
theorem Adjunction.exists_adjunctionChain {G : BimodCatC k B A} (a : Adjunction F G)
    (hη : HasBothAdjoints a.unit) (hε : HasBothAdjoints a.counit) :
    ∃ c : AdjunctionChain F, c.HasAdjointChains := by
  obtain ⟨⟨η₁, ⟨aη₁⟩⟩, η₂, ⟨aη₂⟩⟩ := hη
  obtain ⟨⟨ε₁, ⟨aε₁⟩⟩, ε₂, ⟨aε₂⟩⟩ := hε
  obtain ⟨i, j, hi, hj⟩ := a.isAdjunction.exists_iso_of_adjoints (isAdjointness k)
    (isLeftAdjointTo_homMk_iff.2 ⟨aη₂⟩) (isLeftAdjointTo_homMk_iff.2 ⟨aε₂⟩)
    (isLeftAdjointTo_homMk_iff.2 ⟨aη₁⟩) (isLeftAdjointTo_homMk_iff.2 ⟨aε₁⟩)
  obtain ⟨u, hu, -⟩ := exists_equivalence i
  obtain ⟨v, hv, -⟩ := exists_equivalence j
  obtain ⟨i'⟩ := homMk_eq_iff.1 (hi.trans (congrArg (· ≫ _) hu.symm))
  obtain ⟨j'⟩ := homMk_eq_iff.1 (hj.trans (congrArg (_ ≫ ·) hv.symm))
  obtain ⟨f, f', hf, cf⟩ := (HasAllAdjoints.of_adjoints_equivalence aη₂ aη₁ u (.id _)
    (i' ≪≫ whiskerLeftIso _ (ρ_ _).symm)).exists_chain
  obtain ⟨g, g', hg, cg⟩ := (HasAllAdjoints.of_adjoints_equivalence aε₂ aε₁ (.id _) v
    (j' ≪≫ (λ_ _).symm)).exists_chain
  let b : Adjunction G F := .ofIsAdjunction (η := g' 0) (ε := f' 0) (a.isAdjunction.swap
    (isAdjointness k) (isLeftAdjointTo_homMk_iff.2 (hf ▸ (cf 0).1))
    (isLeftAdjointTo_homMk_iff.2 (hg ▸ (cg 0).1)))
  exact ⟨⟨fun _ => F, fun _ => G, rfl, fun _ => a, fun _ => b⟩, fun _ => ⟨⟨f, f', hf, cf⟩,
    ⟨g, g', hg, cg⟩, ⟨g', fun n => g (n + 1), rfl, fun n => ⟨(cg n).2, (cg (n + 1)).1⟩⟩,
    ⟨f', fun n => f (n + 1), rfl, fun n => ⟨(cf n).2, (cf (n + 1)).1⟩⟩⟩⟩

/-- **2-dualizable 1-morphisms are twice adjunctible**: they lie in infinite chains of adjunctions
whose units and counits lie in infinite chains of adjunctions again. -/
theorem isTwoDualizable_iff_adjunctionChain :
    F.IsTwoDualizable ↔ ∃ c : AdjunctionChain F, c.HasAdjointChains :=
  ⟨fun ⟨⟨_, a, hη, hε⟩, _⟩ => a.exists_adjunctionChain hη hε, fun ⟨c, hc⟩ => c.isTwoDualizable hc⟩

/-- For 2-dualizability a right adjoint is enough. -/
theorem isTwoDualizable_iff_exists_right : F.IsTwoDualizable ↔
    ∃ (G : BimodCatC k B A) (a : Adjunction F G),
      HasBothAdjoints a.unit ∧ HasBothAdjoints a.counit :=
  ⟨fun h => h.1, fun ⟨_, a, hη, hε⟩ =>
    isTwoDualizable_iff_adjunctionChain.2 (a.exists_adjunctionChain hη hε)⟩

end HigherFusion.BimodCatC
