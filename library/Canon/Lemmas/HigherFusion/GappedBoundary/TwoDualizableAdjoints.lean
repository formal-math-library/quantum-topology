/-
Chains of adjoints make 1-morphisms 2-dualizable.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Adjunction

/-!
# Chains of adjoints and 2-dualizable 1-morphisms

* `HigherFusion.BimodCatC.HasAdjointChain.hasBothAdjoints`: a 2-morphism in an infinite chain of
  adjunctions has a left and a right adjoint.
* `HigherFusion.BimodCatC.AdjunctionChain.isTwoDualizable`: a 1-morphism in a chain whose units
  and counits lie in chains is 2-dualizable.
-/

namespace HigherFusion.BimodCatC

open CategoryTheory

universe w

variable {k : Type w} [Field k] {A B : TensorCatC k}

/-- A chain through a 2-morphism gives it a left adjoint and a right adjoint. -/
theorem HasAdjointChain.hasBothAdjoints {M N : BimodCatC k A B} {f : M ⟶ N}
    (h : HasAdjointChain f) : HasBothAdjoints f := by
  obtain ⟨F, G, rfl, hFG⟩ := h
  refine ⟨⟨G (-1), ?_⟩, G 0, (hFG 0).1⟩
  simpa using (hFG (-1)).2

/-- A 1-morphism in an infinite chain of adjunctions whose units and counits are in infinite chains
again is 2-dualizable: the two adjunctions of the chain next to it will do. -/
theorem AdjunctionChain.isTwoDualizable {F : BimodCatC k A B} (c : AdjunctionChain F)
    (hc : c.HasAdjointChains) : F.IsTwoDualizable := by
  have key : ∀ {G : BimodCatC k A B}, G = F → ∀ (a : Adjunction G (c.backward 0))
      (b : Adjunction (c.backward (-1)) G), HasAdjointChain a.unit → HasAdjointChain a.counit →
        HasAdjointChain b.unit → HasAdjointChain b.counit → F.IsTwoDualizable := by
    rintro G rfl a b h₁ h₂ h₃ h₄
    exact ⟨⟨_, a, h₁.hasBothAdjoints, h₂.hasBothAdjoints⟩,
      _, b, h₃.hasBothAdjoints, h₄.hasBothAdjoints⟩
  exact key c.forward_zero (c.adjunction 0) (c.adjunction' (-1)) (hc 0).1 (hc 0).2.1
    (hc (-1)).2.2.1 (hc (-1)).2.2.2

end HigherFusion.BimodCatC
