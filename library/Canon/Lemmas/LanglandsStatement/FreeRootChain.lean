import Canon.LanglandsStatement.RootedGlobalChain
import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.LanglandsStatement.GlobalCutFixtures

/-!
# Chains of trivial bundles with free roots

Over every operation and every algebra the trivial bundle gives a chain without modifications, and
the algebra with its multiplication is a square root of the trivial line at each cut.

## Main definitions

* `LanglandsStatement.freeRootChain`: the chain with these roots.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands

open scoped TensorProduct

namespace LanglandsStatement

/-- The trivial group is the point. -/
instance isIso_hopfGroup_self {k : Type u} [Field k] : IsIso (hopfGroup k k).hom := by
  change IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k)))
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  infer_instance

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (G : Over (Spec (CommRingCat.of k))) [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  (ρ : ModuleOperation.{w}) {R : CommAlgCat.{u} k} (x : Fin ρ.tgt.size → (testScheme R ⟶ X))

/-- The chain of the trivial bundle with the free root of the trivial line at every cut. -/
def freeRootChain : RootedGlobalChain.{u, w} (StackLine.trivial (bunStack X G)) :=
  have h := GlobalCutFixtures.exists_constant x (SchemeTorsor.trivial G _)
  { chain := ⟨ρ, R, x, h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1,
      h.choose_spec.choose_spec.2.1⟩
    root := fun _ => ModuleCat.of R R
    invertible := fun _ => inferInstanceAs (Module.Invertible R R)
    square := fun _ => LinearMap.mul R R
    square_surjective := fun _ y => ⟨(1 : R) ⊗ₜ[R] y, one_mul (M := R) y⟩ }

end LanglandsStatement

end
