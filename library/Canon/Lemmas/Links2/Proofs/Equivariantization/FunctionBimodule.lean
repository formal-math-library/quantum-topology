import Canon.Lemmas.Links2.Proofs.Equivariantization.FunctionAlgebra
import Canon.Lemmas.TensorCat.EquivariantFusion.BimoduleGrading
import Canon.Published2.Equivariantization.FunctionBimodule

/-!
# The degrees of the bimodules over the algebra of functions

The proofs grade the bimodules over the algebra of functions on a finite group by natural
projections.  The bimodules of a degree are the official ones of this degree.

## Main results

* `Published2.Links.EquivariantInduction.component_bimodGrading_iff`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open TensorCat.Equivariant (funAlg indPoint bimodGrading gradeProj lproj rproj)
open Published2.Induction (functionAlgebra)

universe w v u

namespace Published2.Links.EquivariantInduction

variable {G : Type w} [Group G] [Fintype G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [HasFiniteBiproducts C] (T : GroupAction G C) [∀ g, (T.F g).Additive]

/-- The algebra of functions of the proofs is the official one, so its bimodules are the bimodules
over the official algebra. -/
noncomputable def toBimod : BimodCatB (funAlg T) ≃ Bimod (functionAlgebra T) (functionAlgebra T) :=
  Equiv.cast (by rw [← funAlg_eq T]; rfl)

/-- **The bimodules of a degree agree**: a bimodule over the algebra of functions has degree `d` in
the grading of the proofs exactly if it has degree `d` in the official sense. -/
theorem component_bimodGrading_iff [MonoidalPreadditive C] [HasCoequalizers (Equivariant T)]
    [∀ X : Equivariant T, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : Equivariant T, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    [HasKernels (BimodCatB (funAlg T))]
    (hss : ∀ M : BimodCatB (funAlg T), ∃ (n : ℕ) (S : Fin n → BimodCatB (funAlg T))
      (b : Bicone S), (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (M ≅ b.pt))
    (d : G) (M : BimodCatB (funAlg T)) :
    (bimodGrading T hss).component d M ↔
      Equivariantization.bimoduleComponent T d (toBimod T M) := by
  have h1 : gradeProj M d = 𝟙 M ↔ ∀ g, lproj M g = rproj M (g * d) :=
    ⟨fun h => Equivariant.lproj_eq_rproj_of_gradeProj M
      (congrArg (fun f : M ⟶ M => f.hom.1) h), fun h => Bimod.hom_ext _ _ (Subtype.ext
        (Equivariant.gradeProj_val_of_lproj_eq_rproj M h))⟩
  have key {A A' : Mon (Equivariant T)} (h : A = A') {p : G → (𝟙_ C ⟶ A.X.obj)}
      {p' : G → (𝟙_ C ⟶ A'.X.obj)} (hp : p ≍ p') (e : Bimod A A = Bimod A' A') (M : Bimod A A) :
      (∀ g, Bimod.leftPoint M.actLeft.1 (p g) = Bimod.rightPoint M.actRight.1 (p (g * d))) ↔
        ∀ g, Bimod.leftPoint (cast e M).actLeft.1 (p' g) =
          Bimod.rightPoint (cast e M).actRight.1 (p' (g * d)) := by
    subst h
    obtain rfl := eq_of_heq hp
    rfl
  exact h1.trans (key (funAlg_eq T) (p := indPoint T) .rfl _ M)

end Published2.Links.EquivariantInduction
