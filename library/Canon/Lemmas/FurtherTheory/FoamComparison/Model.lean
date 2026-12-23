/-
Models of the coloured homology of a diagram on the top weight of a stage.
-/
import Canon.FoamCategories.ColouredHomology
import Canon.Lemmas.FoamCategories.Comparison.ModelComparison

/-!
# Models of coloured homology

A model of a diagram is a family of scalar functors on the top weight of a stage, without
unbounded weights, that gives the complex of the diagram its coloured homology tensor the values
on the identity, both tensor one more graded space.  Functors for each parity give a model when
summed over the parities.

* `FurtherTheory.FoamComparison.IsColouredModel`: the conditions on the model.
* `FurtherTheory.FoamComparison.exists_isColouredModel`: **the sum over the parities**.
-/

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody FoamCat

noncomputable section

namespace FurtherTheory.FoamComparison

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

/-- Contravariant linear functors on the hom category of the top weight of a stage, one for each
quantum degree, that kill the maps between different shifts of the identity, have on these shifts
the values of the foam functors tensor a space with a basis of degrees `d`, and give the complex
of the diagram its coloured homology, moved by `a` and `b`, tensor that space, both tensor one
more. -/
structure IsColouredModel (D : LinkDiagram n) (a b : ℤ) (s : ℕ) {B : Type} (d : B → ℤ)
    (G : ℤ → (killedWeight (k := k) n (stageWeight s ([] : List (Strand n))) ⟶
      killedWeight n (stageWeight s ([] : List (Strand n))))ᵒᵖ ⥤ ModuleCat.{0} k) : Prop where
  /-- The functors are additive. -/
  additive : ∀ j, (G j).Additive
  /-- The functors are linear. -/
  map_smul : ∀ j (X Z : killedWeight (k := k) n (stageWeight s ([] : List (Strand n))) ⟶
    killedWeight n (stageWeight s ([] : List (Strand n)))) (r : k) (f : X ⟶ Z),
    (G j).map (r • f).op = r • (G j).map f.op
  /-- They kill the maps between different shifts of the identity. -/
  map_eq_zero : ∀ j ⦃t t' : ℤ⦄, t ≠ t' → ∀ f : killedWord (k := k) n []
      (stageWeight s ([] : List (Strand n))) (stageWeight s []) rfl t ⟶
    killedWord n [] (stageWeight s []) (stageWeight s []) rfl t', (G j).map f.op = 0
  /-- Their values on the shifts of the identity. -/
  unit : ∀ j t, Nonempty ((G j).obj (Opposite.op (killedWord (k := k) n []
    (stageWeight s ([] : List (Strand n))) (stageWeight s []) rfl t)) ≃ₗ[k]
      ({c // j - d c = -t} → k))
  /-- Their homology on the complex of the diagram, tensor a space with a basis of degrees
  `w`. -/
  homology : ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (w : W → ℤ), ∀ i j, Nonempty
    ((∀ e, (((G (j - w e)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((CochainComplex.opEquivalence _).functor.obj
        (Opposite.op (killedDiagram k s D).1))).homology i) ≃ₗ[k]
      ∀ e c, colouredKRHomology k D 0 (i - a) (j - w e - d c - b) ×
        colouredKRHomology k D 1 (i - a) (j - w e - d c - b))

/-- **A coloured model from functors of both parities.** -/
theorem exists_isColouredModel (D : LinkDiagram n) {s : ℕ} (a b : ℤ) {B : Type} (d : B → ℤ)
    (G : ZMod 2 → ℤ → (killedWeight (k := k) n (stageWeight s ([] : List (Strand n))) ⟶
      killedWeight n (stageWeight s ([] : List (Strand n))))ᵒᵖ ⥤ ModuleCat.{0} k)
    [∀ ε j, (G ε j).Additive]
    (hsmul : ∀ ε j (X Z : killedWeight (k := k) n (stageWeight s ([] : List (Strand n))) ⟶
      killedWeight n (stageWeight s ([] : List (Strand n)))) (r : k) (f : X ⟶ Z),
      (G ε j).map (r • f).op = r • (G ε j).map f.op)
    (hzero : ∀ ε j ⦃t t' : ℤ⦄, t ≠ t' → ∀ f : killedWord (k := k) n []
        (stageWeight s ([] : List (Strand n))) (stageWeight s []) rfl t ⟶
      killedWord n [] (stageWeight s []) (stageWeight s []) rfl t', (G ε j).map f.op = 0)
    (hunit : ∀ j t, Nonempty ((∀ ε, (G ε j).obj (Opposite.op (killedWord (k := k) n []
      (stageWeight s ([] : List (Strand n))) (stageWeight s []) rfl t))) ≃ₗ[k]
        ({c // j - d c = -t} → k)))
    {W : Type} [Fintype W] [Nonempty W] (w : W → ℤ) (X : ZMod 2 → ℤ → ℤ → ModuleCat.{0} k)
    (hX : ∀ ε i j, Nonempty (((((G ε j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((CochainComplex.opEquivalence _).functor.obj
        (Opposite.op (killedDiagram k s D).1))).homology i) ≃ₗ[k] X ε i j))
    (hKR : ∀ i j, Nonempty ((∀ e ε, X ε i (j - w e)) ≃ₗ[k]
      ∀ e c, colouredKRHomology k D 0 (i - a) (j - w e - d c - b) ×
        colouredKRHomology k D 1 (i - a) (j - w e - d c - b))) :
    ∃ G' : ℤ → (killedWeight (k := k) n (stageWeight s ([] : List (Strand n))) ⟶
        killedWeight n (stageWeight s ([] : List (Strand n))))ᵒᵖ ⥤ ModuleCat.{0} k,
      IsColouredModel D a b s d G' :=
  ⟨fun j => piFunctor fun ε => G ε j,
    { additive := fun _ => inferInstance
      map_smul := fun j X Z r f => ModuleCat.hom_ext (LinearMap.ext fun x => funext fun ε =>
        congrArg (fun g => g.hom (x ε)) (hsmul ε j X Z r f))
      map_eq_zero := fun j _ _ h f => ModuleCat.hom_ext (LinearMap.ext fun x => funext fun ε =>
        congrArg (fun g => g.hom (x ε)) (hzero ε j h f))
      unit := hunit
      homology := ⟨W, inferInstance, inferInstance, w, fun i j =>
        ⟨(LinearEquiv.piCongrRight fun e =>
            (nonempty_homology_piFunctor (fun ε => G ε (j - w e))
              ((CochainComplex.opEquivalence _).functor.obj
                (Opposite.op (killedDiagram k s D).1)) i).some.trans
              (LinearEquiv.piCongrRight fun ε => (hX ε i (j - w e)).some)).trans
          (hKR i j).some⟩⟩ }⟩

end FurtherTheory.FoamComparison

end
