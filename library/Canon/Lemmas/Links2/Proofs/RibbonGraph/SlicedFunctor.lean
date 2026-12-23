import Canon.Lemmas.SharedLemmasB.Proofs.SlicedExpression
import Canon.Published2.TangleCalculus

/-!
# The evaluation of sliced diagrams and the graphical calculus

The proofs evaluate ribbon graphs on the category of sliced diagrams: its objects are lines of
signed colours and its morphisms words in elementary slices, up to the moves of sliced diagrams. The
official functor of Reshetikhin and Turaev is the graphical calculus
`TensorCat.RibbonStructure.tangleCalculus` on the category `RibbonDiagramB.GraphCat` of expressions
in elementary graphs up to isotopy. The two categories are equivalent, a row going to the line of
its entries and an expression to its sliced diagram, and along this equivalence the two functors are
isomorphic.

## Main definitions and results

* `Published2.Links.RibbonGraph.sliceFunctor`: the functor from expressions to sliced diagrams.
* `Published2.Links.RibbonGraph.isEquivalence_sliceFunctor`: it is an equivalence of categories, and
  monoidal by `Published2.Links.RibbonGraph.monoidalSliceFunctor`.
* `Published2.Links.RibbonGraph.sliceFunctorCompEvalIso`: it carries the one evaluation to the
  other.
* `Published2.Links.RibbonGraph.isMonoidal_sliceFunctorCompEvalIso`: and the tensor structure of the
  one to that of the other.
-/

universe v u

open CategoryTheory MonoidalCategory
open RibbonDiagramB RibbonDiagramB.OtherBridge
open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory

noncomputable section

namespace Published2.Links.RibbonGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A bracketed row of signed colours, rebracketed as the nested row of its entries. -/
def nestLine : ∀ X : FreeMonoidalCategory (C × Bool), X ≅ nest (line X).ends
  | .of a => (nestSingle a).symm
  | .unit => Iso.refl _
  | .tensor X Y => (nestLine X ⊗ᵢ nestLine Y) ≪≫ (nestAppend (line X).ends (line Y).ends).symm

variable [BraidedCategory C] [RibbonCategory C]

/-- Every sliced diagram between the lines of two rows is that of an expression. -/
theorem exists_sliced_eq {X Y : FreeMonoidalCategory (C × Bool)} (t : line X ⟶ line Y) :
    ∃ T : RibbonDiagramB C X Y, sliced T = t := by
  induction t using hom_ind with | h w => ?_
  refine ⟨(RibbonDiagramB.struct (nestLine X).hom).comp ((wordExpression w.slices w.isPath).comp
    (RibbonDiagramB.struct (nestLine Y).inv)), ?_⟩
  refine (sliced_conj _ _ _ _ rfl rfl (line_nest (line X).ends) (line_nest (line Y).ends)
    (sliced_wordExpression w.slices w.isPath)).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

variable (C) in
/-- The functor from expressions in elementary graphs to sliced diagrams: a row of signed colours
goes to the line of its entries, the class of an expression to the class of its sliced diagram. -/
def sliceFunctor : GraphCat C ⥤ DiagramCategory C (CouponColour C) where
  obj X := line X
  map {X Y} f := Quotient.liftOn (s := GraphCat.isotopy X Y) f sliced
    fun _ _ h => sliced_eq_of_isotopic h
  map_id _ := rfl
  map_comp f g := by
    obtain ⟨T, rfl⟩ := GraphCat.Hom.mk_surjective f
    obtain ⟨T', rfl⟩ := GraphCat.Hom.mk_surjective g
    rfl

/-- **Expressions up to isotopy and sliced diagrams up to their moves are equivalent categories.**
-/
instance isEquivalence_sliceFunctor : (sliceFunctor C).IsEquivalence where
  faithful := ⟨fun {X Y f g} h => by
    obtain ⟨T, rfl⟩ := GraphCat.Hom.mk_surjective f
    obtain ⟨T', rfl⟩ := GraphCat.Hom.mk_surjective g
    exact GraphCat.Hom.sound (SharedLemmasB.sliced_eq_iff.1 h)⟩
  full := ⟨fun {X Y} t => by
    obtain ⟨T, hT⟩ := exists_sliced_eq t
    exact ⟨GraphCat.homMk T, hT⟩⟩
  essSurj := ⟨fun s => ⟨nest s.ends, ⟨eqToIso (line_nest s.ends)⟩⟩⟩

/-- The equivalence is strictly monoidal: it puts lines and sliced diagrams side by side as rows and
expressions are. -/
instance monoidalSliceFunctor : (sliceFunctor C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun {X Y} f Z => by
        obtain ⟨T, rfl⟩ := GraphCat.Hom.mk_surjective f
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact (tensorHom_id _ _).symm
      μIso_hom_natural_right := fun {X Y} Z f => by
        obtain ⟨T, rfl⟩ := GraphCat.Hom.mk_surjective f
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact (id_tensorHom _ _).symm
      associativity := fun X Y Z => by
        show 𝟙 (line X ⊗ line Y) ▷ line Z ≫ 𝟙 _ ≫ (α_ (line X) (line Y) (line Z)).hom =
          (α_ (line X) (line Y) (line Z)).hom ≫ line X ◁ 𝟙 (line Y ⊗ line Z) ≫ 𝟙 _
        simp
      left_unitality := fun X => by
        show (λ_ (line X)).hom = 𝟙 (𝟙_ _) ▷ line X ≫ 𝟙 _ ≫ (λ_ (line X)).hom
        simp
      right_unitality := fun X => by
        show (ρ_ (line X)).hom = line X ◁ 𝟙 (𝟙_ _) ≫ 𝟙 _ ≫ (ρ_ (line X)).hom
        simp }

/-- **The evaluation of sliced diagrams is the graphical calculus.** Let `r` be the ribbon structure
whose twist is that of the ribbon category `C`. The evaluation of the sliced diagram of an
expression is the morphism that the expression depicts, up to the comparison of the product of the
line of a row with the product of the row; this is an isomorphism of functors on the whole category
of expressions. -/
def sliceFunctorCompEvalIso (r : TensorCat.RibbonStructure C)
    (hr : ∀ X : C, r.twist.hom.app X = (RibbonCategory.twist X).hom) :
    sliceFunctor C ⋙ evalFunctor ≅ r.tangleCalculus :=
  NatIso.ofComponents (fun X => lineIso X) fun {X Y} f => by
    obtain ⟨T, rfl⟩ := GraphCat.Hom.mk_surjective f
    exact evaluation_map_sliced r.twist hr T

/-- **The tensor structures of the two evaluations.** The isomorphism respects the tensor
structures: on the left that of the evaluation of sliced diagrams, on the right the official one. -/
theorem isMonoidal_sliceFunctorCompEvalIso (r : TensorCat.RibbonStructure C)
    (hr : ∀ X : C, r.twist.hom.app X = (RibbonCategory.twist X).hom) :
    letI : (evalFunctor (C := C)).Monoidal :=
      (evaluationMonoidal (respectsCouponMoves id RenormalizedInvariant.couponColour)).toMonoidal
    NatTrans.IsMonoidal (sliceFunctorCompEvalIso r hr).hom := by
  refine ⟨?_, fun X Y => ?_⟩
  · change (Functor.LaxMonoidal.ε evalFunctor ≫ evalFunctor.map (𝟙 (𝟙_ _))) ≫
      Functor.OplaxMonoidal.η evalFunctor = 𝟙 (𝟙_ C)
    rw [evalFunctor.map_id, Category.comp_id, Functor.Monoidal.ε_η]
  · change (Functor.LaxMonoidal.μ evalFunctor (line X) (line Y) ≫
      evalFunctor.map (𝟙 (line X ⊗ line Y))) ≫
        Functor.OplaxMonoidal.δ evalFunctor (line X) (line Y) ≫
          ((lineIso X).hom ⊗ₘ (lineIso Y).hom) = ((lineIso X).hom ⊗ₘ (lineIso Y).hom) ≫ 𝟙 _
    rw [evalFunctor.map_id, Category.comp_id, Functor.Monoidal.μ_δ_assoc, Category.comp_id]

end Published2.Links.RibbonGraph
