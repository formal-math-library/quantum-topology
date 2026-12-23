/-
The rectified diagram of a coCartesian fibration and its strict transport.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.Value
import Canon.Lemmas.Links2.Proofs.HigherCategory.RectificationNerve
import Canon.Published2.InfinityCat.StrictTransport

/-!
# The rectified diagram and the strict transport

For a map `p` of simplicial sets to the nerve of a category `I`, the diagram `straighten p` of the
proofs sends an object `i` to the lifts of the arrows out of `i` that send every edge to a
coCartesian one.  This is the official strict transport of `p`.

In the proofs the objects of `I` may lie in a larger universe than the morphisms, while the official
version belongs to small categories.  So `I` is replaced by the category `ULiftHom I` with the same
objects and the same morphisms, moved to the universe of the objects.

## Main definitions

* `Published2.Links.StrictTransport.lifted`: the map `p` to the nerve of `ULiftHom I`.
* `Published2.Links.StrictTransport.straightenObjIso`: the isomorphism of the values.
* `Published2.Links.StrictTransport.straightenIso`: the isomorphism of the diagrams.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.Rectification
open Published2.Links.HigherCategory (nerveLiftIso)

universe u

noncomputable section

namespace Published2.Links.StrictTransport

variable {I : Type u} [Category.{0} I] {C : SSet.{u}} (p : C ⟶ nerve I)

/-- The map `p` to the nerve of the category with its morphisms in the universe of the objects. -/
abbrev lifted : C ⟶ nerve (ULiftHom.{u} I) :=
  p ≫ (nerveLiftIso I).hom

/-- The change of universe keeps the coCartesian edges. -/
theorem isCoCartesianEdge_lifted (e : C _⦋1⦌) :
    IsCoCartesianEdge (lifted p) e ↔ IsCoCartesianEdge p e := by
  constructor
  · intro h n σ₀ τ w he
    obtain ⟨σ, h1, h2⟩ := h n σ₀ (τ ≫ (nerveLiftIso I).hom)
      (by rw [← Category.assoc, w, Category.assoc]) he
    exact ⟨σ, h1, (cancel_mono (nerveLiftIso I).hom).1 ((Category.assoc _ _ _).trans h2)⟩
  · intro h n σ₀ τ w he
    obtain ⟨σ, h1, h2⟩ := h n σ₀ (τ ≫ (nerveLiftIso I).inv)
      (by rw [← Category.assoc, ← w]; simp) he
    exact ⟨σ, h1, by rw [← Category.assoc, h2]; simp⟩

/-- A chain of objects under `i`, with the morphisms in their first universe. -/
abbrev downChain {i : I} {n : ℕ} (c : ComposableArrows (Under (ULiftHom.up.{0, u, u}.obj i)) n) :
    ComposableArrows (Under i) n :=
  c ⋙ Under.post ULiftHom.down

/-- The simplices of the two values at `i`: maps to `C` from the product of a standard simplex and
the nerve of the objects under `i`, with coCartesian edges over the vertices of the simplex. -/
def simplexEquiv (i : I) (m : SimplexCategoryᵒᵖ) : (straightenObj p i).obj m ≃
    (strictTransportObj (lifted p) (ULiftHom.up.obj i) : SSet.{u}).obj m where
  toFun s := ⟨({
      app := fun Δ f => ↾fun c => s.1.app Δ (stdSimplex.objEquiv.symm f.unop, downChain c)
      naturality := fun {Δ Δ'} φ f => by
        refine ConcreteCategory.hom_ext _ _ fun c => ?_
        exact NatTrans.naturality_apply s.1 φ ((stdSimplex.objEquiv.symm f.unop, downChain c) :
          (SSet.stdSimplex.obj m.unop ⊗ nerve (Under i) : SSet.{u}).obj Δ) },
      stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from _)), by
    constructor
    · refine Functor.HomObj.ext (funext fun Δ => funext fun f =>
        ConcreteCategory.hom_ext _ _ fun c => ?_)
      exact congrArg (fun d : ComposableArrows I Δ.unop.len => d ⋙ ULiftHom.up.{0, u, u})
        (ConcreteCategory.congr_hom (NatTrans.congr_app s.2.1 Δ)
          ((stdSimplex.objEquiv.symm f.unop, downChain c) :
            (SSet.stdSimplex.obj m.unop ⊗ nerve (Under i) : SSet.{u}).obj Δ))
    · intro v e
      refine (isCoCartesianEdge_lifted p _).2 ((congrArg (IsCoCartesianEdge p) ?_).mp
        (s.2.2 (stdSimplex.objEquiv.symm v) (downChain e)))
      exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => s.1.app (op ⦋1⦌)
        (stdSimplex.objEquiv.symm (r ≫ v), downChain e))
        (SimplexCategory.isTerminalZero.hom_ext _ _)⟩
  invFun x := ⟨{
      app := fun Δ => ↾fun z =>
        x.1.1.app Δ (stdSimplex.objEquiv z.1).op (z.2 ⋙ Under.post ULiftHom.up)
      naturality := fun {Δ Δ'} φ => by
        refine ConcreteCategory.hom_ext _ _ fun z => ?_
        exact ConcreteCategory.congr_hom (x.1.1.naturality φ (stdSimplex.objEquiv z.1).op)
          (z.2 ⋙ Under.post ULiftHom.up) }, by
    constructor
    · refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
      exact congrArg (fun d : ComposableArrows (ULiftHom.{u} I) Δ.unop.len => d ⋙ ULiftHom.down)
        (ConcreteCategory.congr_hom (congrFun (congrFun (congrArg Functor.HomObj.app x.2.1) Δ)
          (stdSimplex.objEquiv z.1).op) (z.2 ⋙ Under.post ULiftHom.up))
    · intro v e
      refine (isCoCartesianEdge_lifted p _).1 ((congrArg (IsCoCartesianEdge (lifted p)) ?_).mp
        (x.2.2 (stdSimplex.objEquiv v) (e ⋙ Under.post ULiftHom.up)))
      exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => x.1.1.app (op ⦋1⦌) (r ≫ stdSimplex.objEquiv v).op
        (e ⋙ Under.post ULiftHom.up)) (SimplexCategory.isTerminalZero.hom_ext _ _)⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Prod.ext rfl
    (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)))

/-- **The values agree.**  For every map `p` to the nerve of a category `I` and every object `i` of
`I`, the simplicial set `straightenObj p i` of the proofs is isomorphic to the value at `i` of the
official strict transport. -/
def straightenObjIso (i : I) : straightenObj p i ≅
    (strictTransportObj (lifted p) (ULiftHom.up.obj i) : SSet.{u}) :=
  NatIso.ofComponents (fun m => (simplexEquiv p i m).toIso) fun {m m'} f => by
    refine ConcreteCategory.hom_ext _ _ fun s => Subtype.ext (Prod.ext ?_ ?_)
    · rfl
    · exact stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- **The diagrams agree.**  For every map `p` to the nerve of a category `I`, the rectified diagram
`straighten p` of the proofs is naturally isomorphic to the official strict transport of `p`. -/
def straightenIso : straighten p ≅ ULiftHom.up ⋙ strictTransport (lifted p) :=
  NatIso.ofComponents (straightenObjIso p) fun {i j} f => by
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun s =>
      Subtype.ext (Prod.ext ?_ ?_))
    · refine Functor.HomObj.ext (funext fun Δ => funext fun g =>
        ConcreteCategory.hom_ext _ _ fun c => ?_)
      exact congrArg (fun g' : m ⟶ Δ => s.1.app Δ (stdSimplex.objEquiv.symm g'.unop,
        downChain c ⋙ Under.map f)) (Category.comp_id g).symm
    · rfl

end Published2.Links.StrictTransport
