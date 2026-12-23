import Canon.HigherCat.CoherentNat
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Homotopy coherent transformations into a codiscrete groupoid

The nerve of the codiscrete category on a type `T` is the contractible Kan complex on the vertices
`T`: a simplex is any list of elements of `T`.  Hence any assignment of elements of `T` to the
vertices of a diagram of simplicial sets, natural or not, is the value on vertices of a homotopy
coherent transformation to the constant diagram at this nerve.

## Main results

* `HigherCat.exists_evalAt_eq_codiscrete`: the transformation of an assignment.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable {D : Type} [SmallCategory D] {T : Type} (F : D ⥤ SSet.{0})
  (g : ∀ d : D, F.obj d _⦋0⦌ → T)

/-- The element that `g` assigns to the vertex `j` of the simplex `a` of `F(d₀)`, carried to the
object of the chain `σ` at the vertex `i` of the simplex of the chain. -/
def vertexValue {n : ℕ} (σ : ComposableArrows D n) {q : SimplexCategoryᵒᵖ}
    (a : (F.obj σ.left).obj q) (j : Fin (q.unop.len + 1)) (i : Fin (n + 1)) : T :=
  g (σ.obj i) ((F.map (σ.map (homOfLE (Fin.zero_le i)))).app _
    ((F.obj σ.left).map (SimplexCategory.const ⦋0⦌ q.unop j).op a))

/-- The coherent family of an assignment of elements to vertices. -/
def codiscreteFamily :
    CoherentFamily F ((Functor.const D).obj (nerve (Codiscrete T))) Δ[0] :=
  fun _ σ =>
    { app := fun q => ↾fun x => Codiscrete.functor fun j =>
        vertexValue F g σ x.1 j ((SSet.stdSimplex.objEquiv x.2.1).toOrderHom j)
      naturality := fun q q' f => by
        refine ConcreteCategory.hom_ext _ _ fun ⟨a, t, u⟩ => ?_
        refine CategoryTheory.Functor.ext (fun j => Codiscrete.ext ?_) fun _ _ _ => rfl
        exact congrArg (fun v => g _ ((F.map (σ.map (homOfLE (Fin.zero_le _)))).app _ v))
          (((F.obj σ.left).map_comp_apply f (SimplexCategory.const ⦋0⦌ q'.unop j).op a).symm.trans
            (congrArg (fun h : ⦋0⦌ ⟶ q.unop => (F.obj σ.left).map h.op a)
              (SimplexCategory.const_comp ⦋0⦌ f.unop j))) }

/-- Carrying a simplex along two arrows and then taking a face is taking the face and carrying
it along the composite. -/
theorem map_app_map_comp {X Y Z : D} (e : X ⟶ Y) (f : Y ⟶ Z) {q q' : SimplexCategoryᵒᵖ}
    (c : q ⟶ q') (a : (F.obj X).obj q) :
    (F.map f).app q' ((F.obj Y).map c ((F.map e).app q a)) =
      (F.map (e ≫ f)).app q' ((F.obj X).map c a) := by
  rw [F.map_comp, ← NatTrans.naturality_apply (F.map e) c a]
  rfl

/-- The family of an assignment is coherent. -/
theorem codiscreteFamily_isCoherent : (codiscreteFamily F g).IsCoherent := by
  intro k n θ σ
  ext q ⟨a, t, u⟩
  refine CategoryTheory.Functor.ext (fun j => Codiscrete.ext ?_) fun _ _ _ => rfl
  let i := (SSet.stdSimplex.objEquiv t).toOrderHom j
  refine congrArg (g (σ.obj (θ.toOrderHom i))) ?_
  refine (map_app_map_comp F _ _ _ a).trans ?_
  exact congrArg (fun h => (F.map h).app (op ⦋0⦌)
    ((F.obj σ.left).map (SimplexCategory.const ⦋0⦌ q.unop j).op a)) (σ.map_comp _ _).symm

/-- Any assignment of elements of `T` to the vertices of a diagram is the value on vertices of a
homotopy coherent transformation to the constant diagram at the nerve of the codiscrete category
on `T`. -/
theorem exists_evalAt_eq_codiscrete :
    ∃ φ : (coherentNat F ((Functor.const D).obj (nerve (Codiscrete T)))) _⦋0⦌,
      ∀ (d : D) (x : F.obj d _⦋0⦌),
        ((coherentNat.evalAt d x).app (op ⦋0⦌) φ : ComposableArrows (Codiscrete T) 0).obj 0 =
          Codiscrete.mk (g d x) := by
  refine ⟨⟨codiscreteFamily F g, codiscreteFamily_isCoherent F g⟩, fun d x => ?_⟩
  refine congrArg Codiscrete.mk (congrArg (g d) ?_)
  have e : ((ComposableArrows.mk₀ d).map (homOfLE (Fin.zero_le 0))) = 𝟙 _ :=
    (ComposableArrows.mk₀ d).map_id _
  change (F.map ((ComposableArrows.mk₀ d).map _)).app _ ((F.obj d).map
    (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
      ((F.obj d).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x)) = x
  rw [SimplexCategory.const_eq_id, op_id, (F.obj d).map_id]
  exact (congrArg (fun h => (F.map h).app (op ⦋0⦌) x) e).trans
    (congrFun (congrArg (fun h => (ConcreteCategory.hom (h.app (op ⦋0⦌)) : _ → _))
      (F.map_id d)) x)

end HigherCat
