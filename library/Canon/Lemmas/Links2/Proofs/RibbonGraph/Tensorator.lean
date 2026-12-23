/-
The tensorator of the evaluation of ribbon diagrams.
-/
import Canon.Lemmas.Links2.Proofs.RibbonGraph.Evaluation
import Canon.Published2.TangleCalculus

/-!
# The tensorator of evaluations

The proofs compare the evaluation of a juxtaposition of two boundaries with the tensor product of
their evaluations by `RibbonGraphB.Boundary.evalObjTensor`.  The official notion is the comparison
isomorphism of the functor of Reshetikhin and Turaev (`Published2.TangleCalculus.braided`).

## Main results

* `Published2.Links.RibbonGraph.evalObjTensor_hom_eq`: they agree for all boundaries.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonDiagramB RibbonGraphB

noncomputable section

namespace Published2.Links.RibbonGraph

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The rebracketing that joins two rows in list form has the comparison of the products of their
lists as value. -/
theorem arrow_rowMap_join {l m n : List (V × Bool)} (hn : n = l ++ m)
    (s : (listRow l).tensor (listRow m) ⟶ listRow n) :
    Arrow.mk (rowMap s) = Arrow.mk
      (RibbonGraphB.tensorListAppend (l.map signedObj) (m.map signedObj)).hom := by
  subst hn
  obtain ⟨t, ht⟩ := exists_rowMap_eq_tensorListAppend l m
  have key : ∀ {P Q P' Q' : V} {f : P ⟶ Q} {g : Q ⟶ P} {f' : P' ⟶ Q'} {g' : Q' ⟶ P'} [IsIso g],
      f ≫ g = 𝟙 P → f' ≫ g' = 𝟙 P' → Arrow.mk g = Arrow.mk g' → Arrow.mk f = Arrow.mk f' := by
    intro P Q P' Q' f g f' g' _ h h' e
    obtain rfl : Q = Q' := congrArg (fun φ : Arrow V => φ.left) e
    obtain rfl : P = P' := congrArg (fun φ : Arrow V => φ.right) e
    obtain rfl : g = g' := Arrow.mk_injective _ _ e
    rw [(cancel_mono g).1 (h.trans h'.symm)]
  refine key ?_ (tensorListAppend_comp_tensorListAppend _ _) ht
  rw [← rowMap_comp, Subsingleton.elim (s ≫ t) (𝟙 _), rowMap_id]

/-- A rebracketing joins the rows of two boundaries to the row of their juxtaposition. -/
theorem nonempty_join (A B : Boundary V) : Nonempty
    ((listRow A.colWord).tensor (listRow B.colWord) ⟶ listRow (A.tensor B).colWord) := by
  obtain ⟨t, -⟩ := exists_rowMap_eq_tensorListAppend A.colWord B.colWord
  rw [Boundary.colWord_tensor]
  exact ⟨inv t⟩

variable [BraidedCategory V]

/-- **The tensorator is the comparison isomorphism of the functor of Reshetikhin and Turaev.** For
all boundaries `A` and `B` the comparison of the product of the evaluations of `A` and `B` with the
evaluation of the juxtaposition is that of the functor at the rows of `A` and `B`, followed by the
value of the rebracketing which joins the two rows; there is just one (`nonempty_join`). -/
theorem evalObjTensor_hom_eq (r : TensorCat.RibbonStructure V) (A B : Boundary V)
    (s : (listRow A.colWord).tensor (listRow B.colWord) ⟶ listRow (A.tensor B).colWord) :
    (Boundary.evalObjTensor A B).hom =
      (eqToHom (evalObj_eq_obj A) ⊗ₘ eqToHom (evalObj_eq_obj B)) ≫
        Functor.LaxMonoidal.μ r.tangleCalculus (listRow A.colWord) (listRow B.colWord) ≫
          r.tangleCalculus.map (GraphCat.rebracket s) ≫
            eqToHom (evalObj_eq_obj (A.tensor B)).symm := by
  have key : ∀ {P P' Q Q' R R' : V} {f : P ⊗ Q ⟶ R} {f' : P' ⊗ Q' ⟶ R'} (hP : P = P')
      (hQ : Q = Q') (hR : R = R'), Arrow.mk f = Arrow.mk f' →
        f = (eqToHom hP ⊗ₘ eqToHom hQ) ≫ 𝟙 _ ≫ f' ≫ eqToHom hR.symm := by
    rintro P P' Q Q' R R' f f' rfl rfl rfl e
    obtain rfl : f = f' := Arrow.mk_injective _ _ e
    simp
  refine key (evalObj_eq_obj A) (evalObj_eq_obj B) (evalObj_eq_obj (A.tensor B))
    (Eq.trans ?_ (arrow_rowMap_join (Boundary.colWord_tensor A B) s).symm)
  have hc : ∀ {P Q Q' : V} (f : P ⟶ Q) (h : Q = Q'), Arrow.mk (f ≫ eqToHom h) = Arrow.mk f := by
    rintro P Q Q' f rfl
    simp
  refine (hc _ (Boundary.evalObj_tensor A B).symm).trans ?_
  have hl (D : Boundary V) : D.pointList.map Boundary.ptObj = D.colWord.map signedObj := by
    rw [Boundary.colWord, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    obtain ⟨p, w, X, d⟩ := a
    cases d <;> rfl
  exact congrArg₂ (fun L L' => Arrow.mk (RibbonGraphB.tensorListAppend L L').hom) (hl A) (hl B)

end Published2.Links.RibbonGraph
