import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.LocalizationNerve
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Diagrams in nerves over the homotopy category of a small shape

A diagram in the nerve of a category comes from a functor on the homotopy category of its shape,
also when the shape lies in a smaller universe than the category.

## Main results

* `FurtherNotions.AccessibleNerve.exists_toNerve_comp_liftedFunctor`
* `FurtherNotions.AccessibleNerve.exists_edge_of_toNerve`: morphisms of the homotopy category are edges.
-/

universe v u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace FurtherNotions.AccessibleNerve

private theorem arrowEquiv_edge {C : Type u} [Category.{v} C] {x y : (nerve C) _⦋0⦌}
    (e : (nerve C).Edge x y) :
    ComposableArrows.arrowEquiv e.edge = Arrow.mk (nerve.homEquiv e) :=
  (congrArg ComposableArrows.arrowEquiv (nerve.mk₁_homEquiv_apply e)).symm

variable {K : SSet.{v}} {D : Type (max u v)} [Category.{v} D]
  (q : SSet.uliftFunctor.{u, v}.obj K ⟶ nerve D)

/-- An edge of a shape, as an edge of the lifted shape. -/
abbrev liftedEdge {x y : K _⦋0⦌} (e : Edge x y) :
    Edge (X := SSet.uliftFunctor.{u, v}.obj K) ⟨x⟩ ⟨y⟩ :=
  Edge.mk ⟨e.edge⟩ (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)

/-- A diagram on a lifted shape, as a functor on the homotopy category of the shape. -/
def liftedFunctor : ((truncation 2).obj K).HomotopyCategory ⥤ D :=
  Truncated.HomotopyCategory.lift (V := (truncation 2).obj K)
    (fun x ↦ nerveEquiv (q.app (op ⦋0⦌) ⟨x⟩))
    (fun e ↦ nerve.homEquiv ((liftedEdge (Edge.ofTruncated e)).map q))
    (fun x ↦ by
      have h : (Edge.id (X := SSet.uliftFunctor.{u, v}.obj K) ⟨x⟩).map q = Edge.id _ :=
        Edge.map_id _ _
      exact (congrArg nerve.homEquiv h).trans (nerve.homEquiv_id _))
    (fun {_ _ _ e f g} h ↦ nerve.homEquiv_comp ((Edge.CompStruct.mk
      (e₀₁ := liftedEdge (Edge.ofTruncated e)) (e₁₂ := liftedEdge (Edge.ofTruncated f))
      (e₀₂ := liftedEdge (Edge.ofTruncated g))
      ⟨(Edge.CompStruct.ofTruncated h).simplex⟩
      (congrArg ULift.up (Edge.CompStruct.ofTruncated h).d₂)
      (congrArg ULift.up (Edge.CompStruct.ofTruncated h).d₀)
      (congrArg ULift.up (Edge.CompStruct.ofTruncated h).d₁)).map q))

/-- A diagram on a lifted shape comes from its functor on the homotopy category. -/
theorem exists_toNerve_comp_liftedFunctor :
    ∃ η : K ⟶ nerve ((truncation 2).obj K).HomotopyCategory,
      (∀ {x y : K _⦋0⦌} (e : Edge x y), Arrow.mk (nerve.homEquiv (e.map η)) =
        Arrow.mk (Truncated.HomotopyCategory.homMk e.toTruncated)) ∧
      ∀ {n : SimplexCategoryᵒᵖ} (x : K.obj n),
        ((η.app n x : ComposableArrows _ _) ⋙ liftedFunctor q : ComposableArrows D _) =
          q.app n ⟨x⟩ := by
  obtain ⟨η, hη⟩ := InfinityCat.exists_toNerve_homotopyCategory K
  refine ⟨η, hη, fun x ↦ ?_⟩
  let f : SSet.uliftFunctor.{u, v}.obj K ⟶ nerve D :=
    { app _ := ↾fun x ↦ (η.app _ x.down : ComposableArrows _ _) ⋙ liftedFunctor q
      naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x ↦
        congrArg (· ⋙ liftedFunctor q) (NatTrans.naturality_apply η θ x.down) }
  have h : f = q := InfinityCat.hom_ext_of_app_one fun e ↦ by
    let E : Edge (K.δ 1 e.down) (K.δ 0 e.down) := Edge.mk e.down rfl rfl
    refine ComposableArrows.arrowEquiv.injective
      (Eq.trans ?_ (arrowEquiv_edge ((liftedEdge E).map q)).symm)
    have h₁ := congrArg (liftedFunctor q).mapArrow.obj
      ((arrowEquiv_edge (E.map η)).trans (hη E))
    exact h₁.trans (congrArg Arrow.mk (Category.id_comp _))
  exact congrArg (fun g ↦ g.app _ ⟨x⟩) h

/-- In a quasicategory every morphism of the homotopy category out of the image of a vertex is the
class of an edge out of that vertex. -/
theorem exists_edge_of_toNerve [Quasicategory K]
    {η : K ⟶ nerve ((truncation 2).obj K).HomotopyCategory}
    (hη : ∀ {x y : K _⦋0⦌} (e : Edge x y), Arrow.mk (nerve.homEquiv (e.map η)) =
      Arrow.mk (Truncated.HomotopyCategory.homMk e.toTruncated)) (v : K _⦋0⦌)
    {b : ((truncation 2).obj K).HomotopyCategory}
    (f : (η.app _ v : ComposableArrows _ 0).obj 0 ⟶ b) :
    ∃ e : K _⦋1⦌, K.δ 1 e = v ∧ η.app _ e = ComposableArrows.mk₁ f := by
  obtain ⟨w, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
  have hv : (η.app _ v : ComposableArrows _ 0).obj 0 = Truncated.HomotopyCategory.mk v :=
    congrArg Arrow.leftFunc.obj (hη (Edge.id v))
  obtain ⟨e, he⟩ := InfinityCat.TwoCells.exists_homMk_eq (eqToHom hv.symm ≫ f)
  refine ⟨e.edge, e.src_eq, ComposableArrows.arrowEquiv.injective
    ((arrowEquiv_edge (e.map η)).trans ((hη e).trans ?_))⟩
  rw [he]
  exact (Arrow.mk_eq_mk_iff _ _).2
    ⟨hv.symm, rfl, congrArg (eqToHom hv.symm ≫ ·) (Category.comp_id f).symm⟩

end FurtherNotions.AccessibleNerve

end
