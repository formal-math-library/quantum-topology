import Canon.Lemmas.InfinityCat.Operators.Diagrams

/-!
# Evaluation along an edge

An edge from `z` to `z'` in the shape `K` gives a monoidal transformation from evaluation at `z`
to evaluation at `z'` on the pointwise structure on functors out of `K`.  At a functor its
component is the value of the functor on the edge.

## Main definitions and results

* `InfinityCat.Operators.evalTransport e`: the transformation, monoidal by inference.
* `InfinityCat.Operators.evalTransport_app_diagramColour`: its components at functors.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open MonoidalClosed (curry uncurry)

namespace Operators

variable (C : SymmetricMonoidalInfinityCategory.{u}) {K : SSet.{u}} {z z' : K _⦋0⦌}
  (e : Edge z z')

/-- Evaluation along an edge, as a homotopy of maps of total spaces. -/
noncomputable def evalEdgeHomotopy : (pointwise C K).total ⊗ Δ[1] ⟶ C.total :=
  lift (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) (fst _ _ ≫ pointwiseFun C K) ≫
    (ihom.ev K).app C.total

theorem ι₀_evalEdgeHomotopy : ι₀ ≫ evalEdgeHomotopy C e = pointwiseEvalMap C K z := by
  rw [evalEdgeHomotopy, ← Category.assoc, comp_lift, ι₀_fst_assoc, ι₀_snd_assoc, const_comp]
  refine congrArg (fun v => lift (SSet.const v) _ ≫ _) ?_
  exact Edge.yonedaEquiv_symm_app_zero e

theorem ι₁_evalEdgeHomotopy : ι₁ ≫ evalEdgeHomotopy C e = pointwiseEvalMap C K z' := by
  rw [evalEdgeHomotopy, ← Category.assoc, comp_lift, ι₁_fst_assoc, ι₁_snd_assoc, const_comp]
  refine congrArg (fun v => lift (SSet.const v) _ ≫ _) ?_
  exact Edge.yonedaEquiv_symm_app_one e

theorem evalEdgeHomotopy_proj :
    evalEdgeHomotopy C e ≫ C.proj = fst _ _ ≫ (pointwise C K).proj := by
  rw [evalEdgeHomotopy, Category.assoc, ← ihom.ev_naturality, lift_whiskerLeft_assoc,
    Category.assoc, pointwiseFun_comp, ← Category.assoc (fst _ _), ← lift_whiskerLeft_assoc,
    MonoidalClosed.whiskerLeft_curry_ihom_ev_app, lift_snd]

/-- The transformation of evaluations along an edge, on homotopy categories. -/
noncomputable def evalTrans : (pointwiseEval C K z).functor ⟶ (pointwiseEval C K z').functor :=
  transOfHomotopy (evalEdgeHomotopy C e) (ι₀_evalEdgeHomotopy C e) (ι₁_evalEdgeHomotopy C e)

theorem map_evalTrans (a : ((truncation 2).obj (pointwise C K).total).HomotopyCategory) :
    (homotopyIndex C.proj).map ((evalTrans C e).app a) =
      eqToHom (((pointwiseEval C K z).obj_eq a).trans ((pointwiseEval C K z').obj_eq a).symm) :=
  map_transOfHomotopy _ _ _ (evalEdgeHomotopy_proj C e) a _

/-- Evaluation along an edge, on the monoidal homotopy categories. -/
noncomputable abbrev evalTransport :
    colourFunctor (isOperatorCategory_homotopyIndex (pointwise C K))
        (isOperatorCategory_homotopyIndex C) (pointwiseEval C K z) ⟶
      colourFunctor (isOperatorCategory_homotopyIndex (pointwise C K))
        (isOperatorCategory_homotopyIndex C) (pointwiseEval C K z') :=
  colourTrans _ _ (evalTrans C e) (map_evalTrans C e)

variable {C}

/-- The simplex of a component at a functor is the value of the functor on the edge. -/
theorem evalEdgeHomotopy_diagram (p : K ⟶ (underlying C.proj : SSet.{u})) :
    SSet.yonedaEquiv (lift (SSet.const (diagram p)) (𝟙 Δ[1]) ≫ evalEdgeHomotopy C e) =
      (p.app _ e.edge).1 := by
  have hf : (SSet.const (diagram p) : Δ[1] ⟶ (pointwise C K).total) ≫ pointwiseFun C K =
      curry (fst K Δ[1] ≫ p ≫ (underlying C.proj).ι) := by
    have h := comp_diagramMap
      (SSet.const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 0) : Δ[1] ⟶ Δ[0]) (fst K Δ[0] ≫ p)
    rw [whiskerLeft_fst_assoc, const_comp] at h
    have hd : (SSet.const (diagram p) : Δ[1] ⟶ (pointwise C K).total) =
        diagramMap (fst K Δ[1] ≫ p) := by
      refine Eq.trans (congrArg SSet.const ?_) h
      exact congrArg ((diagramMap (fst K Δ[0] ≫ p)).app _)
        (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)).symm
    rw [hd, diagramMap_fst]
    simp only [Category.assoc]
  have e₁ : lift (SSet.const (diagram p)) (𝟙 Δ[1]) ≫ evalEdgeHomotopy C e =
      SSet.yonedaEquiv.symm e.edge ≫ p ≫ (underlying C.proj).ι := by
    rw [evalEdgeHomotopy, ← Category.assoc, comp_lift, lift_fst_assoc, lift_snd_assoc, hf,
      Category.id_comp, ← Category.id_comp (SSet.yonedaEquiv.symm e.edge)]
    simp only [Category.id_comp]
    rw [show lift (SSet.yonedaEquiv.symm e.edge) (curry (fst K Δ[1] ≫ p ≫ (underlying C.proj).ι)) =
      lift (SSet.yonedaEquiv.symm e.edge) (𝟙 Δ[1]) ≫
        K ◁ curry (fst K Δ[1] ≫ p ≫ (underlying C.proj).ι) by
      rw [lift_whiskerLeft, Category.id_comp], Category.assoc,
      MonoidalClosed.whiskerLeft_curry_ihom_ev_app, lift_fst_assoc]
  rw [e₁, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-- The component at a functor is the value of the functor on the edge. -/
theorem evalTransport_app_diagramColour (p : K ⟶ (underlying C.proj : SSet.{u}))
    (hx : (pointwiseEval C K z).colour (diagramColour p) =
      (underlyingToColours C).obj (Truncated.HomotopyCategory.mk (p.app _ z)))
    (hy : (underlyingToColours C).obj (Truncated.HomotopyCategory.mk (p.app _ z')) =
      (pointwiseEval C K z').colour (diagramColour p)) :
    (evalTransport C e).app (diagramColour p) =
      eqToHom hx ≫
        (underlyingToColours C).map (Truncated.HomotopyCategory.homMk (e.map p).toTruncated) ≫
          eqToHom hy := by
  refine Subtype.ext (Eq.trans ?_ (transport_colour_val C hx _ hy).symm)
  exact (TwoCells.eqToHom_homMk_eqToHom (E := C.total)
    ((e.map p).map (underlying C.proj).ι).toTruncated
    (homotopyEdge (evalEdgeHomotopy C e) (ι₀_evalEdgeHomotopy C e) (ι₁_evalEdgeHomotopy C e)
      (diagram p)).toTruncated
    (evalEdgeHomotopy_diagram e p).symm _ _).symm

end Operators

end InfinityCat
