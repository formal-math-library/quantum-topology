import Canon.Lemmas.InfinityCat.CoherentNerveOp
import Canon.Lemmas.InfinityCat.CoherentOpposite
import Canon.Lemmas.InfinityCat.CoherentStrictPushout
import Canon.Lemmas.InfinityCat.CoherentStrictSquare
import Canon.Lemmas.InfinityCat.Stable.FunctorStable

/-!
# Strict pullbacks in a coherent nerve

Let a square in a simplicial category with Kan mapping objects be a pullback on the simplices of
the mapping objects into it, composition with the two maps to the last corner being Kan fibrations.
Then some pullback square of the coherent nerve has the four objects as corners: read in the
opposite simplicial category the square is a strict pushout (Lurie, *Higher topos theory*,
Theorem 4.2.4.1).

## Main results

* `CoherentNerve.exists_isPullbackSquare_of_strictPullback`.
-/

universe v u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Precomposition in the opposite category is composition. -/
theorem sPrecomp_op {P Y : C} (p : P ⟶ Y) (T : C) :
    sPrecomp p.op (op T) = eHomWhiskerLeft SSet T p := by
  ext d x
  exact (eHomWhiskerLeft_app T p d x).symm

/-- The isomorphism with the nerve of the opposite takes the vertex of an object to its
opposite. -/
theorem opNerveIso_app_vertexOf (x : C) :
    (opNerveIso C).hom.app _ (vertexOf (op x)) = opObjEquiv.symm (vertexOf x) := by
  refine congrArg opObjEquiv.symm (enrichedFunctor_ext_of_sigma fun i j d s => ?_)
  rfl

/-- A square in an opposite is the opposite of its opposite. -/
theorem opSquare_comp_opSquare {N : SSet.{u}} (w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ N.op) :
    opSquare (opSquare w ≫ opFunctorCompOpFunctorIso.hom.app N) = w := by
  rw [← opSquare_comp]
  exact opSquare_opSquare w

/-- **A strict pullback with fibrations gives a pullback square of the coherent nerve.** -/
theorem exists_isPullbackSquare_of_strictPullback [∀ X Y : C, SSet.KanComplex (sHom X Y)]
    {X P Q Y : C} {p : P ⟶ Y} {q : Q ⟶ Y} (ip : X ⟶ P) (iq : X ⟶ Q) (hw : ip ≫ p = iq ≫ q)
    (hpf : ∀ T : C, Fibration (eHomWhiskerLeft SSet T p))
    (hqf : ∀ T : C, Fibration (eHomWhiskerLeft SSet T q))
    (h : ∀ (T : C) (d : SimplexCategoryᵒᵖ) (wp : (sHom T P).obj d) (wq : (sHom T Q).obj d),
      sComp wp (constSimplex p d) = sComp wq (constSimplex q d) →
        ∃! x : (sHom T X).obj d,
          sComp x (constSimplex ip d) = wp ∧ sComp x (constSimplex iq d) = wq) :
    ∃ s : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ SimplicialNerve C,
      IsPullbackSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s) ∧
        s.app _ (unitSquareVertex 0 0) = vertexOf X ∧
        s.app _ (unitSquareVertex 1 0) = vertexOf P ∧
        s.app _ (unitSquareVertex 0 1) = vertexOf Q ∧
        s.app _ (unitSquareVertex 1 1) = vertexOf Y := by
  have : ∀ A B : Cᵒᵖ, SSet.KanComplex (sHom A B) := fun A B =>
    inferInstanceAs (SSet.KanComplex (sHom B.unop A.unop))
  have : ∀ T : Cᵒᵖ, Fibration (sPrecomp p.op T) := fun T => by
    have := hpf T.unop
    rw [← sPrecomp_op] at this
    exact this
  have : ∀ T : Cᵒᵖ, Fibration (sPrecomp q.op T) := fun T => by
    have := hqf T.unop
    rw [← sPrecomp_op] at this
    exact this
  obtain ⟨t, ht, h₀₀, h₁₀, h₀₁, h₁₁⟩ := exists_isPushoutSquare_of_strictPushout
    (r := op Y) (a := op Q) (b := op P) (m := op X) (fa := q.op) (fb := p.op) iq.op ip.op
    (congrArg Quiver.Hom.op hw.symm) fun T d wa wb e => by
      obtain ⟨x, ⟨h₁, h₂⟩, hu⟩ := h T.unop d wb wa e.symm
      exact ⟨x, ⟨h₂, h₁⟩, fun y hy => hu y ⟨hy.2, hy.1⟩⟩
  let N := SimplicialNerve C
  have : Quasicategory N.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory N.op.op := SSet.JoyalHorn.quasicategory_op
  let w := t ≫ (opNerveIso C).hom
  have hwp := (isPushoutSquare_comp_iso_iff t (opNerveIso C).hom).2 ht
  let s : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ N := opSquare w ≫ opFunctorCompOpFunctorIso.hom.app N
  have hs : opSquare s = w := opSquare_comp_opSquare w
  refine ⟨s, (isPullbackSquare_iff_opSquare s).2 (hs.symm ▸ hwp), ?_, ?_, ?_, ?_⟩ <;>
    refine (congrArg ((opFunctorCompOpFunctorIso.hom.app N).app _)
      (opSquare_app_vertex w _ _)).trans ?_
  · exact (congrArg (fun v => opObjEquiv ((opNerveIso C).hom.app _ v)) h₁₁).trans
      (congrArg opObjEquiv (opNerveIso_app_vertexOf X))
  · exact (congrArg (fun v => opObjEquiv ((opNerveIso C).hom.app _ v)) h₁₀).trans
      (congrArg opObjEquiv (opNerveIso_app_vertexOf P))
  · exact (congrArg (fun v => opObjEquiv ((opNerveIso C).hom.app _ v)) h₀₁).trans
      (congrArg opObjEquiv (opNerveIso_app_vertexOf Q))
  · exact (congrArg (fun v => opObjEquiv ((opNerveIso C).hom.app _ v)) h₀₀).trans
      (congrArg opObjEquiv (opNerveIso_app_vertexOf Y))

end CoherentNerve

end
