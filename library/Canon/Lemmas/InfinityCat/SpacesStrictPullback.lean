import Canon.Lemmas.InfinityCat.CoherentStrictPullback
import Canon.Lemmas.InfinityCat.SpacesPoint

/-!
# Fibre products of Kan fibrations in the infinity-category of spaces

Internal homs preserve fibre products and Kan fibrations, so a fibre product of two Kan fibrations
between Kan complexes is a strict pullback in the simplicial category of Kan complexes and gives a
pullback square of the infinity-category of spaces.

## Main results

* `InfinityCat.exists_isPullbackSquare_spaces`.
-/

universe w

open CategoryTheory Limits SSet Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory Opposite HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat

/-- **A fibre product of Kan fibrations is a pullback square of spaces.** -/
theorem exists_isPullbackSquare_spaces {X P Q Y : Kan.{w}} (p : P ⟶ Y) (q : Q ⟶ Y) (ip : X ⟶ P)
    (iq : X ⟶ Q) (hpb : IsPullback ip.hom iq.hom p.hom q.hom) [Fibration p.hom]
    [Fibration q.hom] :
    ∃ s : (Δ[1] : SSet.{w + 1}) ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{w},
      IsPullbackSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s) ∧
        s.app _ (unitSquareVertex 0 0) = CoherentNerve.vertexOf X ∧
        s.app _ (unitSquareVertex 1 0) = CoherentNerve.vertexOf P ∧
        s.app _ (unitSquareVertex 0 1) = CoherentNerve.vertexOf Q ∧
        s.app _ (unitSquareVertex 1 1) = CoherentNerve.vertexOf Y := by
  have : ∀ A B : Kan.{w}, SSet.KanComplex (sHom A B) := fun A B =>
    have : SSet.KanComplex B.obj := B.property
    inferInstanceAs (SSet.KanComplex ((ihom A.obj).obj B.obj))
  refine CoherentNerve.exists_isPullbackSquare_of_strictPullback (p := p) (q := q) ip iq
    (ObjectProperty.hom_ext _ hpb.w)
    (fun T => inferInstanceAs (Fibration ((ihom T.obj).map p.hom)))
    (fun T => inferInstanceAs (Fibration ((ihom T.obj).map q.hom))) fun T d wp wq e => ?_
  have h := (hpb.map (ihom T.obj)).map ((evaluation _ (Type w)).obj d)
  rw [← CoherentNerve.eHomWhiskerLeft_app, ← CoherentNerve.eHomWhiskerLeft_app] at e
  obtain ⟨x, h₁, h₂⟩ := Types.exists_of_isPullback h wp wq e
  refine ⟨x, ⟨(CoherentNerve.eHomWhiskerLeft_app T ip d x).symm.trans h₁,
    (CoherentNerve.eHomWhiskerLeft_app T iq d x).symm.trans h₂⟩, fun y hy => ?_⟩
  exact Types.ext_of_isPullback h
    (((CoherentNerve.eHomWhiskerLeft_app T ip d y).trans hy.1).trans h₁.symm)
    (((CoherentNerve.eHomWhiskerLeft_app T iq d y).trans hy.2).trans h₂.symm)

end InfinityCat

end
