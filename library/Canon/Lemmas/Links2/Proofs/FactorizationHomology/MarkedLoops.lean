import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedDotLifts
import Canon.Published2.DiscEmbeddings.HalfTurn

/-!
# The half-turn of two discs and the loop of a disc, among marked surfaces

The proofs about factorization homology of a surface with a marked point use embeddings of families
of surfaces with marked points. Two of their isotopies are official isotopies of embeddings of
surfaces without marks: the half-turn that exchanges two discs, and, up to homotopy and run
backwards, the loop of a disc round the centre of the plane. Since forgetting the marks is injective
on embeddings, each isotopy of marked surfaces is determined by the one under it.

## Main results

* `Published2.Links.FactorizationHomology.forgetFam_planesBraidPath`, `eq_planesBraidPath`: the
  half-turn of two discs.
* `Published2.Links.FactorizationHomology.exists_homotopic_dotLoopPath`,
  `dotLoopPath_homotopic_of_forall`: the loop of a disc round the marked point.
-/

universe w

open CategoryTheory
open scoped unitInterval

noncomputable section

namespace Published2.Links.FactorizationHomology

open _root_.FactorizationHomology _root_.FactorizationHomology.Bridge Surface IncreasingMap
  MarkedPointSurface Mkd2Op

/-- **The half-turns of two discs agree.** At every time, forgetting the marks, of which the discs
have none, takes the embedding on the path `FactorizationHomology.Bridge.planesBraidPath` to the
embedding on the official half-turn. -/
theorem forgetFam_planesBraidPath (t : I) :
    forgetFam.map (planesBraidPath.{w} t).1 ≍ DiscEmbeddings.halfTurn.{w + 1} t := by
  refine heq_forgetFam_map_of (fun i => by fin_cases i <;> rfl) (fun _ => rfl) _ _ fun i => ?_
  fin_cases i <;> exact Or.inr ⟨(0 : Fin 1), _, _, rfl, rfl, HEq.rfl⟩

/-- The half-turn of the proofs is the only path of embeddings of two discs, as surfaces with marked
points, that becomes the official half-turn when the marks are forgotten. -/
theorem eq_planesBraidPath {f g : markedPair plane.{w + 1} plane ⟶ markedOne plane}
    (γ : Path f g) (hγ : ∀ t, forgetFam.map (γ t).1 ≍ DiscEmbeddings.halfTurn.{w + 1} t) (t : I) :
    γ t = planesBraidPath.{w} t :=
  FamClass.wide_ext (injective_famFunctor_map _ _
    (eq_of_heq ((hγ t).trans (forgetFam_planesBraidPath t).symm)))

/-- **The loops of a disc round the centre agree, with opposite directions.** The anticlockwise loop
of a disc round the marked point is homotopic to a loop of embeddings which, when the mark is
forgotten, is the official clockwise loop round the centre, run backwards. -/
theorem exists_homotopic_dotLoopPath :
    ∃ γ : Path dotHom.{w + 1} dotHom,
      (∀ t : I, forgetFam.map (γ t).1 ≍ Mfld2Op.centreLoop.{w + 1} (1 - t)) ∧
        dotLoopPath.{w}.Homotopic γ :=
  ⟨centreLoopHom.symm, fun t => forgetFam_centreLoopHom (unitInterval.symm t),
    dotLoopPath_homotopic⟩

/-- Every loop of embeddings at the marked point that becomes the official loop round the centre,
run backwards, when the mark is forgotten, is homotopic to the loop of the proofs. -/
theorem dotLoopPath_homotopic_of_forall (γ : Path dotHom.{w + 1} dotHom)
    (hγ : ∀ t : I, forgetFam.map (γ t).1 ≍ Mfld2Op.centreLoop.{w + 1} (1 - t)) :
    dotLoopPath.{w}.Homotopic γ := by
  obtain ⟨γ', hγ', h⟩ := exists_homotopic_dotLoopPath.{w}
  rwa [Path.ext (funext fun t => path_lift_unique γ γ' hγ hγ' t)]

end Published2.Links.FactorizationHomology

end
