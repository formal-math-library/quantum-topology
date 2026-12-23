/-
The vacua of a simple Lie algebra on a closed surface in terms of the fusion matrices.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.BaseCurve
import Canon.Lemmas.FurtherProofs.LevelVacua.Dimension.Surfaces
import Canon.Lemmas.FurtherProofs.LevelVacua.GenusZero.ThreePoint
import Canon.Lemmas.FurtherProofs.LevelVacua.SectionSpace
import Canon.Lemmas.FurtherProofs.LevelVacua.Spheres.Vacua
import Canon.Lemmas.FurtherProofs.LevelVacua.Transport.Evaluation
import Canon.Lemmas.FurtherProofs.StackVerlinde.Bridge.PointedCurve

/-!
# The dimensions of the vacua

Let the spaces of a modular functor be the covariantly constant vacua.  Its fusion matrices count
the fusion forms of the integrable modules, and the vacua of a compact Riemann surface of genus `g`
with one point of weight zero are counted by the `g`-th power of the handle matrix.

## Main results

* `LevelVacua.finrank_obj_eq_vacua`: the spaces have the dimension of the vacua of any curve.
* `LevelVacua.fusionMatrix_eq_finrank_fusionForms`: the fusion matrices.
* `LevelVacua.finrank_conformalBlocks_one`: one point of weight zero.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open BordismB BordismB.MarkedSurface CFT LieAlgebra LieAlgebra.AffineDatum Module
open FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

variable {D : LevelData} {V : BordismB.ModularFunctor D.Label} (e : SectionIdentification V)

include e

/-- The spaces have the dimension of the vacua of any pointed curve on the surface. -/
theorem finrank_obj_eq_vacua (X : Labeled D.Label) {m : ℕ}
    (c : PointedCurve X.toMarkedSurface m) : finrank ℂ (V.obj X) = finrank ℂ (vacua D c X.label) :=
  ((e X).trans (LinearEquiv.ofBijective _ (bijective_vacuumValue D X.label c))).finrank_eq

/-- **The fusion matrices** count the fusion forms of the top levels of the modules. -/
theorem fusionMatrix_eq_finrank_fusionForms (a x y : D.Label) :
    fusionMatrix V a x y = finrank ℂ (fusionForms (topAction (D.rep a)) x y) := by
  set l : (standardSphere 3).points → D.Label :=
    ![a, x, LabelSet.dual y] ∘ (standardNumbering 3).symm
  obtain ⟨m, ⟨c⟩⟩ := exists_pointedCurve (standardSphere 3)
  have : ConnectedSpace c.complexStructure.Curve := connectedSpace_markedSphere c
  refine (finrank_obj_eq_vacua e (Labeled.mk (standardSphere 3) l) c).trans ?_
  refine (finrank_vacua_eq_keepPoints D c l (standardNumbering 3 0)).trans ?_
  generalize hc : c.keepPoints _ _ = c₀
  have : ConnectedSpace c₀.complexStructure.Curve := by subst hc; assumption
  have hX : RiemannSurface.holomorphicOneForms c₀.complexStructure.Curve = ⊥ := by
    subst hc
    exact c.complexStructure.holomorphicOneForms_eq_bot_of_isOfType (isOfType_markedSphere c)
  let f : Option (Option Unit) → Fin 3 := fun i => i.elim 0 fun i => i.elim 2 fun _ => 1
  have hf : Function.Bijective f := by decide
  let E : Option (Option Unit) ≃ PointIndex (standardSphere 3) 0 :=
    ((Equiv.ofBijective f hf).trans (standardNumbering 3)).trans (Equiv.sumEmpty _ _).symm
  have : Nonempty (PointIndex (standardSphere 3) 0) := ⟨E none⟩
  let := Classical.decEq (PointIndex (standardSphere 3) 0)
  rw [vacua_eq_conformalBlocks D c₀ l]
  obtain ⟨E', -⟩ := exists_conformalBlocks_equiv_reindex (fun i => D.rep (pointWeight D l i)) E
    c₀.insertion
  rw [← E'.finrank_eq, ← finrank_conformalBlocks_three D hX (c₀.insertion.reindex E)]
  have hl : ∀ j, l (standardNumbering 3 j) = ![a, x, LabelSet.dual y] j := fun j =>
    congrArg ![a, x, LabelSet.dual y] ((standardNumbering 3).symm_apply_apply j)
  refine congrArg (fun lab : Option (Option Unit) → D.Label =>
    finrank ℂ (conformalBlocks (c₀.insertion.reindex E) fun k => D.rep (lab k)))
    (funext fun k => ?_)
  rcases k with _ | _ | _
  exacts [hl 0, hl 2, hl 1]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [ConnectedSpace S] {g : ℕ}

/-- **One point of weight zero** on a compact Riemann surface of genus `g`. -/
theorem finrank_conformalBlocks_one [Fintype D.Label] [DecidableEq D.Label]
    (hS : Surface.IsOfType S g 0 0) (P : InsertionData S Unit) :
    Module.Finite ℂ (conformalBlocks P fun _ => D.rep LabelSet.one) ∧
      finrank ℂ (conformalBlocks P fun _ => D.rep LabelSet.one) =
        ((∑ μ, fusionMatrix V μ * fusionMatrix V (LabelSet.dual μ)) ^ g) LabelSet.one
          LabelSet.one := by
  let E : Unit ≃ PointIndex (StackVerlinde.Bridge.unmarkedSurface S) 1 :=
    (Equiv.ofUnique Unit (Fin 1)).trans (Equiv.emptySum _ _).symm
  let c := StackVerlinde.Bridge.pointedCurve (m := 1) (P.reindex (Equiv.ofUnique (Fin 1) Unit))
  let l : (StackVerlinde.Bridge.unmarkedSurface S).points → D.Label := fun _ => LabelSet.one
  have : ConnectedSpace c.complexStructure.Curve := inferInstanceAs (ConnectedSpace S)
  have : Nonempty (PointIndex (StackVerlinde.Bridge.unmarkedSurface S) 1) := ⟨E ()⟩
  let := Classical.decEq (PointIndex (StackVerlinde.Bridge.unmarkedSurface S) 1)
  obtain ⟨E', -⟩ := exists_conformalBlocks_equiv_reindex (fun i => D.rep (pointWeight D l i)) E
    c.insertion
  let E'' : vacua D c l ≃ₗ[ℂ] conformalBlocks P fun _ => D.rep LabelSet.one := E'.symm
  have := finiteDimensional_vacua D c l
  refine ⟨Module.Finite.equiv E'', ?_⟩
  have h := finrank_obj_of_isOfType V (X := StackVerlinde.Bridge.unmarkedSurface S)
    (hS.of_homeomorph (StackVerlinde.Bridge.realSurfaceHomeo S)) (Equiv.equivOfIsEmpty (Fin 0) _) l
  rw [List.ofFn_zero, List.prod_nil, mul_one] at h
  exact E''.finrank_eq.symm.trans ((finrank_obj_eq_vacua e (Labeled.mk _ l) c).symm.trans h)

end LevelVacua
