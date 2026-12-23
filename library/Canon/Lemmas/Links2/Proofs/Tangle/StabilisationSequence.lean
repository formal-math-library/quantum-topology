/-
The shifted sequences of framed tangles are the official stabilisation sequence.
-/
import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceUnderlying

/-!
# The stabilisation sequence of framed tangles

`HigherTangle.Bridge.tangSequence m k` is the sequence of the framed tangles in `ℝ^(m+j) × ℝ^k` with
their units, as a sequence of diagrams in `m + k` directions.  At the levels `(1, …, 1, •)` it is
the official stabilisation sequence from the stage `m` on.

## Main results

* `Published2.Links.StabilisationSequence.tangSequence_comp_eq`
-/

open CategoryTheory Simplicial Opposite HigherTangle HigherTangle.Bridge HigherBord HigherCat

noncomputable section

namespace Published2.Links.StabilisationSequence

variable (m k : ℕ)

/-- The levels `(1, …, 1, •)` of the tangles in a diagram with units. -/
def atOnes : (Fin k → SimplexCategory)ᵒᵖ ⥤ Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ :=
  (prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).op ⋙ Prod.sectR 1 _

/-- The entries put in after ones are ones in front. -/
theorem prependIndexFunctor_comp_insertIndexIter : ∀ j,
    prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k ⋙ insertIndexIter m k j =
      prependIndexFunctor (fun _ : Fin (m + j) => ⦋1⦌) k
  | 0 => rfl
  | j + 1 => (congrArg (· ⋙ insertIndex (m + j) k)
      (prependIndexFunctor_comp_insertIndexIter j)).trans
        (prependIndexFunctor_one_succ (m + j) k).symm

/-- The diagram with units is the diagram of tangles at the end `1`. -/
theorem sectR_comp_arrowFunctor {D : Type} [SmallCategory D] {A B : D ⥤ SSet.{0}} (η : A ⟶ B) :
    Prod.sectR (1 : Fin 2) D ⋙ arrowFunctor η = B :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun X _ f => heq_of_eq <|
    (congrArg (fun t => t.app X ≫ B.map f) ((ComposableArrows.mk₁ η).map_id 1)).trans
      (Category.id_comp _)

/-- The official sequence from the stage `m` on. -/
abbrev stagesFrom : ℕ ⥤ NUpleSimplicialSpace.{0} k :=
  (show Monotone (m + ·) from fun _ _ h => Nat.add_le_add_left h m).functor ⋙
    Tang.stabilisationSequence k

/-- The stages of the two sequences agree. -/
theorem atOnes_comp_tangStage (j : ℕ) :
    atOnes m k ⋙ tangStage m k j = (stagesFrom m k).obj j := by
  have h := congrArg (fun F => Functor.op F ⋙ Tang 0 (m + j) k)
    (prependIndexFunctor_comp_insertIndexIter m k j)
  refine Eq.trans ?_ h
  exact congrArg ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k ⋙ insertIndexIter m k j).op ⋙ ·)
    (sectR_comp_arrowFunctor (Tang.empty 0 (m + j) k))

/-- **The shifted sequence of framed tangles is the official stabilisation sequence** from the stage
`m` on, at the levels `(1, …, 1, •)`. -/
theorem tangSequence_comp_eq :
    tangSequence m k ⋙ (Functor.whiskeringLeft _ _ _).obj (atOnes m k) = stagesFrom m k := by
  have h : ∀ j, (tangSequence m k ⋙ (Functor.whiskeringLeft _ _ _).obj (atOnes m k)).obj j =
    (stagesFrom m k).obj j := atOnes_comp_tangStage m k
  let α : tangSequence m k ⋙ (Functor.whiskeringLeft _ _ _).obj (atOnes m k) ⟶ stagesFrom m k :=
    NatTrans.ofSequence (fun j => eqToHom (h j)) fun j => by
      ext K : 2
      refine (congrArg (_ ≫ ·) (eqToHom_app _ _)).trans (Eq.trans (comp_eqToHom_of_heq
        (Functor.congr_obj (h j) K) _ ?_)
          (congrArg (· ≫ _) (eqToHom_app _ _)).symm)
      have h₁ : (tangSequence m k).map (homOfLE (Nat.le_add_right j 1)) = tangStageMap m k j :=
        Functor.ofSequence_map_homOfLE_succ _ j
      have h₂ : (stagesFrom m k).map (homOfLE (Nat.le_add_right j 1)) =
          underlyingStabilisation (m + j) k := Functor.ofSequence_map_homOfLE_succ _ (m + j)
      rw [h₂]
      refine (heq_of_eq (congrArg (fun t => t.app ((atOnes m k).obj K)) h₁)).trans ?_
      refine (heq_of_eq (Tang.stabilisationPointed_app (m + j) k _).2).trans ?_
      refine (stabilisation_app_heq rfl (heq_of_eq (congrArg op (Functor.congr_obj
        (prependIndexFunctor_comp_insertIndexIter m k j) K.unop)))).trans ?_
      exact app_comp_eqToHom_heq (Functor.whiskerLeft
        (prependIndexFunctor (fun _ : Fin (m + j) => ⦋1⦌) k).op
          (Tang.stabilisationDelooped (m + j) k)) _ K
  refine CategoryTheory.Functor.ext h fun a b f => ?_
  rw [← Category.assoc, ← show _ ≫ eqToHom (h b) = eqToHom (h a) ≫ (stagesFrom m k).map f from
    α.naturality f, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end Published2.Links.StabilisationSequence

end
