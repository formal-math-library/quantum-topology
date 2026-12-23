import Canon.Lemmas.InfinityCat.SpanDiagram.EntrySections
import Canon.Lemmas.InfinityCat.SpanDiagram.TupleOperations

/-!
# Sections on a tuple and the inert maps

The functor of sections on tuples takes a tuple to the product of its values at the entries,
along the inert maps.

## Main results

* `InfinityCat.IsCoCartesianFamily.isEquivalence_pi_tupleSections_inert`
-/

universe w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits

noncomputable section

namespace InfinityCat

/-- The only component of an equivalence into a product of one factor is an equivalence. -/
theorem isEquivalence_of_pi_lift_one {A : SSet.{w}} {Z : Fin 1 → SSet.{w}} {f : ∀ i, A ⟶ Z i}
    (h : IsEquivalence (Pi.lift f)) [Quasicategory (Z 0)] : IsEquivalence (f 0) := by
  have : IsIso (Pi.π Z 0) := ⟨Pi.lift fun j => eqToHom (congrArg Z (Subsingleton.elim 0 j)),
    Pi.hom_ext _ _ fun j => by obtain rfl : j = 0 := Subsingleton.elim _ _; simp,
    by simp⟩
  have := h.2.1
  exact Pi.lift_π f 0 ▸ h.comp (isEquivalence_of_isIso (Pi.π Z 0))

namespace PointedTuple

variable {B : SSet.{w}}

/-- The point of an entry among the points, at its position. -/
theorem entryPoints_point (X : PointedTuple (Over B)) (i : Fin X.index.card)
    {d m : SimplexCategoryᵒᵖ} (z : (X.obj i).left.obj d) (θ : d ⟶ m) (h) :
    (livePoints.toPoint ((entryPoints X i).app d z)).point i θ h = (X.obj i).left.map θ z := by
  have hl : ∀ k, inertLive i ((livePoints.toPoint ((entryInert X i).app d z)).chain.obj
      (θ.unop.toOrderHom k)) := h
  refine (livePoints.mapShape_point (live := inertLive.{w} (n := X.index.card))
    (live' := liveAt.{w} (n := X.index.card)) (P := X.obj) (ObjectProperty.ι _) (fun _ _ h => h)
    ((entryInert X i).app d z) i θ h hl).trans ?_
  exact (fromLevel_point X i _ θ hl fun _ => rfl).trans (aliveEnd_point _ z 0 θ _)

/-- An entry is the entry of its tuple of one, moved along the inert map. -/
theorem entryPoints_eq_comp_pointsMap (X : PointedTuple (Over B)) (i : Fin X.index.card) :
    entryPoints X i =
      entryPoints ((constant 1).obj (op (X.obj i))) (0 : Fin 1) ≫ pointsMap (X.inert i) := by
  refine livePoints.hom_ext ?_ rfl fun {d m} z j θ h h' => ?_
  · refine SSet.hom_ext fun d => ?_
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    have hc : ((atLevel.{w} i).obj ⟨0⟩).obj =
        (precomp (X.inert i)).obj ((atLevel.{w} (0 : Fin 1)).obj ⟨0⟩).obj := by
      refine congrArg Under.mk (funext fun j => ?_)
      change atLevelMap i ⟨0⟩ j =
        (if j = i then some (0 : Fin 1) else none).bind (atLevelMap (0 : Fin 1) ⟨0⟩)
      by_cases hj : j = i
      · rw [if_pos hj, Option.bind_some]
        exact (if_pos hj).trans (if_pos rfl).symm
      · rw [if_neg hj, Option.bind_none]
        exact if_neg hj
    refine CategoryTheory.Functor.ext (fun _ => hc) fun a b f => ?_
    change (ObjectProperty.ι _).map ((atLevel.{w} i).map (𝟙 (⟨0⟩ : Level.{w}))) =
      eqToHom hc ≫ (precomp (X.inert i)).map ((ObjectProperty.ι _).map
        ((atLevel.{w} (0 : Fin 1)).map (𝟙 (⟨0⟩ : Level.{w})))) ≫ eqToHom hc.symm
    simp only [CategoryTheory.Functor.map_id]
    refine Eq.symm ((congrArg (fun ψ => eqToHom hc ≫ ψ ≫ eqToHom hc.symm)
      ((precomp (X.inert i)).map_id _)).trans ?_)
    exact (congrArg (eqToHom hc ≫ ·) (Category.id_comp _)).trans (eqToHom_trans hc hc.symm)
  · obtain ⟨rfl, -⟩ := (liveAt_atLevel_iff i j _).1 (h 0)
    have hj : (X.inert j).index j = some (0 : Fin 1) := if_pos rfl
    have hl : ∀ k, liveAt (0 : Fin 1) ((livePoints.toPoint
        ((entryPoints ((constant 1).obj (op (X.obj j))) (0 : Fin 1)).app d z)).chain.obj
          (θ.unop.toOrderHom k)) := fun _ =>
      (liveAt_atLevel_iff (0 : Fin 1) 0 _).2 ⟨rfl, rfl⟩
    refine (entryPoints_point X j z θ h).trans (Eq.symm ?_)
    refine (pointsMap_point (X.inert j) _ hj θ h' hl).trans ?_
    exact congrArg ((eqToHom rfl : X.obj j ⟶ X.obj j).left.app m)
      (entryPoints_point ((constant 1).obj (op (X.obj j))) (0 : Fin 1) z θ hl)

variable [Quasicategory B] {E : SSet.{w}} {q : E ⟶ B ⊗ NFin.{w}}

/-- Sections on a tuple of one are sections on its entry. -/
theorem _root_.InfinityCat.IsCoCartesianFamily.descends_entryPoints_single
    (hq : IsCoCartesianFamily q) (P : Over B) :
    MarkedPair.Descends q ((constant 1).obj (op P)).pointsBase
      (entryPoints ((constant 1).obj (op P)) (0 : Fin 1)) := by
  have := quasicategory_tensor_NFin B
  refine (MarkedPair.descends_iff_isEquivalence
    (entryPoints_base ((constant 1).obj (op P)) (0 : Fin 1))).2 ?_
  have := MarkedPair.quasicategory_sectionsOver hq.1.1
    (CartesianMonoidalCategory.lift (((constant 1).obj (op P)).obj (0 : Fin 1)).hom
      (SSet.const (NFin.pt.{w} 1)))
  exact isEquivalence_of_pi_lift_one (f := fun j : Fin 1 => MarkedPair.restriction q
      (entryPoints ((constant 1).obj (op P)) j) (entryPoints_base ((constant 1).obj (op P)) j))
    (hq.isEquivalence_pi_restriction_entryPoints (X := (constant 1).obj (op P)))

/-- **Sections on a tuple are the product of those at the tuples of one entry.** -/
theorem _root_.InfinityCat.IsCoCartesianFamily.isEquivalence_pi_tupleSections_inert
    (hq : IsCoCartesianFamily q) (X : PointedTuple (Over B)) :
    IsEquivalence (Pi.lift fun i : Fin X.index.card => (tupleSections q).map (X.inert i)) := by
  have := quasicategory_tensor_NFin B
  let r (i : Fin X.index.card) := MarkedPair.restriction q
    (entryPoints ((constant 1).obj (op (X.obj i))) (0 : Fin 1))
    (entryPoints_base ((constant 1).obj (op (X.obj i))) (0 : Fin 1))
  have hr : ∀ i, IsEquivalence (r i) := fun i =>
    (MarkedPair.descends_iff_isEquivalence _).1 (hq.descends_entryPoints_single (X.obj i))
  have e : (Pi.lift fun i => MarkedPair.restriction q (entryPoints X i) (entryPoints_base X i)) =
      (Pi.lift fun i : Fin X.index.card => (tupleSections q).map (X.inert i)) ≫
        Limits.Pi.map r := by
    refine Pi.hom_ext _ _ fun i => ?_
    refine (Pi.lift_π _ i).trans (Eq.symm ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (Pi.lift _ ≫ ·) (Limits.Pi.map_π r i)).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ r i) (Pi.lift_π _ i))).trans ?_))
    refine (MarkedPair.restriction_comp (pointsMap_base (X.inert i))
      (entryPoints_base ((constant 1).obj (op (X.obj i))) (0 : Fin 1))).trans ?_
    congr 1
    exact (entryPoints_eq_comp_pointsMap X i).symm
  have := (isEquivalence_piMap r hr).1
  exact IsEquivalence.of_comp_right (isEquivalence_piMap r hr)
    (e ▸ hq.isEquivalence_pi_restriction_entryPoints (X := X))

end PointedTuple

end InfinityCat
