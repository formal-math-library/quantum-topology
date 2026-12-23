/-
The values at the unit are an equivalence on transformations of words over a trivial algebroid.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Trivial
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.UnitValues
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.WordTransformations
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Surjective

/-!
# Values at the unit and transformations

Over a trivial algebroid every 2-morphism between values of homomorphisms is a map of them, and
every map between components at the unit belongs to a modification.  So words over a trivial
algebroid have the same transformations as their values at the unit.

## Main results

* `Algebroid.isEquivalence_unitValueFun`: the values at the unit are an equivalence on the
  categories of transformations.
* `Algebroid.isWeakEquivalence_unitValueFunctor`: they are a weak equivalence of linear Gray
  monoids.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells (left right tensorLeft tensorRight mapFun)

namespace Algebroid

open ModuleHom

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)}

/-- Over a trivial algebroid every 2-morphism between values is a map of homomorphisms. -/
theorem IsTrivial.exists_component {G : Type u} {A : Algebroid D G} {e : G} (he : A.IsTrivial e)
    {X Y : G × D.hom 0 0} {p q : A.ModuleHom X Y} (κ : p.app e ⟶ q.app e) :
    ∃ κ' : p ⟶ q, component κ' e = κ := by
  have h (p : A.ModuleHom X Y) (g : G) : arr (p.app e) = arr (p.app g) := by rw [he.eq g]
  have hc (g : G) : Cells.cell (castCell κ (h p g) (h q g)) = Cells.cell κ :=
    cell_of_cell (cell_castCell _ _ _)
  refine ⟨⟨fun g => castCell κ (h p g) (h q g), mem_maps fun g g' => ?_⟩, rfl⟩
  rw [he.cell_nat, he.cell_nat, mul_one, one_mul, hc, hc,
    show tensorLeft (l := 0) D (A.obj g g') = tensorLeft D (D.unit 0) by
      rw [he.eq g, he.eq g', he.obj], Cells.tensorLeft_unit]
  exact (DFunLike.congr_fun (left_of_arr (he.arr_action X g g')) _).trans
    ((left_id_of_eq (he.value_eq X e).symm κ).trans ((right_id_of_eq (he.value_eq Y e) κ).symm.trans
      (DFunLike.congr_fun (right_of_arr (he.arr_action Y g g')) _).symm))

variable {ι : Type} {G : ι → Type u} {A : ∀ i, Algebroid D (G i)} (hA : ∀ i, (A i).IsCoherent)
  (hG : ∀ i, Nonempty (G i)) (hs : ∀ i, (A i).IsSplit) {o : ι} {e : G o} (he : (A o).IsTrivial e)

include he

variable {hA} in
/-- Over a trivial algebroid every word is one at its element. -/
theorem IsTrivial.exists_word_eq {U : (moduleFamily hA).Fun o o} (hU : IsWord hA U) :
    ∃ r, U = word hA e r e := by
  cases hU with
  | one => exact ⟨_, (word_eq_id hA he).symm⟩
  | word g r h => exact ⟨r, by rw [he.eq g, he.eq h]⟩

/-- Every 2-morphism between values at the unit belongs to a modification. -/
theorem exists_unitValue_map {U V : (wordGray hA hG hs).hom o o} {F F' : U ⟶ V}
    (κ : ((unitValueFun hA hG hs e).map U V).obj F ⟶ ((unitValueFun hA hG hs e).map U V).obj F') :
    ∃ Γ : F ⟶ F', ((unitValueFun hA hG hs e).map U V).map Γ = κ := by
  have hc (X : (moduleFamily hA).hom o) : ∃ γ : F.app X ⟶ F'.app X,
      Cells.cell (component γ e) = tensorRight D ((A o).value X e) (Cells.cell κ) := by
    obtain ⟨γ, hγ⟩ := he.exists_component (p := F.app X) (q := F'.app X)
      (castCell (((D.right ((A o).value X e)).map _ _).map κ) (he.arr_app F X).symm
        (he.arr_app F' X).symm)
    exact ⟨γ, (congrArg Cells.cell hγ).trans (cell_of_cell (cell_castCell _ _ _))⟩
  choose γ hc using hc
  refine ⟨⟨γ, fun {X Y} p => maps_ext fun g => ?_, fun r X => Cells.heq_of_cell (U.1.obj_act r X)
    (V.1.obj_act r X) (F.app_act r X) (F'.app_act r X) (ModuleHom.cell_congr (U.1.obj_act r X)
      (V.1.obj_act r X) (F.app_act r X) (F'.app_act r X) fun g => ?_)⟩, Cells.cell_injective ?_⟩
  · rw [he.eq g]
    refine (Cells.cell_comp _ _).trans (Eq.trans ?_ (Cells.cell_comp _ _).symm)
    refine (congrArg₂ (· * ·) ((Cells.right_cell _ _).symm.trans ?_)
      (he.cell_component_nat F' p)).trans ((Cells.cross_natural_left D κ (ModuleHom.app p e)).trans
        (congrArg₂ (· * ·) (he.cell_component_nat F p).symm (Eq.trans ?_ (Cells.left_cell _ _))))
    · exact (congrArg (right _) (hc X)).trans
        (DFunLike.congr_fun (right_of_arr (V.2.arr_app he p)) _)
    · exact ((congrArg (left _) (hc Y)).trans
        (DFunLike.congr_fun (left_of_arr (U.2.arr_app he p)) _)).symm
  · rw [he.eq g]
    refine (hc _).trans (Eq.trans ?_ (cell_actMap r (γ X) e).symm)
    exact (congrArg (tensorRight D · _) (D.tensor_assoc _ _ _).symm).trans
      ((Cells.tensorRight_tensor D _ r _).trans (congrArg (tensorRight D r) (hc X).symm))
  · exact (hc _).trans ((congrArg (tensorRight D · _) (he.value_eq (e, D.unit 0) e)).trans
      (Cells.tensorRight_unit D _))

/-- **The values at the unit** are an equivalence on the categories of transformations. -/
theorem isEquivalence_unitValueFun (U V : (wordGray hA hG hs).hom o o) :
    ((unitValueFun hA hG hs e).map U V).IsEquivalence where
  faithful := ⟨fun {F F' Γ Δ} h => Subtype.ext (funext fun X => maps_ext fun g => by
    rw [he.eq g]
    exact (he.cell_component Γ X).trans ((congrArg (fun κ => tensorRight D _ (Cells.cell κ))
      h).trans (he.cell_component Δ X).symm))⟩
  full := ⟨exists_unitValue_map hA hG hs he⟩
  essSurj := ⟨fun f => by
    obtain ⟨U, hU⟩ := U
    obtain ⟨V, hV⟩ := V
    obtain ⟨r, rfl⟩ := he.exists_word_eq hU
    obtain ⟨s, rfl⟩ := he.exists_word_eq hV
    refine ⟨wordTrans hA e e (castArr f (he.value_wordObj (hA o) r) (he.value_wordObj (hA o) s)),
      ⟨eqToIso (eq_of_arr ?_)⟩⟩
    change leftArr D ((A o).obj e e) (rightArr D ((A o).value (e, D.unit 0) e)
      (arr (castArr f _ _))) = arr f
    rw [he.obj, leftArr_unit, he.value_eq, rightArr_unit]
    exact arr_castArr _ _ _⟩

/-- **The values at the unit** are a weak equivalence of linear Gray monoids. -/
theorem isWeakEquivalence_unitValueFunctor : LinearGrayCat.Functor.IsWeakEquivalence
    ((unitValueFunctor hA hG hs he).comp (ofCorner D)) := by
  refine isWeakEquivalence_of_surjective (fun i j => ?_) fun i j => ?_
  · obtain rfl := Subsingleton.elim 0 i
    obtain rfl := Subsingleton.elim 0 j
    exact fun r => ⟨⟨word hA e r e, .word e r e⟩, he.value_wordObj (hA o) r⟩
  · obtain rfl := Subsingleton.elim 0 i
    obtain rfl := Subsingleton.elim 0 j
    exact isEquivalence_unitValueFun hA hG hs he

end Algebroid

end FurtherProofs.MultifusionClassification
