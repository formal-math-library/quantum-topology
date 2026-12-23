/-
The context of the simple summands of the unit of a multifusion 2-category, as a functor.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Extend
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.NumberedContext
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Projections

/-!
# The functor from multifusion 2-categories to contexts

## Main definitions

* `FurtherProofs.MultifusionClassification.SuperMultifusion.number`: the simple summands of the
  unit, numbered.
* `FurtherProofs.MultifusionClassification.SuperMultifusion.context`: the context of the simple
  summands of the unit, as a functor.

## Main results

* `FurtherProofs.MultifusionClassification.SuperMultifusion.context_map_parityAction`: the functor
  respects the parity.
* `FurtherProofs.MultifusionClassification.SuperMultifusion.number_context_map`: the numbers are
  natural.
-/

universe u

open CategoryTheory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification.SuperMultifusion

variable {k : Type u} [Field k]

/-- The identity does not move the simple summands of the unit. -/
theorem Point.equiv_id {X : SuperMultifusion k} (χ : X.Point) : Point.equiv (𝟙 X) χ = χ :=
  Point.ext_toFun fun a => by
    have h := Point.equiv_toFun (𝟙 X) χ a
    rwa [unitMap_id] at h

variable [IsAlgClosed k]

/-- The unit has finitely many simple summands, and at least one. -/
theorem exists_numbering (X : SuperMultifusion k) :
    ∃ n : ℕ, Nonempty (Fin (n + 1) ≃ X.Point) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X.Point
  cases n with
  | zero => exact (e (Classical.arbitrary X.Point)).elim0
  | succ n => exact ⟨n, ⟨e.symm⟩⟩

/-- The number of simple summands of the unit, less one. -/
noncomputable def last (X : SuperMultifusion k) : ℕ := X.exists_numbering.choose

/-- The simple summands of the unit, numbered. -/
noncomputable def number (X : SuperMultifusion k) : Fin (X.last + 1) ≃ X.Point :=
  X.exists_numbering.choose_spec.some

variable {X Y Z : SuperMultifusion k}

/-- The bijection of the numbers of the simple summands of the units of two weakly equivalent
multifusion 2-categories. -/
noncomputable def renumber (Φ : X ⟶ Y) : Fin (X.last + 1) ≃ Fin (Y.last + 1) :=
  (X.number.trans (Point.equiv Φ)).trans Y.number.symm

theorem number_renumber (Φ : X ⟶ Y) (i : Fin (X.last + 1)) :
    Y.number (renumber Φ i) = Point.equiv Φ (X.number i) :=
  Y.number.apply_symm_apply _

theorem renumber_id : renumber (𝟙 X) = Equiv.refl _ :=
  Equiv.ext fun i => X.number.injective ((number_renumber _ i).trans (Point.equiv_id _))

theorem renumber_comp (Φ : X ⟶ Y) (Ψ : Y ⟶ Z) :
    renumber (Φ ≫ Ψ) = (renumber Φ).trans (renumber Ψ) := by
  refine Equiv.ext fun i => Z.number.injective ?_
  rw [number_renumber, Equiv.trans_apply, number_renumber, number_renumber]
  refine Point.ext_toFun fun a => ?_
  obtain ⟨a, rfl⟩ := (unitEquiv (Φ ≫ Ψ)).surjective a
  rw [unitEquiv_apply, Point.equiv_toFun, unitMap_comp, Point.equiv_toFun, Point.equiv_toFun]

variable [CharZero k]

/-- A multifusion 2-category with the numbered projections to the simple summands of its unit. -/
noncomputable def split {n : ℕ} (X : SuperMultifusion k) (ν : Fin (n + 1) ≃ X.Point) :
    SplitMultifusion k n :=
  ⟨X.framed ν, isDecomposed_framed ν, X.isMultifusion, X.isEquivalence_lift⟩

/-- A weak equivalence takes projections to projections. -/
def framedMap {m n : ℕ} {ν : Fin (m + 1) ≃ X.Point} {ν' : Fin (n + 1) ≃ Y.Point} (Φ : X ⟶ Y)
    (f : Fin (m + 1) → Fin (n + 1)) (h : ∀ i, ν' (f i) = Point.equiv Φ (ν i)) :
    X.framed ν ⟶ (Framed.reindex f).obj (Y.framed ν') :=
  ⟨Φ.1, fun i => (cell_pushed Φ.1 (ν i).projection).symm.trans (congrArg Cells.cell
    ((unitMap_projection Φ (ν i)).trans (congrArg Point.projection (h i).symm)))⟩

/-- The morphism of contexts of a weak equivalence. -/
noncomputable def contextMap (Φ : X ⟶ Y) :
    (X.split X.number).numbered ⟶ (Y.split Y.number).numbered :=
  SplitMultifusion.numberedMap (renumber Φ) (framedMap Φ _ (number_renumber Φ)) Φ.2

theorem contextMap_id : contextMap (𝟙 X) = 𝟙 (X.split X.number).numbered := by
  refine Eq.trans ?_ (SplitMultifusion.numberedMap_id (X.split X.number))
  refine SplitMultifusion.numberedMap_congr renumber_id ?_ _ _
  rfl

theorem contextMap_comp (Φ : X ⟶ Y) (Ψ : Y ⟶ Z) :
    contextMap (Φ ≫ Ψ) = contextMap Φ ≫ contextMap Ψ := by
  refine Eq.trans ?_ (SplitMultifusion.numberedMap_comp (X := X.split X.number)
    (Y := Y.split Y.number) (Z := Z.split Z.number) (framedMap Φ _ (number_renumber Φ)) Φ.2
      (framedMap Ψ _ (number_renumber Ψ)) Ψ.2)
  refine SplitMultifusion.numberedMap_congr (renumber_comp Φ Ψ) ?_ _ _
  rfl

/-- The context of the simple summands of the unit. -/
noncomputable def context : SuperMultifusion k ⥤ NumberedBimodules k where
  obj X := (X.split X.number).numbered
  map := contextMap
  map_id _ := contextMap_id
  map_comp := contextMap_comp

/-- The functor respects the parity. -/
theorem context_map_parityAction (X : SuperMultifusion k) :
    context.map (parityAction.app X) = NumberedBimodules.parityAction.app (context.obj X) := by
  have h : renumber (parityAction.app X) = Equiv.refl _ :=
    (Equiv.ext fun _ => rfl : renumber (parityAction.app X) = renumber (𝟙 X)).trans renumber_id
  let Φ : X.framed X.number ⟶ X.framed X.number :=
    ⟨(CentralCat.twist (parity k)).app X.toCentralCat, fun _ => rfl⟩
  have h' : context.map (parityAction.app X) = SplitMultifusion.numberedMap (X := X.split X.number)
      (Y := X.split X.number) (Equiv.refl _) Φ (parityAction.app X).2 := by
    refine SplitMultifusion.numberedMap_congr h ?_ (parityAction.app X).2 _
    rfl
  exact h'.trans (Sigma.ext rfl (heq_of_eq (Subtype.ext
    (Framed.corners_map_twist (parity k) Φ rfl))))

/-- The functor numbers the simple summands naturally. -/
theorem number_context_map (Φ : X ⟶ Y) (i : Fin (X.last + 1)) (a : X.Unit) :
    (Y.number (Equiv.toFun (context.map Φ).1 i)).toFun (unitMap Φ a) = (X.number i).toFun a :=
  (congrArg (fun χ : Y.Point => χ.toFun (unitMap Φ a)) (number_renumber Φ i)).trans
    (Point.equiv_toFun Φ _ a)

end FurtherProofs.MultifusionClassification.SuperMultifusion
