/-
The cotangent bundle of a group is its identity correspondence.
-/
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Composition
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.CotangentUnit

/-!
# The identity correspondence

Exchanging source and target reverses composition.  The cotangent bundle is a left identity, so its
reverse is a right identity, and the two are isomorphic.

## Main definitions

* `FurtherTheorems.MooreTachikawa.Correspondence.reverse`: exchanging source and target.

## Main results

* `FurtherTheorems.MooreTachikawa.Correspondence.IsCotangent.isComposite_left`,
  `FurtherTheorems.MooreTachikawa.Correspondence.IsCotangent.isComposite_right`: the unit laws.
* `FurtherTheorems.MooreTachikawa.Correspondence.IsCotangent.isomorphic`: uniqueness.
-/

noncomputable section

open TensorProduct HopfAlgebra WithConv

namespace FurtherTheorems.MooreTachikawa.Correspondence

variable {G H K : ComplexAlgebraicGroup}

/-- The correspondence with source and target exchanged. -/
def reverse (X : Correspondence G H) : Correspondence H G where
  carrier := X.carrier
  poisson := X.poisson
  isSymplectic := X.isSymplectic
  isHolonomic := X.isHolonomic
  source := X.target
  target := X.source
  act_comm h g x := (X.act_comm g h x).symm
  source_comoment := X.target_comoment
  target_comoment := X.source_comoment
  scaling := X.scaling
  scale_source := X.scale_target
  scale_target := X.scale_source
  scale_source_comoment := X.scale_target_comoment
  scale_target_comoment := X.scale_source_comoment

/-- The moment algebra of the reverse. -/
theorem reverse_toMoment (X : Correspondence G H) :
    X.toMoment.IsRelabelling X.reverse.toMoment Prod.swap Prod.swap :=
  ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ ↦ X.act_comm _ _ _, fun _ _ ↦ rfl,
    fun _ ↦ add_comm _ _⟩

/-- Reversing a composite. -/
theorem IsComposite.reverse {X : Correspondence G H} {Y : Correspondence H K}
    {Z : Correspondence G K} (h : X.IsComposite Y Z) :
    Y.reverse.IsComposite X.reverse Z.reverse := by
  rw [isComposite_iff] at h ⊢
  have := (((MomentAlgebra.tensor_comm Y.reverse.toMoment X.reverse.toMoment).trans
    (X.reverse.reverse_toMoment.tensor Y.reverse.reverse_toMoment)).isReduction_iff.2 h).relabel
      Z.reverse_toMoment
  rw [middlePoints, middleLie, ← Set.range_comp, ← Set.range_comp] at this
  exact this

/-- Composites of isomorphic correspondences. -/
theorem IsComposite.congr {X X' : Correspondence G H} {Y Y' : Correspondence H K}
    {Z : Correspondence G K} (h : X.IsComposite Y Z) (hX : X'.Isomorphic X)
    (hY : Y'.Isomorphic Y) : X'.IsComposite Y' Z := by
  rw [isomorphic_iff] at hX hY
  rw [isComposite_iff] at h ⊢
  have := (hX.tensor hY).isReduction_iff.2 h
  rwa [Prod.map_id, Prod.map_id, Set.image_id, Set.image_id] at this

/-- Every correspondence is isomorphic to itself. -/
theorem isomorphic_refl (X : Correspondence G H) : X.Isomorphic X :=
  isomorphic_iff.2 ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- The cotangent bundle of the source is a left identity. -/
theorem IsCotangent.isComposite_left {C : Correspondence G G} (hC : C.IsCotangent)
    (X : Correspondence G H) : C.IsComposite X X := by
  obtain ⟨e, he⟩ := hC
  exact isComposite_iff.2 (he.isReduction X.isHamiltonian_source fun c ξ ↦ by
    simp [X.scale_source_comoment])

/-- The cotangent bundle is isomorphic to its reverse. -/
theorem IsCotangent.isomorphic_reverse {C : Correspondence G G} (hC : C.IsCotangent) :
    C.Isomorphic C.reverse :=
  (hC.isComposite_left C.reverse).reverse.isomorphic C.isomorphic_refl C.reverse.isomorphic_refl
    (hC.isComposite_left C.reverse)

/-- The cotangent bundle of the target is a right identity. -/
theorem IsCotangent.isComposite_right {C : Correspondence H H} (hC : C.IsCotangent)
    (X : Correspondence G H) : X.IsComposite C X :=
  (hC.isComposite_left X.reverse).reverse.congr X.isomorphic_refl hC.isomorphic_reverse

/-- The cotangent bundle is unique. -/
theorem IsCotangent.isomorphic {C C' : Correspondence G G} (hC : C.IsCotangent)
    (hC' : C'.IsCotangent) : C.Isomorphic C' :=
  (hC'.isComposite_right C).isomorphic C.isomorphic_refl C'.isomorphic_refl (hC.isComposite_left C')

end FurtherTheorems.MooreTachikawa.Correspondence
