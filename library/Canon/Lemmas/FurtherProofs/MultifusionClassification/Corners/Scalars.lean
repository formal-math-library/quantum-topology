/-
Endomorphisms of the identities of units act on the identities of objects from both sides.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Dual
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Corner

/-!
# Scalars acting from both sides

An endomorphism of the identity of a unit of a linear Gray category acts on the identity of an
object from the left (`scalar`, in `Corners.Corner`) and from the right (`coscalar`). Both actions
are linear, respect composition and are natural.

* `FurtherProofs.MultifusionClassification.coscalar`: the action from the right.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j : ι}

/-- An endomorphism of the identity of a unit acts on the identity of an object from the other
side. -/
def coscalar (a : 𝟙 (D.unit j) ⟶ 𝟙 (D.unit j)) (x : D.hom i j) : 𝟙 x ⟶ 𝟙 x :=
  eqToHom (actLeft_obj_id x).symm ≫ (D.actLeft x).map a ≫ eqToHom (actLeft_obj_id x)

/-- The element of the action. -/
theorem cell_coscalar (a : 𝟙 (D.unit j) ⟶ 𝟙 (D.unit j)) (x : D.hom i j) :
    Cells.cell (coscalar D a x) = Cells.tensorLeft D x (Cells.cell a) := by
  rw [← Cells.cell_actLeft]
  refine (Cells.cell_comp _ _).trans ?_
  rw [Cells.cell_eqToHom, one_mul]
  refine (Cells.cell_comp _ _).trans ?_
  rw [Cells.cell_eqToHom, mul_one]

/-- The action respects composition. -/
theorem scalar_comp (a b : 𝟙 (D.unit i) ⟶ 𝟙 (D.unit i)) (x : D.hom i j) :
    scalar D (a ≫ b) x = scalar D a x ≫ scalar D b x := by
  simp [scalar]

/-- The action from the other side respects composition. -/
theorem coscalar_comp (a b : 𝟙 (D.unit j) ⟶ 𝟙 (D.unit j)) (x : D.hom i j) :
    coscalar D (a ≫ b) x = coscalar D a x ≫ coscalar D b x := by
  simp [coscalar]

/-- The action respects scalar multiplication. -/
theorem scalar_smul (c : k) (a : 𝟙 (D.unit i) ⟶ 𝟙 (D.unit i)) (x : D.hom i j) :
    scalar D (c • a) x = c • scalar D a x := by
  rw [scalar, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
  rfl

/-- The action from the other side respects scalar multiplication. -/
theorem coscalar_smul (c : k) (a : 𝟙 (D.unit j) ⟶ 𝟙 (D.unit j)) (x : D.hom i j) :
    coscalar D (c • a) x = c • coscalar D a x := by
  rw [coscalar, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
  rfl

/-- The action on a 1-morphism, at its target. -/
theorem scaled_eq {a : 𝟙 (D.unit i) ⟶ 𝟙 (D.unit i)} {x y : D.hom i j} (f : x ⟶ y) :
    scaled D a f = (ρ_ f).inv ≫ f ◁ scalar D a y ≫ (ρ_ f).hom := by
  refine Cells.cell_injective ?_
  rw [cell_scaled, Cells.cell_comp, Cells.cell_comp, Cells.cell_rightUnitor_inv,
    Cells.cell_rightUnitor_hom, one_mul, mul_one, ← Cells.left_cell, cell_scalar,
    right_tensorRight]

/-- The action from the other side is alike on both ends of a 1-morphism. -/
theorem coscalar_whiskerRight (a : 𝟙 (D.unit j) ⟶ 𝟙 (D.unit j)) {x y : D.hom i j} (f : x ⟶ y) :
    (λ_ f).inv ≫ coscalar D a x ▷ f ≫ (λ_ f).hom =
      (ρ_ f).inv ≫ f ◁ coscalar D a y ≫ (ρ_ f).hom := by
  have h := Cells.cross_natural_right D f a
  have e := heq_obj (D.tensor_unit x) (D.tensor_unit y) (D.right_unit x y) f
  rw [Cells.cross_id_right, one_mul, mul_one, Cells.right_heq (D.tensor_unit x) (D.tensor_unit y) e,
    Cells.left_heq (D.tensor_unit x) (D.tensor_unit y) e] at h
  refine Cells.cell_injective ?_
  rw [Cells.cell_comp, Cells.cell_comp, Cells.cell_comp, Cells.cell_comp, Cells.cell_leftUnitor_inv,
    Cells.cell_leftUnitor_hom, Cells.cell_rightUnitor_inv, Cells.cell_rightUnitor_hom, one_mul,
    mul_one, one_mul, mul_one, ← Cells.left_cell, ← Cells.right_cell, cell_coscalar, cell_coscalar]
  exact h.symm

/-- The action on the identity of an object. -/
theorem scaled_id (a : 𝟙 (D.unit i) ⟶ 𝟙 (D.unit i)) (x : D.hom i j) :
    scaled D a (𝟙 x) = scalar D a x := by
  refine Cells.cell_injective ?_
  rw [cell_scaled, ← cell_scalar, Cells.right_id_cell]

/-- The action on the identity of a unit. -/
theorem scaled_id_unit (a : 𝟙 (D.unit i) ⟶ 𝟙 (D.unit i)) : scaled D a (𝟙 (D.unit i)) = a := by
  refine Cells.cell_injective ?_
  rw [cell_scaled, Cells.tensorRight_unit, Cells.right_id_cell]

/-- The action on 1-morphisms respects composition. -/
theorem scaled_comp_scaled (a b : 𝟙 (D.unit i) ⟶ 𝟙 (D.unit i)) {x y : D.hom i j} (f : x ⟶ y) :
    scaled D a f ≫ scaled D b f = scaled D (a ≫ b) f := by
  simp [scaled, scalar_comp]

/-- An idempotent acts by idempotents. -/
theorem scaled_comp_self {a : 𝟙 (D.unit i) ⟶ 𝟙 (D.unit i)} (ha : a ≫ a = a) {x y : D.hom i j}
    (f : x ⟶ y) : scaled D a f ≫ scaled D a f = scaled D a f := by
  rw [scaled_comp_scaled, ha]

/-- An object lies in a corner if the two endomorphisms that cut it out act alike on it. -/
theorem cornerPart_obj_iff {ι : Type} {C : LinearGrayCat.{w, u} k (Fin 1)}
    {e : ι → (𝟙 (C.unit 0) ⟶ 𝟙 (C.unit 0))} {i j : ι} {x : C.hom 0 0} :
    (cornerPart C e).obj (i := i) (j := j) x ↔ scalar C (e i) x = coscalar C (e j) x := by
  rw [← Cells.cell_injective.eq_iff, cell_scalar, cell_coscalar]
  rfl

end FurtherProofs.MultifusionClassification
