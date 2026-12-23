/-
Linear 1-morphisms on the object of a split algebra are retracts of free ones.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.RightSquare
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.RightUnits

/-!
# Linear 1-morphisms on the object of a split algebra

## Main results

* `SplitAlgebra.Product.exists_retract_left`: linear 1-morphisms are retracts of products of the
  object with endomorphisms of the unit.
* `SplitAlgebra.Product.nonempty_iso_of_scalar`: a split algebra is trivial if its scalars on the
  right come from a 2-morphism to the unit, and the identity of the unit is simple.
-/

universe w u

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction

namespace FurtherProofs.MultifusionClassification.SplitAlgebra

open Cells (left right tensorLeft)

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)} (S : SplitAlgebra D)

/-- The action and the multiplication of the monad. -/
theorem cell_act_psi : right S.split.r (Cells.cell S.split.act) * Cells.cell S.split.ψ.hom =
    left S.mon (Cells.cell S.split.ψ.hom) * Cells.cell S.mul := by
  have h := congrArg Cells.cell S.split.act_ψ
  simpa only [Cells.cell_comp, Cells.cell_associator_hom, one_mul, ← Cells.left_cell,
    ← Cells.right_cell] using h

/-- The unit of the monad is a unit on the left. -/
theorem cell_one_mul : right S.mon (Cells.cell S.one) * Cells.cell S.mul = 1 := by
  have h₁ := congrArg Cells.cell S.split.act_one
  have h₂ := Cells.exchange S.one S.split.ψ.hom
  simp only [Cells.cell_comp, ← Cells.right_cell, Cells.cell_leftUnitor_hom] at h₁
  have h₃ := congrArg (right S.split.r) h₁
  refine (CoherentSections.isUnit_cell S.split.ψ).mul_left_cancel ?_
  rw [Cells.left_id_cell, Cells.right_comp_apply] at h₂
  rw [map_mul, map_one] at h₃
  rw [← mul_assoc, h₂, mul_assoc, ← S.cell_act_psi, ← mul_assoc, h₃, one_mul, mul_one]

/-- The unit of the monad is a unit on the right. -/
theorem cell_mul_one : left S.mon (Cells.cell S.one) * Cells.cell S.mul = 1 := by
  have h := Cells.crossInv_natural_left D S.one S.mon
  rw [left_left_unit, right_left_unit, Cells.crossInv_id_left, Cells.tensorRight_unit,
    one_mul] at h
  rw [← S.comm, ← mul_assoc, h, S.cell_one_mul]

variable {S}

/-- When the scalars on the right come from a 2-morphism to the unit, the unit of the monad is
inverse to it on one side. -/
theorem Product.comp_one_of_scalar (P' : S.reverse.Product) {φ : S.mon ⟶ 𝟙 (D.unit 0)}
    (h : tensorLeft D S.obj (Cells.cell φ) = Cells.cell P'.scalar) : φ ≫ S.one = 𝟙 S.mon := by
  have h₁ := Cells.cross_natural_right D S.free φ
  rw [left_right_unit, right_right_unit, Cells.tensorLeft_unit, Cells.cross_id_right, mul_one,
    h] at h₁
  have h₂ : Cells.cell S.split.act = right S.free (Cells.cell φ) := by
    have h₃ : Cells.cross D S.free S.mon * Cells.cell S.split.act =
        Cells.cross D S.free S.mon * right S.free (Cells.cell φ) := P'.left_scalar.symm.trans h₁
    rw [← one_mul (Cells.cell _), ← Cells.crossInv_mul_cross D S.free S.mon, mul_assoc, h₃,
      ← mul_assoc, Cells.crossInv_mul_cross, one_mul]
  have h₃ : Cells.cell S.mul = right S.mon (Cells.cell φ) := by
    have h₄ := Cells.exchange φ S.split.ψ.hom
    have h₅ := S.cell_act_psi
    rw [h₂, ← Cells.right_comp_apply] at h₅
    rw [Cells.left_id_cell, h₅] at h₄
    exact ((CoherentSections.isUnit_cell S.split.ψ).map (left S.mon)).mul_left_cancel h₄.symm
  have h₄ := Cells.exchange φ S.one
  rw [Cells.left_id_cell, Cells.right_id_cell, ← h₃, S.cell_mul_one] at h₄
  exact Cells.cell_injective (by rw [Cells.cell_comp, ← h₄, Cells.cell_id])

/-- When the scalars on the right come from a 2-morphism to the unit and the identity of the unit is
simple, the monad is trivial. -/
theorem Product.nonempty_iso_of_scalar [Simple (𝟙 (D.unit 0))] (P' : S.reverse.Product)
    {φ : S.mon ⟶ 𝟙 (D.unit 0)} (h : tensorLeft D S.obj (Cells.cell φ) = Cells.cell P'.scalar)
    (h₀ : 𝟙 S.mon ≠ 0) : Nonempty (S.mon ≅ 𝟙 (D.unit 0)) := by
  have e := P'.comp_one_of_scalar h
  have : IsSplitMono φ := ⟨⟨S.one, e⟩⟩
  have := isIso_of_mono_of_nonzero fun hφ : φ = 0 => h₀ (by rw [← e, hφ, Limits.zero_comp])
  exact ⟨asIso φ⟩

/-- **Linear 1-morphisms are retracts** of products of the object with endomorphisms of the unit. -/
theorem Product.exists_retract_left (P : S.Product)
    {b : D.tensor S.obj (D.unit 0) ⟶ D.tensor S.obj (D.unit 0)} (hb : P.scalars.IsLinear b) :
    ∃ z : D.unit 0 ⟶ D.unit 0, Nonempty (Retract b (((D.left S.obj).map _ _).obj z)) := by
  obtain ⟨_, _, S', -⟩ := S.exists_splitAt (D.unit 0)
  obtain ⟨ν, -⟩ := hb.exists_isUnital
  obtain ⟨ρ, -⟩ := P.exists_rightUnit
  let L {s t : D.hom 0 0} := (D.left S.obj).map s t
  let f := S.freeAt (D.unit 0)
  let m := P.mulAt (D.unit 0)
  let ρ' : L.obj f ≫ m ≅ 𝟙 _ := castIso ρ
    (by
      rw [arr_comp_eq, arr_comp_eq, arr_freeAfter]
      exact congrArg₂ hcomp (congrArg (leftArr D S.obj) ((S.arr_freeAt _).trans
        (rightArr_unit D _)).symm) ((P.arr_mulAt _).trans (rightArr_unit D _)).symm)
    (congrArg (fun x => arr (𝟙 x)) (D.tensor_unit S.obj).symm)
  -- the multiplication is a retract of the image of the forgetful 1-morphism
  let R : Retract m (L.obj S'.r) :=
    ((Retract.ofIso ((λ_ m).symm ≪≫
      eqToIso (congrArg (· ≫ m) ((D.left S.obj).map_id _).symm))).trans
        (((Retract.mk S'.s S'.ε S'.s_ε).map L).map (postcomp _ m))).trans
          (Retract.ofIso (eqToIso (congrArg (· ≫ m) ((D.left S.obj).map_comp S'.r f)) ≪≫
            α_ _ _ _ ≪≫ whiskerLeftIso _ ρ' ≪≫ ρ_ _))
  exact ⟨f ≫ b ≫ S'.r, ⟨((Retract.ofIso ((λ_ b).symm ≪≫ whiskerRightIso ρ'.symm b ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ν ≪≫ (α_ _ _ _).symm)).trans (R.map (precomp _ (L.obj f ≫ L.obj b)))).trans
      (Retract.ofIso (α_ _ _ _ ≪≫ eqToIso (((D.left S.obj).map_comp f _).trans
        (congrArg (L.obj f ≫ ·) ((D.left S.obj).map_comp b _))).symm))⟩⟩

end FurtherProofs.MultifusionClassification.SplitAlgebra
