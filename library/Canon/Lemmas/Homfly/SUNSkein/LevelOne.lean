/-
The purification at `N = 2`, `K = 1`.
-/
import Canon.Lemmas.Homfly.SUNSkein.RowTwo
import Canon.Lemmas.Homfly.SUNSkein.VerlindeEquivalence
import Canon.Lemmas.VerlindeSL.TensorSquare

/-!
# The row of two cells at level one

At `N = 2`, `K = 1` the tensor square of the vector object of the Verlinde category is the unit
object, so there the antisymmetriser of two points becomes the identity and the symmetriser, an
idempotent of the skein category with coupons complementary to it, becomes zero.

* `Homfly.SUNSkeinCategory.id_young_row_two_eq_zero`: the object of the row of two cells is zero.
-/

open CategoryTheory MonoidalCategory BraidRep QuantumGroup YoungDiagram

noncomputable section

universe w v u

namespace Homfly

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- When the endomorphisms of the unit are scalars, a retraction onto the unit of an object
isomorphic to the unit is an isomorphism. -/
theorem comp_eq_id_of_iso_unit {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C]
    (hend : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, f = c • 𝟙 (𝟙_ C)) {A : C} (e : A ≅ 𝟙_ C)
    {i : 𝟙_ C ⟶ A} {r : A ⟶ 𝟙_ C} (h : i ≫ r = 𝟙 _) : r ≫ i = 𝟙 A := by
  obtain ⟨a, ha⟩ := hend (i ≫ e.hom)
  obtain ⟨b, hb⟩ := hend (e.inv ≫ r)
  have hi : i = a • e.inv := by rw [← Category.comp_id i, ← e.hom_inv_id, ← Category.assoc, ha,
    Linear.smul_comp, Category.id_comp]
  have hr : r = b • e.hom := by rw [← Category.id_comp r, ← e.hom_inv_id, Category.assoc, hb,
    Linear.comp_smul, Category.comp_id]
  subst hi hr
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, e.inv_hom_id, e.hom_inv_id] at h ⊢
  by_cases h0 : 𝟙 (𝟙_ C) = 0
  · rw [← Category.comp_id (𝟙 A), ← e.hom_inv_id, ← Category.comp_id e.hom, h0]
    simp
  · have hab : b * a = 1 := by
      by_contra hne
      exact h0 ((smul_eq_zero.1 (show (b * a - 1) • 𝟙 (𝟙_ C) = 0 by
        rw [sub_smul, one_smul, h, sub_self])).resolve_left (sub_ne_zero.2 hne))
    rw [mul_comm, hab, one_smul]

end Homfly

namespace Homfly.SUNSkeinCategory

open VerlindeSL

/-- **At `N = 2`, `K = 1` the object of the row of two cells is zero.** -/
theorem id_young_row_two_eq_zero {x s : ℂˣ} (hxs : x ^ 2 = s⁻¹) (hx : IsPrimitiveRoot x 12) :
    𝟙 (young (k := ℂ) (N := 2) x s (ofRowLens [2] (by decide))) = 0 := by
  have hx' : IsPrimitiveRoot (x : ℂ) (2 * 2 * (2 + 1)) :=
    hx.map_of_injective (f := Units.coeHom ℂ) Units.val_injective
  have hq : (s : ℂ) = ((x : ℂ) ^ 2)⁻¹ := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_inv_eq_inv_val, hxs, inv_inv]
  have hc : (x : ℂ) ^ 2 * (s : ℂ) = 1 := by
    rw [hq, mul_inv_cancel₀ (pow_ne_zero _ x.ne_zero)]
  have hl : orderOf (s ^ 2) = 2 + 1 :=
    orderOf_sq_of_isPrimitiveRoot (by norm_num) (by norm_num) hx' hq
  have hq' : (s : ℂ) ^ 4 + (s : ℂ) ^ 2 + 1 = 0 := by
    have h6 : ((s : ℂ) ^ 2) ^ 3 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
        show (s ^ 2) ^ 3 = 1 from (congrArg ((s ^ 2) ^ ·) hl.symm).trans (pow_orderOf_eq_one _), Units.val_one]
    have h1 : (s : ℂ) ^ 2 ≠ 1 := fun h => by
      have := (orderOf_eq_one_iff (x := s ^ 2)).2 (Units.ext (by simpa using h))
      omega
    apply mul_left_cancel₀ (sub_ne_zero.2 h1)
    linear_combination h6
  have hF : TensorCat.IsFusion ℂ (Ver s 2).1 := Ver.isFusion s 2 le_rfl (by omega)
  obtain ⟨hR⟩ := hF.toIsMultitensor.rigid
  let _ := Ver.braided hc
  let _ : RightRigidCategory (Ver s 2).1 := hR.toRightRigidCategory
  have := Ver.isIdempotentComplete s 2
  obtain ⟨G, hGb, hGa, hGl, hGt, ⟨e⟩⟩ :=
    Ver.exists_couponSkeinFunctor hc le_rfl (by omega) hR.toRightRigidCategory
  have : G.Full :=
    ⟨fun {A B} => Ver.map_surjective_of_braided hc le_rfl (by omega) G e A B⟩
  obtain ⟨H, hHb, hHa, hHl, hHf, hHF, hHt, hHy⟩ :=
    exists_lift x s (by omega) G hGt
      (fun h => (hF.unit_end.1.ne (one_ne_zero (α := ℂ))) (by rw [map_one, map_zero]; exact h))
      (fun f hf => by
        by_contra h0
        obtain ⟨g, hg⟩ := TensorCat.exists_ribbonTrace_comp_ne_zero ℂ (Ver.twist hc) h0
        exact hg (hf g))
  let X : CouponSkeinCategory ℂ 2 x s := CouponSkeinCategory.obj x s [false]
  have h1 := one_add_sq_ne_zero (q := s) (n := 2) le_rfl (by omega)
  -- the antisymmetriser goes to the identity
  obtain ⟨ν, ν', hνν', hν, -⟩ := Ver.exists_det_morphisms hc (show 2 < orderOf (s ^ 2) by omega) h1
  obtain ⟨eV⟩ := Ver.nonempty_vector_tensor_vector_iso_unit hq'
  have ha : antisymmetriser x s (Ver.vectorObj s 2) 2 = 𝟙 (tensorPow (Ver.vectorObj s 2) 2) := by
    have hν1 : ν' ≫ ν = 𝟙 _ := comp_eq_id_of_iso_unit Ver.exists_eq_smul_id_unit
      ((KazhdanWenzl.rightPowIso (Ver.vectorObj s 2) 2) ≪≫
        whiskerLeftIso (Ver.vectorObj s 2) (ρ_ (Ver.vectorObj s 2)) ≪≫ eV) hνν'
    refine (Ver.antisymmetriser_eq hc (m := 1) h1 (by omega)).trans ?_
    refine (congrArg (fun f => (KazhdanWenzl.rightPowIso (Ver.vectorObj s 2) 2).inv ≫ f ≫
      (KazhdanWenzl.rightPowIso (Ver.vectorObj s 2) 2).hom) (hν.symm.trans hν1)).trans ?_
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Iso.inv_hom_id _)
  have hg : G.map (antisymmetriser x s X 2) = 𝟙 _ := by
    have h := map_antisymmetriser G e x s 2
    rw [ha, Category.comp_id] at h
    rw [← cancel_mono (powImageIso G e 2).hom, h, Category.id_comp]
  have hs2 : (s : ℂ) + (↑s⁻¹ : ℂ) ≠ 0 := fun h => h1 (by
    rw [Units.val_inv_eq_inv_val] at h; field_simp at h; linear_combination h)
  let p : tensorPow X 2 ⟶ tensorPow X 2 := youngMorphism x s X (ofRowLens [2] (by decide))
  let g : tensorPow X 2 ⟶ tensorPow X 2 := antisymmetriser x s X 2
  have hy : G.map p = 0 := by
    have hp : p + g = 𝟙 _ := youngMorphism_row_two_add_antisymmetriser x s X hs2
    have h : G.map p + G.map g = 𝟙 _ := by rw [← G.map_add, hp, G.map_id]
    rwa [show G.map g = 𝟙 _ from hg, add_eq_right] at h
  obtain ⟨i, r, hir, hri⟩ := hHy (ofRowLens [2] (by decide))
    (mem_completionLabels_of_card_le_two hs2 (by decide))
    (Homfly.youngMorphism_comp_self x s _ _ (CouponSkeinCategory.crossing_point x s) rfl _
      (by rw [hookProduct_row_two]; exact hs2))
  refine H.map_injective ?_
  have h0 : r ≫ i = 0 := hri.trans hy
  rw [H.map_id, H.map_zero, ← Category.comp_id (𝟙 _)]
  conv_lhs => rw [← hir, Category.assoc, ← Category.assoc r, h0]
  simp

end Homfly.SUNSkeinCategory

end
