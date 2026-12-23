/-
Pillows of labels with strands.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.Pairs
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.Legs

/-!
# Pillows of labels with strands

Two opposite tetrahedra with strands that have three faces in common, closed up along one of them,
are the partial trace in `C_A` of the composite of their coupons.  A third tetrahedron on a free
face absorbs this trace into its coupon.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.loopLeft_strandPoint`: the value of two opposite points.
* `FurtherTheorems.GeneralisedOrbifolds.hasStrandPillow`: pillows with strands.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
  DefectTQFT.SpecialOrbifoldDatum.CrossingObject FieldTheoryResults.Orbifold DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {X Y U X' Y' Z : D.CrossingObject}

/-! ### Weights of lines -/

/-- A morphism passes the weights of a line if it passes that of each region. -/
theorem comp_strandWeight {f : X.X ⊗ D.T ⟶ Y.X ⊗ D.T}
    (h : ∀ a, f ≫ (strandRegion Y a).hom = (strandRegion X a).hom ≫ f) (x : Fin 3 → ℤ) :
    f ≫ (strandWeight Y x).hom = (strandWeight X x).hom ≫ f := by
  let S : Subgroup (Aut (X.X ⊗ D.T) × Aut (Y.X ⊗ D.T)) :=
    { carrier := {p | f ≫ p.2.hom = p.1.hom ≫ f}
      mul_mem' := fun {p q} hp hq => by
        change f ≫ q.2.hom ≫ p.2.hom = (q.1.hom ≫ p.1.hom) ≫ f
        rw [reassoc_of% show f ≫ q.2.hom = q.1.hom ≫ f from hq,
          show f ≫ p.2.hom = p.1.hom ≫ f from hp, Category.assoc]
      one_mem' := (Category.comp_id f).trans (Category.id_comp f).symm
      inv_mem' := fun {p} hp => by
        have e : f ≫ p.2.hom = p.1.hom ≫ f := hp
        exact (Iso.comp_inv_eq (α := p.2)).2 (((Category.assoc _ _ _).trans
          (congrArg _ e)).trans (Iso.inv_hom_id_assoc p.1 f)).symm }
  have hS : ∀ a, (strandRegion X a, strandRegion Y a) ∈ S := h
  exact S.mul_mem (S.mul_mem (S.zpow_mem (hS 0) (x 0)) (S.zpow_mem (hS 1) (x 1)))
    (S.zpow_mem (hS 2) (x 2))

/-- The contraction of a strand and its line passes the weights of the line. -/
theorem below_strandWeight (X : D.CrossingObject) (x : Fin 3 → ℤ) :
    X.below ≫ (strandWeight X x).hom = (strandWeight X x).hom ≫ X.below := by
  refine comp_strandWeight (fun a => ?_) x
  fin_cases a
  · exact (whiskerRight_comp_contraction D
      (actLeftBy_actRight X.bimodule.actLeft_actRight _)).symm
  · exact (whiskerLeft_comp_contraction D (D.actLeft_sheetWeight 1)).symm
  · exact (whiskerLeft_comp_contraction D (D.actLeft_sheetWeight 0)).symm

/-- A morphism of `C_A` on a strand passes the weights of the line. -/
theorem whiskerRight_strandWeight (t : X ⟶ Y) (x : Fin 3 → ℤ) :
    t.1 ▷ D.T ≫ (strandWeight Y x).hom = (strandWeight X x).hom ≫ t.1 ▷ D.T := by
  refine comp_strandWeight (fun a => ?_) x
  fin_cases a
  · change t.1 ▷ D.T ≫ Y.leftWeight.hom ▷ D.T = X.leftWeight.hom ▷ D.T ≫ t.1 ▷ D.T
    rw [← comp_whiskerRight, ← comp_whiskerRight]
    exact congrArg (· ▷ D.T) (actLeftBy_naturality t.2.1 _).symm
  · exact (whisker_exchange _ _).symm
  · exact (whisker_exchange _ _).symm

/-! ### Morphisms on the first legs -/

section Legs

variable [IsIdempotentComplete C]

attribute [local instance] CrossingObject.monoidalCategory

/-- A morphism of `C_A` on the first leg below a label moves into its coupon. -/
theorem whiskerRight_below_strandLabel (i : Fin 2) (t : U ⟶ X) (f : X ⊗ Y ⟶ X' ⊗ Y') :
    (t.1 ▷ D.T ≫ X.below) ▷ (Y.X ⊗ D.T) ≫ strandLabel i f = strandLabel i (t ▷ Y ≫ f) := by
  have h : X.below ▷ (Y.X ⊗ D.T) ≫ strandLabel i f = strandLabel i f := by
    conv_lhs => rw [← below_strandLabel]
    rw [← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom_assoc, X.below_below,
      Category.id_comp, below_strandLabel]
  have e := tensorHom_strandLabel i f t (𝟙 Y)
  rw [show Subtype.val (𝟙 Y) = 𝟙 Y.X from rfl, id_whiskerRight, tensorHom_id, tensorHom_id] at e
  rw [comp_whiskerRight, Category.assoc, h, e]

/-- A morphism of `C_A` on the first leg above a label moves into its coupon. -/
theorem strandLabel_whiskerRight_below (i : Fin 2) (t : X' ⟶ U) (f : X ⊗ Y ⟶ X' ⊗ Y') :
    strandLabel i f ≫ (t.1 ▷ D.T ≫ U.below) ▷ (Y'.X ⊗ D.T) = strandLabel i (f ≫ t ▷ Y') := by
  have h : ∀ g : X ⊗ Y ⟶ U ⊗ Y',
      strandLabel i g ≫ U.below ▷ (Y'.X ⊗ D.T) = strandLabel i g := fun g => by
    conv_lhs => rw [← strandLabel_below]
    rw [Category.assoc, ← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, U.below_below,
      Category.comp_id, strandLabel_below]
  have e := strandLabel_tensorHom i f t (𝟙 Y')
  rw [show Subtype.val (𝟙 Y') = 𝟙 Y'.X from rfl, id_whiskerRight, tensorHom_id, tensorHom_id] at e
  rw [comp_whiskerRight, ← Category.assoc, e, h]

variable (p : Bool) (m : Fin 4 → Fin 4 → ℤ)

/-- A morphism of `C_A` on the first leg below a point moves into its coupon. -/
theorem whiskerRight_below_strandPoint (t : U ⟶ X) (f : X ⊗ Y ⟶ X' ⊗ Y') :
    (t.1 ▷ D.T ≫ X.below) ▷ (Y.X ⊗ D.T) ≫ strandPoint f p m = strandPoint (t ▷ Y ≫ f) p m := by
  simp only [strandPoint, strandLegs, bareLabel]
  rw [← whiskerRight_below_strandLabel, ← tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.assoc, below_strandWeight,
    reassoc_of% whiskerRight_strandWeight t, Category.id_comp, Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- A morphism of `C_A` on the first leg above a point moves into its coupon. -/
theorem strandPoint_whiskerRight_below (t : X' ⟶ U) (f : X ⊗ Y ⟶ X' ⊗ Y') :
    strandPoint f p m ≫ (t.1 ▷ D.T ≫ U.below) ▷ (Y'.X ⊗ D.T) = strandPoint (f ≫ t ▷ Y') p m := by
  simp only [strandPoint, strandLegs, bareLabel]
  rw [← strandLabel_whiskerRight_below, ← tensorHom_id]
  simp only [Category.assoc]
  rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.comp_id, Category.id_comp, Category.assoc, below_strandWeight,
    reassoc_of% whiskerRight_strandWeight t]

end Legs

/-! ### The pillow -/

section Pillow

variable [IsIdempotentComplete C]

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory

omit [IsIdempotentComplete C] in
/-- The weight `ψ²` on the regions beside the first of two common lines. -/
theorem strandWeight_first (X : D.CrossingObject) :
    (strandWeight X ![2, 0, 2]).hom =
      (X.leftWeight.hom ≫ X.leftWeight.hom) ⊗ₘ D.weightAt 0 := by
  have h : strandWeight X ![2, 0, 2] =
      strandRegion X 0 * strandRegion X 0 * 1 * (strandRegion X 2 * strandRegion X 2) := by
    rw [← zpow_two, ← zpow_two, ← zpow_zero (strandRegion X 1)]
    rfl
  rw [h, MonoidalCategory.tensorHom_def']
  change (X.X ◁ (D.sheetWeight 0).hom ≫ X.X ◁ (D.sheetWeight 0).hom) ≫ 𝟙 _ ≫
    X.leftWeight.hom ▷ D.T ≫ X.leftWeight.hom ▷ D.T = _
  rw [Category.id_comp, ← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp]
  rfl

omit [IsIdempotentComplete C] in
/-- The weight `ψ²` on the region on the left of a line. -/
theorem strandWeight_left (X : D.CrossingObject) :
    (strandWeight X ![2, 0, 0]).hom = (X.leftWeight.hom ≫ X.leftWeight.hom) ▷ D.T := by
  have h : strandWeight X ![2, 0, 0] = strandRegion X 0 * strandRegion X 0 * 1 * 1 := by
    rw [← zpow_two]
    rfl
  rw [h, mul_one, mul_one, comp_whiskerRight]
  rfl

/-- **Two opposite points with strands**, with `ψ²` on the edges at the vertex between them, closed
up along the first of their common lines, are the trace of the coupons in `C_A`. -/
theorem loopLeft_strandPoint [IsAlgClosed k] [TensorCat.IsFusion k C] (hD : D.IsSimple)
    (f : X ⊗ Y ⟶ X' ⊗ Y') (g : X' ⊗ Y' ⟶ X ⊗ Z) :
    loopLeft θ (strandPoint f false (fun _ y => if y = 3 then 2 else 0) ≫ strandPoint g true 0) =
      (((D.phi ^ 2)⁻¹ : kˣ) : k) •
        (Subtype.val (loopLeft (orbifoldTwist D) (f ≫ g)) ▷ D.T ≫ Z.below) := by
  have h := loopLeft_strandLabel hD 1 f g
  have e : strandPoint f false (fun _ y => if y = 3 then 2 else 0) =
      (strandWeight X ![2, 0, 2]).hom ▷ (Y.X ⊗ D.T) ≫ strandLabel 1 f ≫
        (X'.X ⊗ D.T) ◁ (strandWeight Y' ![2, 0, 0]).hom := by
    have h0 : ![(0 : ℤ), 0, 0] = 0 := by
      funext a
      fin_cases a <;> rfl
    change ((strandWeight X ![2, 0, 2]).hom ⊗ₘ (strandWeight Y ![0, 0, 0]).hom) ≫
      strandLabel 1 f ≫ ((strandWeight X' 0).hom ⊗ₘ (strandWeight Y' ![2, 0, 0]).hom) = _
    rw [h0, strandWeight_zero, strandWeight_zero]
    change (_ ⊗ₘ 𝟙 _) ≫ _ ≫ (𝟙 _ ⊗ₘ _) = _
    rw [tensorHom_id, id_tensorHom]
  rw [strandPoint_zero, e, strandWeight_first, strandWeight_left]
  simp only [Category.assoc]
  exact h

/-- **Pillows with strands.** -/
theorem hasStrandPillow [IsAlgClosed k] [TensorCat.IsFusion k C] (hD : D.IsSimple) (σ : Bool) :
    HasStrandPillow D σ := by
  have e {X Y X' Y' Z : D.CrossingObject} (n : X ⊗ Y ⟶ X' ⊗ Y') (p : X' ⊗ Y' ⟶ X ⊗ Z) :
      loopLeft θ (strandPoint n false (fun _ y => ((if y = 3 then 2 else 0 : ℕ) : ℤ)) ≫
        strandPoint p true fun _ _ => ((0 : ℕ) : ℤ)) = (((D.phi ^ 2)⁻¹ : kˣ) : k) •
          (Subtype.val (loopLeft (orbifoldTwist D) (n ≫ p)) ▷ D.T ≫ Z.below) := by
    rw [← loopLeft_strandPoint hD]
    exact congrArg₂ (fun a b => loopLeft θ (a ≫ b))
      (strandPoint_congr _ _ fun _ _ _ => by split_ifs <;> rfl) rfl
  intro X Y a b c g l u g₀ h m
  cases σ
  · obtain ⟨g', p, n, g₀', rfl, rfl, rfl, rfl, h⟩ := h
    refine ⟨0, fun _ y => if y = 3 then 2 else 0, _, _, _, _, fun x y _ => zero_add _,
      ⟨g', rfl, rfl⟩, ⟨p, rfl, rfl⟩, ⟨n, rfl, rfl⟩, ⟨g₀', rfl, rfl⟩, _, _, _, _, rfl, rfl, rfl, rfl,
      ?_⟩
    rw [one_smul] at h
    refine (congrArg (fun t => t ▷ ((X 3).X ⊗ D.T) ≫ strandPoint g' false fun x y => m x y)
      (e n p)).trans ?_
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, whiskerRight_below_strandPoint, h]
    rfl
  · obtain ⟨g', n, p, g₀', rfl, rfl, rfl, rfl, h⟩ := h
    refine ⟨fun _ y => if y = 3 then 2 else 0, 0, _, _, _, _, fun x y _ => add_zero _,
      ⟨g', rfl, rfl⟩, ⟨n, rfl, rfl⟩, ⟨p, rfl, rfl⟩, ⟨g₀', rfl, rfl⟩, _, _, _, _, rfl, rfl, rfl, rfl,
      ?_⟩
    rw [one_smul] at h
    refine (congrArg (fun t => (strandPoint g' true fun x y => m x y) ≫ t ▷ ((X 3).X ⊗ D.T))
      (e n p)).trans ?_
    rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, strandPoint_whiskerRight_below, h]
    rfl

end Pillow

end FurtherTheorems.GeneralisedOrbifolds

end
