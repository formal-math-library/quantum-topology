/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicGeometry/Group/Abelian.lean
  Copyright (c) 2026 Andrew Yang. Authors: Andrew Yang, Christian Merten
-/
import Mathlib.AlgebraicGeometry.Group.Abelian

/-!
# The rigidity lemma

A morphism from a product with a proper factor is constant on all the fibres of that factor if it is
so on one. So a morphism from a proper group scheme to a group scheme is a homomorphism if it
preserves the identity, and a morphism from a product to a group scheme is a product of morphisms of
the factors.

## Main results

* `FurtherNotions.AbelianVariety.eq_lift_comp`: the rigidity lemma over a field.
* `FurtherNotions.AbelianVariety.existsUnique_eq_mul`: morphisms from a product to a group scheme.
* `FurtherNotions.AbelianVariety.isMonHom_of_one_comp`: morphisms of group schemes.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

namespace FurtherNotions.AbelianVariety

variable {K : Type u} [Field K]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The fibre of a product over a rational point of a factor is the image of the other factor. -/
theorem range_lift {X Y : Over (Spec (.of K))} (y : 𝟙_ _ ⟶ Y) :
    Set.range (lift (𝟙 X) (toUnit X ≫ y)).left =
      (snd X Y).left ⁻¹' {y.left (IsLocalRing.closedPoint K)} := by
  have h₁ : lift (𝟙 X) (toUnit X ≫ y) = (ρ_ X).inv ≫ (𝟙 X ⊗ₘ y) := by ext <;> simp
  have h₂ : Set.range y.left = {y.left (IsLocalRing.closedPoint K)} := by
    have : Nonempty (𝟙_ (Over (Spec (.of K)))).left := ⟨IsLocalRing.closedPoint K⟩
    exact Set.range_eq_singleton fun t =>
      congrArg y.left (Subsingleton.elim (α := Spec (.of K)) _ _)
  rw [← h₂, h₁, Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.2 (ρ_ X).inv.left.surjective, Set.image_univ, Over.tensorHom_left]
  simp [Scheme.Pullback.range_map]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The *rigidity lemma* over an algebraically closed field: a morphism on a product with a proper
factor, constant on one fibre of that factor, is constant on all of them. -/
theorem eq_lift_comp_of_isAlgClosed [IsAlgClosed K] {X Y Z : Over (Spec (.of K))} [IsProper X.hom]
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom]
    [IsIntegral (X ⊗ Y).left] (f : X ⊗ Y ⟶ Z) (x : 𝟙_ _ ⟶ X) (y : 𝟙_ _ ⟶ Y) (z : 𝟙_ _ ⟶ Z)
    (h : lift (𝟙 X) (toUnit X ≫ y) ≫ f = toUnit X ≫ z) :
    f = lift (toUnit _ ≫ x) (snd X Y) ≫ f := by
  let S := Spec (.of K)
  let point : S := IsLocalRing.closedPoint K
  have hpoint : IsClosed {point} := isClosed_discrete _
  have : Nonempty X.left := ⟨x.left point⟩
  have : Surjective X.hom := ⟨Function.surjective_to_subsingleton (α := X.left) (β := Spec _) _⟩
  have : LocallyOfFiniteType (X ⊗ Y).hom := by dsimp; infer_instance
  have : JacobsonSpace (X ⊗ Y).left := LocallyOfFiniteType.jacobsonSpace (Y := Spec _) (X ⊗ Y).hom
  have : IsProper (snd X Y).left := by dsimp; infer_instance
  have : Surjective (snd X Y).left := by dsimp; infer_instance
  have : IsSeparated (snd Z Y).left := by dsimp; infer_instance
  have : LocallyOfFiniteType (snd Z Y).left := by dsimp; infer_instance
  let γ : X ⊗ Y ⟶ Z ⊗ Y := lift f (snd _ _)
  have hγ : γ.left ≫ (snd Z Y).left = (snd X Y).left := by
    rw [← Over.comp_left, lift_snd]
  have : IsProper (γ.left ≫ (snd Z Y).left) := by rw [hγ]; infer_instance
  have : IsProper γ.left := .of_comp _ (snd Z Y).left
  have H : γ.left '' ((snd X Y).left ⁻¹' {y.left point}) ⊆ {(lift z y).left point} := by
    rw [← range_lift, ← Set.range_comp]
    rintro _ ⟨t, rfl⟩
    have e : lift (𝟙 X) (toUnit X ≫ y) ≫ γ = toUnit X ≫ lift z y := by
      ext1 <;> simp [γ, h]
    exact congr(($e).left t).trans (congrArg (lift z y).left (Subsingleton.elim (α := S) _ _))
  obtain ⟨U, hyU, H⟩ := exists_finite_imageι_comp_morphismRestrict_of_finite_image_preimage
    γ.left (snd Z Y).left (y.left point) (by
      rw [hγ]
      exact (Set.finite_singleton _).subset H)
  have H (t : U) : ((snd Z Y).left ⁻¹' {t.1} ∩ Set.range γ.left).Finite := by
    refine ((((γ.left.imageι ≫ (snd Z Y).left) ∣_ U).finite_preimage_singleton t).image
      (Scheme.Opens.ι _ ≫ γ.left.imageι)).subset ?_
    have : U.ι ⁻¹' {t.1} = {t} := by ext; simp
    rw [← this, ← Set.preimage_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base,
      morphismRestrict_ι, ← Category.assoc, Scheme.Hom.comp_base (_ ≫ _) (snd Z Y).left,
      TopCat.coe_comp, Set.preimage_comp, Set.image_preimage_eq_inter_range]
    simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι]
    dsimp
    rw [Set.image_preimage_eq_inter_range, Scheme.IdealSheafData.range_subschemeι,
      Scheme.Hom.support_ker, ← Set.inter_assoc, ← Set.preimage_inter,
      Set.singleton_inter_of_mem t.2, IsClosed.closure_eq
      (by exact γ.left.isClosedMap.isClosed_range)]
  have : LocallyOfFiniteType (f.left ≫ Z.hom) := by rw [Over.w]; infer_instance
  ext1
  refine ext_of_apply_eq Z.hom _ ((snd X Y).left ⁻¹ᵁ U).isOpen.isLocallyClosed
    (((snd X Y).left ⁻¹ᵁ U).isOpen.dense ?_) ?_ ?_
  · exact .preimage ⟨_, hyU⟩ (snd X Y).left.surjective
  · intro p hpU hp
    have ht : IsClosed {(snd X Y).left p} := by simpa using (snd X Y).left.isClosedMap _ hp
    let t : 𝟙_ _ ⟶ Y := Over.homMk (pointOfClosedPoint Y.hom _ ht) (by simp)
    have ht' : t.left point = (snd X Y).left p := pointOfClosedPoint_apply _ _ _ _
    let q : (X ⊗ Y).left := (lift (toUnit _ ≫ x) (snd X Y)).left p
    have hq : (snd X Y).left q = (snd X Y).left p :=
      congr(($(lift_snd (toUnit _ ≫ x) (snd X Y))).left p)
    have : γ.left p = γ.left q := by
      refine subsingleton_image_closure_of_finite_of_isPreirreducible
        (ht.preimage (snd X Y).left.continuous).isLocallyClosed ?_ γ.left.continuous
        γ.left.isClosedMap ((H ⟨_, hpU⟩).subset (Set.image_subset_iff.mpr fun r hr ↦ ?_))
        ⟨p, subset_closure rfl, rfl⟩ ⟨q, subset_closure hq, rfl⟩
      · have : Nonempty Y.left := ⟨t.left point⟩
        have : Surjective Y.hom :=
          ⟨Function.surjective_to_subsingleton (α := Y.left) (β := Spec _) _⟩
        have : Surjective (fst X Y).left := by dsimp; infer_instance
        have := (IrreducibleSpace.isIrreducible_univ (X ⊗ Y).left).image
          (fst X Y ≫ lift (𝟙 X) (toUnit X ≫ t)).left
          (fst X Y ≫ lift (𝟙 X) (toUnit X ≫ t)).left.continuous.continuousOn
        rw [Set.image_univ, Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
          Set.range_eq_univ.2 (fst X Y).left.surjective, Set.image_univ, range_lift, ht'] at this
        exact this.isPreirreducible
      · exact ⟨congr($hγ r).trans hr, r, rfl⟩
    have e := congr((fst Z Y).left $this)
    have hf : γ.left ≫ (fst Z Y).left = f.left := by rw [← Over.comp_left, lift_fst]
    exact congr($hf p).symm.trans (e.trans congr($hf q))
  · rw [Over.w, Over.w]

open Functor.LaxMonoidal in
set_option backward.defeqAttrib.useBackward true in
/-- The *rigidity lemma*: a morphism on a product with a proper factor, constant on one fibre of
that factor, is constant on all of them. -/
theorem eq_lift_comp {X Y Z : Over (Spec (.of K))} [IsProper X.hom] [GeometricallyIntegral X.hom]
    [GeometricallyIntegral Y.hom] [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom]
    [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom] (f : X ⊗ Y ⟶ Z) (x : 𝟙_ _ ⟶ X) (y : 𝟙_ _ ⟶ Y)
    (z : 𝟙_ _ ⟶ Z) (h : lift (𝟙 X) (toUnit X ≫ y) ≫ f = toUnit X ≫ z) :
    f = lift (toUnit _ ≫ x) (snd X Y) ≫ f := by
  let F := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
  have : IsProper (F.obj X).hom := by dsimp [F]; infer_instance
  have : IsSeparated (F.obj Y).hom := by dsimp [F]; infer_instance
  have : LocallyOfFiniteType (F.obj Y).hom := by dsimp [F]; infer_instance
  have : IsSeparated (F.obj Z).hom := by dsimp [F]; infer_instance
  have : LocallyOfFiniteType (F.obj Z).hom := by dsimp [F]; infer_instance
  have : IsIntegral (F.obj X ⊗ F.obj Y).left := by dsimp [F]; infer_instance
  have key := eq_lift_comp_of_isAlgClosed (μ F X Y ≫ F.map f) (ε F ≫ F.map x) (ε F ≫ F.map y)
    (ε F ≫ F.map z) (by
      have := congr(F.map $h)
      rw [F.map_comp, ← Functor.Monoidal.lift_μ, F.map_comp, F.map_comp, F.map_id,
        ← Functor.Monoidal.toUnit_ε] at this
      simpa using this)
  have e : μ F X Y ≫ F.map (toUnit (X ⊗ Y)) = toUnit _ ≫ ε F := by
    rw [← Functor.Monoidal.toUnit_ε, ← Category.assoc, toUnit_unique (μ F X Y ≫ toUnit _)]
  apply F.map_injective
  rw [← cancel_epi (μ F X Y), key, F.map_comp, ← Functor.Monoidal.lift_μ, F.map_comp]
  simp [comp_lift_assoc, reassoc_of% e]

section Group

open scoped MonObj

variable {A B V W : Over (Spec (.of K))} [GrpObj A] [GrpObj B]

section Product

variable [IsProper V.hom] [GeometricallyIntegral V.hom] [GeometricallyIntegral W.hom]
  [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [IsSeparated A.hom] [LocallyOfFiniteType A.hom]

/-- A morphism from a product to a group scheme is trivial if it is so on the two axes. -/
theorem eq_one_of_axes {h : V ⊗ W ⟶ A} {v : 𝟙_ _ ⟶ V} {w : 𝟙_ _ ⟶ W}
    (h₁ : lift (𝟙 V) (toUnit V ≫ w) ≫ h = 1) (h₂ : lift (toUnit W ≫ v) (𝟙 W) ≫ h = 1) : h = 1 := by
  rw [eq_lift_comp h v w η h₁]
  calc
    _ = snd V W ≫ lift (toUnit W ≫ v) (𝟙 W) ≫ h := by simp [comp_lift_assoc]
    _ = 1 := by rw [h₂, MonObj.comp_one]

/-- A morphism from a product to a group scheme, trivial at a point, is the product of a unique
pair of morphisms of the factors, trivial at that point. -/
theorem existsUnique_eq_mul (h : V ⊗ W ⟶ A) (v : 𝟙_ _ ⟶ V) (w : 𝟙_ _ ⟶ W) (hvw : lift v w ≫ h = 1) :
    ∃! p : (V ⟶ A) × (W ⟶ A), v ≫ p.1 = 1 ∧ w ≫ p.2 = 1 ∧
      h = (fst V W ≫ p.1) * (snd V W ≫ p.2) := by
  have hv : v ≫ lift (𝟙 V) (toUnit V ≫ w) ≫ h = 1 := by simpa [comp_lift_assoc] using hvw
  have hw : w ≫ lift (toUnit W ≫ v) (𝟙 W) ≫ h = 1 := by simpa [comp_lift_assoc] using hvw
  refine ⟨(lift (𝟙 V) (toUnit V ≫ w) ≫ h, lift (toUnit W ≫ v) (𝟙 W) ≫ h), ⟨hv, hw, ?_⟩, ?_⟩
  · refine div_eq_one.1 (eq_one_of_axes (v := v) (w := w) ?_ ?_)
    · rw [GrpObj.comp_div, MonObj.comp_mul, lift_fst_assoc, Category.id_comp, lift_snd_assoc,
        Category.assoc, hw, MonObj.comp_one, mul_one, div_self']
    · rw [GrpObj.comp_div, MonObj.comp_mul, lift_fst_assoc, Category.assoc, hv, MonObj.comp_one,
        lift_snd_assoc, Category.id_comp, one_mul, div_self']
  · rintro ⟨f, g⟩ ⟨hf, hg, rfl⟩
    rw [MonObj.comp_mul, MonObj.comp_mul, lift_fst_assoc, Category.id_comp, lift_snd_assoc,
      Category.assoc, hg, MonObj.comp_one, mul_one, lift_fst_assoc, Category.assoc, hf,
      MonObj.comp_one, lift_snd_assoc, Category.id_comp, one_mul]

end Product

section Hom

variable [IsProper A.hom] [GeometricallyIntegral A.hom] [IsSeparated B.hom]
  [LocallyOfFiniteType B.hom]

/-- A morphism from a proper group scheme to a group scheme is a homomorphism if it preserves the
identity. -/
theorem isMonHom_of_one_comp {f : A ⟶ B} (hf : η ≫ f = η) : IsMonHom f where
  one_hom := hf
  mul_hom := by
    have h₁ : lift (𝟙 A) (toUnit A ≫ η) ≫ μ = 𝟙 A := by
      rw [← Hom.one_def, ← Hom.mul_def, mul_one]
    have h₂ : lift (toUnit A ≫ η) (𝟙 A) ≫ μ = 𝟙 A := by
      rw [← Hom.one_def, ← Hom.mul_def, one_mul]
    have key : μ ≫ f = (fst A A ≫ f) * (snd A A ≫ f) := by
      refine div_eq_one.1 (eq_one_of_axes (v := η) (w := η) ?_ ?_)
      · rw [GrpObj.comp_div, MonObj.comp_mul, reassoc_of% h₁, lift_fst_assoc, Category.id_comp,
          lift_snd_assoc, Category.assoc, hf, ← Hom.one_def, mul_one, div_self']
      · rw [GrpObj.comp_div, MonObj.comp_mul, reassoc_of% h₂, lift_fst_assoc, Category.assoc, hf,
          ← Hom.one_def, lift_snd_assoc, Category.id_comp, one_mul, div_self']
    rw [key, Hom.mul_def]
    congr 1

/-- A morphism from a proper group scheme to a group scheme is a homomorphism, followed by a
translation. -/
theorem exists_isMonHom_eq_mul (f : A ⟶ B) :
    ∃ g : A ⟶ B, IsMonHom g ∧ f = g * (toUnit A ≫ η ≫ f) := by
  refine ⟨f / (toUnit A ≫ η ≫ f), isMonHom_of_one_comp ?_, (div_mul_cancel _ _).symm⟩
  have h : η ≫ toUnit A ≫ η ≫ f = η ≫ f := by
    rw [← Category.assoc, toUnit_unique (η ≫ toUnit A) (𝟙 _), Category.id_comp]
  rw [GrpObj.comp_div, h, div_self', MonObj.one_eq_one]

end Hom

end Group

end FurtherNotions.AbelianVariety
