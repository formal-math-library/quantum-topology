/-
Walls between two regions and the twists of their algebras.
-/
import Canon.DefectTQFT.RTDefect.Labels
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.GradedPairs
import Canon.Lemmas.DefectTQFT.RTDefect.UnitLabel
import Canon.Lemmas.FurtherTheory.RTDefect.PairAlgebra
import Canon.Lemmas.TensorCat.DeligneProductPremodular

/-!
# Walls between two regions

An algebra of either of two regions, paired with the unit of the other, labels a wall between
them: folding reverses the second region.

* `FurtherTheory.RTDefect.surfaceLeft`, `FurtherTheory.RTDefect.surfaceRight`
-/

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat DefectTQFT DefectTQFT.RTDefect
open scoped CategoryTheory.Obj

noncomputable section

universe v

namespace FurtherTheory.RTDefect

attribute [local instance] FrobeniusObj.instTensorUnit Functor.obj.instComonObj FrobeniusObj.map

/-- A symmetric pairing of a ribbon category is symmetric for the inverse braiding and the inverse
twist. -/
theorem pairing_symm_reverse {B : Type (v + 1)} [Category.{v} B] [MonoidalCategory B]
    [BraidedCategory B] [RightRigidCategory B] {θ : 𝟭 B ≅ 𝟭 B} (hθ : IsRibbon θ) {A : B}
    (f : A ⊗ A ⟶ 𝟙_ B) (h : (β_ A A).hom ≫ θ.hom.app A ▷ A ≫ f = f) :
    (β_ A A).inv ≫ θ.inv.app A ▷ A ≫ f = f := by
  have h1 : θ.hom.app A ▷ A ≫ (β_ A A).hom ≫ f = f := by
    dsimp only [Functor.id_obj] at h ⊢
    rw [BraidedCategory.braiding_naturality_left_assoc]
    exact (congrArg ((β_ A A).hom ≫ ·) (whiskerRight_pairing_of_isRibbon hθ f).symm).trans h
  rw [Iso.inv_comp_eq]
  refine (cancel_epi (θ.hom.app A ▷ A)).1 ?_
  rw [← comp_whiskerRight_assoc, Iso.hom_inv_id_app]
  simpa using h1.symm

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] [∀ i, RightRigidCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (P : ∀ i j, FoldedProduct k (θ i) (θ j))

/-- The braiding of pairs whose second members carry the reversed one. -/
@[instance_reducible]
def pairsBraided (i j : ι) : BraidedCategory (C i × RevBraided (C j)) where
  braiding p q := (β_ p.1 q.1).prod (β_ p.2 q.2)
  braiding_naturality_right p _ _ f :=
    Prod.ext (BraidedCategory.braiding_naturality_right p.1 f.1)
      (BraidedCategory.braiding_naturality_right p.2 f.2)
  braiding_naturality_left f r :=
    Prod.ext (BraidedCategory.braiding_naturality_left f.1 r.1)
      (BraidedCategory.braiding_naturality_left f.2 r.2)
  hexagon_forward p q r :=
    Prod.ext (BraidedCategory.hexagon_forward p.1 q.1 r.1)
      (BraidedCategory.hexagon_forward p.2 q.2 r.2)
  hexagon_reverse p q r :=
    Prod.ext (BraidedCategory.hexagon_reverse p.1 q.1 r.1)
      (BraidedCategory.hexagon_reverse p.2 q.2 r.2)

/-- A Δ-separable symmetric algebra of each of two regions label a surface between them together: in
the second the pairing is symmetric for the reversed braiding and the inverse twist. -/
def surfacePair {i j : ι} (hi : IsRibbon (θ i)) (hj : IsRibbon (θ j)) (A : C i) (B : C j)
    [FrobeniusObj A] [FrobeniusObj B]
    (hA : letI := twistPivotal (θ i) hi.1; IsDeltaSeparableSymmetric A)
    (hB : letI := twistPivotal (θ j) hj.1; IsDeltaSeparableSymmetric B) : SurfaceLabel (P i j) :=
  have hA' := (isDeltaSeparableSymmetric_iff hi A).1 hA
  have hB' := (isDeltaSeparableSymmetric_iff hj B).1 hB
  let _ := pairsBraided (C := C) i j
  let F : C i × RevBraided (C j) ⥤ (P i j).carrier := (P i j).pairing
  let _ : F.Monoidal := (P i j).pairingMonoidal
  let _ : F.Braided :=
    { toMonoidal := (P i j).pairingMonoidal
      braided := fun p q => (P i j).isProdBraided p.1 q.1 p.2 q.2 }
  let a : C i × RevBraided (C j) := (A, B)
  let _ : FrobeniusObj (C := RevBraided (C j)) B := ‹FrobeniusObj B›
  let _ : FrobeniusObj a := prodFrobenius A (B : RevBraided (C j))
  let τ : 𝟭 (C i × RevBraided (C j)) ≅ 𝟭 (C i × RevBraided (C j)) :=
    NatIso.ofComponents (fun p => ((θ i).app p.1).prod ((RevBraided.twist (θ j)).app p.2))
      fun f => Prod.ext ((θ i).hom.naturality f.1) ((RevBraided.twist (θ j)).hom.naturality f.2)
  have hP : IsRibbon (P i j).twist := isRibbon_of_isDeligneProduct (T := F) hi
    (RevBraided.isRibbon_twist_iff.2 hj) (P i j).isDeligneProduct (P i j).isProdBraided
      (P i j).isProdTwist
  { obj := F.obj a
    frobenius := FrobeniusObj.map F a
    isDeltaSeparableSymmetric := isDeltaSeparableSymmetric_image F τ hP a ((P i j).isProdTwist A B)
      (Prod.ext hA'.1 hB'.1) (Prod.ext hA'.2 (pairing_symm_reverse hj _ hB'.2)) }

/-- An algebra of the first region labels a surface to any second region. -/
abbrev surfaceLeft {i j : ι} (hi : IsRibbon (θ i)) (hj : IsRibbon (θ j)) (A : C i) [FrobeniusObj A]
    (hA : letI := twistPivotal (θ i) hi.1; IsDeltaSeparableSymmetric A) : SurfaceLabel (P i j) :=
  surfacePair P hi hj A (𝟙_ (C j)) hA (isDeltaSeparableSymmetric_tensorUnit hj.1)

/-- As an algebra it is `A ⊠ 1`. -/
theorem mon_surfaceLeft {i j : ι} (hi : IsRibbon (θ i)) (hj : IsRibbon (θ j)) (A : C i)
    [FrobeniusObj A] (hA : letI := twistPivotal (θ i) hi.1; IsDeltaSeparableSymmetric A) :
    (⟨(surfaceLeft P hi hj A hA).obj⟩ : Mon (P i j).carrier) =
      (P i j).pairing.mapMon.obj (pairOne ⟨A⟩) :=
  rfl

/-- An algebra of the second region labels one too. -/
abbrev surfaceRight {i j : ι} (hi : IsRibbon (θ i)) (hj : IsRibbon (θ j)) (B : C j)
    [FrobeniusObj B] (hB : letI := twistPivotal (θ j) hj.1; IsDeltaSeparableSymmetric B) :
    SurfaceLabel (P i j) :=
  surfacePair P hi hj (𝟙_ (C i)) B (isDeltaSeparableSymmetric_tensorUnit hi.1) hB

omit [∀ i, RightRigidCategory (C i)] in
/-- A quadratic relation for the components of the inverse twist of the second region holds in the
whole product when the first twist is trivial. -/
theorem twist_quadratic_of_right (i j : ι) (hi : ∀ X, (θ i).hom.app X = 𝟙 X) (a : k)
    (hj : ∀ Y : C j, (((θ j).app Y).inv - 𝟙 _) ≫ (((θ j).app Y).inv - a • 𝟙 _) = 0)
    (Z : (P i j).carrier) :
    ((P i j).twist.hom.app Z - 𝟙 _) ≫ ((P i j).twist.hom.app Z - a • 𝟙 _) = 0 := by
  have hd := (P i j).isDeligneProduct
  let φ : ∀ W : (P i j).carrier, W ⟶ W := fun W =>
    ((P i j).twist.hom.app W - 𝟙 _) ≫ ((P i j).twist.hom.app W - a • 𝟙 _)
  have nat : ∀ {U W : (P i j).carrier} (f : U ⟶ W), f ≫ φ W = φ U ≫ f := fun {U W} f => by
    have hn : f ≫ (P i j).twist.hom.app W = (P i j).twist.hom.app U ≫ f :=
      (P i j).twist.hom.naturality f
    have h1 : f ≫ ((P i j).twist.hom.app W - 𝟙 _) = ((P i j).twist.hom.app U - 𝟙 _) ≫ f := by
      rw [Preadditive.comp_sub, Preadditive.sub_comp, hn]
      dsimp only [Functor.id_obj]
      rw [Category.id_comp, Category.comp_id]
    have h2 : f ≫ ((P i j).twist.hom.app W - a • 𝟙 _) =
        ((P i j).twist.hom.app U - a • 𝟙 _) ≫ f := by
      rw [Preadditive.comp_sub, Preadditive.sub_comp, hn, Linear.comp_smul, Linear.smul_comp]
      dsimp only [Functor.id_obj]
      rw [Category.id_comp, Category.comp_id]
    simp only [φ]
    rw [← Category.assoc, h1, Category.assoc, h2, Category.assoc]
  have pairs : ∀ (X : C i) (Y : C j), φ ((P i j).pairing.obj (X, Y)) = 0 := fun X Y => by
    obtain ⟨e, he⟩ := hd.exists_homEquiv X X Y Y
    have hs : ∀ b : k, e (𝟙 X ⊗ₜ[k] (((θ j).app Y).inv - b • 𝟙 _)) =
        (P i j).twist.hom.app ((P i j).pairing.obj (X, Y)) - b • 𝟙 _ := fun b => by
      rw [TensorProduct.tmul_sub, map_sub, TensorProduct.tmul_smul, map_smul, he, he,
        (P i j).isProdTwist X Y, hi]
      simp only [← CategoryTheory.Functor.map_id]
      rfl
    have h1 := hs 1
    rw [one_smul, one_smul] at h1
    simp only [φ]
    rw [← h1, ← hs a, he, he, ← Functor.map_comp]
    rw [show Prod.mkHom (𝟙 X) (((θ j).app Y).inv - 𝟙 _) ≫
      Prod.mkHom (𝟙 X) (((θ j).app Y).inv - a • 𝟙 _) = Prod.mkHom (𝟙 X) 0 from
        Prod.ext (Category.comp_id _) (hj Y), ← he, TensorProduct.tmul_zero, map_zero]
  obtain ⟨n, X, Y, b, ⟨hb⟩, ⟨e⟩⟩ := hd.exists_biproduct Z
  have hpt : φ b.pt = 0 := hb.isColimit.hom_ext fun c => by
    refine Eq.trans ?_ Limits.comp_zero.symm
    refine (nat _).trans ?_
    rw [show φ (Discrete.functor (fun a => (P i j).pairing.obj (X a, Y a)) |>.obj c) = 0 from
      pairs _ _, Limits.zero_comp]
    rfl
  have h := nat e.hom
  rw [hpt, Limits.zero_comp] at h
  exact (cancel_epi e.hom).1 (h.trans Limits.comp_zero.symm)

end FurtherTheory.RTDefect

end
