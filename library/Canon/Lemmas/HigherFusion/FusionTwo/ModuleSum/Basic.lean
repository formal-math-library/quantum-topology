import Canon.HigherFusion.FusionTwo.LinearModule
import Canon.Lemmas.Bicategory.DirectSum.Whiskering
import Canon.Lemmas.Bicategory.GradedAdditive
import Canon.Lemmas.HigherFusion.FusionTwo.ModuleSum.Data
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# The direct sum of two module 2-categories

A monoidal 2-category acts componentwise on the product of two module 2-categories. When both are
locally additive with zero objects and the actions preserve these, the product splits into the
two.

* `HigherFusion.sumAction A B`: the componentwise action.
* `HigherFusion.isLocallyAdditive_prod`: a product of locally additive bicategories is one.
* `HigherFusion.isSplitting_sumAction`: the componentwise action splits into the two factors.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]

open SumAction

set_option backward.isDefEq.respectTransparency false in
/-- The componentwise action of a monoidal 2-category on the product of two module 2-categories. -/
noncomputable def sumAction (A : ModuleTwoCategory MC M) (B : ModuleTwoCategory MC N) :
    ModuleTwoCategory MC (M × N) where
  toActionData := data A B
  pentagonator a b c m := Iso.prod (A.pentagonator a b c m.1) (B.pentagonator a b c m.2)
  pentagonator_naturality f g h x := Prod.ext (A.pentagonator_naturality f g h x.1)
    (B.pentagonator_naturality f g h x.2)
  lambda c m := Iso.prod (A.lambda c m.1) (B.lambda c m.2)
  lambda_naturality f x := Prod.ext (A.lambda_naturality f x.1) (B.lambda_naturality f x.2)
  mu c m := Iso.prod (A.mu c m.1) (B.mu c m.2)
  mu_naturality f x := Prod.ext (A.mu_naturality f x.1) (B.mu_naturality f x.2)
  associahedron a b c d m := Prod.ext (A.associahedron a b c d m.1) (B.associahedron a b c d m.2)
  unitPrism₂ a c m := Prod.ext (A.unitPrism₂ a c m.1) (B.unitPrism₂ a c m.2)
  unitPrism₃ a b m := Prod.ext (A.unitPrism₃ a b m.1) (B.unitPrism₃ a b m.2)

/-- The action on a pair of objects. -/
theorem sumAction_actObj (A : ModuleTwoCategory MC M) (B : ModuleTwoCategory MC N) (c : C)
    (x : M × N) : (sumAction A B).actObj c x = (A.actObj c x.1, B.actObj c x.2) := rfl

variable [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : N, Preadditive (a ⟶ b)]

attribute [local instance] prodHomPreadditive

/-- A pair of zero 1-morphisms is zero. -/
theorem isZero_prod {x y : M × N} {f : x ⟶ y} (h₁ : IsZero f.1) (h₂ : IsZero f.2) : IsZero f :=
  (IsZero.iff_id_eq_zero f).2 (Prod.ext ((IsZero.iff_id_eq_zero f.1).1 h₁)
    ((IsZero.iff_id_eq_zero f.2).1 h₂))

/-- The product of two locally additive bicategories is locally additive. -/
theorem isLocallyAdditive_prod [IsLocallyAdditive M] [IsLocallyAdditive N] :
    IsLocallyAdditive (M × N) where
  homBiproducts a b := by
    have : HasBinaryBiproducts (a.1 ⟶ b.1) := hasBinaryBiproducts_of_finite_biproducts _
    have : HasBinaryBiproducts (a.2 ⟶ b.2) := hasBinaryBiproducts_of_finite_biproducts _
    have : HasBinaryBiproducts (a ⟶ b) := ⟨fun f g => ⟨⟨{
      bicone := {
        pt := (f.1 ⊞ g.1) ×ₘ (f.2 ⊞ g.2)
        fst := biprod.fst ×ₘ biprod.fst
        snd := biprod.snd ×ₘ biprod.snd
        inl := biprod.inl ×ₘ biprod.inl
        inr := biprod.inr ×ₘ biprod.inr
        inl_fst := Prod.ext biprod.inl_fst biprod.inl_fst
        inl_snd := Prod.ext biprod.inl_snd biprod.inl_snd
        inr_fst := Prod.ext biprod.inr_fst biprod.inr_fst
        inr_snd := Prod.ext biprod.inr_snd biprod.inr_snd }
      isBilimit := isBinaryBilimitOfTotal _ (Prod.ext biprod.total biprod.total) }⟩⟩⟩
    obtain ⟨z, hz⟩ := Limits.HasZeroObject.zero (C := a.1 ⟶ b.1)
    obtain ⟨z', hz'⟩ := Limits.HasZeroObject.zero (C := a.2 ⟶ b.2)
    have : HasTerminal (a ⟶ b) :=
      (isZero_prod (f := (z ×ₘ z' : a ⟶ b)) hz hz').isTerminal.hasTerminal
    have := hasFiniteProducts_of_has_binary_and_terminal (C := a ⟶ b)
    exact HasFiniteBiproducts.of_hasFiniteProducts
  whiskerLeft_add f _ _ η θ := Prod.ext (IsLocallyAdditive.whiskerLeft_add f.1 η.1 θ.1)
    (IsLocallyAdditive.whiskerLeft_add f.2 η.2 θ.2)
  add_whiskerRight η θ h := Prod.ext (IsLocallyAdditive.add_whiskerRight η.1 θ.1 h.1)
    (IsLocallyAdditive.add_whiskerRight η.2 θ.2 h.2)

section Split

variable [IsLocallyAdditive M] [IsLocallyAdditive N]

/-- Between an object and a zero object every 1-morphism is zero. -/
theorem isZero_of_isZero_id_target {x y : M} (f : x ⟶ y) (hy : IsZero (𝟙 y)) : IsZero f :=
  (isZero_comp_right_of_add (@IsLocallyAdditive.whiskerLeft_add M _ _ _) f hy).of_iso (ρ_ f).symm

/-- Between a zero object and an object every 1-morphism is zero. -/
theorem isZero_of_isZero_id_source {x y : M} (f : x ⟶ y) (hx : IsZero (𝟙 x)) : IsZero f :=
  (isZero_comp_left_of_add (@IsLocallyAdditive.add_whiskerRight M _ _ _) hx f).of_iso (λ_ f).symm

/-- A pair of objects is the direct sum of the two pairs with one object replaced by a zero
object. -/
theorem nonempty_directSum_pair (x : M × N) {z : M} {z' : N} (hz : IsZero (𝟙 z))
    (hz' : IsZero (𝟙 z')) :
    ∃ S : BinaryDirectSum (x.1, z') (z, x.2), S.pt = x := by
  obtain ⟨i, -⟩ := Limits.HasZeroObject.zero (C := z' ⟶ x.2)
  obtain ⟨p, -⟩ := Limits.HasZeroObject.zero (C := x.2 ⟶ z')
  obtain ⟨j, -⟩ := Limits.HasZeroObject.zero (C := z ⟶ x.1)
  obtain ⟨q, -⟩ := Limits.HasZeroObject.zero (C := x.1 ⟶ z)
  have h₁ : IsZero (p ≫ i) := isZero_comp_left_of_add
    (@IsLocallyAdditive.add_whiskerRight N _ _ _) (isZero_of_isZero_id_target p hz') i
  have h₂ : IsZero (q ≫ j) := isZero_comp_left_of_add
    (@IsLocallyAdditive.add_whiskerRight M _ _ _) (isZero_of_isZero_id_target q hz) j
  refine ⟨{
    pt := x
    ι₁ := 𝟙 x.1 ×ₘ i
    ι₂ := j ×ₘ 𝟙 x.2
    π₁ := 𝟙 x.1 ×ₘ p
    π₂ := q ×ₘ 𝟙 x.2
    ιπ₁ := Iso.prod (λ_ (𝟙 x.1)) ((isZero_of_isZero_id_target _ hz').iso hz')
    ιπ₂ := Iso.prod ((isZero_of_isZero_id_target _ hz).iso hz) (λ_ (𝟙 x.2))
    isZero_ι₁_π₂ := isZero_prod (isZero_of_isZero_id_target _ hz)
      (isZero_of_isZero_id_source _ hz')
    isZero_ι₂_π₁ := isZero_prod (isZero_of_isZero_id_source _ hz)
      (isZero_of_isZero_id_target _ hz')
    bicone := {
      pt := 𝟙 x.1 ×ₘ 𝟙 x.2
      fst := (λ_ (𝟙 x.1)).inv ×ₘ 0
      snd := 0 ×ₘ (λ_ (𝟙 x.2)).inv
      inl := (λ_ (𝟙 x.1)).hom ×ₘ 0
      inr := 0 ×ₘ (λ_ (𝟙 x.2)).hom
      inl_fst := Prod.ext (λ_ (𝟙 x.1)).hom_inv_id (h₁.eq_of_src _ _)
      inl_snd := Prod.ext (h₂.eq_of_tgt _ _) (h₁.eq_of_src _ _)
      inr_fst := Prod.ext (h₂.eq_of_src _ _) (h₁.eq_of_tgt _ _)
      inr_snd := Prod.ext (h₂.eq_of_src _ _) (λ_ (𝟙 x.2)).hom_inv_id }
    isBilimit := isBinaryBilimitOfTotal _ (Prod.ext
      (by
        change (λ_ (𝟙 x.1)).inv ≫ (λ_ (𝟙 x.1)).hom + 0 ≫ 0 = 𝟙 (𝟙 x.1)
        simp)
      (by
        change 0 ≫ 0 + (λ_ (𝟙 x.2)).inv ≫ (λ_ (𝟙 x.2)).hom = 𝟙 (𝟙 x.2)
        simp))
    biconeIso := Iso.refl _ }, rfl⟩

variable {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N}

/-- The componentwise action splits into the objects with a zero object as second component and
those with a zero object as first component. -/
theorem isSplitting_sumAction (hA : ∀ c m, IsZero (𝟙 m) → IsZero (𝟙 (A.actObj c m)))
    (hB : ∀ c n, IsZero (𝟙 n) → IsZero (𝟙 (B.actObj c n))) (hM : ∃ z : M, IsZero (𝟙 z))
    (hN : ∃ z : N, IsZero (𝟙 z)) :
    (sumAction A B).IsSplitting (fun x => IsZero (𝟙 x.2)) fun x => IsZero (𝟙 x.1) where
  act_left c {x} hx := hB c x.2 hx
  act_right c {x} hx := hA c x.1 hx
  isZero_of_left f hx hy := isZero_prod (isZero_of_isZero_id_target _ hy)
    (isZero_of_isZero_id_source _ hx)
  isZero_of_right f hx hy := isZero_prod (isZero_of_isZero_id_source _ hx)
    (isZero_of_isZero_id_target _ hy)
  exists_directSum x := by
    obtain ⟨z, hz⟩ := hM
    obtain ⟨z', hz'⟩ := hN
    obtain ⟨S, hS⟩ := nonempty_directSum_pair x hz hz'
    exact ⟨_, _, S, hz', hz, ⟨by rw [hS]; exact .id x⟩⟩

end Split

omit [∀ a b : N, Preadditive (a ⟶ b)] in
/-- A linear action preserves zero objects. -/
theorem isZero_actObj (k : Type*) [Field k] [∀ a b : C, Preadditive (a ⟶ b)]
    [∀ a b : C, Linear k (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
    [A.IsLinear k] (c : C) {m : M} (hm : IsZero (𝟙 m)) : IsZero (𝟙 (A.actObj c m)) := by
  have h := ModuleTwoCategory.IsLinear.map₂_add_smul_right (k := k) (A := A) (𝟙 (𝟙 c))
    (0 : 𝟙 m ⟶ 𝟙 m) 0 1
  rw [one_smul, one_smul, add_zero, left_eq_add] at h
  refine IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 ?_) (A.actIdIso c m).symm
  rw [← h, ← (IsZero.iff_id_eq_zero _).1 hm]
  exact (A.act.map₂_id _).symm

end HigherFusion
