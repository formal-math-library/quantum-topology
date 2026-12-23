/-
Transparent objects of the Drinfeld centre of a multifusion category.
-/
import Canon.Lemmas.Center.TrivialMugerCenter
import Canon.Lemmas.DrinfeldCenter.Dual
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.UnitSplit
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.Generation
import Canon.Lemmas.TensorCat.UnitComponentFamily

/-!
# Transparent objects of the Drinfeld centre of a multifusion category

The unit object of a multifusion category `C` need not be simple, so a transparent object of
the Drinfeld centre need not be a sum of copies of the unit of the centre.  A transparent
object that is not zero nevertheless has a non-zero morphism to the unit.

* `TensorCat.exists_family_through_unit`: exchanging with the summands of the unit object gives
  natural families `V ⊗ W ⟶ W ⊗ V`, whose unit component is the identity when the endomorphisms
  of the unit act on `V` in the same way from both sides.
* `TensorCat.exists_unit_factorization_of_mugerCenter`: so the identity of the object under a
  transparent `A` factors through the unit object, and on objects with balanced action the
  half-braiding of `A` is trivial against every morphism from `A` to the unit.
* `TensorCat.exists_hom_unit_ne_zero_of_mugerCenter`: a morphism to the unit supported on one
  component is carried to the components joined to it, and their sum is a morphism of the centre.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

noncomputable section

namespace TensorCat

open DrinfeldCenter (forget halfBraiding)

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

section Family

variable [IsAlgClosed k] [IsMultifusion k C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsAlgClosed k] in
include k in
/-- A simple object has a morphism to the unit object that either splits or, every such morphism
being zero, is zero. -/
theorem exists_unit_splitting (S : C) [Simple S] :
    ∃ (q : S ⟶ 𝟙_ C) (p : 𝟙_ C ⟶ S), ∀ t : S ⟶ 𝟙_ C, t ≠ 0 → q ≫ p = 𝟙 S := by
  by_cases h : ∃ t : S ⟶ 𝟙_ C, t ≠ 0
  · obtain ⟨t, ht⟩ := h
    let := IsLocallyFinite.toAbelian k C
    have : Mono t := mono_of_nonzero_from_simple ht
    obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k t
    exact ⟨t, g, fun _ _ => (cancel_mono t).1 (by rw [Category.assoc, hg, Category.id_comp])⟩
  · exact ⟨0, 0, fun t ht => absurd ⟨t, ht⟩ h⟩

open CenterTransparent in
include k in
/-- A natural family `V ⊗ W ⟶ W ⊗ V` that passes through the unit object on every `W`; its unit
component is the identity if the endomorphisms of the unit object act on `V` in the same way
from both sides. The morphisms through which it passes at `W` do not depend on `V`. -/
theorem exists_family_through_unit :
    ∃ (N : C → ℕ) (q : ∀ W : C, Fin (N W) → (W ⟶ 𝟙_ C))
      (p : ∀ W : C, Fin (N W) → (𝟙_ C ⟶ W)), ∀ V : C, ∃ n : tensorLeft V ⟶ tensorRight V,
        (∀ W, n.app W = ∑ s, swapTerm V (q W s) (p W s)) ∧
          ((∀ e : 𝟙_ C ⟶ 𝟙_ C, unitLeftMul e V = unitRightMul e V) →
            unitComponent n = 𝟙 V) := by
  classical
  have hs := MoritaCentre.isSplitSemisimple_out_of_isMultifusion k C
  let := IsLocallyFinite.toAbelian k C
  choose q₀ p₀ h₀ using fun a : SimpleClass C => exists_unit_splitting k a.out
  let D : ∀ W : C, Decomposition (fun a : SimpleClass C => a.out) W := fun W => (hs.decomp W).some
  refine ⟨fun W => (D W).n, fun W s => (D W).π s ≫ q₀ ((D W).idx s),
    fun W s => p₀ ((D W).idx s) ≫ (D W).ι s, fun V => ?_⟩
  have hnat : ∀ {W W' : C} (f : W ⟶ W'),
      V ◁ f ≫ ∑ s, swapTerm V ((D W').π s ≫ q₀ ((D W').idx s))
          (p₀ ((D W').idx s) ≫ (D W').ι s) =
        (∑ s, swapTerm V ((D W).π s ≫ q₀ ((D W).idx s)) (p₀ ((D W).idx s) ≫ (D W).ι s)) ≫
          f ▷ V := by
    intro W W' f
    calc _ = ∑ t, swapTerm V (∑ s, (D W).π s ≫ (D W).ι s ≫ f ≫ (D W').π t ≫
            q₀ ((D W').idx t)) (p₀ ((D W').idx t) ≫ (D W').ι t) := by
          rw [Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [whiskerLeft_comp_swapTerm]
          congr 1
          refine (Category.id_comp _).symm.trans ?_
          rw [← (D W).total, Preadditive.sum_comp]
          simp only [Category.assoc]
      _ = ∑ s, swapTerm V ((D W).π s ≫ q₀ ((D W).idx s)) (∑ t, p₀ ((D W).idx s) ≫
            (D W).ι s ≫ f ≫ (D W').π t ≫ (D W').ι t) := by
          simp only [swapTerm_sum_left, swapTerm_sum_right]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
          by_cases hst : (D W).idx s = (D W').idx t
          · obtain ⟨c, hc⟩ := hs.scalar _
              (((D W).ι s ≫ f ≫ (D W').π t) ≫ eqToHom (congrArg (fun a => a.out) hst.symm))
            have hc' : (D W).ι s ≫ f ≫ (D W').π t =
                c • eqToHom (congrArg (fun a => a.out) hst) := by
              have h1 := congrArg (fun g => g ≫ eqToHom (congrArg (fun a => a.out) hst)) hc
              simpa [Linear.smul_comp] using h1
            have hcast : ∀ {a b : SimpleClass C} (hab : a = b),
                eqToHom (congrArg (fun a => a.out) hab) ≫ q₀ b = q₀ a ∧
                  p₀ a ≫ eqToHom (congrArg (fun a => a.out) hab) = p₀ b := by
              rintro a b rfl
              simp
            have hq : ((D W).ι s ≫ f ≫ (D W').π t) ≫ q₀ ((D W').idx t) =
                c • q₀ ((D W).idx s) := by
              rw [hc', Linear.smul_comp, (hcast hst).1]
            have hp : p₀ ((D W).idx s) ≫ ((D W).ι s ≫ f ≫ (D W').π t) =
                c • p₀ ((D W').idx t) := by
              rw [hc', Linear.comp_smul, (hcast hst).2]
            have h1 := congrArg (fun g => (D W).π s ≫ g) hq
            have h2 := congrArg (fun g => g ≫ (D W').ι t) hp
            simp only [Category.assoc] at h1 h2
            rw [h1, h2, Linear.comp_smul, Linear.smul_comp]
            simp [swapTerm, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight]
          · have h0 := hs.orth.eq_zero hst ((D W).ι s ≫ f ≫ (D W').π t)
            have h1 := congrArg (fun g => (D W).π s ≫ g ≫ q₀ ((D W').idx t)) h0
            have h2 := congrArg (fun g => p₀ ((D W).idx s) ≫ g ≫ (D W').ι t) h0
            simp only [Category.assoc, zero_comp, comp_zero] at h1 h2
            rw [h1, h2, swapTerm_zero_left, swapTerm_zero_right]
      _ = _ := by
          rw [Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [swapTerm_comp_whiskerRight]
          congr 1
          rw [← Category.comp_id ((p₀ _ ≫ (D W).ι s) ≫ f), ← (D W').total, Preadditive.comp_sum]
          simp only [Category.assoc]
  refine ⟨{ app := fun W => ∑ s, swapTerm V ((D W).π s ≫ q₀ ((D W).idx s))
              (p₀ ((D W).idx s) ≫ (D W).ι s)
            naturality := fun _ _ f => hnat f }, fun W => rfl, fun hV => ?_⟩
  let x : Fin (D (𝟙_ C)).n → (𝟙_ C ⟶ 𝟙_ C) :=
    fun s => (D (𝟙_ C)).π s ≫ q₀ ((D (𝟙_ C)).idx s)
  let y : Fin (D (𝟙_ C)).n → (𝟙_ C ⟶ 𝟙_ C) :=
    fun s => p₀ ((D (𝟙_ C)).idx s) ≫ (D (𝟙_ C)).ι s
  have hterm : ∀ s, (ρ_ V).inv ≫ swapTerm V (x s) (y s) ≫ (λ_ V).hom =
      unitRightMul (x s ≫ y s) V := by
    intro s
    rw [unitRightMul_comp, ← hV (y s)]
    simp only [swapTerm, unitRightMul, unitLeftMul, Category.assoc]
  have hxy : ∀ s, x s ≫ y s = (D (𝟙_ C)).π s ≫ (D (𝟙_ C)).ι s := by
    intro s
    have hι : (D (𝟙_ C)).ι s ≠ 0 := fun h =>
      id_nonzero ((D (𝟙_ C)).idx s).out (by rw [← (D (𝟙_ C)).ι_π s, h, zero_comp])
    simp only [x, y, Category.assoc]
    rw [reassoc_of% (h₀ _ _ hι)]
  change (ρ_ V).inv ≫ (∑ s, swapTerm V (x s) (y s)) ≫ (λ_ V).hom = 𝟙 V
  rw [Preadditive.sum_comp, Preadditive.comp_sum, Finset.sum_congr rfl fun s _ => hterm s,
    ← unitRightMul_sum, Finset.sum_congr rfl fun s _ => hxy s, (D (𝟙_ C)).total]
  simp [unitRightMul]

open CenterTransparent in
include k in
/-- The identity of the object under a transparent object `A` of the centre factors through the
unit object, and on an object with balanced action of the endomorphisms of the unit object the
half-braiding of `A` is trivial against every morphism to the unit object. -/
theorem exists_unit_factorization_of_mugerCenter {A : DrinfeldCenter C}
    (hA : mugerCenter (DrinfeldCenter C) A) :
    (∃ (n : ℕ) (q : Fin n → ((forget C).obj A ⟶ 𝟙_ C)) (p : Fin n → (𝟙_ C ⟶ (forget C).obj A)),
      ∑ s, q s ≫ p s = 𝟙 _) ∧
      ∀ V : C, (∀ e : 𝟙_ C ⟶ 𝟙_ C, unitLeftMul e V = unitRightMul e V) →
        ∀ g : (forget C).obj A ⟶ 𝟙_ C,
          g ▷ V ≫ (λ_ V).hom = (halfBraiding A V).hom ≫ V ◁ g ≫ (ρ_ V).hom := by
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  let _ : Fintype (SimpleClass C) :=
    @Fintype.ofFinite _ (SimpleClass.finite_of_isFiniteAbelian k C)
  have hs := MoritaCentre.isSplitSemisimple_out_of_isMultifusion k C
  let := IsLocallyFinite.toAbelian k C
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  have hfree := exists_isFreeHalfBraiding_of_conjCoend
    (C := C) fun V => ⟨CenterInduction.conjCoend (fun a : SimpleClass C => (a.out)ᘁ) V hs⟩
  obtain ⟨N, q, p, hfam⟩ := exists_family_through_unit k (C := C)
  have key : ∀ V : C, (∀ e : 𝟙_ C ⟶ 𝟙_ C, unitLeftMul e V = unitRightMul e V) →
      (halfBraiding A V).inv = ∑ s, swapTerm V (q _ s) (p ((forget C).obj A) s) := by
    intro V hV
    obtain ⟨n, hn, hn1⟩ := hfam V
    obtain ⟨F, u, hF⟩ := hfree V
    have h := app_eq_of_centralize hF (show Center C from A)
      (DrinfeldCenter.halfBraiding_comp_of_mugerCenter A hA F) n
    rw [hn1 hV, MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
    exact h.symm.trans (hn _)
  have h1 : ∑ s, q ((forget C).obj A) s ≫ p ((forget C).obj A) s = 𝟙 _ := by
    have h := key (𝟙_ C) fun e => by rw [unitLeftMul_tensorUnit, unitRightMul_tensorUnit]
    have hone : (halfBraiding A (𝟙_ C)).inv =
        (λ_ ((forget C).obj A)).hom ≫ (ρ_ ((forget C).obj A)).inv := by
      rw [← cancel_mono (halfBraiding A (𝟙_ C)).hom, Iso.inv_hom_id,
        show (halfBraiding A (𝟙_ C)).hom = (ρ_ _).hom ≫ (λ_ _).inv from
          CategoryTheory.HalfBraiding.β_tensorUnit_hom_eq (show Center C from A).2]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
    rw [hone] at h
    have hterm : ∀ (a : (forget C).obj A ⟶ 𝟙_ C) (b : 𝟙_ C ⟶ (forget C).obj A),
        swapTerm (𝟙_ C) a b = (λ_ _).hom ≫ (a ≫ b) ≫ (ρ_ _).inv := by
      intro a b
      rw [swapTerm, ← unitors_equal, unitors_inv_equal, leftUnitor_naturality_assoc,
        ← rightUnitor_inv_naturality]
      simp only [Category.assoc]
    rw [Finset.sum_congr rfl fun s _ => hterm _ _, ← Preadditive.comp_sum,
      ← Preadditive.sum_comp] at h
    exact ((cancel_mono _).1 (((cancel_epi _).1 h).symm.trans (Category.id_comp _).symm))
  refine ⟨⟨_, q _, p _, h1⟩, fun V hV g => ?_⟩
  rw [← cancel_epi (halfBraiding A V).inv, Iso.inv_hom_id_assoc, key V hV, Preadditive.sum_comp]
  have hterm : ∀ s, swapTerm V (q _ s) (p _ s) ≫ g ▷ V ≫ (λ_ V).hom =
      V ◁ ((q _ s ≫ p _ s) ≫ g) ≫ (ρ_ V).hom := by
    intro s
    have hb := hV (p _ s ≫ g)
    rw [unitLeftMul, unitRightMul, ← cancel_epi (ρ_ V).hom, Iso.hom_inv_id_assoc] at hb
    simp only [swapTerm, Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [← comp_whiskerRight_assoc, hb, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [Finset.sum_congr rfl fun s _ => hterm s, ← Preadditive.sum_comp, ← whiskerLeft_sum,
    ← Preadditive.sum_comp, h1, Category.id_comp]

end Family

section Carry

/-- The morphism `g` to the unit object on the left of `U` is carried by the half-braiding of `A`
to the morphism `h` on its right. -/
def Carries (A : DrinfeldCenter C) (g h : (forget C).obj A ⟶ 𝟙_ C) (U : C) : Prop :=
  g ▷ U ≫ (λ_ U).hom = (halfBraiding A U).hom ≫ U ◁ h ≫ (ρ_ U).hom

variable {A : DrinfeldCenter C} {g h m : (forget C).obj A ⟶ 𝟙_ C}

omit [Preadditive C] [MonoidalPreadditive C] in
private theorem left_tensor (g : (forget C).obj A ⟶ 𝟙_ C) (U V : C) :
    g ▷ (U ⊗ V) ≫ (λ_ (U ⊗ V)).hom = (α_ _ U V).inv ≫ (g ▷ U ≫ (λ_ U).hom) ▷ V := by
  monoidal

omit [Preadditive C] [MonoidalPreadditive C] in
private theorem right_tensor (m : (forget C).obj A ⟶ 𝟙_ C) (U V : C) :
    (halfBraiding A (U ⊗ V)).hom ≫ (U ⊗ V) ◁ m ≫ (ρ_ (U ⊗ V)).hom =
      (α_ _ U V).inv ≫ (halfBraiding A U).hom ▷ V ≫ (α_ U _ V).hom ≫
        U ◁ ((halfBraiding A V).hom ≫ V ◁ m ≫ (ρ_ V).hom) := by
  rw [DrinfeldCenter.halfBraiding_tensor]
  simp only [Category.assoc]
  congr 3
  monoidal

omit [Preadditive C] [MonoidalPreadditive C] in
private theorem middle_tensor (h : (forget C).obj A ⟶ 𝟙_ C) (U V : C) :
    (U ◁ h ≫ (ρ_ U).hom) ▷ V = (α_ U _ V).hom ≫ U ◁ (h ▷ V ≫ (λ_ V).hom) := by
  monoidal

/-- An agreement on the left factor of a product and one on the product give one on the right
factor, when that factor is seen faithfully. -/
theorem Carries.cancel_left {U V : C} (h₁ : Carries A g h U) (h₂ : Carries A g m (U ⊗ V))
    (hf : ∀ f : (forget C).obj A ⊗ V ⟶ V, U ◁ f = 0 → f = 0) : Carries A h m V := by
  unfold Carries at *
  rw [left_tensor, h₁, comp_whiskerRight, middle_tensor, right_tensor, cancel_epi,
    cancel_epi, cancel_epi] at h₂
  exact sub_eq_zero.1 (hf _ ((tensorLeft U).map_sub.trans (sub_eq_zero.2 h₂)))

/-- An agreement on the right factor of a product and one on the product give one on the left
factor, when that factor is seen faithfully. -/
theorem Carries.cancel_right {U V : C} (h₁ : Carries A h m V) (h₂ : Carries A g m (U ⊗ V))
    (hf : ∀ f : (forget C).obj A ⊗ U ⟶ U, f ▷ V = 0 → f = 0) : Carries A g h U := by
  unfold Carries at *
  rw [left_tensor, right_tensor, ← h₁, ← middle_tensor, ← comp_whiskerRight, cancel_epi] at h₂
  exact sub_eq_zero.1 (hf _ ((tensorRight V).map_sub.trans (sub_eq_zero.2 h₂)))

end Carry

section Components

variable [IsAlgClosed k] [IsMultifusion k C]

omit [MonoidalLinear k C] in
include k in
/-- Tensoring on the left with a non-zero object whose right component is `l` is faithful on
morphisms to objects whose left component is `l`. -/
theorem eq_zero_of_whiskerLeft_eq_zero_of_component (l : UnitComponent C) {W X Y : C}
    (hW : ¬ IsZero W)
    (hWl : unitRightMul l.idem W = 𝟙 W) (hY : unitLeftMul l.idem Y = 𝟙 Y) (f : X ⟶ Y)
    (hf : W ◁ f = 0) : f = 0 := by
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have hl : l.idem ≫ η_ (ᘁW : C) W = η_ (ᘁW : C) W := by
    rw [← coevaluation_unitRightMul, hWl, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  have h0 : η_ (ᘁW : C) W ≠ 0 := fun h => hW ((IsZero.iff_id_eq_zero W).2
    (eq_zero_of_coevaluation_whiskerLeft (ᘁW : C) W _ (by rw [h, zero_comp])))
  obtain ⟨r, hr⟩ := exists_comp_eq_idem k l _ hl h0
  have hzero : ((ᘁW : C) ⊗ W) ◁ f = 0 := by
    rw [tensor_whiskerLeft, hf, MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]
  calc f = f ≫ unitLeftMul l.idem Y := by rw [hY, Category.comp_id]
    _ = (λ_ X).inv ≫ η_ (ᘁW : C) W ▷ X ≫ (((ᘁW : C) ⊗ W) ◁ f) ≫ r ▷ Y ≫ (λ_ Y).hom := by
        rw [← hr, ← whisker_exchange_assoc, unitLeftMul, leftUnitor_inv_naturality_assoc,
          ← comp_whiskerRight_assoc]
    _ = 0 := by rw [hzero, zero_comp, comp_zero, comp_zero]

omit [MonoidalLinear k C] in
include k in
/-- Tensoring on the right with a non-zero object whose left component is `i` is faithful on
morphisms to objects whose right component is `i`. -/
theorem eq_zero_of_whiskerRight_eq_zero_of_component (i : UnitComponent C) {W X Y : C}
    (hW : ¬ IsZero W)
    (hWi : unitLeftMul i.idem W = 𝟙 W) (hY : unitRightMul i.idem Y = 𝟙 Y) (f : X ⟶ Y)
    (hf : f ▷ W = 0) : f = 0 := by
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have hi : i.idem ≫ η_ W (Wᘁ : C) = η_ W (Wᘁ : C) := by
    rw [← coevaluation_unitLeftMul, hWi, id_whiskerRight, Category.comp_id]
  have h0 : η_ W (Wᘁ : C) ≠ 0 := fun h => hW ((IsZero.iff_id_eq_zero W).2
    (eq_zero_of_coevaluation_whiskerRight W (Wᘁ : C) _ (by rw [h, zero_comp])))
  obtain ⟨r, hr⟩ := exists_comp_eq_idem k i _ hi h0
  have hzero : f ▷ (W ⊗ (Wᘁ : C)) = 0 := by
    rw [whiskerRight_tensor, hf, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]
  calc f = f ≫ unitRightMul i.idem Y := by rw [hY, Category.comp_id]
    _ = (ρ_ X).inv ≫ X ◁ η_ W (Wᘁ : C) ≫ (f ▷ (W ⊗ (Wᘁ : C))) ≫ Y ◁ r ≫ (ρ_ Y).hom := by
        rw [← hr, whisker_exchange_assoc, unitRightMul, rightUnitor_inv_naturality_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc]
    _ = 0 := by rw [hzero, zero_comp, comp_zero, comp_zero]

omit [Linear k C] [MonoidalLinear k C] [IsAlgClosed k] [IsMultifusion k C] in
/-- The right dual of a non-zero object between the components `i` and `l` lies between `l`
and `i` and is not zero. -/
theorem dual_component (i l : UnitComponent C) {W : C} [RigidCategory C] (hW : ¬ IsZero W)
    (hWi : unitLeftMul i.idem W = 𝟙 W) (hWl : unitRightMul l.idem W = 𝟙 W) :
    unitLeftMul l.idem (Wᘁ : C) = 𝟙 (Wᘁ : C) ∧ unitRightMul i.idem (Wᘁ : C) = 𝟙 (Wᘁ : C) ∧
      ¬ IsZero (Wᘁ : C) := by
  have hη : i.idem ≫ η_ W (Wᘁ : C) = η_ W (Wᘁ : C) := by
    rw [← coevaluation_unitLeftMul, hWi, id_whiskerRight, Category.comp_id]
  refine ⟨(sub_eq_zero.1 (eq_zero_of_coevaluation_whiskerLeft W (Wᘁ : C) _ ?_)).symm,
    (sub_eq_zero.1 (eq_zero_of_coevaluation_whiskerLeft W (Wᘁ : C) _ ?_)).symm, fun hz => ?_⟩
  · rw [show ∀ a b : (Wᘁ : C) ⟶ (Wᘁ : C), W ◁ (a - b) = W ◁ a - W ◁ b from
      fun a b => (tensorLeft W).map_sub]
    rw [MonoidalCategory.whiskerLeft_id, ← unitRightMul_whiskerRight, hWl, id_whiskerRight,
      sub_self, comp_zero]
  · rw [show ∀ a b : (Wᘁ : C) ⟶ (Wᘁ : C), W ◁ (a - b) = W ◁ a - W ◁ b from
      fun a b => (tensorLeft W).map_sub]
    rw [MonoidalCategory.whiskerLeft_id, Preadditive.comp_sub, Category.comp_id,
      coevaluation_unitRightMul, hη, sub_self]
  · refine hW ((IsZero.iff_id_eq_zero W).2 (eq_zero_of_coevaluation_whiskerRight W (Wᘁ : C) _ ?_))
    have : IsZero (W ⊗ (Wᘁ : C)) := (tensorLeft W).map_isZero hz
    rw [this.eq_of_tgt (η_ W (Wᘁ : C)) 0, zero_comp]

omit [MonoidalLinear k C] in
include k in
/-- The product of non-zero objects between components `i`, `j` and `j`, `l` is not zero. -/
theorem not_isZero_tensor_of_component (j : UnitComponent C) {W U : C} (hW : ¬ IsZero W)
    (hU : ¬ IsZero U)
    (hWj : unitRightMul j.idem W = 𝟙 W) (hUj : unitLeftMul j.idem U = 𝟙 U) :
    ¬ IsZero (W ⊗ U) := fun hz => hU ((IsZero.iff_id_eq_zero U).2
  (eq_zero_of_whiskerLeft_eq_zero_of_component k j hW hWj hUj (𝟙 U) (hz.eq_of_src _ _)))

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsAlgClosed k] in
include k in
/-- A non-zero object between two components has a simple retract between the same components. -/
theorem exists_simple_component (i l : UnitComponent C) {X : C} (hX : ¬ IsZero X)
    (hi : unitLeftMul i.idem X = 𝟙 X) (hl : unitRightMul l.idem X = 𝟙 X) :
    ∃ S : C, Simple S ∧ unitLeftMul i.idem S = 𝟙 S ∧ unitRightMul l.idem S = 𝟙 S := by
  let := IsLocallyFinite.toAbelian k C
  obtain ⟨D⟩ := nonempty_decomposition_out k X
  have hn : 0 < D.n := by
    by_contra h
    refine hX ((IsZero.iff_id_eq_zero X).2 ?_)
    rw [← D.total]
    exact Finset.sum_eq_zero fun s _ => absurd s.2 (by omega)
  let a : Fin D.n := ⟨0, hn⟩
  refine ⟨(D.idx a).out, inferInstance, ?_, ?_⟩
  · have h := unitLeftMul_naturality i.idem (D.ι a)
    rw [hi, Category.comp_id] at h
    simpa [D.ι_π a] using congrArg (fun t => t ≫ D.π a) h
  · have h := unitRightMul_naturality l.idem (D.ι a)
    rw [hl, Category.comp_id] at h
    simpa [D.ι_π a] using congrArg (fun t => t ≫ D.π a) h

end Components

variable [IsAlgClosed k] [IsMultifusion k C]

include k in
/-- A transparent object of the Drinfeld centre of a multifusion category that is not zero has
a non-zero morphism to the unit object of the centre. -/
theorem exists_hom_unit_ne_zero_of_mugerCenter {A : DrinfeldCenter C}
    (hA : mugerCenter (DrinfeldCenter C) A) (hA0 : ¬ IsZero A) :
    ∃ f : A ⟶ 𝟙_ (DrinfeldCenter C), f ≠ 0 := by
  classical
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have hs := MoritaCentre.isSplitSemisimple_out_of_isMultifusion k C
  obtain ⟨⟨N, q, p, hqp⟩, hbal⟩ := exists_unit_factorization_of_mugerCenter k hA
  obtain ⟨n, c, horth, hsum, -⟩ := exists_fin_unitComponent k (C := C)
  let P : C := (forget C).obj A
  -- a morphism to one component
  obtain ⟨g₀, i, hi, hg₀⟩ : ∃ (g₀ : P ⟶ 𝟙_ C) (i : Fin n),
      g₀ ≫ (c i).idem = g₀ ∧ g₀ ≠ 0 := by
    by_contra hne
    refine hA0 ((IsZero.iff_id_eq_zero A).2 (DrinfeldCenter.hom_ext ?_))
    rw [DrinfeldCenter.forget_map_zero]
    change 𝟙 P = 0
    rw [← hqp]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [← Category.comp_id (q s), ← hsum, Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun a _ => ?_
    have : q s ≫ (c a).idem = 0 := by
      by_contra h0
      exact hne ⟨q s ≫ (c a).idem, a, by rw [Category.assoc, (c a).idem_comp_idem], h0⟩
    rw [this, zero_comp]
  have hdiag : ∀ X : C, unitLeftMul (c i).idem X = 𝟙 X → unitRightMul (c i).idem X = 𝟙 X →
      ∀ g : P ⟶ 𝟙_ C, Carries A g g X := fun X hX hX' g => by
    refine hbal X (fun e => ?_) g
    obtain ⟨t, ht, ht'⟩ := exists_smul_unitMul k (c i) e
    rw [ht X hX, ht' X hX']
  -- it is carried to the components joined to that one
  let Linked : Fin n → Prop := fun l =>
    ∃ S : C, Simple S ∧ unitLeftMul (c i).idem S = 𝟙 S ∧ unitRightMul (c l).idem S = 𝟙 S
  have hmove : ∀ S : C, Simple S → ∀ g : P ⟶ 𝟙_ C, ∃ h : P ⟶ 𝟙_ C, Carries A g h S := by
    intro S hS g
    let f : S ⊗ P ⟶ S := (halfBraiding A S).inv ≫ g ▷ S ≫ (λ_ S).hom
    have hc : ∀ s : Fin N, ∃ t : k, S ◁ p s ≫ f = t • (ρ_ S).hom := fun s => by
      obtain ⟨t, ht⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k S hS
        ((ρ_ S).inv ≫ S ◁ p s ≫ f)
      refine ⟨t, ?_⟩
      rw [← cancel_epi (ρ_ S).inv, ht, Linear.comp_smul, Iso.inv_hom_id]
    choose t ht using hc
    refine ⟨∑ s, t s • q s, ?_⟩
    have hf : f = S ◁ (∑ s, t s • q s) ≫ (ρ_ S).hom := by
      rw [whiskerLeft_sum, Preadditive.sum_comp, ← Category.id_comp f,
        ← MonoidalCategory.whiskerLeft_id, ← hqp, whiskerLeft_sum, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ht s,
        MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
    unfold Carries
    rw [← hf, Iso.hom_inv_id_assoc]
  have hkill : ∀ {X : C} (g : P ⟶ 𝟙_ C) (e : 𝟙_ C ⟶ 𝟙_ C),
      unitRightMul e X = 𝟙 X → X ◁ (g ≫ e) ≫ (ρ_ X).hom = X ◁ g ≫ (ρ_ X).hom := by
    intro X g e he
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    congr 1
    rw [unitRightMul, Iso.inv_comp_eq] at he
    rw [he, Category.comp_id]
  have hh : ∀ l : Fin n, ∃ h : P ⟶ 𝟙_ C, h ≫ (c l).idem = h ∧ (l = i → h = g₀) ∧
      (¬ Linked l → h = 0) ∧ (Linked l → ∃ S : C, ¬ IsZero S ∧
        unitLeftMul (c i).idem S = 𝟙 S ∧ unitRightMul (c l).idem S = 𝟙 S ∧
          Carries A g₀ h S) := by
    intro l
    by_cases hli : l = i
    · subst hli
      have hobj : unitLeftMul (c l).idem (c l).obj = 𝟙 _ ∧
          unitRightMul (c l).idem (c l).obj = 𝟙 _ := by
        constructor
        · have h := unitLeftMul_naturality (c l).idem (c l).ι
          rw [unitLeftMul_tensorUnit] at h
          nth_rw 2 [← (c l).π_comp_ι] at h
          rw [reassoc_of% (c l).ι_comp_π] at h
          simpa [(c l).ι_comp_π] using congrArg (fun t => t ≫ (c l).π) h
        · have h := unitRightMul_naturality (c l).idem (c l).ι
          rw [unitRightMul_tensorUnit] at h
          nth_rw 2 [← (c l).π_comp_ι] at h
          rw [reassoc_of% (c l).ι_comp_π] at h
          simpa [(c l).ι_comp_π] using congrArg (fun t => t ≫ (c l).π) h
      exact ⟨g₀, hi, fun _ => rfl, fun hn => absurd
        ⟨(c l).obj, (c l).simple_obj k, hobj.1, hobj.2⟩ hn,
        fun _ => ⟨(c l).obj, (c l).not_isZero_obj, hobj.1, hobj.2, hdiag _ hobj.1 hobj.2 g₀⟩⟩
    · by_cases hl : Linked l
      · obtain ⟨S, hS, hSi, hSl⟩ := hl
        obtain ⟨h, hh⟩ := hmove S hS g₀
        refine ⟨h ≫ (c l).idem, by rw [Category.assoc, (c l).idem_comp_idem],
          fun e => absurd e hli, fun hn => absurd ⟨S, hS, hSi, hSl⟩ hn,
          fun _ => ⟨S, Simple.not_isZero S, hSi, hSl, ?_⟩⟩
        unfold Carries at hh ⊢
        rw [hkill h _ hSl, hh]
      · exact ⟨0, zero_comp, fun e => absurd e hli, fun _ => rfl, fun h => absurd h hl⟩
  choose h hhc hhi hh0 hhL using hh
  have hall : ∀ (l : Fin n) (S : C), Linked l → unitLeftMul (c i).idem S = 𝟙 S →
      unitRightMul (c l).idem S = 𝟙 S → Carries A g₀ (h l) S := by
    intro l S hl hSi hSl
    obtain ⟨W, hW, hWi, hWl, hWh⟩ := hhL l hl
    obtain ⟨hZl, hZi, hZ⟩ := dual_component (c i) (c l) hW hWi hWl
    have hdiag' : ∀ {X : C}, unitLeftMul (c i).idem X = 𝟙 X →
        Carries A g₀ g₀ (X ⊗ (Wᘁ : C)) := fun {X} hX =>
      hdiag _ (by rw [unitLeftMul_tensorObj, hX, id_whiskerRight])
        (by rw [unitRightMul_tensorObj, hZi, MonoidalCategory.whiskerLeft_id]) g₀
    have h1 : Carries A (h l) g₀ (Wᘁ : C) := hWh.cancel_left (hdiag' hWi)
      fun f => eq_zero_of_whiskerLeft_eq_zero_of_component k (c l) hW hWl hZl f
    exact h1.cancel_right (hdiag' hSi)
      fun f => eq_zero_of_whiskerRight_eq_zero_of_component k (c l) hZ hZl hSl f
  -- so the sum of the carried morphisms is a morphism of the centre
  let g : P ⟶ 𝟙_ C := ∑ l, h l
  have hgc : ∀ a, g ≫ (c a).idem = h a := fun a => by
    rw [Preadditive.sum_comp, Finset.sum_eq_single a]
    · exact hhc a
    · intro b _ hb
      rw [← hhc b, Category.assoc, horth b a hb, comp_zero]
    · simp
  have hsimple : ∀ U : C, Simple U → Carries A g g U := by
    intro U hU
    have hU0 := Simple.not_isZero U
    have := IsLocallyFinite.hasKernels k C
    obtain ⟨j, hj⟩ : ∃ j, unitLeftMul (c j).idem U = 𝟙 U := by
      by_contra hne
      refine hU0 ((IsZero.iff_id_eq_zero U).2 ?_)
      have h1 : 𝟙 U = unitLeftMul (∑ a, (c a).idem) U := by simp [hsum, unitLeftMul]
      rw [h1, unitLeftMul_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      refine (UnitComponent.eq_zero_or_eq_id_of_simple _ ?_).resolve_right fun h => hne ⟨a, h⟩
      rw [← unitLeftMul_comp, (c a).idem_comp_idem]
    obtain ⟨l, hl⟩ : ∃ l, unitRightMul (c l).idem U = 𝟙 U := by
      by_contra hne
      refine hU0 ((IsZero.iff_id_eq_zero U).2 ?_)
      have h1 : 𝟙 U = unitRightMul (∑ a, (c a).idem) U := by simp [hsum, unitRightMul]
      rw [h1, unitRightMul_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      refine (UnitComponent.eq_zero_or_eq_id_of_simple _ ?_).resolve_right fun h => hne ⟨a, h⟩
      rw [← unitRightMul_comp, (c a).idem_comp_idem]
    have key : Carries A (h j) (h l) U := by
      by_cases hLj : Linked j
      · obtain ⟨W, hW, hWi, hWj, hWh⟩ := hhL j hLj
        have hWUi : unitLeftMul (c i).idem (W ⊗ U) = 𝟙 _ := by
          rw [unitLeftMul_tensorObj, hWi, id_whiskerRight]
        have hWUl : unitRightMul (c l).idem (W ⊗ U) = 𝟙 _ := by
          rw [unitRightMul_tensorObj, hl, MonoidalCategory.whiskerLeft_id]
        have hLl : Linked l := exists_simple_component k (c i) (c l)
          (not_isZero_tensor_of_component k (c j) hW hU0 hWj hj) hWUi hWUl
        exact hWh.cancel_left (hall l (W ⊗ U) hLl hWUi hWUl)
          fun f => eq_zero_of_whiskerLeft_eq_zero_of_component k (c j) hW hWj hj f
      · have hLl : ¬ Linked l := fun hLl => by
          obtain ⟨W, hW, hWi, hWl, -⟩ := hhL l hLl
          obtain ⟨hUl, hUj, hU'⟩ := dual_component (c j) (c l) hU0 hj hl
          refine hLj (exists_simple_component k (c i) (c j)
            (not_isZero_tensor_of_component k (c l) hW hU' hWl hUl) ?_ ?_)
          · rw [unitLeftMul_tensorObj, hWi, id_whiskerRight]
          · rw [unitRightMul_tensorObj, hUj, MonoidalCategory.whiskerLeft_id]
        rw [hh0 j hLj, hh0 l hLl]
        simp [Carries]
    unfold Carries at key ⊢
    rw [← hkill g _ hl, hgc l, ← key]
    have hnat := unitLeftMul_naturality (c j).idem (g ▷ U ≫ (λ_ U).hom)
    rw [hj, Category.comp_id] at hnat
    rw [← hgc j, comp_whiskerRight, Category.assoc]
    congr 1
    rw [unitLeftMul, Iso.inv_comp_eq] at hj
    rw [hj, Category.comp_id]
  have hall' : ∀ U : C, Carries A g g U := by
    intro U
    obtain ⟨D⟩ := hs.decomp U
    unfold Carries
    rw [← Category.id_comp (g ▷ U ≫ (λ_ U).hom), ← MonoidalCategory.whiskerLeft_id,
      ← Category.id_comp ((halfBraiding A U).hom ≫ _), ← MonoidalCategory.whiskerLeft_id,
      ← D.total, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    congr 1
    rw [whisker_exchange_assoc, leftUnitor_naturality,
      DrinfeldCenter.halfBraiding_naturality_assoc, ← whisker_exchange_assoc,
      rightUnitor_naturality]
    simpa only [Category.assoc] using congrArg (fun t => t ≫ D.ι s) (hsimple _ inferInstance)
  refine ⟨DrinfeldCenter.homMk g fun U => ?_, fun h0 => ?_⟩
  · rw [DrinfeldCenter.halfBraiding_unit, Iso.trans_hom, Iso.symm_hom]
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (fun t => t ≫ (ρ_ U).inv) (hall' U)).trans ?_
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  · have h1 := congrArg (fun f => (forget C).map f) h0
    simp only [DrinfeldCenter.forget_map_zero] at h1
    exact hg₀ (by rw [← hhi i rfl, ← hgc i, show g = 0 from h1, zero_comp])

end TensorCat
