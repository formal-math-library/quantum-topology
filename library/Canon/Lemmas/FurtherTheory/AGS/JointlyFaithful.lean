import Canon.Lemmas.AGS.LinkPairing
import Canon.Lemmas.AGS.TorusFaithful
import Canon.Lemmas.AGS.CoendExistence
import Canon.Lemmas.FurtherTheory.AGS.ProductAction

/-!
# Jointly faithful actions

An object `L` acts jointly faithfully on a family of objects when the morphisms into `L` are the
families of endomorphisms of the members.  A product of two such actions is one, and the coend of a
modular category acts in this way on the simple objects, by loops around them.

## Main definitions

* `FurtherTheory.AGS.IsJointlyFaithful act`: the actions `act` are jointly faithful.

## Main results

* `FurtherTheory.AGS.IsJointlyFaithful.product`: the product of two families of actions.
* `FurtherTheory.AGS.exists_isJointlyFaithful_loop`: the coend acts on the simple objects.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory BraidedCategory MonObj TensorCat
open _root_.AGS

namespace FurtherTheory.AGS

section Products

variable {C : Type*} [Category C]

/-- The maps `t i : L ⟶ T i` make `L` the product of the objects `T i`. -/
def IsProductFamily {ι : Type*} {L : C} {T : ι → C} (t : ∀ i, L ⟶ T i) : Prop :=
  ∀ Z : C, Function.Bijective fun (x : Z ⟶ L) i => x ≫ t i

variable [Preadditive C] {ι : Type*} [Fintype ι] {L : C} {T : ι → C} {t : ∀ i, L ⟶ T i}

/-- A product of finitely many objects is a direct sum. -/
theorem isProductFamily_iff : IsProductFamily t ↔ ∃ s : ∀ i, T i ⟶ L,
    (∀ i, s i ≫ t i = 𝟙 _) ∧ (∀ i j, i ≠ j → s i ≫ t j = 0) ∧ ∑ i, t i ≫ s i = 𝟙 L := by
  classical
  constructor
  · intro h
    choose s hs using fun i => (h (T i)).2 fun j => if e : i = j then eqToHom (congrArg T e) else 0
    have h₁ : ∀ i, s i ≫ t i = 𝟙 _ := fun i => by simpa using congrFun (hs i) i
    have h₂ : ∀ i j, i ≠ j → s i ≫ t j = 0 := fun i j hij => by simpa [hij] using congrFun (hs i) j
    refine ⟨s, h₁, h₂, (h L).1 (funext fun j => ?_)⟩
    simp only [Preadditive.sum_comp, Category.assoc, Category.id_comp]
    rw [Finset.sum_eq_single j (fun i _ hij => by rw [h₂ i j hij, comp_zero])
      fun hj => absurd (Finset.mem_univ j) hj, h₁, Category.comp_id]
  · rintro ⟨s, h₁, h₂, hs⟩ Z
    refine ⟨fun x y hxy => ?_, fun y => ⟨∑ i, y i ≫ s i, funext fun j => ?_⟩⟩
    · rw [← Category.comp_id x, ← Category.comp_id y, ← hs, Preadditive.comp_sum,
        Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← Category.assoc, ← Category.assoc, show x ≫ t i = y ≫ t i from congrFun hxy i]
    · simp only [Preadditive.sum_comp, Category.assoc]
      rw [Finset.sum_eq_single j (fun i _ hij => by rw [h₂ i j hij, comp_zero])
        fun hj => absurd (Finset.mem_univ j) hj, h₁, Category.comp_id]

/-- Products of objects are compatible with the tensor product. -/
theorem IsProductFamily.tensor [MonoidalCategory C] [MonoidalPreadditive C]
    (h : IsProductFamily t) {κ : Type*} [Fintype κ] {L' : C} {T' : κ → C} {t' : ∀ i, L' ⟶ T' i}
    (h' : IsProductFamily t') : IsProductFamily fun p : ι × κ => t p.1 ⊗ₘ t' p.2 := by
  obtain ⟨s, h₁, h₂, hs⟩ := isProductFamily_iff.1 h
  obtain ⟨s', h₁', h₂', hs'⟩ := isProductFamily_iff.1 h'
  refine isProductFamily_iff.2 ⟨fun p => s p.1 ⊗ₘ s' p.2, fun p => ?_, fun p q hpq => ?_, ?_⟩
  · rw [tensorHom_comp_tensorHom, h₁, h₁', id_tensorHom_id]
  · rw [tensorHom_comp_tensorHom]
    by_cases e : p.1 = q.1
    · rw [h₂' _ _ fun e' => hpq (Prod.ext e e'), MonoidalPreadditive.tensor_zero]
    · rw [h₂ _ _ e, MonoidalPreadditive.zero_tensor]
  · simp only [tensorHom_comp_tensorHom, Fintype.sum_prod_type, ← tensor_sum, hs']
    rw [← sum_tensor, hs, id_tensorHom_id]

end Products

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The morphisms into `L` are the families of endomorphisms of the objects on which `L` acts. -/
def IsJointlyFaithful {ι : Type*} {L : C} {W : ι → C} (act : ∀ i, L ⊗ W i ⟶ W i) : Prop :=
  ∀ Z : C, Function.Bijective fun (x : Z ⟶ L) i => x ▷ W i ≫ act i

section Product

variable {ι : Type*} {L : C} {W : ι → C} {act : ∀ i, L ⊗ W i ⟶ W i}

/-- Actions are jointly faithful when their transposes make `L` a product. -/
theorem isJointlyFaithful_iff [RightRigidCategory C] : IsJointlyFaithful act ↔
    IsProductFamily fun i => tensorRightHomEquiv L (W i) ((W i)ᘁ : C) (W i) (act i) := by
  refine forall_congr' fun Z => ?_
  have e : (fun (x : Z ⟶ L) i => x ▷ W i ≫ act i) =
      (Equiv.piCongrRight fun i => (tensorRightHomEquiv Z (W i) ((W i)ᘁ : C) (W i)).symm) ∘
        fun x i => x ≫ tensorRightHomEquiv L (W i) ((W i)ᘁ : C) (W i) (act i) :=
    funext fun x => funext fun i => whiskerRight_comp_eq_symm x
  rw [e, Equiv.comp_bijective]

variable [BraidedCategory C]

/-- **A product of jointly faithful actions is jointly faithful.** -/
theorem IsJointlyFaithful.product [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
    [Finite ι] (h : IsJointlyFaithful act) {κ : Type*} [Finite κ] {L' : C} {Y : κ → C}
    {act' : ∀ i, L' ⊗ Y i ⟶ Y i} (h' : IsJointlyFaithful act') :
    IsJointlyFaithful fun p : ι × κ => productAction (act p.1) (act' p.2) := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  let ev : ∀ X : C, (X ⊗ (Xᘁ : C)) ⊗ X ⟶ X := fun X =>
    (tensorRightHomEquiv (X ⊗ (Xᘁ : C)) X (Xᘁ : C) X).symm (𝟙 _)
  have hev : ∀ X : C, IsFaithfulAction (ev X) := fun X => by
    rw [IsFaithfulAction, Equiv.apply_symm_apply]
    infer_instance
  have hact : ∀ {A X : C} (a : A ⊗ X ⟶ X),
      a = tensorRightHomEquiv A X (Xᘁ : C) X a ▷ X ≫ ev X := fun {A X} a => by
    rw [whiskerRight_comp_eq_symm, Equiv.apply_symm_apply, Category.comp_id,
      Equiv.symm_apply_apply]
  intro Z
  let f := fun (p : ι × κ) (x : Z ⟶ (W p.1 ⊗ ((W p.1)ᘁ : C)) ⊗ (Y p.2 ⊗ ((Y p.2)ᘁ : C))) =>
    x ▷ (W p.1 ⊗ Y p.2) ≫ productAction (ev (W p.1)) (ev (Y p.2))
  have hf : ∀ p, Function.Bijective (f p) := fun p => by
    simp only [f, productAction_eq]
    exact ((hev (W p.1)).tensor (hev (Y p.2))).bijective Z
  have e : (fun (x : Z ⟶ L ⊗ L') (p : ι × κ) =>
      x ▷ (W p.1 ⊗ Y p.2) ≫ productAction (act p.1) (act' p.2)) =
      (Equiv.piCongrRight fun p => Equiv.ofBijective (f p) (hf p)) ∘ fun x p =>
        x ≫ (tensorRightHomEquiv L (W p.1) ((W p.1)ᘁ : C) (W p.1) (act p.1) ⊗ₘ
          tensorRightHomEquiv L' (Y p.2) ((Y p.2)ᘁ : C) (Y p.2) (act' p.2)) := by
    funext x p
    show _ = (x ≫ _) ▷ (W p.1 ⊗ Y p.2) ≫ productAction (ev (W p.1)) (ev (Y p.2))
    rw [comp_whiskerRight_assoc, productAction, productAction, tensorμ_natural_left_assoc,
      tensorHom_comp_tensorHom, ← hact, ← hact]
  rw [e, Equiv.comp_bijective]
  exact (isJointlyFaithful_iff.1 h).tensor (isJointlyFaithful_iff.1 h') Z

end Product

section Coend

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype (TensorCat.SimpleClass C)]
  [HasFiniteBiproducts C] [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- **The coend acts on the simple objects by loops around them**, and in a modular category the
morphisms into the coend are the families of endomorphisms of the simple objects. -/
theorem exists_isJointlyFaithful_loop {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) (F : CoendAlgebra C) :
    ∃ loop : ∀ X : C, F.X ⊗ X ⟶ X,
      (∀ (V X : C) [HasRightDual V], F.ι V ▷ X ≫ loop X =
        (α_ (Vᘁ : C) V X).hom ≫ dualEval V ((β_ V X).hom ≫ (β_ X V).hom)) ∧
      IsJointlyFaithful fun a : TensorCat.SimpleClass C => loop a.out := by
  obtain ⟨loop, ω, hloop, hω⟩ := exists_loopPairing F
  refine ⟨loop, hloop, fun Z => ?_⟩
  obtain ⟨e, he⟩ := exists_biproduct_iso_coend k F
  have hnd := bijective_linkPairing h F e he loop ω hloop hω Z
  -- the values of the pairing on the summands of the coend
  let Φ : ∀ a : C, (Z ⊗ a ⟶ a) → (Z ⊗ ((aᘁ : C) ⊗ a) ⟶ 𝟙_ C) := fun a r =>
    (α_ Z (aᘁ : C) a).inv ≫ (β_ Z (aᘁ : C)).hom ▷ a ≫ (α_ (aᘁ : C) Z a).hom ≫ (aᘁ : C) ◁ r ≫
      ε_ a (aᘁ : C)
  have hΦ : ∀ a, Function.Bijective (Φ a) := fun a => by
    have hΦ' : Φ a = (fun r : (aᘁ : C) ⊗ (Z ⊗ a) ⟶ 𝟙_ C => (α_ Z (aᘁ : C) a).inv ≫
        (β_ Z (aᘁ : C)).hom ▷ a ≫ (α_ (aᘁ : C) Z a).hom ≫ r) ∘
          (tensorLeftHomEquiv (Z ⊗ a) a (aᘁ : C) (𝟙_ C)).symm ∘ fun r => r ≫ (ρ_ a).inv := by
      funext r
      simp only [Φ, Function.comp, tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
      monoidal
    rw [hΦ']
    exact .comp ⟨fun x y hxy => (cancel_epi ((α_ Z (aᘁ : C) a).inv ≫ (β_ Z (aᘁ : C)).hom ▷ a ≫
        (α_ (aᘁ : C) Z a).hom)).1 (by simpa only [Category.assoc] using hxy),
      fun y => ⟨(α_ (aᘁ : C) Z a).inv ≫ (β_ Z (aᘁ : C)).inv ▷ a ≫ (α_ Z (aᘁ : C) a).hom ≫ y,
        by simp⟩⟩ (.comp (Equiv.bijective _)
          ⟨fun x y hxy => (cancel_mono _).1 hxy, fun y => ⟨y ≫ (ρ_ a).hom, by simp⟩⟩)
  have hΨ : Function.Bijective fun (y : Z ⊗ F.X ⟶ 𝟙_ C) (a : TensorCat.SimpleClass C) =>
      Z ◁ F.ι a.out ≫ y := by
    classical
    let S : TensorCat.SimpleClass C → C := fun a => (a.outᘁ : C) ⊗ a.out
    let π : ∀ a, F.X ⟶ S a := fun a => e.inv ≫ biproduct.π S a
    have h₁ : ∀ b, F.ι b.out ≫ π b = 𝟙 (S b) := fun b => by simp [π, S, ← he]
    have h₂ : ∀ a b, a ≠ b → F.ι a.out ≫ π b = 0 := fun a b hab => by
      rw [← he, Category.assoc, Iso.hom_inv_id_assoc]
      exact biproduct.ι_π_ne S hab
    have hπ : ∑ a, π a ≫ F.ι a.out = 𝟙 F.X := by
      refine (cancel_epi e.hom).1 (biproduct.hom_ext' _ _ fun b => ?_)
      rw [reassoc_of% he b, Category.comp_id, he, Preadditive.comp_sum, Finset.sum_eq_single b
        (fun a _ hab => by rw [reassoc_of% h₂ b a hab.symm, zero_comp])
        fun hb => absurd (Finset.mem_univ b) hb, reassoc_of% h₁ b]
      exact Category.id_comp (F.ι b.out)
    refine ⟨fun y y' h => ?_, fun y => ⟨∑ a, Z ◁ π a ≫ y a, funext fun b => ?_⟩⟩
    · have hy : ∀ y : Z ⊗ F.X ⟶ 𝟙_ C, y = ∑ a, Z ◁ π a ≫ Z ◁ F.ι a.out ≫ y := fun y => by
        simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← Preadditive.sum_comp,
          ← whiskerLeft_sum, hπ, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      rw [hy y, hy y']
      exact Finset.sum_congr rfl fun a _ => congrArg _ (congrFun h a)
    · simp only [Preadditive.comp_sum, ← MonoidalCategory.whiskerLeft_comp_assoc]
      rw [Finset.sum_eq_single b (fun a _ hab => by
        rw [h₂ b a hab.symm, MonoidalPreadditive.whiskerLeft_zero, zero_comp])
        fun hb => absurd (Finset.mem_univ b) hb, h₁, MonoidalCategory.whiskerLeft_id]
      exact Category.id_comp (y b)
  have key : (fun (y : Z ⊗ F.X ⟶ 𝟙_ C) (a : TensorCat.SimpleClass C) => Z ◁ F.ι a.out ≫ y) ∘
      (fun x : Z ⟶ F.X => x ▷ F.X ≫ ω) =
      (Equiv.piCongrRight fun a : TensorCat.SimpleClass C => Equiv.ofBijective _ (hΦ a.out)) ∘
        fun (x : Z ⟶ F.X) a => x ▷ a.out ≫ loop a.out := by
    funext x a
    show Z ◁ F.ι a.out ≫ x ▷ F.X ≫ ω = Φ a.out (x ▷ a.out ≫ loop a.out)
    rw [whisker_exchange_assoc, hω, associator_inv_naturality_left_assoc,
      ← comp_whiskerRight_assoc, braiding_naturality_left, comp_whiskerRight_assoc,
      associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  exact (Equiv.comp_bijective _ _).1 (key ▸ hΨ.comp hnd)

end Coend

end FurtherTheory.AGS
