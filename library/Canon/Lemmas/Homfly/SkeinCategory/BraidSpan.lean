/-
The span of the braids between bracketed powers of an object of a linear braided category.
-/
import Canon.Lemmas.BraidRep.Generator
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Combinations of braids between bracketed powers of an object

For an object `X` of a linear braided category, a bracketed power of `X` is the value of a binary
tree whose leaves are `X` and the unit.  Every such power is isomorphic to some `X^{⊗n}` by
rebracketing, and `Homfly.PTree.IsBraidComb` says that a morphism between two of them becomes a
linear combination of braids after rebracketing.  This class of morphisms is closed under
composition, whiskering, the associators, the unitors and the braiding.

* `Homfly.PTree`, `Homfly.PTree.obj`, `Homfly.PTree.norm`: bracketed powers and their
  rebracketing.
* `Homfly.braidSpan`: the combinations of braids between two tensor powers.
* `Homfly.PTree.IsBraidComb`: the morphisms that are combinations of braids.
-/

open CategoryTheory MonoidalCategory BraidRep

universe w v u

namespace Homfly

/-- A bracketing of a power of an object: a binary tree with leaves the object and the unit. -/
inductive PTree : Type
  | unit : PTree
  | pt : PTree
  | pow (n : ℕ) : PTree
  | tensor (S T : PTree) : PTree

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace PTree

/-- The number of factors of a bracketed power. -/
@[reducible] def len : PTree → ℕ
  | unit => 0
  | pt => 1
  | pow n => n
  | tensor S T => T.len + S.len

/-- The bracketed power of `X`. -/
@[reducible] def obj (X : C) : PTree → C
  | unit => 𝟙_ C
  | pt => X
  | pow n => tensorPow X n
  | tensor S T => S.obj X ⊗ T.obj X

/-- Rebracketing of a power to the right. -/
def norm (X : C) : ∀ T : PTree, T.obj X ≅ tensorPow X T.len
  | unit => Iso.refl _
  | pt => (ρ_ X).symm
  | pow _ => Iso.refl _
  | tensor S T => (S.norm X ⊗ᵢ T.norm X) ≪≫ tensorPowMul X S.len T.len

end PTree

variable (X : C)

/-- Rebracketing a power next to the empty power. -/
theorem tensorPowMul_zero_right : ∀ a : ℕ, (tensorPowMul X a 0).hom =
    (ρ_ (tensorPow X a)).hom ≫ eqToHom (congrArg (tensorPow X) (Nat.zero_add a).symm)
  | 0 => by
    change (λ_ (𝟙_ C)).hom = _
    simp
    monoidal
  | a + 1 => by
    change (α_ X (tensorPow X a) (𝟙_ C)).hom ≫ X ◁ (tensorPowMul X a 0).hom = _
    rw [tensorPowMul_zero_right a, MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom,
      ← Category.assoc, ← rightUnitor_tensor_hom]
    rfl

/-- Rebracketing three powers. -/
theorem tensorPowMul_assoc : ∀ a b c : ℕ,
    (tensorPowMul X a b).hom ▷ tensorPow X c ≫ (tensorPowMul X (b + a) c).hom =
      (α_ (tensorPow X a) (tensorPow X b) (tensorPow X c)).hom ≫
        tensorPow X a ◁ (tensorPowMul X b c).hom ≫ (tensorPowMul X a (c + b)).hom ≫
          eqToHom (congrArg (tensorPow X) (Nat.add_assoc c b a))
  | 0, b, c => by
    change (λ_ (tensorPow X b)).hom ▷ tensorPow X c ≫ (tensorPowMul X b c).hom =
      (α_ (𝟙_ C) (tensorPow X b) (tensorPow X c)).hom ≫
        𝟙_ C ◁ (tensorPowMul X b c).hom ≫ (λ_ (tensorPow X (c + b))).hom ≫
          eqToHom (congrArg (tensorPow X) (Nat.add_assoc c b 0))
    rw [eqToHom_refl]
    simp
  | a + 1, b, c => by
    change ((α_ X (tensorPow X a) (tensorPow X b)).hom ≫ X ◁ (tensorPowMul X a b).hom) ▷
        tensorPow X c ≫ (α_ X (tensorPow X (b + a)) (tensorPow X c)).hom ≫
          X ◁ (tensorPowMul X (b + a) c).hom =
      (α_ (X ⊗ tensorPow X a) (tensorPow X b) (tensorPow X c)).hom ≫
        (X ⊗ tensorPow X a) ◁ (tensorPowMul X b c).hom ≫
          ((α_ X (tensorPow X a) (tensorPow X (c + b))).hom ≫
            X ◁ (tensorPowMul X a (c + b)).hom) ≫
          eqToHom (congrArg (tensorPow X) (Nat.add_assoc c b (a + 1)))
    have e : eqToHom (congrArg (tensorPow X) (Nat.add_assoc c b (a + 1))) =
        X ◁ eqToHom (congrArg (tensorPow X) (Nat.add_assoc c b a)) := by
      rw [whiskerLeft_eqToHom]
      rfl
    refine Eq.trans ?_ (congrArg (fun y => _ ≫ _ ≫ _ ≫ y) e).symm
    simp only [comp_whiskerRight, Category.assoc, tensor_whiskerLeft,
      associator_naturality_middle_assoc]
    simp only [← MonoidalCategory.whiskerLeft_comp]
    rw [tensorPowMul_assoc a b c]
    simp only [MonoidalCategory.whiskerLeft_comp]
    monoidal

/-- Rebracketing after renaming the three factors. -/
theorem associator_rename {A B D A' B' D' P Q M N : C} (a : A ⟶ A') (b : B ⟶ B') (d : D ⟶ D')
    (m₁ : A' ⊗ B' ⟶ P) (m₂ : P ⊗ D' ⟶ M) (n₁ : B' ⊗ D' ⟶ Q) (n₂ : A' ⊗ Q ⟶ N) (e : N ⟶ M)
    (h : m₁ ▷ D' ≫ m₂ = (α_ A' B' D').hom ≫ A' ◁ n₁ ≫ n₂ ≫ e) :
    (α_ A B D).hom ≫ ((a ⊗ₘ ((b ⊗ₘ d) ≫ n₁)) ≫ n₂) ≫ e =
      (((a ⊗ₘ b) ≫ m₁) ⊗ₘ d) ≫ m₂ := by
  have h' : (α_ A B D).hom ≫ (a ⊗ₘ ((b ⊗ₘ d) ≫ n₁)) =
      ((a ⊗ₘ b) ⊗ₘ d) ≫ (α_ A' B' D').hom ≫ A' ◁ n₁ := by
    rw [tensorHom_def a, MonoidalCategory.whiskerLeft_comp, associator_naturality_assoc]
    simp only [tensorHom_def, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [Category.assoc, reassoc_of% h', ← h]
  simp only [tensorHom_def', comp_whiskerRight, Category.assoc]

variable [BraidedCategory C]

/-- Reindexing a power is the action of a braid. -/
theorem isBraidIso_eqToIso {n m : ℕ} (h : n = m) :
    IsBraidIso X (eqToIso (congrArg (tensorPow X) h)) := by
  subst h
  exact IsBraidIso.refl n

omit [BraidedCategory C] in
/-- Reindexing the second factor of a product of powers. -/
theorem whiskerLeft_eqToHom_tensorPowMul (a : ℕ) {n m : ℕ} (h : n = m) :
    tensorPow X a ◁ eqToHom (congrArg (tensorPow X) h) ≫ (tensorPowMul X a m).hom =
      (tensorPowMul X a n).hom ≫ eqToHom (congrArg (fun j => tensorPow X (j + a)) h) := by
  subst h
  simp

omit [BraidedCategory C] in
/-- The inverse rebracketing next to the empty power. -/
theorem tensorPowMul_zero_right_inv (b : ℕ) : (tensorPowMul X b 0).inv =
    eqToHom (congrArg (tensorPow X) (Nat.zero_add b)) ≫ (ρ_ (tensorPow X b)).inv := by
  have e : tensorPowMul X b 0 =
      ρ_ (tensorPow X b) ≪≫ eqToIso (congrArg (tensorPow X) (Nat.zero_add b).symm) :=
    Iso.ext (tensorPowMul_zero_right X b)
  exact (congrArg Iso.inv e).trans rfl

/-- A crossing of two factors next to the unit is their braiding. -/
theorem braidHead_unit_conj {A B A' B' P Q : C} (ca : A ⟶ A') (cb : B' ⟶ B) (p : P ⟶ A ⊗ B')
    (q : B ⊗ A' ⟶ Q) :
    p ≫ A ◁ (cb ≫ (ρ_ B).inv) ≫ (braidHead A B (𝟙_ C)).hom ≫ B ◁ ((ρ_ A).hom ≫ ca) ≫ q =
      p ≫ A ◁ cb ≫ (β_ A B).hom ≫ B ◁ ca ≫ q := by
  simp [braidHead_hom]

/-- The braiding of two powers, rebracketed, is the crossing of two blocks. -/
theorem braiding_eq_blockCross (a b : ℕ) :
    (tensorPowMul X a b).inv ≫ (β_ (tensorPow X a) (tensorPow X b)).hom ≫
        (tensorPowMul X b a).hom =
      eqToHom (congrArg (fun j => tensorPow X (j + a)) (Nat.zero_add b).symm) ≫
        (blockCross X a b 0).hom ≫
          eqToHom (congrArg (fun j => tensorPow X (j + b)) (Nat.zero_add a)) := by
  have hn : (tensorPowMul X a b).inv = eqToHom
      (congrArg (fun j => tensorPow X (j + a)) (Nat.zero_add b).symm) ≫
        (tensorPowMul X a (0 + b)).inv ≫
          tensorPow X a ◁ eqToHom (congrArg (tensorPow X) (Nat.zero_add b)) := by
    rw [← cancel_mono (tensorPowMul X a b).hom, Iso.inv_hom_id, Category.assoc, Category.assoc,
      whiskerLeft_eqToHom_tensorPowMul X a (Nat.zero_add b), Iso.inv_hom_id_assoc, eqToHom_trans, eqToHom_refl]
  have hm : (tensorPowMul X b a).hom =
      tensorPow X b ◁ eqToHom (congrArg (tensorPow X) (Nat.zero_add a).symm) ≫
        (tensorPowMul X b (0 + a)).hom ≫
          eqToHom (congrArg (fun j => tensorPow X (j + b)) (Nat.zero_add a)) := by
    rw [reassoc_of% whiskerLeft_eqToHom_tensorPowMul X b (Nat.zero_add a).symm, eqToHom_trans,
      eqToHom_refl, Category.comp_id]
  have e := braidHead_unit_conj (eqToHom (congrArg (tensorPow X) (Nat.zero_add a).symm))
    (eqToHom (congrArg (tensorPow X) (Nat.zero_add b))) (tensorPowMul X a (0 + b)).inv
    (tensorPowMul X b (0 + a)).hom
  have hc : (blockCross X a b 0).hom = (tensorPowMul X a (0 + b)).inv ≫
      tensorPow X a ◁ eqToHom (congrArg (tensorPow X) (Nat.zero_add b)) ≫
        (β_ (tensorPow X a) (tensorPow X b)).hom ≫
          tensorPow X b ◁ eqToHom (congrArg (tensorPow X) (Nat.zero_add a).symm) ≫
            (tensorPowMul X b (0 + a)).hom := by
    refine Eq.trans ?_ e
    rw [← tensorPowMul_zero_right_inv, ← tensorPowMul_zero_right]
    rfl
  rw [hn, hm, hc]
  simp only [Category.assoc]

variable (R : Type w) [CommRing R] [Preadditive C] [Linear R C]

/-- The linear combinations of braids between two tensor powers of `X`. -/
def braidSpan (n m : ℕ) : Submodule R (tensorPow X n ⟶ tensorPow X m) :=
  Submodule.span R {f | ∃ e, IsBraidIso X e ∧ e.hom = f}

variable {X R}

/-- The action of a braid is a combination of braids. -/
theorem hom_mem_braidSpan {n m : ℕ} {e : tensorPow X n ≅ tensorPow X m} (h : IsBraidIso X e) :
    e.hom ∈ braidSpan X R n m :=
  Submodule.subset_span ⟨e, h, rfl⟩

/-- The identity is a combination of braids. -/
theorem id_mem_braidSpan (n : ℕ) : 𝟙 _ ∈ braidSpan X R n n :=
  hom_mem_braidSpan (IsBraidIso.refl n)

/-- A composite of combinations of braids is one. -/
theorem comp_mem_braidSpan {l n m : ℕ} {f : tensorPow X l ⟶ tensorPow X n}
    {g : tensorPow X n ⟶ tensorPow X m} (hf : f ∈ braidSpan X R l n)
    (hg : g ∈ braidSpan X R n m) : f ≫ g ∈ braidSpan X R l m := by
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem f g hf hg =>
    obtain ⟨e, he, rfl⟩ := hf
    obtain ⟨e', he', rfl⟩ := hg
    exact hom_mem_braidSpan (he.trans he')
  | zero_left y _ => simp
  | zero_right x _ => simp
  | add_left x y z _ _ _ hx hy =>
    rw [Preadditive.add_comp]
    exact add_mem hx hy
  | add_right x y z _ _ _ hx hy =>
    rw [Preadditive.comp_add]
    exact add_mem hx hy
  | smul_left r x y _ _ hx =>
    rw [Linear.smul_comp]
    exact Submodule.smul_mem _ r hx
  | smul_right r x y _ _ hx =>
    rw [Linear.comp_smul]
    exact Submodule.smul_mem _ r hx

/-- A tensor power next to a combination of braids, rebracketed, is a combination of braids. -/
theorem tensorPowMul_conj_mem_braidSpan [MonoidalPreadditive C] [MonoidalLinear R C] {n m : ℕ}
    {f : tensorPow X n ⟶ tensorPow X m} (hf : f ∈ braidSpan X R n m) (a : ℕ) :
    (tensorPowMul X a n).inv ≫ tensorPow X a ◁ f ≫ (tensorPowMul X a m).hom ∈
      braidSpan X R (n + a) (m + a) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨e, he, rfl⟩ := hf
    exact hom_mem_braidSpan (he.tensorPowMul_conj a)
  | zero => simp
  | add x y _ _ hx hy =>
    simpa using add_mem hx hy
  | smul r x _ hx =>
    simpa using Submodule.smul_mem _ r hx

namespace PTree

variable (X R)

/-- A morphism between two bracketed powers of `X` that is a combination of braids. -/
def IsBraidComb (S T : PTree) (g : S.obj X ⟶ T.obj X) : Prop :=
  (S.norm X).inv ≫ g ≫ (T.norm X).hom ∈ braidSpan X R S.len T.len

variable {X R}

namespace IsBraidComb

theorem id (T : PTree) : IsBraidComb X R T T (𝟙 _) := by
  simp [IsBraidComb, id_mem_braidSpan]

theorem comp {S T U : PTree} {f : S.obj X ⟶ T.obj X} {g : T.obj X ⟶ U.obj X}
    (hf : IsBraidComb X R S T f) (hg : IsBraidComb X R T U g) :
    IsBraidComb X R S U (f ≫ g) := by
  simpa [IsBraidComb] using comp_mem_braidSpan hf hg

theorem add {S T : PTree} {f g : S.obj X ⟶ T.obj X}
    (hf : IsBraidComb X R S T f) (hg : IsBraidComb X R S T g) :
    IsBraidComb X R S T (f + g) := by
  simpa [IsBraidComb] using add_mem hf hg

theorem smul {S T : PTree} {f : S.obj X ⟶ T.obj X} (r : R) (hf : IsBraidComb X R S T f) :
    IsBraidComb X R S T (r • f) := by
  simpa [IsBraidComb] using Submodule.smul_mem _ r hf

theorem sub {S T : PTree} {f g : S.obj X ⟶ T.obj X}
    (hf : IsBraidComb X R S T f) (hg : IsBraidComb X R S T g) :
    IsBraidComb X R S T (f - g) := by
  simpa [IsBraidComb] using sub_mem hf hg

/-- An isomorphism that becomes the action of a braid after rebracketing is a combination of
braids, with its inverse. -/
theorem of_isBraidIso {S T : PTree} (i : S.obj X ≅ T.obj X)
    (h : IsBraidIso X ((S.norm X).symm ≪≫ i ≪≫ T.norm X)) :
    IsBraidComb X R S T i.hom ∧ IsBraidComb X R T S i.inv := by
  refine ⟨hom_mem_braidSpan h, ?_⟩
  simpa [IsBraidComb] using hom_mem_braidSpan (R := R) h.symm

/-- Rebracketing is a combination of braids. -/
theorem associator (S T U : PTree) :
    IsBraidComb X R (tensor (tensor S T) U) (tensor S (tensor T U))
        (α_ (S.obj X) (T.obj X) (U.obj X)).hom ∧
      IsBraidComb X R (tensor S (tensor T U)) (tensor (tensor S T) U)
        (α_ (S.obj X) (T.obj X) (U.obj X)).inv := by
  refine of_isBraidIso _ ?_
  have key : (norm X (tensor (tensor S T) U)).symm ≪≫ α_ (S.obj X) (T.obj X) (U.obj X) ≪≫
      norm X (tensor S (tensor T U)) =
      eqToIso (congrArg (tensorPow X) (Nat.add_assoc U.len T.len S.len).symm) := by
    apply Iso.ext
    rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
    refine (Iso.inv_comp_eq _).2 ?_
    have h := associator_rename (S.norm X).hom (T.norm X).hom (U.norm X).hom
      (tensorPowMul X S.len T.len).hom (tensorPowMul X (T.len + S.len) U.len).hom
      (tensorPowMul X T.len U.len).hom (tensorPowMul X S.len (U.len + T.len)).hom _
      (tensorPowMul_assoc X S.len T.len U.len)
    refine (cancel_mono (eqToHom (congrArg (tensorPow X) (Nat.add_assoc U.len T.len S.len)))).1 ?_
    rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    exact h
  rw [key]
  exact isBraidIso_eqToIso X (Nat.add_assoc U.len T.len S.len).symm

/-- The unitors are combinations of braids. -/
theorem leftUnitor (T : PTree) :
    IsBraidComb X R (tensor unit T) T (λ_ (T.obj X)).hom ∧
      IsBraidComb X R T (tensor unit T) (λ_ (T.obj X)).inv := by
  refine of_isBraidIso _ ?_
  have key : (norm X (tensor unit T)).symm ≪≫ λ_ (T.obj X) ≪≫ T.norm X = Iso.refl _ := by
    apply Iso.ext
    simp [norm, tensorPowMul]
  rw [key]
  exact IsBraidIso.refl _

/-- A combination of braids with a power on its left is a combination of braids. -/
theorem whiskerLeft [MonoidalPreadditive C] [MonoidalLinear R C] {S T : PTree} (U : PTree)
    {g : S.obj X ⟶ T.obj X} (hg : IsBraidComb X R S T g) :
    IsBraidComb X R (tensor U S) (tensor U T) (U.obj X ◁ g) := by
  have key : (norm X (tensor U S)).inv ≫ U.obj X ◁ g ≫ (norm X (tensor U T)).hom =
      (tensorPowMul X U.len S.len).inv ≫
        tensorPow X U.len ◁ ((S.norm X).inv ≫ g ≫ (T.norm X).hom) ≫
          (tensorPowMul X U.len T.len).hom := by
    simp only [norm, Iso.trans_inv, Iso.trans_hom, tensorIso_hom, tensorIso_inv, Category.assoc]
    congr 1
    simp [tensorHom_def, ← whisker_exchange_assoc]
  unfold IsBraidComb
  rw [key]
  exact tensorPowMul_conj_mem_braidSpan hg U.len

/-- The braidings of powers, and their inverses, are combinations of braids. -/
theorem braiding (S T : PTree) :
    IsBraidComb X R (tensor S T) (tensor T S) (β_ (S.obj X) (T.obj X)).hom ∧
      IsBraidComb X R (tensor T S) (tensor S T) (β_ (S.obj X) (T.obj X)).inv := by
  refine of_isBraidIso _ ?_
  have key : (norm X (tensor S T)).symm ≪≫ β_ (S.obj X) (T.obj X) ≪≫ norm X (tensor T S) =
      eqToIso (congrArg (tensorPow X)
          (congrArg (fun j => j + S.len) (Nat.zero_add T.len).symm)) ≪≫
        blockCross X S.len T.len 0 ≪≫ eqToIso (congrArg (tensorPow X)
          (congrArg (fun j => j + T.len) (Nat.zero_add S.len))) := by
    apply Iso.ext
    simp only [norm, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, tensorIso_hom, tensorIso_inv,
      eqToIso.hom, Category.assoc, BraidedCategory.braiding_naturality_assoc]
    simp only [tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]
    exact braiding_eq_blockCross X S.len T.len
  rw [key]
  exact (isBraidIso_eqToIso X (congrArg (fun j => j + S.len) (Nat.zero_add T.len).symm)).trans
    ((isBraidIso_blockCross T.len 0 S.len).trans
      (isBraidIso_eqToIso X (congrArg (fun j => j + T.len) (Nat.zero_add S.len))))

/-- A combination of braids with a power on its right is a combination of braids. -/
theorem whiskerRight [MonoidalPreadditive C] [MonoidalLinear R C] {S T : PTree}
    {g : S.obj X ⟶ T.obj X} (hg : IsBraidComb X R S T g) (U : PTree) :
    IsBraidComb X R (tensor S U) (tensor T U) (g ▷ U.obj X) := by
  have h := ((braiding (R := R) S U).1.comp (hg.whiskerLeft U)).comp (braiding T U).2
  rwa [Category.assoc, ← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id,
    Category.comp_id] at h

/-- The right unitors are combinations of braids. -/
theorem rightUnitor (T : PTree) :
    IsBraidComb X R (tensor T unit) T (ρ_ (T.obj X)).hom ∧
      IsBraidComb X R T (tensor T unit) (ρ_ (T.obj X)).inv := by
  constructor
  · have h := (braiding (X := X) (R := R) T unit).1.comp (leftUnitor T).1
    rwa [braiding_leftUnitor] at h
  · have h := (leftUnitor (X := X) (R := R) T).2.comp (braiding T unit).2
    have e : (λ_ (T.obj X)).inv ≫ (β_ (T.obj X) (𝟙_ C)).inv = (ρ_ (T.obj X)).inv := by
      rw [← cancel_mono (β_ (T.obj X) (𝟙_ C)).hom, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, braiding_tensorUnit_right]
      simp
    rwa [e] at h

/-- A combination of braids between two powers `X^{⊗n}` is in the span of the braids. -/
theorem mem_span_range_rep {n : ℕ} {g : tensorPow X n ⟶ tensorPow X n}
    (h : IsBraidComb X R (pow n) (pow n) g) :
    g ∈ Submodule.span R (Set.range fun b => (rep X n b).hom) := by
  have h' : g ∈ braidSpan X R n n := by simpa [IsBraidComb, norm] using h
  refine Submodule.span_le.2 ?_ h'
  rintro _ ⟨e, he, rfl⟩
  cases he with
  | of g hg =>
    obtain ⟨b, rfl⟩ := hg
    exact Submodule.subset_span ⟨b, rfl⟩

end IsBraidComb

end PTree

end Homfly
