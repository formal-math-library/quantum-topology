/-
Linear structure and splittings of equivariant 1-morphisms.
-/
import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ModificationLinear
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Basic
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SplitTransformation
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Categories of equivariant 1-morphisms

For a weak action by linear pseudofunctors the compatible 2-morphisms form subspaces, so the
categories of 1-morphisms of equivariant objects are linear.  A matrix of compatible 2-morphisms
that splits through one 1-morphism cuts out an equivariant 1-morphism; hence idempotents split and
finite biproducts exist as soon as they do downstairs.

* `HigherFusion.Reduction.MergeData.Equivariant.homPreadditive`,
  `HigherFusion.Reduction.MergeData.Equivariant.homLinear`: the linear structure.
* `HigherFusion.Reduction.MergeData.Equivariant.exists_cut`: the cut of a split matrix.
* `HigherFusion.Reduction.MergeData.Equivariant.isIdempotentComplete_hom`,
  `HigherFusion.Reduction.MergeData.Equivariant.hasFiniteBiproducts_hom`: consequences.
-/

universe t w w₁ v₁ u₁

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction

variable (k : Type w) [Field k] {M : Type u₁} [Bicategory.{w₁, v₁} M]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M]

include k in
/-- The modification law passes to finite sums of retracts. -/
theorem squareComm_of_legs_family {a b a' b' : M} {x y : a ⟶ b} {x' y' : a' ⟶ b'} {ι : Type*}
    [Fintype ι] {u : a ⟶ a'} {v : b ⟶ b'} {u₂ : ι → (a ⟶ a')} {v₂ : ι → (b ⟶ b')}
    {n : u ≫ x' ≅ x ≫ v} {m : u ≫ y' ≅ y ≫ v} {n' : ∀ j, u₂ j ≫ x' ≅ x ≫ v₂ j}
    {m' : ∀ j, u₂ j ≫ y' ≅ y ≫ v₂ j} {σ : x ⟶ y} {σ' : x' ⟶ y'} {s : ∀ j, u ⟶ u₂ j}
    {t : ∀ j, v ⟶ v₂ j} {r : ∀ j, v₂ j ⟶ v} (htr : ∑ j, t j ≫ r j = 𝟙 v)
    (hn : ∀ j, LegsComm n (n' j) (s j) (t j)) (hm : ∀ j, LegsComm m (m' j) (s j) (t j))
    (h : ∀ j, SquareComm (n' j) (m' j) σ σ') : SquareComm n m σ σ' := by
  have he : ∑ j, y ◁ t j ≫ y ◁ r j = 𝟙 (y ≫ v) := by
    simp only [← whiskerLeft_comp]
    rw [← whiskerLeft_finset_sum k, htr, whiskerLeft_id]
  unfold SquareComm
  rw [← Category.comp_id (u ◁ σ' ≫ m.hom), ← Category.comp_id (n.hom ≫ σ ▷ v), ← he,
    Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have e := congrArg (· ≫ y ◁ r j) (SquareComm.eq_after_legs (hn j) (hm j) (h j))
  simpa only [Category.assoc] using e

include k in
omit [LocallyLinear k M] in
/-- A linear pseudofunctor sends finite sums of 2-morphisms to sums. -/
theorem map₂_finset_sum (P : M ⥤ᵖ M) [P.IsLinear k] {x y : M} {f g : x ⟶ y} {ι : Type*}
    (s : Finset ι) (η : ι → (f ⟶ g)) : P.map₂ (∑ j ∈ s, η j) = ∑ j ∈ s, P.map₂ (η j) := by
  have := Pseudofunctor.IsLinear.additive (k := k) (F := P) x y
  exact (P.mapFunctor x y).map_sum η s

namespace Pointed

variable {K : Type t} {T : K → M ⥤ᵖ M} [∀ g, (T g).IsLinear k]

/-- The compatible 2-morphisms form a subspace. -/
def compatSubmodule {X Y : Pointed T} (f f' : X ⟶ Y) : Submodule k (f.hom ⟶ f'.hom) where
  carrier := {γ | IsCompat f f' γ}
  add_mem' {γ δ} hγ hδ g := by
    have := Pseudofunctor.IsLinear.additive (k := k) (F := T g) X.obj Y.obj
    have e : (T g).map₂ (γ + δ) = (T g).map₂ γ + (T g).map₂ δ :=
      ((T g).mapFunctor X.obj Y.obj).map_add
    unfold LegsComm
    rw [e, LocallyLinear.whiskerLeft_add (k := k),
      LocallyLinear.add_whiskerRight (k := k), Preadditive.add_comp, Preadditive.comp_add]
    exact congrArg₂ (· + ·) (hγ g) (hδ g)
  zero_mem' g := by
    have := Pseudofunctor.IsLinear.additive (k := k) (F := T g) X.obj Y.obj
    have e : (T g).map₂ (0 : f.hom ⟶ f'.hom) = 0 :=
      ((T g).mapFunctor X.obj Y.obj).map_zero _ _
    unfold LegsComm
    rw [e, HigherFusion.whiskerLeft_zero k, HigherFusion.zero_whiskerRight k,
      zero_comp, comp_zero]
  smul_mem' c γ hγ g := by
    have := Pseudofunctor.IsLinear.additive (k := k) (F := T g) X.obj Y.obj
    have := Pseudofunctor.IsLinear.linear (k := k) (F := T g) X.obj Y.obj
    have e : (T g).map₂ (c • γ) = c • (T g).map₂ γ :=
      Functor.map_smul ((T g).mapFunctor X.obj Y.obj) c γ
    unfold LegsComm
    rw [e, LocallyLinear.whiskerLeft_smul, LocallyLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul]
    exact congrArg (c • ·) (hγ g)

/-- The square cut out by a split matrix of compatible 2-morphisms. -/
@[simps]
def cutSq {X Y : Pointed T} {ι : Type*} [Fintype ι] (f : ι → (X ⟶ Y)) {q : X.obj ⟶ Y.obj}
    (i : ∀ j, q ⟶ (f j).hom) (p : ∀ j, (f j).hom ⟶ q) (hip : ∑ j, i j ≫ p j = 𝟙 q)
    (he : ∀ j l, IsCompat (f j) (f l) (p j ≫ i l)) (g : K) :
    q ≫ Y.pt g ≅ X.pt g ≫ (T g).map q where
  hom := ∑ j, i j ▷ Y.pt g ≫ ((f j).sq g).hom ≫ X.pt g ◁ (T g).map₂ (p j)
  inv := ∑ j, X.pt g ◁ (T g).map₂ (i j) ≫ ((f j).sq g).inv ≫ p j ▷ Y.pt g
  hom_inv_id := by
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    have h1 (j l : ι) : i j ▷ Y.pt g ≫ ((f j).sq g).hom ≫ X.pt g ◁ (T g).map₂ (p j) ≫
        X.pt g ◁ (T g).map₂ (i l) ≫ ((f l).sq g).inv ≫ p l ▷ Y.pt g =
        ((i j ≫ p j) ≫ i l ≫ p l) ▷ Y.pt g := by
      rw [← whiskerLeft_comp_assoc, ← PrelaxFunctor.map₂_comp, ← reassoc_of% (he j l g),
        Iso.hom_inv_id_assoc]
      simp
    simp only [h1]
    simp only [← finset_sum_whiskerRight k, ← Preadditive.sum_comp, ← Preadditive.comp_sum]
    rw [hip, Category.id_comp, id_whiskerRight]
  inv_hom_id := by
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    have h1 (j l : ι) : X.pt g ◁ (T g).map₂ (i j) ≫ ((f j).sq g).inv ≫ p j ▷ Y.pt g ≫
        i l ▷ Y.pt g ≫ ((f l).sq g).hom ≫ X.pt g ◁ (T g).map₂ (p l) =
        X.pt g ◁ (T g).map₂ ((i j ≫ p j) ≫ i l ≫ p l) := by
      rw [← comp_whiskerRight_assoc, reassoc_of% (he j l g), Iso.inv_hom_id_assoc]
      simp [PrelaxFunctor.map₂_comp]
    simp only [h1]
    simp only [← whiskerLeft_finset_sum k, ← map₂_finset_sum k, ← Preadditive.sum_comp,
      ← Preadditive.comp_sum]
    rw [hip, Category.id_comp, PrelaxFunctor.map₂_id, whiskerLeft_id]

/-- The cut 1-morphism. -/
def cut {X Y : Pointed T} {ι : Type*} [Fintype ι] (f : ι → (X ⟶ Y)) {q : X.obj ⟶ Y.obj}
    (i : ∀ j, q ⟶ (f j).hom) (p : ∀ j, (f j).hom ⟶ q) (hip : ∑ j, i j ≫ p j = 𝟙 q)
    (he : ∀ j l, IsCompat (f j) (f l) (p j ≫ i l)) : X ⟶ Y :=
  ⟨q, cutSq k f i p hip he⟩

/-- The maps into the components are compatible with the cut square. -/
theorem isCompat_cut_i {X Y : Pointed T} {ι : Type*} [Fintype ι] {f : ι → (X ⟶ Y)}
    {q : X.obj ⟶ Y.obj} {i : ∀ j, q ⟶ (f j).hom} {p : ∀ j, (f j).hom ⟶ q}
    (hip : ∑ j, i j ≫ p j = 𝟙 q) (he : ∀ j l, IsCompat (f j) (f l) (p j ≫ i l)) (l : ι) :
    IsCompat (cut k f i p hip he) (f l) (i l) := fun g ↦ by
  change i l ▷ Y.pt g ≫ ((f l).sq g).hom =
    (cutSq k f i p hip he g).hom ≫ X.pt g ◁ (T g).map₂ (i l)
  rw [cutSq_hom]
  simp only [Preadditive.sum_comp, Category.assoc]
  have h1 (j : ι) : i j ▷ Y.pt g ≫ ((f j).sq g).hom ≫ X.pt g ◁ (T g).map₂ (p j) ≫
      X.pt g ◁ (T g).map₂ (i l) = ((i j ≫ p j) ≫ i l) ▷ Y.pt g ≫ ((f l).sq g).hom := by
    rw [← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp, ← he j l g]
    simp
  simp only [h1, ← Preadditive.sum_comp, ← finset_sum_whiskerRight k]
  rw [hip, Category.id_comp]

/-- The maps out of the components are compatible with the cut square. -/
theorem isCompat_cut_p {X Y : Pointed T} {ι : Type*} [Fintype ι] {f : ι → (X ⟶ Y)}
    {q : X.obj ⟶ Y.obj} {i : ∀ j, q ⟶ (f j).hom} {p : ∀ j, (f j).hom ⟶ q}
    (hip : ∑ j, i j ≫ p j = 𝟙 q) (he : ∀ j l, IsCompat (f j) (f l) (p j ≫ i l)) (l : ι) :
    IsCompat (f l) (cut k f i p hip he) (p l) := fun g ↦ by
  change p l ▷ Y.pt g ≫ (cutSq k f i p hip he g).hom =
    ((f l).sq g).hom ≫ X.pt g ◁ (T g).map₂ (p l)
  rw [cutSq_hom]
  simp only [Preadditive.comp_sum]
  have h1 (j : ι) : p l ▷ Y.pt g ≫ i j ▷ Y.pt g ≫ ((f j).sq g).hom ≫
      X.pt g ◁ (T g).map₂ (p j) = ((f l).sq g).hom ≫
        X.pt g ◁ (T g).map₂ (p l ≫ i j ≫ p j) := by
    rw [← comp_whiskerRight_assoc, reassoc_of% (he l j g)]
    simp [PrelaxFunctor.map₂_comp]
  simp only [h1, ← Preadditive.comp_sum, ← whiskerLeft_finset_sum k, ← map₂_finset_sum k]
  rw [hip, Category.comp_id]

end Pointed

namespace MergeData.Equivariant

variable {K : Type} [Mul K] {D : MergeData K M} [∀ g, (D.T g).IsLinear k]

/-- The categories of equivariant 1-morphisms are preadditive. -/
@[instance_reducible]
def homPreadditive (a b : D.Equivariant) : Preadditive (a ⟶ b) where
  homGroup f f' := inferInstanceAs (AddCommGroup (Pointed.compatSubmodule k f.1 f'.1))
  add_comp _ _ _ _ _ _ := Pointed.hom₂_ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := Pointed.hom₂_ext (Preadditive.comp_add _ _ _ _ _ _)

/-- The categories of equivariant 1-morphisms are linear. -/
@[instance_reducible]
def homLinear (a b : D.Equivariant) :
    letI := homPreadditive k a b
    Linear k (a ⟶ b) :=
  letI := homPreadditive k a b
  { homModule := fun f f' ↦ inferInstanceAs (Module k (Pointed.compatSubmodule k f.1 f'.1))
    smul_comp := fun _ _ _ _ _ _ ↦ Pointed.hom₂_ext (Linear.smul_comp _ _ _ _ _ _)
    comp_smul := fun _ _ _ _ _ _ ↦ Pointed.hom₂_ext (Linear.comp_smul _ _ _ _ _ _) }

/-- Equivariant objects form a linear 2-category. -/
theorem locallyLinear [∀ {a b : D.Equivariant} (f f' : a ⟶ b),
      Module.Finite k (f.1.hom ⟶ f'.1.hom)] :
    letI := fun a b : D.Equivariant ↦ homPreadditive k a b
    letI := fun a b : D.Equivariant ↦ homLinear k a b
    LocallyLinear k D.Equivariant := by
  let := fun a b : D.Equivariant ↦ homPreadditive k a b
  let := fun a b : D.Equivariant ↦ homLinear k a b
  exact
    { homFinite := fun a b ↦ ⟨fun f f' ↦
        inferInstanceAs (Module.Finite k (Pointed.compatSubmodule k f.1 f'.1))⟩
      whiskerLeft_add := fun _ _ _ _ _ ↦
        Pointed.hom₂_ext (LocallyLinear.whiskerLeft_add (k := k) _ _ _)
      whiskerLeft_smul := fun _ _ _ _ _ ↦
        Pointed.hom₂_ext (LocallyLinear.whiskerLeft_smul (k := k) _ _ _)
      add_whiskerRight := fun _ _ _ ↦
        Pointed.hom₂_ext (LocallyLinear.add_whiskerRight (k := k) _ _ _)
      smul_whiskerRight := fun _ _ _ ↦
        Pointed.hom₂_ext (LocallyLinear.smul_whiskerRight (k := k) _ _ _) }

/-- A split matrix of compatible 2-morphisms cuts out an equivariant 1-morphism. -/
theorem exists_cut {a b : D.Equivariant} {ι : Type*} [Fintype ι] (f : ι → (a ⟶ b))
    {q : a.obj ⟶ b.obj} (i : ∀ j, q ⟶ (f j).1.hom) (p : ∀ j, (f j).1.hom ⟶ q)
    (hip : ∑ j, i j ≫ p j = 𝟙 q) (he : ∀ j l, Pointed.IsCompat (f j).1 (f l).1 (p j ≫ i l)) :
    ∃ (c : a ⟶ b) (i' : ∀ j, c ⟶ f j) (p' : ∀ j, f j ⟶ c),
      (letI := homPreadditive k a b; ∑ j, i' j ≫ p' j = 𝟙 c) ∧
        ∀ j l, (p' j ≫ i' l).1 = p j ≫ i l := by
  let c := Pointed.cut k (fun j ↦ (f j).1) i p hip he
  let I (j : ι) : c ⟶ (f j).1 := ⟨i j, Pointed.isCompat_cut_i k hip he j⟩
  let P (j : ι) : (f j).1 ⟶ c := ⟨p j, Pointed.isCompat_cut_p k hip he j⟩
  have hc : Mem a b c := by
    rw [mem_iff]
    intro g h u hu
    refine squareComm_of_legs_family k (ι := ι) (r := fun j ↦ (D.T u).map₂ (p j)) ?_
      (fun j ↦ (D.prodTrans hu).naturality_naturality (I j))
      (fun j ↦ (Pointed.ptTrans D.T u).naturality_naturality (I j))
      (fun j ↦ mem_iff.1 (f j).2 hu)
    change ∑ j, (D.T u).map₂ (i j) ≫ (D.T u).map₂ (p j) = 𝟙 _
    simp only [← PrelaxFunctor.map₂_comp, ← map₂_finset_sum k, hip, PrelaxFunctor.map₂_id]
  let := homPreadditive k a b
  refine ⟨⟨c, hc⟩, I, P, Pointed.hom₂_ext ?_, fun _ _ ↦ rfl⟩
  exact (map_sum (Pointed.compatSubmodule k c c).subtype
    (fun j ↦ (⟨i j ≫ p j, (I j ≫ P j).2⟩ : Pointed.compatSubmodule k c c)) _).trans hip

include k in
/-- Idempotent equivariant 2-morphisms split. -/
theorem isIdempotentComplete_hom (a b : D.Equivariant) [IsIdempotentComplete (a.obj ⟶ b.obj)] :
    IsIdempotentComplete (a ⟶ b) where
  idempotents_split f e he := by
    obtain ⟨q, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split f.1.hom e.1
      (congrArg Subtype.val he)
    obtain ⟨c, i', p', h₁, h₂⟩ := exists_cut k (ι := Unit) (fun _ ↦ f) (fun _ ↦ i) (fun _ ↦ p)
      (by simpa using hip) (fun _ _ ↦ by rw [hpi]; exact e.2)
    exact ⟨c, i' (), p' (), by simpa using h₁,
      Pointed.hom₂_ext ((h₂ () ()).trans hpi)⟩

/-- Equivariant 1-morphisms have finite biproducts. -/
theorem hasFiniteBiproducts_hom (a b : D.Equivariant) [HasFiniteBiproducts (a.obj ⟶ b.obj)] :
    letI := homPreadditive k a b
    HasFiniteBiproducts (a ⟶ b) := by
  let := homPreadditive k a b
  refine ⟨fun n ↦ ⟨fun f ↦ ?_⟩⟩
  let F (j : Fin n) : a.obj ⟶ b.obj := (f j).1.hom
  obtain ⟨c, i', p', h₁, h₂⟩ := exists_cut k f (q := ⨁ F) (biproduct.π F) (biproduct.ι F)
    biproduct.total fun j l ↦ by
      by_cases h : j = l
      · subst h
        rw [biproduct.ι_π_self]
        exact Subtype.property (𝟙 (f j).1 : (f j).1 ⟶ (f j).1)
      · rw [biproduct.ι_π_ne F h]
        exact (Pointed.compatSubmodule k (f j).1 (f l).1).zero_mem
  refine HasBiproduct.mk ⟨
    { pt := c
      π := i'
      ι := p'
      ι_π := fun j l ↦ Pointed.hom₂_ext ?_ }, isBilimitOfTotal _ h₁⟩
  refine (h₂ j l).trans ?_
  by_cases h : j = l
  · subst h
    rw [biproduct.ι_π_self, dif_pos rfl]
    rfl
  · rw [biproduct.ι_π_ne F h, dif_neg h]
    rfl

end MergeData.Equivariant

end HigherFusion.Reduction
