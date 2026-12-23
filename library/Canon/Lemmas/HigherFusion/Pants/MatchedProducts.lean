/-
Braided functors from isomorphisms that match products.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Functors that match products

Let `H : B ⥤ B'` be a functor between monoidal categories with isomorphisms
`δ : H a ⊗ H b ≅ H (a ⊗ b)`. Products `m : a ⊗ b ≅ c` and `m' : a' ⊗ b' ≅ c'` match if `δ` carries
one to the other. If enough products match, the laws of a braided functor follow from laws of
association, of the units and of the braiding for these products.

* `HigherFusion.Pants.Matches`: matching products.
* `HigherFusion.Pants.coreMonoidal`: a functor that matches enough products is monoidal.
-/

universe v w v' w'

open CategoryTheory MonoidalCategory

noncomputable section

namespace HigherFusion.Pants

variable {B : Type w} [Category.{v} B] [MonoidalCategory B]
  {B' : Type w'} [Category.{v'} B'] [MonoidalCategory B'] {H : B ⥤ B'}
  (δ : H.prod H ⋙ tensor B' ≅ tensor B ⋙ H)

/-- The isomorphism at a pair of objects. -/
def muIso (a b : B) : H.obj a ⊗ H.obj b ≅ H.obj (a ⊗ b) :=
  δ.app (a, b)

@[reassoc]
theorem muIso_naturality {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    (H.map f ⊗ₘ H.map g) ≫ (muIso δ a' b').hom = (muIso δ a b).hom ≫ H.map (f ⊗ₘ g) :=
  δ.hom.naturality (Prod.mkHom f g)

/-- The products `m` and `m'` match along the isomorphisms `i`, `j` and `k`. -/
def Matches {a b c : B} {a' b' c' : B'} (i : H.obj a ≅ a') (j : H.obj b ≅ b') (k : H.obj c ≅ c')
    (m : a ⊗ b ≅ c) (m' : a' ⊗ b' ≅ c') : Prop :=
  (muIso δ a b).hom ≫ H.map m.hom ≫ k.hom = (i.hom ⊗ₘ j.hom) ≫ m'.hom

variable {δ}

/-- Products match if they do so after a change of their factors and their value. -/
theorem matches_iff {a b c p q r : B} {a' b' c' p' q' r' : B'} {i : H.obj a ≅ a'} {j : H.obj b ≅ b'}
    {k : H.obj c ≅ c'} {m : a ⊗ b ≅ c} {m' : a' ⊗ b' ≅ c'} {i₀ : H.obj p ≅ p'} {j₀ : H.obj q ≅ q'}
    {k₀ : H.obj r ≅ r'} {m₀ : p ⊗ q ≅ r} {m₀' : p' ⊗ q' ≅ r'} (f : p ≅ a) (g : q ≅ b) (n : r ≅ c)
    {f' : p' ≅ a'} {g' : q' ≅ b'} {n' : r' ≅ c'} (hf : i₀.hom ≫ f'.hom = H.map f.hom ≫ i.hom)
    (hg : j₀.hom ≫ g'.hom = H.map g.hom ≫ j.hom) (hn : k₀.hom ≫ n'.hom = H.map n.hom ≫ k.hom)
    (hm : m₀.hom ≫ n.hom = (f.hom ⊗ₘ g.hom) ≫ m.hom)
    (hm' : m₀'.hom ≫ n'.hom = (f'.hom ⊗ₘ g'.hom) ≫ m'.hom) :
    Matches δ i₀ j₀ k₀ m₀ m₀' ↔ Matches δ i j k m m' := by
  have h₁ : ((muIso δ p q).hom ≫ H.map m₀.hom ≫ k₀.hom) ≫ n'.hom =
      (H.map f.hom ⊗ₘ H.map g.hom) ≫ (muIso δ a b).hom ≫ H.map m.hom ≫ k.hom := by
    rw [muIso_naturality_assoc, ← H.map_comp_assoc, ← hm, H.map_comp_assoc]
    simp only [Category.assoc, hn]
  have h₂ : ((i₀.hom ⊗ₘ j₀.hom) ≫ m₀'.hom) ≫ n'.hom =
      (H.map f.hom ⊗ₘ H.map g.hom) ≫ (i.hom ⊗ₘ j.hom) ≫ m'.hom := by
    rw [Category.assoc, hm', tensorHom_comp_tensorHom_assoc, hf, hg,
      tensorHom_comp_tensorHom_assoc]
  rw [Matches, Matches, ← cancel_mono n'.hom, h₁, h₂, cancel_epi]

variable (δ) in
/-- The law of association at three objects. -/
def AssocAt (a b c : B) : Prop :=
  (muIso δ a b).hom ▷ H.obj c ≫ (muIso δ (a ⊗ b) c).hom ≫ H.map (α_ a b c).hom =
    (α_ (H.obj a) (H.obj b) (H.obj c)).hom ≫ H.obj a ◁ (muIso δ b c).hom ≫
      (muIso δ a (b ⊗ c)).hom

/-- The law of association holds at the factors of matching products. -/
theorem assocAt_of_matches {a b c p q r : B} {a' b' c' p' q' r' : B'} {ia : H.obj a ≅ a'}
    {ib : H.obj b ≅ b'} {ic : H.obj c ≅ c'} {ip : H.obj p ≅ p'} {iq : H.obj q ≅ q'}
    {ir : H.obj r ≅ r'} {m₁ : a ⊗ b ≅ p} {n₁ : p ⊗ c ≅ r} {m₂ : b ⊗ c ≅ q} {n₂ : a ⊗ q ≅ r}
    {m₁' : a' ⊗ b' ≅ p'} {n₁' : p' ⊗ c' ≅ r'} {m₂' : b' ⊗ c' ≅ q'} {n₂' : a' ⊗ q' ≅ r'}
    (h : (α_ a b c).hom ≫ a ◁ m₂.hom ≫ n₂.hom = m₁.hom ▷ c ≫ n₁.hom)
    (h' : (α_ a' b' c').hom ≫ a' ◁ m₂'.hom ≫ n₂'.hom = m₁'.hom ▷ c' ≫ n₁'.hom)
    (hm₁ : Matches δ ia ib ip m₁ m₁') (hn₁ : Matches δ ip ic ir n₁ n₁')
    (hm₂ : Matches δ ib ic iq m₂ m₂') (hn₂ : Matches δ ia iq ir n₂ n₂') : AssocAt δ a b c := by
  have e₁ : (muIso δ a b).hom ≫ H.map m₁.hom ≫ ip.hom = (ia.hom ⊗ₘ ib.hom) ≫ m₁'.hom := hm₁
  have e₂ : (muIso δ p c).hom ≫ H.map n₁.hom ≫ ir.hom = (ip.hom ⊗ₘ ic.hom) ≫ n₁'.hom := hn₁
  have e₃ : (muIso δ b c).hom ≫ H.map m₂.hom ≫ iq.hom = (ib.hom ⊗ₘ ic.hom) ≫ m₂'.hom := hm₂
  have e₄ : (muIso δ a q).hom ≫ H.map n₂.hom ≫ ir.hom = (ia.hom ⊗ₘ iq.hom) ≫ n₂'.hom := hn₂
  rw [AssocAt, ← cancel_mono (H.map (a ◁ m₂.hom) ≫ H.map n₂.hom ≫ ir.hom)]
  have l : (muIso δ a b).hom ▷ H.obj c ≫ (muIso δ (a ⊗ b) c).hom ≫ H.map (m₁.hom ▷ c) ≫
      H.map n₁.hom ≫ ir.hom = ((ia.hom ⊗ₘ ib.hom) ⊗ₘ ic.hom) ≫ m₁'.hom ▷ c' ≫ n₁'.hom := by
    rw [← tensorHom_id m₁.hom, ← muIso_naturality_assoc, e₂, H.map_id, ← tensorHom_id,
      ← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc]
    simp only [Category.id_comp, Category.comp_id, Category.assoc, e₁]
  have r : H.obj a ◁ (muIso δ b c).hom ≫ (muIso δ a (b ⊗ c)).hom ≫ H.map (a ◁ m₂.hom) ≫
      H.map n₂.hom ≫ ir.hom = (ia.hom ⊗ₘ ib.hom ⊗ₘ ic.hom) ≫ a' ◁ m₂'.hom ≫ n₂'.hom := by
    rw [← id_tensorHom a m₂.hom, ← muIso_naturality_assoc, e₄, H.map_id, ← id_tensorHom,
      ← id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc]
    simp only [Category.id_comp, Category.comp_id, Category.assoc, e₃]
  simp only [Category.assoc]
  rw [r, ← associator_naturality_assoc, h', ← l, ← H.map_comp_assoc, ← H.map_comp_assoc,
    Category.assoc, h, H.map_comp_assoc]

/-- The law of association passes along isomorphisms. -/
theorem AssocAt.of_iso {a b c a₁ b₁ c₁ : B} (h : AssocAt δ a b c) (i : a ≅ a₁) (j : b ≅ b₁)
    (k : c ≅ c₁) : AssocAt δ a₁ b₁ c₁ := by
  refine assocAt_of_matches (ia := H.mapIso i.symm) (ib := H.mapIso j.symm) (ic := H.mapIso k.symm)
    (ip := Iso.refl _) (iq := Iso.refl _) (ir := Iso.refl _)
    (m₁ := i.symm ⊗ᵢ j.symm) (n₁ := (Iso.refl _ ⊗ᵢ k.symm) ≪≫ α_ _ _ _)
    (m₂ := j.symm ⊗ᵢ k.symm) (n₂ := i.symm ⊗ᵢ Iso.refl _)
    (m₁' := muIso δ a b) (n₁' := muIso δ (a ⊗ b) c ≪≫ H.mapIso (α_ a b c)) (m₂' := muIso δ b c)
    (n₂' := muIso δ a (b ⊗ c)) ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [MonoidalCategory.tensorIso_hom, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
      ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, Category.comp_id, associator_naturality]
  · simpa using h.symm
  · simp [Matches, ← muIso_naturality]
  · simp only [Matches, Iso.trans_hom, MonoidalCategory.tensorIso_hom, Iso.refl_hom, H.map_comp,
      Category.assoc, ← muIso_naturality_assoc]
    simp
  · simp [Matches, ← muIso_naturality]
  · simp only [Matches, MonoidalCategory.tensorIso_hom, Iso.refl_hom, ← muIso_naturality_assoc]
    simp

variable (δ) in
/-- The left unit law at an object. -/
def LeftUnitAt (ε : 𝟙_ B' ≅ H.obj (𝟙_ B)) (a : B) : Prop :=
  (λ_ (H.obj a)).hom = ε.hom ▷ H.obj a ≫ (muIso δ (𝟙_ B) a).hom ≫ H.map (λ_ a).hom

variable (δ) in
/-- The right unit law at an object. -/
def RightUnitAt (ε : 𝟙_ B' ≅ H.obj (𝟙_ B)) (a : B) : Prop :=
  (ρ_ (H.obj a)).hom = H.obj a ◁ ε.hom ≫ (muIso δ a (𝟙_ B)).hom ≫ H.map (ρ_ a).hom

variable (δ) in
/-- The braiding is preserved at two objects. -/
def BraidingAt [BraidedCategory B] [BraidedCategory B'] (a b : B) : Prop :=
  (muIso δ a b).hom ≫ H.map (β_ a b).hom = (β_ (H.obj a) (H.obj b)).hom ≫ (muIso δ b a).hom

/-- The braiding is preserved at the factors of matching products. -/
theorem braiding_of_matches [BraidedCategory B] [BraidedCategory B'] {a b r : B} {a' b' r' : B'}
    {ia : H.obj a ≅ a'} {ib : H.obj b ≅ b'} {ir : H.obj r ≅ r'} {m : a ⊗ b ≅ r} {n : b ⊗ a ≅ r}
    {m' : a' ⊗ b' ≅ r'} {n' : b' ⊗ a' ≅ r'} (h : m.hom = (β_ a b).hom ≫ n.hom)
    (h' : m'.hom = (β_ a' b').hom ≫ n'.hom) (hm : Matches δ ia ib ir m m')
    (hn : Matches δ ib ia ir n n') : BraidingAt δ a b := by
  have e₁ : (muIso δ a b).hom ≫ H.map m.hom ≫ ir.hom = (ia.hom ⊗ₘ ib.hom) ≫ m'.hom := hm
  have e₂ : (muIso δ b a).hom ≫ H.map n.hom ≫ ir.hom = (ib.hom ⊗ₘ ia.hom) ≫ n'.hom := hn
  rw [BraidingAt, ← cancel_mono (H.map n.hom ≫ ir.hom)]
  simp only [Category.assoc]
  rw [← H.map_comp_assoc, ← h, e₁, e₂, h', BraidedCategory.braiding_naturality_assoc]

/-- That the braiding is preserved passes along isomorphisms. -/
theorem BraidingAt.of_iso [BraidedCategory B] [BraidedCategory B'] {a b c d : B}
    (h : BraidingAt δ a b) (i : a ≅ c) (j : b ≅ d) : BraidingAt δ c d := by
  have h' : (muIso δ a b).hom ≫ H.map (β_ a b).hom =
    (β_ (H.obj a) (H.obj b)).hom ≫ (muIso δ b a).hom := h
  rw [BraidingAt, ← cancel_epi (H.map i.hom ⊗ₘ H.map j.hom), muIso_naturality_assoc, ← H.map_comp,
    BraidedCategory.braiding_naturality, H.map_comp, reassoc_of% h',
    BraidedCategory.braiding_naturality_assoc, muIso_naturality]

/-- **Functors that match enough products are monoidal.** -/
def coreMonoidal (ε : 𝟙_ B' ≅ H.obj (𝟙_ B)) (assoc : ∀ a b c, AssocAt δ a b c)
    (left : ∀ a, LeftUnitAt δ ε a) (right : ∀ a, RightUnitAt δ ε a) : H.CoreMonoidal where
  εIso := ε
  μIso a b := muIso δ a b
  μIso_hom_natural_left f c := by
    have e := muIso_naturality δ f (𝟙 c)
    rwa [H.map_id, tensorHom_id, tensorHom_id] at e
  μIso_hom_natural_right c f := by
    have e := muIso_naturality δ (𝟙 c) f
    rwa [H.map_id, id_tensorHom, id_tensorHom] at e
  associativity := assoc
  left_unitality := left
  right_unitality := right

end HigherFusion.Pants
