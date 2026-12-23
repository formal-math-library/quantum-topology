/-
Augmentations carried to an object covered by a family of retractions.
-/
import Canon.Lemmas.Bicategory.Presemisimple.DirectSum
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Square

/-!
# Augmentations and families of retractions

Let `1 : Z ⟶ Z` be split by composites through objects `X i` with augmented endomorphisms. If the
composites `X i ⟶ Z ⟶ X j` are compatible, the object `Z` gets an augmentation for which all
the 1-morphisms of the family are compatible; it is an algebra augmentation when those of the
`X i` are.

## Main definitions and results

* `HigherFusion.Reduction.retractAug`: the augmentation of `Z`.
* `HigherFusion.Reduction.compat_retractAug_left`, `HigherFusion.Reduction.compat_retractAug_right`:
  the family is compatible.
* `HigherFusion.Reduction.IsAlgebra.of_family`: it is an algebra augmentation.
-/

universe w w' v u

open CategoryTheory Bicategory

namespace HigherFusion.Reduction

/-- An augmentation of an endomorphism with multiplication and unit that respects both. -/
structure IsAlgebra {D : Type u} [Bicategory.{w', v} D] {X : D} {t : X ⟶ X} (μ : t ≫ t ⟶ t)
    (η : 𝟙 X ⟶ t) (ε : t ⟶ 𝟙 X) : Prop where
  /-- The augmentation respects the unit. -/
  one : η ≫ ε = 𝟙 _
  /-- The augmentation respects the multiplication. -/
  mul : μ ≫ ε = t ◁ ε ≫ (ρ_ t).hom ≫ ε

/-- A unit and a multiplication commuting with a square. -/
structure IsMonadNatural {D : Type u} [Bicategory.{w', v} D] {X Y : D} {tX : X ⟶ X}
    {tY : Y ⟶ Y} (μX : tX ≫ tX ⟶ tX) (ηX : 𝟙 X ⟶ tX) (μY : tY ≫ tY ⟶ tY) (ηY : 𝟙 Y ⟶ tY)
    {F : X ⟶ Y} (σ : F ≫ tY ≅ tX ≫ F) : Prop where
  /-- The square respects the units. -/
  one : F ◁ ηY ≫ σ.hom = (ρ_ F).hom ≫ (λ_ F).inv ≫ ηX ▷ F
  /-- The square respects the multiplications. -/
  mul : F ◁ μY ≫ σ.hom = (α_ F tY tY).inv ≫ σ.hom ▷ tY ≫ (α_ tX F tY).hom ≫ tX ◁ σ.hom ≫
    (α_ tX tX F).inv ≫ μX ▷ F

variable (k : Type w) [Field k] {D : Type u} [Bicategory.{w', v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]
  {ι : Type} [Fintype ι] {X : ι → D} {Z : D} (F : ∀ i, X i ⟶ Z) (G : ∀ i, Z ⟶ X i)
  (s : ∀ i, 𝟙 Z ⟶ G i ≫ F i) (r : ∀ i, G i ≫ F i ⟶ 𝟙 Z)

include k in
/-- A 2-morphism is determined by its composites after the members of a covering family. -/
theorem eq_of_family (hsr : ∑ i, s i ≫ r i = 𝟙 _) {W : D} {p q : Z ⟶ W} {x y : p ⟶ q}
    (h : ∀ i, F i ◁ x = F i ◁ y) : x = y := by
  have key : ∀ z : p ⟶ q, z = ∑ i, (λ_ p).inv ≫ s i ▷ p ≫ (α_ _ _ _).hom ≫
      G i ◁ F i ◁ z ≫ (α_ _ _ _).inv ≫ r i ▷ q ≫ (λ_ q).hom := by
    intro z
    have hz : ∀ i, (λ_ p).inv ≫ s i ▷ p ≫ (α_ _ _ _).hom ≫ G i ◁ F i ◁ z ≫
        (α_ _ _ _).inv ≫ r i ▷ q ≫ (λ_ q).hom =
        ((λ_ p).inv ≫ 𝟙 Z ◁ z) ≫ (s i ≫ r i) ▷ q ≫ (λ_ q).hom := fun i => by
      calc _ = (λ_ p).inv ≫ (s i ▷ p ≫ (G i ≫ F i) ◁ z) ≫ r i ▷ q ≫ (λ_ q).hom := by bicategory
        _ = _ := by rw [← whisker_exchange, comp_whiskerRight]; simp only [Category.assoc]
    simp only [hz]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp,
      ← LocallyLinear.sum_whiskerRight k Finset.univ, hsr]
    simp
  rw [key x, key y]
  simp only [h]

variable {t : ∀ i, X i ⟶ X i} {tZ : Z ⟶ Z} (ε : ∀ i, t i ⟶ 𝟙 (X i))
  (σF : ∀ i, F i ≫ tZ ≅ t i ≫ F i) (σG : ∀ i, G i ≫ t i ≅ tZ ≫ G i)

/-- One term of the transported augmentation. -/
def retractTerm (i : ι) : tZ ⟶ 𝟙 Z :=
  𝟙 tZ ⊗≫ tZ ◁ s i ⊗≫ (σG i).inv ▷ F i ⊗≫ (G i ◁ ε i ≫ (ρ_ (G i)).hom) ▷ F i ⊗≫ r i

/-- The augmentation of the covered object. -/
noncomputable def retractAug : tZ ⟶ 𝟙 Z :=
  ∑ i, retractTerm F G s r ε σG i

variable (hc : ∀ i j, Compat (ε i) (ε j) (pasteSquare (σF i) (σG j)))
  (hs : ∀ i, IsNatural (idSquare tZ) (pasteSquare (σG i) (σF i)) (s i))
  (hsr : ∑ i, s i ≫ r i = 𝟙 _)

include k hc hsr in
/-- The members of the family are compatible. -/
theorem compat_retractAug_left (j : ι) :
    Compat (ε j) (retractAug F G s r ε σG) (σF j) := by
  have key : ∀ i, F j ◁ retractTerm F G s r ε σG i =
      ((σF j).hom ≫ ε j ▷ F j ≫ (λ_ (F j)).hom ≫ (ρ_ (F j)).inv) ≫ F j ◁ (s i ≫ r i) := by
    intro i
    have h := hc j i
    unfold Compat at h
    simp only [pasteSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom] at h
    unfold retractTerm
    calc _ = 𝟙 _ ⊗≫ F j ◁ tZ ◁ s i ⊗≫ F j ◁ (σG i).inv ▷ F i ⊗≫
          ((F j ≫ G i) ◁ ε i ≫ (ρ_ (F j ≫ G i)).hom) ▷ F i ⊗≫ F j ◁ r i := by bicategory
      _ = 𝟙 _ ⊗≫ F j ◁ tZ ◁ s i ⊗≫ F j ◁ ((σG i).inv ≫ (σG i).hom) ▷ F i ⊗≫
          ((σF j).hom ▷ (G i) ⊗≫ ε j ▷ (F j ≫ G i) ⊗≫ 𝟙 (F j ≫ G i)) ▷ F i ⊗≫
            F j ◁ r i := by
          rw [h]; bicategory
      _ = 𝟙 _ ⊗≫ ((F j ≫ tZ) ◁ s i ≫ (σF j).hom ▷ (G i ≫ F i)) ⊗≫
          ε j ▷ (F j ≫ G i ≫ F i) ⊗≫ F j ◁ r i := by rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ (σF j).hom ⊗≫ ((t j ≫ F j) ◁ s i ≫
          ((α_ _ _ _).hom ≫ ε j ▷ (F j ≫ G i ≫ F i))) ⊗≫ F j ◁ r i := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (σF j).hom ⊗≫ (t j ◁ (F j ◁ s i) ≫ ε j ▷ (F j ≫ G i ≫ F i)) ⊗≫
          F j ◁ r i := by bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  unfold Compat retractAug
  rw [LocallyLinear.whiskerLeft_sum k]
  simp only [key]
  rw [← Preadditive.comp_sum, ← LocallyLinear.whiskerLeft_sum k, hsr]
  simp [Category.assoc]

include k hc hsr hs in
/-- The retractions are compatible. -/
theorem compat_retractAug_right (j : ι) :
    Compat (retractAug F G s r ε σG) (ε j) (σG j) := by
  have key : ∀ i, retractTerm F G s r ε σG i ▷ G j ≫ (λ_ (G j)).hom =
      ((σG j).inv ≫ G j ◁ ε j ≫ (ρ_ (G j)).hom) ≫
        ((λ_ (G j)).inv ≫ (s i ≫ r i) ▷ G j ≫ (λ_ (G j)).hom) := by
    intro i
    have h := hc i j
    unfold Compat at h
    have h' : ε i ▷ (F i ≫ G j) ≫ (λ_ (F i ≫ G j)).hom =
        (pasteSquare (σF i) (σG j)).inv ≫ (F i ≫ G j) ◁ ε j ≫ (ρ_ (F i ≫ G j)).hom := by
      rw [h, Iso.inv_hom_id_assoc]
    simp only [pasteSquare, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
      whiskerRightIso_inv] at h'
    have hn : tZ ◁ s i ⊗≫ (σG i).inv ▷ F i ⊗≫ G i ◁ (σF i).inv ⊗≫ 𝟙 ((G i ≫ F i) ≫ tZ) =
        (idSquare tZ).inv ≫ s i ▷ tZ := by
      rw [← cancel_mono (pasteSquare (σG i) (σF i)).hom, Category.assoc, hs i,
        Iso.inv_hom_id_assoc]
      unfold pasteSquare
      simp [bicategoricalComp]
    unfold retractTerm
    calc _ = 𝟙 _ ⊗≫ tZ ◁ s i ▷ G j ⊗≫ (σG i).inv ▷ F i ▷ G j ⊗≫
          G i ◁ (ε i ▷ (F i ≫ G j) ≫ (λ_ (F i ≫ G j)).hom) ⊗≫ r i ▷ G j ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (tZ ◁ s i ⊗≫ (σG i).inv ▷ F i ⊗≫ G i ◁ (σF i).inv ⊗≫
          𝟙 ((G i ≫ F i) ≫ tZ)) ▷ G j ⊗≫
          (G i ≫ F i) ◁ ((σG j).inv ≫ G j ◁ ε j ≫ (ρ_ (G j)).hom) ⊗≫
          r i ▷ G j ⊗≫ 𝟙 _ := by rw [h']; bicategory
      _ = 𝟙 _ ⊗≫ (s i ▷ (tZ ≫ G j) ≫
          (G i ≫ F i) ◁ ((σG j).inv ≫ G j ◁ ε j ≫ (ρ_ (G j)).hom)) ⊗≫
          r i ▷ G j ⊗≫ 𝟙 _ := by
          rw [hn]; simp only [idSquare, Iso.trans_inv, Iso.symm_inv]; bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory
  unfold Compat
  rw [← Iso.inv_comp_eq]
  unfold retractAug
  rw [LocallyLinear.sum_whiskerRight k, Preadditive.sum_comp]
  simp only [key]
  rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    ← LocallyLinear.sum_whiskerRight k, hsr]
  simp

omit [Fintype ι] [∀ a b : D, Preadditive (a ⟶ b)] in
/-- After a compatible 1-morphism out of an algebra the target satisfies the algebra laws. -/
theorem IsAlgebra.whisker {U V : D} {tU : U ⟶ U} {tV : V ⟶ V} {μU : tU ≫ tU ⟶ tU}
    {ηU : 𝟙 U ⟶ tU} {μV : tV ≫ tV ⟶ tV} {ηV : 𝟙 V ⟶ tV} {εU : tU ⟶ 𝟙 U} {εV : tV ⟶ 𝟙 V}
    {f : U ⟶ V} {σ : f ≫ tV ≅ tU ≫ f} (hU : IsAlgebra μU ηU εU)
    (hσ : IsMonadNatural μU ηU μV ηV σ) (hf : Compat εU εV σ) :
    f ◁ (ηV ≫ εV) = f ◁ 𝟙 _ ∧ f ◁ (μV ≫ εV) = f ◁ (tV ◁ εV ≫ (ρ_ tV).hom ≫ εV) := by
  have e : f ◁ εV = σ.hom ≫ εU ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv := by
    rw [← Category.assoc (εU ▷ f), ← Category.assoc σ.hom]
    exact (Iso.eq_comp_inv (ρ_ f)).2 hf
  constructor
  · rw [Bicategory.whiskerLeft_comp, e, ← Category.assoc, hσ.one]
    simp only [Category.assoc, ← comp_whiskerRight_assoc, hU.one]
    simp
  · have h₁ : f ◁ (tV ◁ εV) = 𝟙 _ ⊗≫ σ.hom ▷ tV ⊗≫ tU ◁ (f ◁ εV) ⊗≫ σ.inv ▷ 𝟙 V ⊗≫ 𝟙 _ := by
      symm
      calc _ = 𝟙 _ ⊗≫ (σ.hom ▷ tV ≫ (tU ≫ f) ◁ εV) ⊗≫ σ.inv ▷ 𝟙 V ⊗≫ 𝟙 _ := by bicategory
        _ = 𝟙 _ ⊗≫ ((f ≫ tV) ◁ εV ≫ (σ.hom ≫ σ.inv) ▷ 𝟙 V) ⊗≫ 𝟙 _ := by
            rw [← whisker_exchange, comp_whiskerRight]; bicategory
        _ = _ := by rw [Iso.hom_inv_id]; bicategory
    calc f ◁ (μV ≫ εV) = (f ◁ μV ≫ σ.hom) ≫ εU ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv := by
          rw [Bicategory.whiskerLeft_comp, e, Category.assoc]
      _ = (α_ f tV tV).inv ≫ σ.hom ▷ tV ≫ (α_ tU f tV).hom ≫ tU ◁ σ.hom ≫
          (α_ tU tU f).inv ≫ (μU ≫ εU) ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv := by
          rw [hσ.mul]; simp
      _ = 𝟙 _ ⊗≫ σ.hom ▷ tV ⊗≫ tU ◁ (σ.hom ≫ εU ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv) ⊗≫
          εU ▷ f ⊗≫ 𝟙 _ := by rw [hU.mul]; bicategory
      _ = 𝟙 _ ⊗≫ σ.hom ▷ tV ⊗≫ tU ◁ (f ◁ εV) ⊗≫ (σ.inv ≫ σ.hom) ▷ 𝟙 V ⊗≫
          εU ▷ f ⊗≫ 𝟙 _ := by rw [← e, Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 (f ≫ tV ≫ tV) ⊗≫ σ.hom ▷ tV ⊗≫ tU ◁ (f ◁ εV) ⊗≫ σ.inv ▷ 𝟙 V ⊗≫
          𝟙 (f ≫ tV ≫ 𝟙 V)) ⊗≫ (σ.hom ≫ εU ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv) ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by rw [← h₁, ← e]; bicategory

include k hsr in
/-- An object covered by compatible 1-morphisms out of algebras is an algebra. -/
theorem IsAlgebra.of_family {μ : ∀ i, t i ≫ t i ⟶ t i} {η : ∀ i, 𝟙 (X i) ⟶ t i}
    {μZ : tZ ≫ tZ ⟶ tZ} {ηZ : 𝟙 Z ⟶ tZ} {εZ : tZ ⟶ 𝟙 Z}
    (hσ : ∀ i, IsMonadNatural (μ i) (η i) μZ ηZ (σF i))
    (h : ∀ i, IsAlgebra (μ i) (η i) (ε i)) (hf : ∀ i, Compat (ε i) εZ (σF i)) :
    IsAlgebra μZ ηZ εZ :=
  ⟨eq_of_family k F G s r hsr fun i => ((h i).whisker (hσ i) (hf i)).1,
    eq_of_family k F G s r hsr fun i => ((h i).whisker (hσ i) (hf i)).2⟩

end HigherFusion.Reduction
