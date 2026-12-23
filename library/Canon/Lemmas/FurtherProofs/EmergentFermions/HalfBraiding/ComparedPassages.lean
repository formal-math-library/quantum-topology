/-
Comparing passages by their trivialisations.
-/
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Trivialised

/-!
# Comparing passages by their trivialisations

Two 1-morphisms `p` and `p'` with a common inverse `q`, up to trivialisations of `p ≫ q` and
`p' ≫ q`, are compared by an invertible 2-morphism. Laws for the two trivialisations say how this
comparison commutes with the cells of a half-braiding.

* `FurtherProofs.EmergentFermions.comparison_comp_cell`: the comparison commutes with cells.
* `FurtherProofs.EmergentFermions.squareComm_of_braidingCellOfParts`: if it commutes with the
  cells of braidings, it does so with the squares of the half-braidings.
* `FurtherProofs.EmergentFermions.factorsCell_of_comm` and
  `FurtherProofs.EmergentFermions.eq_of_tensorCell`: comparisons at tensor products.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M]

/-- Cells over composites with an equivalence determine those of the first factor. -/
private theorem core_comp_cancel {a b c a' b' c' : M} {p₀ p₁ : a ⟶ b} {q₀ q₁ : a' ⟶ b'} {g : b ⟶ c}
    {g' : b' ⟶ c'} {W₀ W₁ : a ⟶ c} {V₀ V₁ : a' ⟶ c'} {h : a ⟶ a'} {h' : b ⟶ b'} {h'' : c ⟶ c'}
    {r₀ : W₀ ≅ p₀ ≫ g} {r₁ : W₁ ≅ p₁ ≫ g} {s₀ : V₀ ≅ q₀ ≫ g'} {s₁ : V₁ ≅ q₁ ≫ g'}
    {φ : p₀ ⟶ p₁} {ψ : q₀ ⟶ q₁} {Φ : W₀ ⟶ W₁} {Ψ : V₀ ⟶ V₁} (hΦ : Φ ≫ r₁.hom = r₀.hom ≫ φ ▷ g)
    (hΨ : Ψ ≫ s₁.hom = s₀.hom ≫ ψ ▷ g') {k : c' ⟶ b'} (hg : g' ≫ k ≅ 𝟙 b') (c : g ≫ h'' ≅ h' ≫ g')
    (b₀ : p₀ ≫ h' ≅ h ≫ q₀) (b₁ : p₁ ≫ h' ≅ h ≫ q₁)
    (H : Φ ▷ h'' ≫ (whiskerRightIso r₁ h'' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ c ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso b₁ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ s₁.symm).hom =
      (whiskerRightIso r₀ h'' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ c ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso b₀ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ s₀.symm).hom ≫
          h ◁ Ψ) : φ ▷ h' ≫ b₁.hom = b₀.hom ≫ h ◁ ψ := by
  refine eq_of_whiskerRight hg ?_
  have hΨ' : s₀.inv ≫ Ψ = ψ ▷ g' ≫ s₁.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hΨ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    Category.assoc, ← comp_whiskerRight_assoc, hΦ, ← whiskerLeft_comp, hΨ'] at H
  rw [comp_whiskerRight_assoc, cancel_epi, associator_naturality_left_assoc,
    ← whisker_exchange_assoc] at H
  rw [cancel_epi, cancel_epi, associator_inv_naturality_left_assoc, cancel_epi, whiskerLeft_comp,
    ← associator_naturality_middle_assoc] at H
  rw [comp_whiskerRight, comp_whiskerRight]
  refine (cancel_mono ((α_ h q₁ g').hom ≫ h ◁ s₁.inv)).1 ?_
  rw [Category.assoc, Category.assoc, H]

/-- Cells of two inverses of a 1-morphism commute with their comparison when the trivialisations
commute with the cells. -/
theorem comparison_comp_cell {T T' : M ⥤ᵖ M} {X₀ X₁ : M} {p₀ p₁ : X₀ ⟶ X₁} {q : X₁ ⟶ X₀}
    {θ₀ : p₀ ≫ q ≅ 𝟙 X₀} {θ₁ : p₁ ≫ q ≅ 𝟙 X₀} {ν : p₀ ⟶ p₁} (hν : ν ▷ q ≫ θ₁.hom = θ₀.hom)
    {h : T.obj X₀ ⟶ T'.obj X₀} {h' : T.obj X₁ ⟶ T'.obj X₁} (c : T.map q ≫ h ≅ h' ≫ T'.map q)
    (d : T.map (𝟙 X₀) ≫ h ≅ h ≫ T'.map (𝟙 X₀)) (b₀ : T.map p₀ ≫ h' ≅ h ≫ T'.map p₀)
    (b₁ : T.map p₁ ≫ h' ≅ h ≫ T'.map p₁)
    (H₀ : T.map₂ θ₀.hom ▷ h ≫ d.hom = (whiskerRightIso (T.mapComp p₀ q) h ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ c ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso b₀ _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (T'.mapComp p₀ q).symm).hom ≫ h ◁ T'.map₂ θ₀.hom)
    (H₁ : T.map₂ θ₁.hom ▷ h ≫ d.hom = (whiskerRightIso (T.mapComp p₁ q) h ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ c ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso b₁ _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (T'.mapComp p₁ q).symm).hom ≫ h ◁ T'.map₂ θ₁.hom)
    (hq : Bicategory.IsEquivalence q) :
    T.map₂ ν ▷ h' ≫ b₁.hom = b₀.hom ≫ h ◁ T'.map₂ ν := by
  obtain ⟨k, ⟨η⟩, -⟩ := SymBicatGeneral.isEquivalence_pseudofunctor_map T' hq
  refine core_comp_cancel (r₀ := T.mapComp p₀ q) (r₁ := T.mapComp p₁ q) (s₀ := T'.mapComp p₀ q)
    (s₁ := T'.mapComp p₁ q) (Φ := T.map₂ (ν ▷ q)) (Ψ := T'.map₂ (ν ▷ q)) (by simp) (by simp)
    η.symm c b₀ b₁ ?_
  refine (cancel_mono (whiskerLeftIso h (T'.map₂Iso θ₁)).hom).1 ?_
  rw [Category.assoc, Category.assoc]
  refine (congrArg (_ ≫ ·) H₁.symm).trans ?_
  rw [← comp_whiskerRight_assoc, ← T.map₂_comp, hν, H₀]
  refine congrArg (_ ≫ ·) ((congrArg (fun η => h ◁ T'.map₂ η) hν.symm).trans ?_)
  rw [T'.map₂_comp, whiskerLeft_comp]
  rfl

/-- An invertible 2-morphism passes an equivalence along two squares. -/
theorem exists_squareComm_of_isEquivalence {a b a' b' : M} {u : a ⟶ a'} {v : b ⟶ b'} {x y : a ⟶ b}
    {x' y' : a' ⟶ b'} (hu : Bicategory.IsEquivalence u) (n : u ≫ x' ≅ x ≫ v) (m : u ≫ y' ≅ y ≫ v)
    (σ : x ≅ y) : ∃ σ' : x' ≅ y', SquareComm n m σ.hom σ'.hom := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hu
  obtain ⟨σ', h⟩ := (whiskerLeftIsoEquiv η ε _ _).surjective (n ≪≫ whiskerRightIso σ v ≪≫ m.symm)
  have h' : u ◁ σ'.hom = n.hom ≫ σ.hom ▷ v ≫ m.inv := congrArg Iso.hom h
  exact ⟨σ', by simp [SquareComm, h']⟩

section Braiding

variable {o p q r s t o' p' q' r' s' t' : M} {A : o ⟶ q} {P P' : q ⟶ r} {B : r ⟶ s} {F F' : o ⟶ p}
  {C : p ⟶ t} {H : t ⟶ s} {B' : s ⟶ r} {L : r ⟶ r'} {K : r' ⟶ s'} {m : q ⟶ q'} {Q Q' : q' ⟶ r'}
  {D : o' ⟶ q'} {D' : q' ⟶ o'} {J : o' ⟶ p'} {E : p' ⟶ t'} {F₁ F₁' : t' ⟶ s'}

/-- The cell of a braiding, for single 1-morphisms. -/
def braidingCellOfParts (uB : 𝟙 r ≅ B ≫ B') (ε : D' ≫ D ≅ 𝟙 q') (R : A ≫ P ≫ B ≅ F ≫ C ≫ H)
    (n : m ≫ Q ≅ P ≫ L) (R₁ : D ≫ Q ≫ K ≅ J ≫ E ≫ F₁) :
    F ≫ C ≫ H ≫ B' ≫ L ≫ K ≅ (A ≫ m ≫ D' ≫ J ≫ E) ≫ F₁ :=
  Iso.refl _ ≪⊗≫ whiskerRightIso R.symm (B' ≫ L ≫ K) ≪⊗≫
    whiskerLeftIso (A ≫ P) (whiskerRightIso uB.symm (L ≫ K)) ≪⊗≫
    whiskerLeftIso A (whiskerRightIso n.symm K) ≪⊗≫
    whiskerLeftIso (A ≫ m) (whiskerRightIso ε.symm (Q ≫ K)) ≪⊗≫
    whiskerLeftIso (A ≫ m ≫ D') R₁ ≪⊗≫ Iso.refl _

/-- The cell of a braiding determines the naturality of the half-braiding. -/
theorem squareComm_of_braidingCellOfParts (uB : 𝟙 r ≅ B ≫ B') (ε : D' ≫ D ≅ 𝟙 q')
    {R : A ≫ P ≫ B ≅ F ≫ C ≫ H} {n : m ≫ Q ≅ P ≫ L} {R₁ : D ≫ Q ≫ K ≅ J ≫ E ≫ F₁}
    {R' : A ≫ P' ≫ B ≅ F' ≫ C ≫ H} {n' : m ≫ Q' ≅ P' ≫ L} {R₁' : D ≫ Q' ≫ K ≅ J ≫ E ≫ F₁'}
    {φ : F ⟶ F'} {φ₁ : F₁ ⟶ F₁'} {l : P ⟶ P'} {r : Q ⟶ Q'}
    (hl : A ◁ l ▷ B ≫ R'.hom = R.hom ≫ φ ▷ (C ≫ H))
    (hr : D ◁ r ▷ K ≫ R₁'.hom = R₁.hom ≫ J ◁ E ◁ φ₁)
    (hb : φ ▷ (C ≫ H ≫ B' ≫ L ≫ K) ≫ (braidingCellOfParts uB ε R' n' R₁').hom =
      (braidingCellOfParts uB ε R n R₁).hom ≫ (A ≫ m ≫ D' ≫ J ≫ E) ◁ φ₁)
    {A' : q ⟶ o} (hA : A' ≫ A ≅ 𝟙 q) {K' : s' ⟶ r'} (hK : K ≫ K' ≅ 𝟙 r') :
    SquareComm n n' l r := by
  let X {P : q ⟶ _} {F : o ⟶ p} (R : A ≫ P ≫ B ≅ F ≫ C ≫ H) :
      F ≫ C ≫ H ≫ B' ≫ L ≫ K ≅ A ≫ (P ≫ L) ≫ K :=
    Iso.refl _ ≪⊗≫ whiskerRightIso R.symm (B' ≫ L ≫ K) ≪⊗≫
      whiskerLeftIso (A ≫ P) (whiskerRightIso uB.symm (L ≫ K)) ≪⊗≫ Iso.refl _
  let Y {Q : q' ⟶ r'} {F₁ : t' ⟶ s'} (R₁ : D ≫ Q ≫ K ≅ J ≫ E ≫ F₁) :
      A ≫ (m ≫ Q) ≫ K ≅ (A ≫ m ≫ D' ≫ J ≫ E) ≫ F₁ :=
    Iso.refl _ ≪⊗≫ whiskerLeftIso (A ≫ m) (whiskerRightIso ε.symm (Q ≫ K)) ≪⊗≫
      whiskerLeftIso (A ≫ m ≫ D') R₁ ≪⊗≫ Iso.refl _
  have hX : φ ▷ (C ≫ H ≫ B' ≫ L ≫ K) ≫ (X R').hom = (X R).hom ≫ A ◁ (l ▷ L) ▷ K := by
    have hl' : φ ▷ (C ≫ H) ≫ R'.inv = R.inv ≫ A ◁ l ▷ B := by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← hl, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    simp only [X, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.symm_hom, Iso.refl_hom]
    calc
      _ = 𝟙 _ ⊗≫ (φ ▷ (C ≫ H) ≫ R'.inv) ▷ (B' ≫ L ≫ K) ⊗≫ (A ≫ P') ◁ (uB.inv ▷ (L ≫ K)) ⊗≫
          𝟙 (A ≫ (P' ≫ L) ≫ K) := by bicategory
      _ = 𝟙 _ ⊗≫ R.inv ▷ (B' ≫ L ≫ K) ⊗≫ A ◁ (l ▷ ((B ≫ B') ≫ L ≫ K) ≫
          P' ◁ (uB.inv ▷ (L ≫ K))) ⊗≫ 𝟙 (A ≫ (P' ≫ L) ≫ K) := by
        rw [hl']
        bicategory
      _ = _ := by
        rw [← whisker_exchange]
        bicategory
  have hY : A ◁ (m ◁ r) ▷ K ≫ (Y R₁').hom = (Y R₁).hom ≫ (A ≫ m ≫ D' ≫ J ≫ E) ◁ φ₁ := by
    simp only [Y, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.symm_hom, Iso.refl_hom]
    calc
      _ = 𝟙 _ ⊗≫ (A ≫ m) ◁ (𝟙 _ ◁ (r ▷ K) ≫ ε.inv ▷ (Q' ≫ K)) ⊗≫ (A ≫ m ≫ D') ◁ R₁'.hom ⊗≫
          𝟙 ((A ≫ m ≫ D' ≫ J ≫ E) ≫ F₁') := by bicategory
      _ = 𝟙 _ ⊗≫ (A ≫ m) ◁ (ε.inv ▷ (Q ≫ K)) ⊗≫ (A ≫ m ≫ D') ◁ (D ◁ r ▷ K ≫ R₁'.hom) ⊗≫
          𝟙 ((A ≫ m ≫ D' ≫ J ≫ E) ≫ F₁') := by
        rw [whisker_exchange]
        bicategory
      _ = _ := by
        rw [hr]
        bicategory
  have e {P : q ⟶ _} {F : o ⟶ p} {Q : q' ⟶ r'} {F₁ : t' ⟶ s'} (R : A ≫ P ≫ B ≅ F ≫ C ≫ H)
      (n : m ≫ Q ≅ P ≫ L) (R₁ : D ≫ Q ≫ K ≅ J ≫ E ≫ F₁) : (braidingCellOfParts uB ε R n R₁).hom =
        (X R).hom ≫ A ◁ n.inv ▷ K ≫ (Y R₁).hom := by
    simp only [braidingCellOfParts, X, Y, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.symm_hom, Iso.refl_hom]
    bicategory
  rw [e, e, reassoc_of% hX, Category.assoc, Category.assoc, ← hY, cancel_epi, ← Category.assoc,
    ← Category.assoc, cancel_mono, ← whiskerLeft_comp, ← comp_whiskerRight, ← whiskerLeft_comp,
    ← comp_whiskerRight] at hb
  have h := eq_of_whiskerRight hK (eq_of_whiskerLeft hA hb)
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp] at h
  exact h.symm

end Braiding

/-- Trivialisations factor by factor are natural in the first factor, for single 1-morphisms. -/
private theorem core_factors {o p q r s t : M} {A : o ⟶ p} {P P' : p ⟶ q} {B : q ⟶ r} {B' : r ⟶ q}
    {Q : q ⟶ p} {A' : p ⟶ o} {F F' : o ⟶ s} {C : s ⟶ t} {G : t ⟶ r} {G' : r ⟶ t} {C' : t ⟶ s}
    {F₁ : s ⟶ o} (uB : 𝟙 q ⟶ B ≫ B') {R : A ≫ P ≫ B ⟶ F ≫ C ≫ G}
    {R' : A ≫ P' ≫ B ⟶ F' ≫ C ≫ G} (H : B' ≫ Q ≫ A' ⟶ G' ≫ C' ≫ F₁) (tG : G ≫ G' ⟶ 𝟙 t)
    (uC : C ≫ C' ⟶ 𝟙 s) {tF : F ≫ F₁ ⟶ 𝟙 o} {tF' : F' ≫ F₁ ⟶ 𝟙 o} {l : P ⟶ P'} {φ : F ⟶ F'}
    (hl : A ◁ l ▷ B ≫ R' = R ≫ φ ▷ (C ≫ G)) (ht : φ ▷ F₁ ≫ tF' = tF) :
    (𝟙 (A ≫ (P ≫ Q) ≫ A') ⊗≫ (A ≫ P) ◁ (uB ▷ (Q ≫ A')) ⊗≫ R ▷ (B' ≫ Q ≫ A') ⊗≫
        (F ≫ C ≫ G) ◁ H ⊗≫ (F ≫ C) ◁ (tG ▷ (C' ≫ F₁)) ⊗≫ F ◁ (uC ▷ F₁) ⊗≫ tF ⊗≫ 𝟙 (𝟙 o)) =
      A ◁ ((l ▷ Q) ▷ A') ≫ (𝟙 (A ≫ (P' ≫ Q) ≫ A') ⊗≫ (A ≫ P') ◁ (uB ▷ (Q ≫ A')) ⊗≫
        R' ▷ (B' ≫ Q ≫ A') ⊗≫ (F' ≫ C ≫ G) ◁ H ⊗≫ (F' ≫ C) ◁ (tG ▷ (C' ≫ F₁)) ⊗≫
          F' ◁ (uC ▷ F₁) ⊗≫ tF' ⊗≫ 𝟙 (𝟙 o)) := by
  symm
  calc
    _ = 𝟙 (A ≫ (P ≫ Q) ≫ A') ⊗≫ A ◁ (l ▷ (𝟙 q ≫ Q ≫ A') ≫ P' ◁ (uB ▷ (Q ≫ A'))) ⊗≫
        R' ▷ (B' ≫ Q ≫ A') ⊗≫ (F' ≫ C ≫ G) ◁ H ⊗≫ (F' ≫ C) ◁ (tG ▷ (C' ≫ F₁)) ⊗≫
          F' ◁ (uC ▷ F₁) ⊗≫ tF' ⊗≫ 𝟙 (𝟙 o) := by bicategory
    _ = 𝟙 (A ≫ (P ≫ Q) ≫ A') ⊗≫ (A ≫ P) ◁ (uB ▷ (Q ≫ A')) ⊗≫
        (A ◁ l ▷ B ≫ R') ▷ (B' ≫ Q ≫ A') ⊗≫ (F' ≫ C ≫ G) ◁ H ⊗≫ (F' ≫ C) ◁ (tG ▷ (C' ≫ F₁)) ⊗≫
          F' ◁ (uC ▷ F₁) ⊗≫ tF' ⊗≫ 𝟙 (𝟙 o) := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 (A ≫ (P ≫ Q) ≫ A') ⊗≫ (A ≫ P) ◁ (uB ▷ (Q ≫ A')) ⊗≫ R ▷ (B' ≫ Q ≫ A') ⊗≫
        (φ ▷ ((C ≫ G) ≫ B' ≫ Q ≫ A') ≫ F' ◁ (𝟙 _ ⊗≫ (C ≫ G) ◁ H ⊗≫ C ◁ (tG ▷ (C' ≫ F₁)) ⊗≫
          uC ▷ F₁ ⊗≫ 𝟙 F₁)) ⊗≫ tF' ⊗≫ 𝟙 (𝟙 o) := by
      rw [hl]
      bicategory
    _ = _ := by
      rw [← whisker_exchange, ← ht]
      bicategory

variable {S : TensorAssociator M} {x y z : M}

/-- **The trivialisation factor by factor is natural in the passage of the first factor.** -/
theorem factorsCell_of_comm {p p' : S.tensorObj x y ⟶ S.tensorObj y x}
    {q : S.tensorObj y x ⟶ S.tensorObj x y} {r : S.tensorObj x z ⟶ S.tensorObj z x}
    {s : S.tensorObj z x ⟶ S.tensorObj x z}
    {P P' : S.tensorObj x (S.tensorObj y z) ⟶ S.tensorObj (S.tensorObj y z) x}
    {Q : S.tensorObj (S.tensorObj y z) x ⟶ S.tensorObj x (S.tensorObj y z)}
    {R : S.assocApp x y z ≫ P ≫ S.assocApp y z x ≅
      S.tensorHom p (𝟙 z) ≫ S.assocApp y x z ≫ S.tensorHom (𝟙 y) r}
    {R' : S.assocApp x y z ≫ P' ≫ S.assocApp y z x ≅
      S.tensorHom p' (𝟙 z) ≫ S.assocApp y x z ≫ S.tensorHom (𝟙 y) r}
    (H : S.assocInvApp y z x ≫ Q ≫ S.assocInvApp x y z ≅
      S.tensorHom (𝟙 y) s ≫ S.assocInvApp y x z ≫ S.tensorHom q (𝟙 z))
    {t : p ≫ q ≅ 𝟙 _} {t' : p' ≫ q ≅ 𝟙 _} (t₁ : r ≫ s ≅ 𝟙 _) {φ : p ⟶ p'} {l : P ⟶ P'}
    (hl : S.assocApp x y z ◁ l ▷ S.assocApp y z x ≫ R'.hom = R.hom ≫ rightMap₂ φ z ▷ _)
    (ht : φ ▷ q ≫ t'.hom = t.hom) :
    Descent.factorsCell R H t t₁ =
      S.assocApp x y z ◁ ((l ▷ Q) ▷ S.assocInvApp x y z) ≫ Descent.factorsCell R' H t' t₁ := by
  refine core_factors (S.assocUnitIso y z x).hom H.hom _ (S.assocUnitIso y x z).inv hl ?_
  let F := tensorRightBy S z
  have h₁ : (F.mapComp p q).inv ≫ F.map₂ (φ ▷ q) = F.map₂ φ ▷ F.map q ≫ (F.mapComp p' q).inv := by
    rw [F.map₂_whisker_right, Iso.inv_hom_id_assoc]
  have h₂ : F.map₂ t.hom = F.map₂ (φ ▷ q) ≫ F.map₂ t'.hom := by rw [← F.map₂_comp, ht]
  let e := (S.tensorIdIso (S.tensorObj x y) z).hom
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.map₂ t'.hom ≫ e) h₁.symm).trans
    ((Category.assoc _ _ _).trans (congrArg ((F.mapComp p q).inv ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e) h₂.symm)))))

/-- The trivialisation at once determines how two passages of a tensor product compare. -/
theorem eq_of_tensorCell {P P' : S.tensorObj x (S.tensorObj y z) ⟶ S.tensorObj (S.tensorObj y z) x}
    {Q : S.tensorObj (S.tensorObj y z) x ⟶ S.tensorObj x (S.tensorObj y z)} {T : P ≫ Q ≅ 𝟙 _}
    {T' : P' ≫ Q ≅ 𝟙 _} {l : P ⟶ P'} (h : Descent.tensorCell S x y z T =
      S.assocApp x y z ◁ ((l ▷ Q) ▷ S.assocInvApp x y z) ≫ Descent.tensorCell S x y z T') :
    l ▷ Q ≫ T'.hom = T.hom := by
  have hT {P : S.tensorObj x (S.tensorObj y z) ⟶ S.tensorObj (S.tensorObj y z) x}
      (T : P ≫ Q ≅ 𝟙 _) : Descent.tensorCell S x y z T =
        S.assocApp x y z ◁ (T.hom ▷ S.assocInvApp x y z) ≫
          S.assocApp x y z ◁ (λ_ _).hom ≫ (S.assocUnitIso x y z).inv := by
    simp [Descent.tensorCell, bicategoricalComp]
  rw [hT, hT] at h
  have h' := (cancel_mono _).1 (h.trans (Category.assoc _ _ _).symm)
  rw [← whiskerLeft_comp, ← comp_whiskerRight] at h'
  exact eq_of_whiskerRight (S.assocCounitIso x y z) <|
    eq_of_whiskerLeft (S.assocCounitIso x y z) h'.symm

end FurtherProofs.EmergentFermions
