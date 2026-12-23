/-
Squares over a 1-morphism at the endomorphisms of the unit, glued from two classes that commute.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Transformation
import Canon.Lemmas.FurtherTheory.RTDefect.MonoidalExtension
import Canon.Lemmas.HigherFusion.FusionTwo.UnitSwap
import Canon.Lemmas.TensorCat.Condensation.CenterFactorization

/-!
# Transformations at a class of endomorphisms

Let `F`, `F'` be pseudofunctors and `t` a 1-morphism from `F R` to `F' R`. A transformation at a
class `N` of endomorphisms of `R` consists of squares over `t` at the members of `N` that are
natural and multiplicative; at the class of all endomorphisms it is a transformation of `F` and `F'`
at `R`.

Transformations at two classes that commute are the restrictions of one at all endomorphisms when
the composites of the members generate: the squares are pasted at the composites, and extended by
linearity. This applies to a nondegenerate fusion subcategory of the endomorphisms of the unit of a
monoidal 2-category and to its centralizer.

## Main definitions and results

* `FurtherProofs.EmergentFermions.pasteOver`: the pasting of two squares.
* `FurtherProofs.EmergentFermions.ClassTrans`: transformations at a class of endomorphisms.
* `FurtherProofs.EmergentFermions.exists_classTrans_top_of_generates`: gluing over classes that
  generate.
* `FurtherProofs.EmergentFermions.exists_classTrans_top`: gluing over a nondegenerate fusion
  subcategory and its centralizer.
-/

universe w₀ w v u v₁ u₁

open CategoryTheory Bicategory TensorCat HigherFusion FurtherTheory.RTDefect

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {D : Type u₁} [Bicategory.{w, v₁} D] {R : M}

/-- Cells over `t` at two endomorphisms, pasted to one at their composite. -/
def pasteOver {F F' : M ⥤ᵖ D} {t : F.obj R ⟶ F'.obj R} {c d : R ⟶ R}
    (x : F.map c ≫ t ⟶ t ≫ F'.map c) (y : F.map d ≫ t ⟶ t ≫ F'.map d) :
    F.map (c ≫ d) ≫ t ⟶ t ≫ F'.map (c ≫ d) :=
  (F.mapComp c d).hom ▷ t ≫ (α_ _ _ _).hom ≫ F.map c ◁ y ≫ (α_ _ _ _).inv ≫ x ▷ F'.map d ≫
    (α_ _ _ _).hom ≫ t ◁ (F'.mapComp c d).inv

/-- Squares over a 1-morphism `t` at a class `N` of endomorphisms, natural and multiplicative. -/
structure ClassTrans (N : ObjectProperty (R ⟶ R)) (F F' : M ⥤ᵖ D) (t : F.obj R ⟶ F'.obj R) where
  /-- The squares. -/
  square (c : R ⟶ R) : N c → (F.map c ≫ t ≅ t ≫ F'.map c)
  naturality {c d : R ⟶ R} (hc : N c) (hd : N d) (η : c ⟶ d) :
    F.map₂ η ▷ t ≫ (square d hd).hom = (square c hc).hom ≫ t ◁ F'.map₂ η
  comp {c d : R ⟶ R} (hc : N c) (hd : N d) (h : N (c ≫ d)) :
    (square (c ≫ d) h).hom = pasteOver (square c hc).hom (square d hd).hom

/-- Squares at all endomorphisms are a transformation at `R`. -/
def ClassTrans.pointTrans {F F' : M ⥤ᵖ D} {t : F.obj R ⟶ F'.obj R} (ω : ClassTrans ⊤ F F' t) :
    PointTrans R F F' where
  app := t
  naturality c := ω.square c trivial
  naturality_naturality := ω.naturality trivial trivial
  naturality_comp c d := by
    rw [ω.comp trivial trivial trivial, pasteOver]
    simp [← Bicategory.whiskerLeft_comp]

variable {F F' : M ⥤ᵖ D} {t : F.obj R ⟶ F'.obj R} {c c' d d' e : R ⟶ R}

section Squares

/-- Squares that are natural for two 2-morphisms are natural for their composite. -/
theorem square_comp {x : F.map c ≫ t ⟶ t ≫ F'.map c} {y : F.map d ≫ t ⟶ t ≫ F'.map d}
    {z : F.map e ≫ t ⟶ t ≫ F'.map e} {η : c ⟶ d} {θ : d ⟶ e}
    (h : F.map₂ η ▷ t ≫ y = x ≫ t ◁ F'.map₂ η) (h' : F.map₂ θ ▷ t ≫ z = y ≫ t ◁ F'.map₂ θ) :
    F.map₂ (η ≫ θ) ▷ t ≫ z = x ≫ t ◁ F'.map₂ (η ≫ θ) := by
  simp [h', reassoc_of% h]

/-- Squares that are natural for an invertible 2-morphism are natural for its inverse. -/
theorem square_inv {x : F.map c ≫ t ⟶ t ≫ F'.map c} {y : F.map d ≫ t ⟶ t ≫ F'.map d}
    {η : c ≅ d} (h : F.map₂ η.hom ▷ t ≫ y = x ≫ t ◁ F'.map₂ η.hom) :
    F.map₂ η.inv ▷ t ≫ x = y ≫ t ◁ F'.map₂ η.inv := by
  rw [← cancel_epi (F.map₂ η.hom ▷ t), reassoc_of% h]
  simp [← comp_whiskerRight_assoc, ← Bicategory.whiskerLeft_comp, ← PrelaxFunctor.map₂_comp]

/-- A square is carried along an invertible 2-morphism. -/
theorem exists_square (η : c ≅ d) (x : F.map c ≫ t ⟶ t ≫ F'.map c) :
    ∃ y : F.map d ≫ t ⟶ t ≫ F'.map d, F.map₂ η.hom ▷ t ≫ y = x ≫ t ◁ F'.map₂ η.hom :=
  ⟨F.map₂ η.inv ▷ t ≫ x ≫ t ◁ F'.map₂ η.hom, by
    rw [← comp_whiskerRight_assoc, ← PrelaxFunctor.map₂_comp]
    simp⟩

/-- The pasting of invertible squares. -/
def pasteIso (x : F.map c ≫ t ≅ t ≫ F'.map c) (y : F.map d ≫ t ≅ t ≫ F'.map d) :
    F.map (c ≫ d) ≫ t ≅ t ≫ F'.map (c ≫ d) :=
  have : IsIso (pasteOver x.hom y.hom) := by
    unfold pasteOver
    infer_instance
  asIso (pasteOver x.hom y.hom)

/-- Pasting is natural in the first square. -/
theorem pasteOver_naturality_left {x : F.map c ≫ t ⟶ t ≫ F'.map c}
    {x' : F.map c' ≫ t ⟶ t ≫ F'.map c'} {η : c ⟶ c'}
    (h : F.map₂ η ▷ t ≫ x' = x ≫ t ◁ F'.map₂ η) (y : F.map d ≫ t ⟶ t ≫ F'.map d) :
    F.map₂ (η ▷ d) ▷ t ≫ pasteOver x' y = pasteOver x y ≫ t ◁ F'.map₂ (η ▷ d) := by
  simp only [pasteOver, Category.assoc, ← Bicategory.whiskerLeft_comp]
  rw [F'.map₂_whisker_right, F.map₂_whisker_right]
  simp only [comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h]
  simp

/-- Pasting is natural in the second square. -/
theorem pasteOver_naturality_right {y : F.map d ≫ t ⟶ t ≫ F'.map d}
    {y' : F.map d' ≫ t ⟶ t ≫ F'.map d'} {η : d ⟶ d'}
    (h : F.map₂ η ▷ t ≫ y' = y ≫ t ◁ F'.map₂ η) (x : F.map c ≫ t ⟶ t ≫ F'.map c) :
    F.map₂ (c ◁ η) ▷ t ≫ pasteOver x y' = pasteOver x y ≫ t ◁ F'.map₂ (c ◁ η) := by
  simp only [pasteOver, Category.assoc, ← Bicategory.whiskerLeft_comp]
  rw [F'.map₂_whisker_left, F.map₂_whisker_left]
  simp only [comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc]
  rw [associator_naturality_middle_assoc, ← Bicategory.whiskerLeft_comp_assoc, h,
    Bicategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc]
  simp

/-- Pasting is associative. -/
theorem pasteOver_assoc (x : F.map c ≫ t ⟶ t ≫ F'.map c) (y : F.map d ≫ t ⟶ t ≫ F'.map d)
    (z : F.map e ≫ t ⟶ t ≫ F'.map e) :
    F.map₂ (α_ c d e).hom ▷ t ≫ pasteOver x (pasteOver y z) =
      pasteOver (pasteOver x y) z ≫ t ◁ F'.map₂ (α_ c d e).hom := by
  have h₁ : F.map c ◁ t ◁ (F'.mapComp d e).inv ≫ (α_ (F.map c) t (F'.map (d ≫ e))).inv ≫
      x ▷ F'.map (d ≫ e) = (α_ _ _ _).inv ≫ x ▷ (F'.map d ≫ F'.map e) ≫
        (t ≫ F'.map c) ◁ (F'.mapComp d e).inv := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange]
  have h₂ : F.map (c ≫ d) ◁ z ≫ (α_ _ _ _).inv ≫ (F.mapComp c d).hom ▷ t ▷ F'.map e =
      (F.mapComp c d).hom ▷ (F.map e ≫ t) ≫ (F.map c ≫ F.map d) ◁ z ≫ (α_ _ _ _).inv := by
    rw [← associator_inv_naturality_left, whisker_exchange_assoc]
  simp only [pasteOver, Category.assoc, ← Bicategory.whiskerLeft_comp]
  rw [F'.map₂_associator, F.map₂_associator]
  simp [reassoc_of% h₁, reassoc_of% h₂]

/-- Pastings of four squares, two of which commute, are exchanged. -/
theorem pasteOver_exchange {x : F.map c ≫ t ⟶ t ≫ F'.map c} {y : F.map d ≫ t ⟶ t ≫ F'.map d}
    {x' : F.map c' ≫ t ⟶ t ≫ F'.map c'} {y' : F.map d' ≫ t ⟶ t ≫ F'.map d'} {s : c' ≫ d ≅ d ≫ c'}
    (h : F.map₂ s.hom ▷ t ≫ pasteOver y x' = pasteOver x' y ≫ t ◁ F'.map₂ s.hom) :
    F.map₂ ((α_ c d (c' ≫ d')).hom ≫ c ◁ ((α_ d c' d').inv ≫ s.inv ▷ d' ≫ (α_ c' d d').hom) ≫
        (α_ c c' (d ≫ d')).inv) ▷ t ≫ pasteOver (pasteOver x x') (pasteOver y y') =
      pasteOver (pasteOver x y) (pasteOver x' y') ≫ t ◁ F'.map₂ ((α_ c d (c' ≫ d')).hom ≫
        c ◁ ((α_ d c' d').inv ≫ s.inv ▷ d' ≫ (α_ c' d d').hom) ≫ (α_ c c' (d ≫ d')).inv) :=
  square_comp (pasteOver_assoc _ _ _) (square_comp
    (pasteOver_naturality_right (square_comp (square_inv (pasteOver_assoc _ _ _))
      (square_comp (pasteOver_naturality_left (square_inv h) _) (pasteOver_assoc _ _ _))) _)
    (square_inv (pasteOver_assoc _ _ _)))

variable (u : F.map (𝟙 R) ≫ t ⟶ t ≫ F'.map (𝟙 R)) [IsIso u]

/-- Pasting with an invertible square at the identity, on the right, is injective. -/
theorem pasteOver_cancel_right {x x' : F.map c ≫ t ⟶ t ≫ F'.map c}
    (h : pasteOver x u = pasteOver x' u) : x = x' := by
  have h' : x ▷ F'.map (𝟙 R) = x' ▷ F'.map (𝟙 R) := by
    simpa only [pasteOver, cancel_epi, ← Category.assoc, cancel_mono] using h
  have hx : ∀ y : F.map c ≫ t ⟶ t ≫ F'.map c, y ▷ 𝟙 _ =
      (F.map c ≫ t) ◁ (F'.mapId R).inv ≫ y ▷ F'.map (𝟙 R) ≫
        (t ≫ F'.map c) ◁ (F'.mapId R).hom := fun y => by
    rw [← whisker_exchange, ← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id]
    simp
  rw [← whiskerRight_iff, hx, hx, h']

/-- Pasting with an invertible square at the identity, on the left, is injective. -/
theorem pasteOver_cancel_left {y y' : F.map c ≫ t ⟶ t ≫ F'.map c}
    (h : pasteOver u y = pasteOver u y') : y = y' := by
  have h' : F.map (𝟙 R) ◁ y = F.map (𝟙 R) ◁ y' := by
    simpa only [pasteOver, cancel_epi, ← Category.assoc, cancel_mono] using h
  have hx : ∀ y : F.map c ≫ t ⟶ t ≫ F'.map c, 𝟙 _ ◁ y =
      (F.mapId R).inv ▷ (F.map c ≫ t) ≫ F.map (𝟙 R) ◁ y ≫
        (F.mapId R).hom ▷ (t ≫ F'.map c) := fun y => by
    rw [whisker_exchange, ← comp_whiskerRight_assoc, Iso.inv_hom_id]
    simp
  rw [← whiskerLeft_iff, hx, hx, h']

variable {u} (hu : F.map₂ (λ_ (𝟙 R)).hom ▷ t ≫ u = pasteOver u u ≫ t ◁ F'.map₂ (λ_ (𝟙 R)).hom)
include hu

/-- An invertible idempotent square at the identity is a unit on the right. -/
theorem pasteOver_unit_right (x : F.map c ≫ t ⟶ t ≫ F'.map c) :
    F.map₂ (ρ_ c).hom ▷ t ≫ x = pasteOver x u ≫ t ◁ F'.map₂ (ρ_ c).hom := by
  obtain ⟨z, hz⟩ := exists_square (ρ_ c) (pasteOver x u)
  have h := square_comp (pasteOver_assoc x u u) (pasteOver_naturality_right hu x)
  rw [triangle, ← pasteOver_naturality_left hz u, cancel_epi] at h
  rwa [← pasteOver_cancel_right u h] at hz

/-- An invertible idempotent square at the identity is a unit on the left. -/
theorem pasteOver_unit_left (x : F.map c ≫ t ⟶ t ≫ F'.map c) :
    F.map₂ (λ_ c).hom ▷ t ≫ x = pasteOver u x ≫ t ◁ F'.map₂ (λ_ c).hom := by
  obtain ⟨z, hz⟩ := exists_square (λ_ c) (pasteOver u x)
  have h := square_comp (pasteOver_assoc u u x) (pasteOver_naturality_right hz u)
  rw [triangle, ← unitors_equal, ← pasteOver_naturality_left hu x, cancel_epi] at h
  rwa [pasteOver_cancel_left u h] at hz

end Squares

/-- The square of a transformation at the identity is idempotent. -/
theorem ClassTrans.unit_square {N : ObjectProperty (R ⟶ R)} [N.IsMonoidal]
    (σ : ClassTrans N F F' t) (h : N (𝟙 R)) :
    F.map₂ (λ_ (𝟙 R)).hom ▷ t ≫ (σ.square (𝟙 R) h).hom =
      pasteOver (σ.square (𝟙 R) h).hom (σ.square (𝟙 R) h).hom ≫ t ◁ F'.map₂ (λ_ (𝟙 R)).hom := by
  have h' : N (𝟙 R ≫ 𝟙 R) := N.prop_tensor h h
  rw [σ.naturality h' h, σ.comp h h h']

variable {k : Type w₀} [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]

/-- Transformations at two classes of endomorphisms that commute are the restrictions of one at all
endomorphisms when the composites of the members generate. -/
theorem exists_classTrans_top_of_generates [MonoidalPreadditive (R ⟶ R)]
    {N S : ObjectProperty (R ⟶ R)} [N.IsMonoidal] [S.IsMonoidal]
    (hg : Generates k ((N.ι.prod S.ι) ⋙ MonoidalCategory.tensor (R ⟶ R)))
    (hF : F.IsLinear k) (hF' : F'.IsLinear k) (σ : ClassTrans N F F' t) (τ : ClassTrans S F F' t)
    (s : ∀ n b : R ⟶ R, n ≫ b ≅ b ≫ n)
    (h : ∀ (n b : R ⟶ R) (hn : N n) (hb : S b),
      F.map₂ (s n b).hom ▷ t ≫ pasteOver (τ.square b hb).hom (σ.square n hn).hom =
        pasteOver (σ.square n hn).hom (τ.square b hb).hom ≫ t ◁ F'.map₂ (s n b).hom) :
    ∃ ω : ClassTrans ⊤ F F' t, (∀ n (hn : N n), ω.square n trivial = σ.square n hn) ∧
      ∀ b (hb : S b), ω.square b trivial = τ.square b hb := by
  let F₀ : (R ⟶ R) ⥤ (F.obj R ⟶ F'.obj R) := F.mapFunctor R R ⋙ postcomp _ t
  let G₀ : (R ⟶ R) ⥤ (F.obj R ⟶ F'.obj R) := F'.mapFunctor R R ⋙ precomp _ t
  have := hF.additive R R
  have := hF.linear R R
  have := hF'.additive R R
  have := hF'.linear R R
  have : (postcomp (F.obj R) t).Additive := ⟨LocallyLinear.add_whiskerRight (k := k) _ _ t⟩
  have : (precomp (F'.obj R) t).Additive := ⟨LocallyLinear.whiskerLeft_add (k := k) t _ _⟩
  have : (postcomp (F.obj R) t).Linear k := ⟨fun _ _ => LocallyLinear.smul_whiskerRight _ _ t⟩
  have : (precomp (F'.obj R) t).Linear k := ⟨fun _ _ => LocallyLinear.whiskerLeft_smul t _ _⟩
  have : F₀.Additive := inferInstance
  obtain ⟨r, hr, hrT⟩ : ∃ r : ∀ c : R ⟶ R, F.map c ≫ t ≅ t ≫ F'.map c,
      (∀ {c d : R ⟶ R} (η : c ⟶ d), F.map₂ η ▷ t ≫ (r d).hom = (r c).hom ≫ t ◁ F'.map₂ η) ∧
      ∀ n b (hn : N n) (hb : S b), (r (n ≫ b)).hom =
        pasteOver (σ.square n hn).hom (τ.square b hb).hom := by
    obtain ⟨e, he⟩ := hg.exists_iso F₀ G₀ (NatIso.ofComponents
      (fun x => pasteIso (σ.square x.1.obj x.1.property) (τ.square x.2.obj x.2.property))
      fun {x y} f => square_comp
        (pasteOver_naturality_left (σ.naturality x.1.property y.1.property f.1.hom) _)
        (pasteOver_naturality_right (τ.naturality x.2.property y.2.property f.2.hom) _))
    exact ⟨fun c => e.app c, fun η => e.hom.naturality η, fun n b hn hb => he (⟨n, hn⟩, ⟨b, hb⟩)⟩
  have h₁ : ∀ {n b n' b' : R ⟶ R}, N n → S b → N n' → S b' →
      (r ((n ≫ b) ≫ n' ≫ b')).hom = pasteOver (r (n ≫ b)).hom (r (n' ≫ b')).hom := by
    intro n b n' b' hn hb hn' hb'
    have hN : N (n ≫ n') := N.prop_tensor hn hn'
    have hS : S (b ≫ b') := S.prop_tensor hb hb'
    have h' := pasteOver_exchange (x := (σ.square n hn).hom) (y' := (τ.square b' hb').hom)
      (h n' b hn' hb)
    rw [← σ.comp hn hn' hN, ← τ.comp hb hb' hS, ← hrT _ _ hN hS, hr, cancel_mono] at h'
    rw [h', hrT n b hn hb, hrT n' b' hn' hb']
  have h₂ : ∀ {n b : R ⟶ R}, N n → S b → ∀ d,
      (r ((n ≫ b) ≫ d)).hom = pasteOver (r (n ≫ b)).hom (r d).hom := by
    intro n b hn hb d
    refine hg.hom_ext_one (F := MonoidalCategory.tensorLeft (n ≫ b) ⋙ F₀) fun y f => ?_
    change F.map₂ ((n ≫ b) ◁ f) ▷ t ≫ _ = F.map₂ ((n ≫ b) ◁ f) ▷ t ≫ _
    rw [hr, pasteOver_naturality_right (hr f)]
    exact congrArg (· ≫ _) (h₁ hn hb y.1.property y.2.property)
  have h₃ : ∀ c d : R ⟶ R, (r (c ≫ d)).hom = pasteOver (r c).hom (r d).hom := by
    intro c d
    refine hg.hom_ext_one (F := MonoidalCategory.tensorRight d ⋙ F₀) fun x f => ?_
    change F.map₂ (f ▷ d) ▷ t ≫ _ = F.map₂ (f ▷ d) ▷ t ≫ _
    rw [hr, pasteOver_naturality_left (hr f)]
    exact congrArg (· ≫ _) (h₂ x.1.property x.2.property d)
  have hN : N (𝟙 R) := N.prop_unit
  have hS : S (𝟙 R) := S.prop_unit
  refine ⟨⟨fun c _ => r c, fun _ _ => hr, fun _ _ _ => h₃ _ _⟩, fun n hn => Iso.ext ?_,
    fun b hb => Iso.ext ?_⟩
  · have h' := pasteOver_unit_right (τ.unit_square hS) (σ.square n hn).hom
    rw [← hrT n _ hn hS, ← hr, cancel_epi] at h'
    exact h'.symm
  · have h' := pasteOver_unit_left (σ.unit_square hN) (τ.square b hb).hom
    rw [← hrT _ b hN hb, ← hr, cancel_epi] at h'
    exact h'.symm

variable {MC : MonoidalBicategory M} [IsAlgClosed k] [CharZero k]
  [IsFusion k (EndMonoidal MC.tensorUnit.unit)]

/-- **Gluing of squares.** Transformations at a nondegenerate fusion subcategory `N` of the
endomorphisms of the unit and at its centralizer that commute are the restrictions of one at all
endomorphisms. -/
theorem exists_classTrans_top
    (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)
    (N S : ObjectProperty (EndMonoidal MC.tensorUnit.unit)) [IsFusionSubcategory k N]
    (hN : letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
      HasTrivialMugerCenter N.FullSubcategory)
    (hS : letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
      S = centralizer N)
    {F F' : M ⥤ᵖ D} (hF : F.IsLinear k) (hF' : F'.IsLinear k)
    {t : F.obj MC.tensorUnit.unit ⟶ F'.obj MC.tensorUnit.unit} (σ : ClassTrans N F F' t)
    (τ : ClassTrans S F F' t)
    (h : ∀ (n b : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (hn : N n) (hb : S b),
      F.map₂ (MC.tensorUnit.endSwap θ n b).hom ▷ t ≫
          pasteOver (τ.square b hb).hom (σ.square n hn).hom =
        pasteOver (σ.square n hn).hom (τ.square b hb).hom ≫
          t ◁ F'.map₂ (MC.tensorUnit.endSwap θ n b).hom) :
    ∃ ω : ClassTrans ⊤ F F' t, (∀ n (hn : N n), ω.square n trivial = σ.square n hn) ∧
      ∀ b (hb : S b), ω.square b trivial = τ.square b hb := by
  let _ := UnitBraiding.endSwapBraided MC.tensorUnit θ
  subst hS
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := EndMonoidal MC.tensorUnit.unit)
  have := IsFusionSubcategory.isThickMonoidal k N
  have := IsThickMonoidal.isFusion_fullSubcategory k N
  exact exists_classTrans_top_of_generates
    (isDeligneProduct_tensor_centralizer_of_isNondegenerate_fullSubcategory N
      ((isNondegenerate_iff_hasTrivialMugerCenter k).2 hN)).1.generates hF hF' σ τ
    (MC.tensorUnit.endSwap θ) h

end FurtherProofs.EmergentFermions

end
