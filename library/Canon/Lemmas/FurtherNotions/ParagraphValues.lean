import Canon.Lemmas.Bicategory.AbsorbingMate
import Canon.Lemmas.Bicategory.FreeSymmetric.TensorComponents
import Canon.Lemmas.Bicategory.ParagraphWeight
import Canon.Lemmas.Bicategory.WhiskerCancel

/-!
# Values of paragraphs

No generating 2-morphism occurs in a coherence paragraph. So it can be read over any other family of
generating 2-morphisms, and it has an inverse. The value of a concatenation beside, before or after
a 1-morphism is the composite of the values of its two parts there.

## Main results

* `FurtherNotions.exists_isCoherence_of_family`: a coherence paragraph over another family of generating
  2-morphisms with the same value.
* `FurtherNotions.exists_isCoherence_inverse`: a coherence paragraph with the inverse value.
* `FurtherNotions.evalParagraph_whiskerLeft_append`, `FurtherNotions.evalParagraph_whiskerRight_append`: the
  value of a concatenation before and after a 1-morphism.
-/

universe w v u₁ u

open CategoryTheory CategoryTheory.Bicategory

namespace FurtherNotions

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u}

/-- A coherence paragraph can be read over every other family of generating 2-morphisms, and keeps
its value. -/
theorem exists_isCoherence_of_family
    (H₂ : ∀ {a b : FreeMonoidalCategory G₀},
      BinarySentence G₁ a b → BinarySentence G₁ a b → Type u)
    {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (p : Paragraph G₂ f g)
    (hp : p.IsCoherence) :
    ∃ q : Paragraph H₂ f g, q.IsCoherence ∧
      ∀ (N : SymMonBicat.{w, v, u₁}) (o : G₀ → N.carrier)
        (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))
        (s : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
          (N.evalSentence o m f ⟶ N.evalSentence o m g))
        (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, H₂ f g →
          (N.evalSentence o m f ⟶ N.evalSentence o m g)),
        N.evalParagraph o m t q = N.evalParagraph o m s p :=
  Paragraph.rec
    (motive_1 := fun f g x => (Paragraph.single x).IsCoherence →
      ∃ y : Paragraph.Atom H₂ f g, (Paragraph.single y).IsCoherence ∧
        ∀ (N : SymMonBicat.{w, v, u₁}) (o : G₀ → N.carrier)
          (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))
          (s : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
            (N.evalSentence o m f ⟶ N.evalSentence o m g))
          (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, H₂ f g →
            (N.evalSentence o m f ⟶ N.evalSentence o m g)),
          N.evalParagraph o m t (.single y) = N.evalParagraph o m s (.single x))
    (motive_2 := fun f g p => p.IsCoherence → ∃ q : Paragraph H₂ f g, q.IsCoherence ∧
      ∀ (N : SymMonBicat.{w, v, u₁}) (o : G₀ → N.carrier)
        (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))
        (s : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
          (N.evalSentence o m f ⟶ N.evalSentence o m g))
        (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, H₂ f g →
          (N.evalSentence o m f ⟶ N.evalSentence o m g)),
        N.evalParagraph o m t q = N.evalParagraph o m s p)
    (fun e he => by
      cases e with
      | gen e => exact (he : False).elim
      | sym x => exact ⟨.word (.sym x), trivial, fun _ _ _ _ _ => rfl⟩
      | symInv x => exact ⟨.word (.symInv x), trivial, fun _ _ _ _ _ => rfl⟩)
    (fun p p' ihp ihp' h => by
      have h' : p.IsCoherence ∧ p'.IsCoherence := h
      obtain ⟨q, hq, e⟩ := ihp h'.1
      obtain ⟨q', hq', e'⟩ := ihp' h'.2
      refine ⟨.hcomp q q', ⟨hq, hq'⟩, fun N o m s t => ?_⟩
      exact congrArg₂ (fun x y => y ▷ _ ≫ _ ◁ x) (e N o m s t) (e' N o m s t))
    (fun p p' ihp ihp' h => by
      have h' : p.IsCoherence ∧ p'.IsCoherence := h
      obtain ⟨q, hq, e⟩ := ihp h'.1
      obtain ⟨q', hq', e'⟩ := ihp' h'.2
      refine ⟨.tensor q q', ⟨hq, hq'⟩, fun N o m s t => ?_⟩
      exact congrArg₂ (tensorMap₂ N.monoidal.tensor) (e N o m s t) (e' N o m s t))
    (fun x ih h => (ih h).imp' Paragraph.single fun _ hy => hy)
    (fun x p ihx ihp h => by
      have h' : (Paragraph.single x).IsCoherence ∧ p.IsCoherence := h
      obtain ⟨y, hy, e⟩ := ihx h'.1
      obtain ⟨q, hq, e'⟩ := ihp h'.2
      refine ⟨.cons y q, ⟨hy, hq⟩, fun N o m s t => ?_⟩
      exact congrArg₂ (fun x y => y ≫ x) (e N o m s t) (e' N o m s t)) p hp

/-- If `T` has an inverse `I`, then what composes with `T` to the identity is `I`. -/
theorem comp_eq_of_inverse {C : Type*} [Category C] {A B D : C} {y : A ⟶ B} {c : B ⟶ D} {T : D ⟶ A}
    {I : A ⟶ D} (h : y ≫ c ≫ T = 𝟙 A) (h' : T ≫ I = 𝟙 D) : y ≫ c = I := by
  rw [← Category.comp_id (y ≫ c), ← h', ← Category.assoc, Category.assoc y, h, Category.id_comp]

/-- Let `l` be left adjoint to `r`, and let `σr` and `σl` absorb an endomorphism `h` into `r` and
into `l`. If they agree under the counit, they agree after the unit. -/
theorem unit_pasting_of_counit_pasting {B : Type*} [Bicategory B] {a b : B} {l : b ⟶ a} {r : a ⟶ b}
    {h : b ⟶ b} (adj : Bicategory.Adjunction l r) (σr : r ≫ h ⟶ r) (σl : h ≫ l ⟶ l)
    (e : r ◁ σl ≫ adj.counit = (α_ r h l).inv ≫ σr ▷ l ≫ adj.counit) :
    (λ_ h).inv ≫ adj.unit ▷ h ≫ (α_ l r h).hom ≫ l ◁ σr =
      (ρ_ h).inv ≫ h ◁ adj.unit ≫ (α_ h l r).inv ≫ σl ▷ r := by
  rw [eq_mate_of_counit_pasting adj σr σl e]
  symm
  calc (ρ_ h).inv ≫ h ◁ adj.unit ≫ (α_ h l r).inv ≫
        ((λ_ (h ≫ l)).inv ≫ adj.unit ▷ (h ≫ l) ≫ (α_ l r (h ≫ l)).hom ≫
          l ◁ ((α_ r h l).inv ≫ σr ▷ l ≫ adj.counit) ≫ (ρ_ l).hom) ▷ r
      = 𝟙 _ ⊗≫ (𝟙 b ◁ (h ◁ adj.unit) ≫ adj.unit ▷ (h ≫ l ≫ r)) ⊗≫ l ◁ σr ▷ l ▷ r ⊗≫
          l ◁ adj.counit ▷ r ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ adj.unit ▷ h ⊗≫ l ◁ ((r ≫ h) ◁ adj.unit ≫ σr ▷ (l ≫ r)) ⊗≫
          l ◁ adj.counit ▷ r ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ adj.unit ▷ h ⊗≫ l ◁ σr ⊗≫ l ◁ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, rightZigzag]; bicategory
    _ = _ := by rw [adj.right_triangle]; bicategory

/-- The horizontal composites of two pairs of 2-morphisms which compose to identities compose to the
identity. -/
theorem hcomp_comp_hcomp_eq_id {B : Type*} [Bicategory B] {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c}
    {x : f ⟶ f'} {y : f' ⟶ f} {x' : g ⟶ g'} {y' : g' ⟶ g} (h : x ≫ y = 𝟙 f) (h' : x' ≫ y' = 𝟙 g) :
    (x ▷ g ≫ f' ◁ x') ≫ y ▷ g' ≫ f ◁ y' = 𝟙 (f ≫ g) := by
  rw [Category.assoc, whisker_exchange_assoc, ← whiskerLeft_comp, h', whiskerLeft_id,
    Category.comp_id, ← comp_whiskerRight, h, id_whiskerRight]

/-- The tensor products of two pairs of 2-morphisms which compose to identities compose to the
identity. -/
theorem tensorMap₂_comp_tensorMap₂_eq_id {M : Type*} [Bicategory M] (T : M × M ⥤ᵖ M) {a b a' b' : M}
    {f g : a ⟶ b} {f' g' : a' ⟶ b'} {x : f ⟶ g} {y : g ⟶ f} {x' : f' ⟶ g'} {y' : g' ⟶ f'}
    (h : x ≫ y = 𝟙 f) (h' : x' ≫ y' = 𝟙 f') :
    tensorMap₂ T x x' ≫ tensorMap₂ T y y' = 𝟙 _ :=
  (tensorMap₂_comp T x y x' y').symm.trans
    ((congrArg₂ (tensorMap₂ T) h h').trans (tensorMap₂_id T f f'))

/-- Every coherence paragraph has an inverse: a coherence paragraph in the opposite direction, the
value of which is always the inverse of the value of the first one. -/
theorem exists_isCoherence_inverse {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (p : Paragraph G₂ f g) (hp : p.IsCoherence) :
    ∃ q : Paragraph G₂ g f, q.IsCoherence ∧
      ∀ (N : SymMonBicat.{w, v, u₁}) (o : G₀ → N.carrier)
        (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))
        (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
          (N.evalSentence o m f ⟶ N.evalSentence o m g)),
        N.evalParagraph o m t p ≫ N.evalParagraph o m t q = 𝟙 _ ∧
          N.evalParagraph o m t q ≫ N.evalParagraph o m t p = 𝟙 _ :=
  Paragraph.rec
    (motive_1 := fun f g x => (Paragraph.single x).IsCoherence →
      ∃ q : Paragraph G₂ g f, q.IsCoherence ∧
        ∀ (N : SymMonBicat.{w, v, u₁}) (o : G₀ → N.carrier)
          (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))
          (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
            (N.evalSentence o m f ⟶ N.evalSentence o m g)),
          N.evalParagraph o m t (.single x) ≫ N.evalParagraph o m t q = 𝟙 _ ∧
            N.evalParagraph o m t q ≫ N.evalParagraph o m t (.single x) = 𝟙 _)
    (motive_2 := fun f g p => p.IsCoherence → ∃ q : Paragraph G₂ g f, q.IsCoherence ∧
      ∀ (N : SymMonBicat.{w, v, u₁}) (o : G₀ → N.carrier)
        (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))
        (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
          (N.evalSentence o m f ⟶ N.evalSentence o m g)),
        N.evalParagraph o m t p ≫ N.evalParagraph o m t q = 𝟙 _ ∧
          N.evalParagraph o m t q ≫ N.evalParagraph o m t p = 𝟙 _)
    (fun e he => by
      cases e with
      | gen e => exact (he : False).elim
      | sym x => exact ⟨.single (.word (.symInv x)), trivial, fun N o m _ =>
          ⟨(N.evalSymbol₂ o m x).hom_inv_id, (N.evalSymbol₂ o m x).inv_hom_id⟩⟩
      | symInv x => exact ⟨.single (.word (.sym x)), trivial, fun N o m _ =>
          ⟨(N.evalSymbol₂ o m x).inv_hom_id, (N.evalSymbol₂ o m x).hom_inv_id⟩⟩)
    (fun p p' ihp ihp' h => by
      have h' : p.IsCoherence ∧ p'.IsCoherence := h
      obtain ⟨q, hq, e⟩ := ihp h'.1
      obtain ⟨q', hq', e'⟩ := ihp' h'.2
      exact ⟨.single (.hcomp q q'), ⟨hq, hq'⟩, fun N o m t =>
        ⟨hcomp_comp_hcomp_eq_id (e' N o m t).1 (e N o m t).1,
          hcomp_comp_hcomp_eq_id (e' N o m t).2 (e N o m t).2⟩⟩)
    (fun p p' ihp ihp' h => by
      have h' : p.IsCoherence ∧ p'.IsCoherence := h
      obtain ⟨q, hq, e⟩ := ihp h'.1
      obtain ⟨q', hq', e'⟩ := ihp' h'.2
      exact ⟨.single (.tensor q q'), ⟨hq, hq'⟩, fun N o m t =>
        ⟨tensorMap₂_comp_tensorMap₂_eq_id _ (e N o m t).1 (e' N o m t).1,
          tensorMap₂_comp_tensorMap₂_eq_id _ (e N o m t).2 (e' N o m t).2⟩⟩)
    (fun x ih h => ih h)
    (fun x p ihx ihp h => by
      have h' : (Paragraph.single x).IsCoherence ∧ p.IsCoherence := h
      obtain ⟨r, hr, e⟩ := ihx h'.1
      obtain ⟨q, hq, e'⟩ := ihp h'.2
      refine ⟨q.append r, (Paragraph.isCoherence_append q r).2 ⟨hq, hr⟩, fun N o m t => ?_⟩
      rw [N.evalParagraph_append]
      have hx := e N o m t
      have hp := e' N o m t
      constructor
      · refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) hp.1)
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) hx.1).trans (Category.id_comp _))
      · refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) hx.2)
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) hp.2).trans (Category.id_comp _))) p hp

section Append

/-- Concatenation of 2-morphisms before a 1-morphism, written with horizontal composites. -/
theorem comp_hcomp_id {B : Type*} [Bicategory B] {a b c : B} {f g h : a ⟶ b} (x : f ⟶ g) (y : g ⟶ h)
    (k : b ⟶ c) : (x ≫ y) ▷ k ≫ h ◁ 𝟙 k = (x ▷ k ≫ g ◁ 𝟙 k) ≫ y ▷ k ≫ h ◁ 𝟙 k := by
  simp

/-- Concatenation of 2-morphisms after a 1-morphism, written with horizontal composites. -/
theorem id_hcomp_comp {B : Type*} [Bicategory B] {a b c : B} (k : a ⟶ b) {f g h : b ⟶ c} (x : f ⟶ g)
    (y : g ⟶ h) : 𝟙 k ▷ f ≫ k ◁ (x ≫ y) = (𝟙 k ▷ f ≫ k ◁ x) ≫ 𝟙 k ▷ g ≫ k ◁ y := by
  simp

variable (N : SymMonBicat.{w, v, u₁}) (o : G₀ → N.carrier)
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))
  (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence o m f ⟶ N.evalSentence o m g))

/-- The value of a concatenation followed by a 1-morphism. -/
theorem evalParagraph_whiskerLeft_append {a b c : FreeMonoidalCategory G₀}
    (k : BinarySentence G₁ b c) {f g h : BinarySentence G₁ a b} (p : Paragraph G₂ g h)
    (q : Paragraph G₂ f g) :
    N.evalParagraph o m t (.whiskerLeft k (p.append q)) =
      N.evalParagraph o m t (.whiskerLeft k q) ≫ N.evalParagraph o m t (.whiskerLeft k p) :=
  (congrArg (fun x => x ▷ _ ≫ _ ◁ 𝟙 _) (N.evalParagraph_append o m t p q)).trans
    (comp_hcomp_id _ _ _)

/-- The value of a concatenation preceded by a 1-morphism. -/
theorem evalParagraph_whiskerRight_append {a b c : FreeMonoidalCategory G₀}
    {f g h : BinarySentence G₁ b c} (p : Paragraph G₂ g h) (q : Paragraph G₂ f g)
    (k : BinarySentence G₁ a b) :
    N.evalParagraph o m t ((p.append q).whiskerRight k) =
      N.evalParagraph o m t (q.whiskerRight k) ≫ N.evalParagraph o m t (p.whiskerRight k) :=
  (congrArg (fun x => 𝟙 _ ▷ _ ≫ _ ◁ x) (N.evalParagraph_append o m t p q)).trans
    (id_hcomp_comp _ _ _)

/-- The value of a concatenation beside a 1-morphism on its left, followed by a 1-morphism. -/
theorem evalParagraph_whiskerLeft_tensor_append {a b a' b' c : FreeMonoidalCategory G₀}
    (k : BinarySentence G₁ (b.tensor b') c) (i : BinarySentence G₁ a b)
    {f g h : BinarySentence G₁ a' b'} (p : Paragraph G₂ g h) (q : Paragraph G₂ f g) :
    N.evalParagraph o m t (.whiskerLeft k (.tensor (.idCell i) (p.append q))) =
      N.evalParagraph o m t (.whiskerLeft k (.tensor (.idCell i) q)) ≫
        N.evalParagraph o m t (.whiskerLeft k (.tensor (.idCell i) p)) :=
  (congrArg (fun x => x ▷ _ ≫ _ ◁ 𝟙 _) ((congrArg₂ (tensorMap₂ N.monoidal.tensor)
    (Category.comp_id _).symm (N.evalParagraph_append o m t p q)).trans
      (tensorMap₂_comp _ _ _ _ _))).trans (comp_hcomp_id _ _ _)

/-- The value of a concatenation beside a 1-morphism on its right, preceded by a 1-morphism. -/
theorem evalParagraph_whiskerRight_append_tensor {a b a' b' c : FreeMonoidalCategory G₀}
    {f g h : BinarySentence G₁ a b} (p : Paragraph G₂ g h) (q : Paragraph G₂ f g)
    (i : BinarySentence G₁ a' b') (k : BinarySentence G₁ c (a.tensor a')) :
    N.evalParagraph o m t (((p.append q).tensor (.idCell i)).whiskerRight k) =
      N.evalParagraph o m t ((q.tensor (.idCell i)).whiskerRight k) ≫
        N.evalParagraph o m t ((p.tensor (.idCell i)).whiskerRight k) :=
  (congrArg (fun x => 𝟙 _ ▷ _ ≫ _ ◁ x) ((congrArg₂ (tensorMap₂ N.monoidal.tensor)
    (N.evalParagraph_append o m t p q) (Category.comp_id _).symm).trans
      (tensorMap₂_comp _ _ _ _ _))).trans (id_hcomp_comp _ _ _)

end Append

end FurtherNotions
