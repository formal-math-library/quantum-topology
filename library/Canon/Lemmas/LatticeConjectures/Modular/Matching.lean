import Canon.Skein.Spider.WordProduct
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Data.List.Nodup

/-!
# Cups of noncrossing matchings of a word of points

A word of points gives an object, the product of the objects of its points nested to the right.
A noncrossing matching of the points, given by a map that sends each point to its partner, gives
a morphism from the unit to this object: one cup for each pair, nested as the pairs are.

## Main definitions

* `LatticeConjectures.Modular.wordObj`: the object of a word.
* `LatticeConjectures.Modular.IsCups`: a morphism is the cups of a noncrossing matching.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace LatticeConjectures.Modular

variable {α : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] (obj : α → C)

/-- The object of a word of points: the product of the objects of its points, nested to the
right. -/
@[implicit_reducible] def wordObj : List α → C
  | [] => 𝟙_ C
  | a :: l => obj a ⊗ wordObj l

/-- The object of a word is the ordered tensor product `Skein.tensorWord` along it. -/
theorem wordObj_eq_tensorWord : ∀ l : List α, wordObj obj l = _root_.Skein.tensorWord obj l
  | [] => rfl
  | a :: l => congrArg (obj a ⊗ ·) (wordObj_eq_tensorWord l)

/-- The objects of a pair of words, one in each sheet. -/
abbrev wordPair (w : Bool → List α) : C × C :=
  (wordObj obj (w false), wordObj obj (w true))

/-- The object of a concatenation is the product of the objects of the two words. -/
def appendIso : ∀ l₁ l₂ : List α, wordObj obj (l₁ ++ l₂) ≅ wordObj obj l₁ ⊗ wordObj obj l₂
  | [], l => (λ_ (wordObj obj l)).symm
  | a :: l₁, l₂ => whiskerLeftIso (obj a) (appendIso l₁ l₂) ≪≫ (α_ _ _ _).symm

/-- Appending to the empty word is the inverse left unitor. -/
theorem appendIso_nil_hom (l : List α) :
    (appendIso obj [] l).hom = (λ_ (wordObj obj l)).inv := rfl

/-- Splitting off the empty word is the left unitor. -/
theorem appendIso_nil_inv (l : List α) :
    (appendIso obj [] l).inv = (λ_ (wordObj obj l)).hom := rfl

/-- A first point stays in front when a word is split. -/
theorem appendIso_cons_hom (a : α) (l₁ l₂ : List α) :
    (appendIso obj (a :: l₁) l₂).hom =
      obj a ◁ (appendIso obj l₁ l₂).hom ≫ (α_ _ _ _).inv := rfl

/-- A first point stays in front when two words are joined. -/
theorem appendIso_cons_inv (a : α) (l₁ l₂ : List α) :
    (appendIso obj (a :: l₁) l₂).inv =
      (α_ _ _ _).hom ≫ obj a ◁ (appendIso obj l₁ l₂).inv := rfl

variable {obj}

/-- Putting a morphism from the unit into the word `l₁` in front of a word. -/
def prefixWith {l₁ : List α} (f : 𝟙_ C ⟶ wordObj obj l₁) (l₂ : List α) :
    wordObj obj l₂ ⟶ wordObj obj (l₁ ++ l₂) :=
  (λ_ _).inv ≫ f ▷ wordObj obj l₂ ≫ (appendIso obj l₁ l₂).inv

/-- Two morphisms from the unit side by side. -/
def join {l₁ l₂ : List α} (f : 𝟙_ C ⟶ wordObj obj l₁) (g : 𝟙_ C ⟶ wordObj obj l₂) :
    𝟙_ C ⟶ wordObj obj (l₁ ++ l₂) :=
  g ≫ prefixWith f l₂

/-- Two morphisms from the unit side by side are their product. -/
theorem join_eq {l₁ l₂ : List α} (f : 𝟙_ C ⟶ wordObj obj l₁) (g : 𝟙_ C ⟶ wordObj obj l₂) :
    join f g = (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ (appendIso obj l₁ l₂).inv := by
  simp [join, prefixWith, tensorHom_def']

variable (σ : α → α) (cup : ∀ a, 𝟙_ C ⟶ obj a ⊗ obj (σ a))

/-- The cup at `a` round the morphism `f`, followed by `g`. -/
def archHom (a : α) {l₁ l₂ : List α} (f : 𝟙_ C ⟶ wordObj obj l₁) (g : 𝟙_ C ⟶ wordObj obj l₂) :
    𝟙_ C ⟶ wordObj obj (a :: (l₁ ++ σ a :: l₂)) :=
  cup a ≫ obj a ◁ ((ρ_ (obj (σ a))).inv ≫ obj (σ a) ◁ g ≫ prefixWith f (σ a :: l₂))

/-- `IsCups obj σ cup l f`: the word `l` has a noncrossing matching by `σ` and `f` is the
morphism of its cups. The first point `a` is matched with `σ a`, and the points between them
and the points after them are matched among themselves. -/
inductive IsCups : (l : List α) → (𝟙_ C ⟶ wordObj obj l) → Prop
  | nil : IsCups [] (𝟙 (𝟙_ C))
  | arch (a : α) {l₁ l₂ : List α} {f : 𝟙_ C ⟶ wordObj obj l₁} {g : 𝟙_ C ⟶ wordObj obj l₂}
      (hf : IsCups l₁ f) (hg : IsCups l₂ g) :
      IsCups (a :: (l₁ ++ σ a :: l₂)) (archHom σ cup a f g)

variable {σ cup}

/-- The points of a matched word are closed under the matching, for an involution. -/
theorem IsCups.mem_partner (hσ : Function.Involutive σ) {l : List α} {f : 𝟙_ C ⟶ wordObj obj l}
    (h : IsCups σ cup l f) : ∀ x ∈ l, σ x ∈ l := by
  induction h with
  | nil => simp
  | arch a _ _ ihf ihg =>
    intro x hx
    simp only [List.mem_cons, List.mem_append] at hx ⊢
    rcases hx with rfl | hx | rfl | hx
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl (ihf x hx))
    · exact Or.inl (hσ a)
    · exact Or.inr (Or.inr (Or.inr (ihg x hx)))

/-- A word without repetitions splits at one of its points in one way. -/
theorem eq_and_eq_of_append_cons {b : α} : ∀ {l₁ l₁' l₂ l₂' : List α},
    b ∉ l₁ → b ∉ l₁' → l₁ ++ b :: l₂ = l₁' ++ b :: l₂' → l₁ = l₁' ∧ l₂ = l₂'
  | [], [], _, _, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], c :: l, _, _, _, h', h => (h' (by simp [(List.cons.inj h).1])).elim
  | c :: l, [], _, _, h', _, h => (h' (by simp [(List.cons.inj h).1])).elim
  | c :: l, c' :: l', _, _, hl, hl', h => by
    obtain ⟨hc, ht⟩ := List.cons.inj h
    have := eq_and_eq_of_append_cons (fun hb => hl (List.mem_cons_of_mem _ hb))
      (fun hb => hl' (List.mem_cons_of_mem _ hb)) ht
    exact ⟨by rw [hc, this.1], this.2⟩

/-- Cups of equal words without repetitions agree. -/
theorem IsCups.unique_aux {l : List α} {f : 𝟙_ C ⟶ wordObj obj l} (h : IsCups σ cup l f) :
    l.Nodup → ∀ {l'} {f' : 𝟙_ C ⟶ wordObj obj l'}, IsCups σ cup l' f' → ∀ e : l' = l,
      f' ≫ eqToHom (congrArg (wordObj obj) e) = f := by
  induction h with
  | nil =>
    intro _ l' f' h' e
    cases h' with
    | nil => exact Category.comp_id _
    | arch a _ _ => simp at e
  | @arch a l₁ l₂ f g hf hg ihf ihg =>
    intro hl l' f' h' e
    cases h' with
    | nil => simp at e
    | @arch a' l₁' l₂' f₁ g₁ hf' hg' =>
      obtain ⟨rfl, e'⟩ := List.cons.inj e
      have hnd : (l₁ ++ σ a' :: l₂).Nodup := (List.nodup_cons.1 hl).2
      have h1 : σ a' ∉ l₁ := fun hm =>
        (List.nodup_append.1 hnd).2.2 _ hm _ (List.mem_cons_self) rfl
      have hnd' : (l₁' ++ σ a' :: l₂').Nodup := e' ▸ hnd
      have h1' : σ a' ∉ l₁' := fun hm =>
        (List.nodup_append.1 hnd').2.2 _ hm _ (List.mem_cons_self) rfl
      obtain ⟨rfl, rfl⟩ := eq_and_eq_of_append_cons h1' h1 e'
      have hf1 := ihf (List.nodup_append.1 hnd).1 hf' rfl
      have hg1 := ihg (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).2 hg' rfl
      simp only [eqToHom_refl, Category.comp_id] at hf1 hg1 ⊢
      rw [hf1, hg1]

/-- A word without repetitions has at most one morphism of cups. -/
theorem IsCups.unique {l : List α} {f f' : 𝟙_ C ⟶ wordObj obj l} (hl : l.Nodup)
    (h : IsCups σ cup l f) (h' : IsCups σ cup l f') : f' = f := by
  simpa using h.unique_aux hl h' rfl

/-- A word has cups when its matching has no crossing: of two pairs, one that starts inside the
other ends inside it. -/
theorem exists_isCups [DecidableEq α] (cup : ∀ a, 𝟙_ C ⟶ obj a ⊗ obj (σ a))
    (hσ : Function.Involutive σ) (hne : ∀ a, σ a ≠ a) :
    ∀ l : List α, l.Nodup → (∀ x ∈ l, σ x ∈ l) →
      (∀ x ∈ l, ∀ z ∈ l, l.idxOf x < l.idxOf z → l.idxOf z < l.idxOf (σ x) →
        l.idxOf x < l.idxOf (σ z) ∧ l.idxOf (σ z) < l.idxOf (σ x)) →
      ∃ f, IsCups σ cup l f := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  intro hl hcl hnc
  subst hn
  cases l with
  | nil => exact ⟨_, IsCups.nil⟩
  | cons a r =>
    obtain ⟨u, v, rfl⟩ := List.append_of_mem
      ((List.mem_cons.1 (hcl a (List.mem_cons_self))).resolve_left (hne a))
    obtain ⟨ha, huv⟩ := List.nodup_cons.1 hl
    obtain ⟨hu, hbv, hdisj⟩ := List.nodup_append.1 huv
    obtain ⟨hb, hv⟩ := List.nodup_cons.1 hbv
    simp only [List.mem_append, List.mem_cons, not_or] at ha
    have hbu : σ a ∉ u := fun h => hdisj _ h _ (List.mem_cons_self) rfl
    have hidb : (a :: (u ++ σ a :: v)).idxOf (σ a) = u.length + 1 := by
      rw [List.idxOf_cons_ne _ (hne a).symm, List.idxOf_append_of_notMem hbu, List.idxOf_cons_self]
    have hidu : ∀ x ∈ u, (a :: (u ++ σ a :: v)).idxOf x = u.idxOf x + 1 := fun x hx => by
      rw [List.idxOf_cons_ne _ (by rintro rfl; exact ha.1 hx), List.idxOf_append_of_mem hx]
    have hidv : ∀ x ∈ v, (a :: (u ++ σ a :: v)).idxOf x = u.length + 1 + v.idxOf x + 1 :=
        fun x hx => by
      rw [List.idxOf_cons_ne _ (by rintro rfl; exact ha.2.2 hx),
        List.idxOf_append_of_notMem (fun h => hdisj _ h _ (List.mem_cons_of_mem _ hx) rfl),
        List.idxOf_cons_ne _ (by rintro rfl; exact hb hx)]
      omega
    have hcu : ∀ x ∈ u, σ x ∈ u := fun x hx => by
      have h := hnc a (List.mem_cons_self) x (by simp [hx])
        (by rw [List.idxOf_cons_self, hidu x hx]; omega)
        (by rw [hidu x hx, hidb]; exact Nat.succ_lt_succ (List.idxOf_lt_length_of_mem hx))
      have hm : σ x ∈ a :: (u ++ σ a :: v) := hcl x (by simp [hx])
      simp only [List.mem_cons, List.mem_append] at hm
      rcases hm with hm | hm | hm | hm
      · rw [hm] at h; exact absurd h.1 (lt_irrefl _)
      · exact hm
      · rw [hm] at h; exact absurd h.2 (lt_irrefl _)
      · have := h.2; rw [hidb, hidv _ hm] at this; omega
    have hcv : ∀ x ∈ v, σ x ∈ v := fun x hx => by
      have hm : σ x ∈ a :: (u ++ σ a :: v) := hcl x (by simp [hx])
      simp only [List.mem_cons, List.mem_append] at hm
      rcases hm with hm | hm | hm | hm
      · exact absurd (by rw [← hσ x, hm] at hx; exact hx) hb
      · have := hcu _ hm
        rw [hσ x] at this
        exact absurd rfl (hdisj _ this _ (List.mem_cons_of_mem _ hx))
      · exact absurd (hσ.injective hm ▸ hx) ha.2.2
      · exact hm
    obtain ⟨f, hf⟩ := ih u.length (by simp; omega) u rfl hu hcu fun x hx z hz h1 h2 => by
      have := hnc x (by simp [hx]) z (by simp [hz])
      rw [hidu x hx, hidu z hz, hidu _ (hcu x hx), hidu _ (hcu z hz)] at this
      have := this (by omega) (by omega)
      omega
    obtain ⟨g, hg⟩ := ih v.length (by simp; omega) v rfl hv hcv fun x hx z hz h1 h2 => by
      have := hnc x (by simp [hx]) z (by simp [hz])
      rw [hidv x hx, hidv z hz, hidv _ (hcv x hx), hidv _ (hcv z hz)] at this
      have := this (by omega) (by omega)
      omega
    exact ⟨_, IsCups.arch a hf hg⟩

/-! ### Adjacent pairs -/

/-- A morphism of words under a prefix. -/
def underPrefix : ∀ (l : List α) {l₁ l₂ : List α}, (wordObj obj l₁ ⟶ wordObj obj l₂) →
    (wordObj obj (l ++ l₁) ⟶ wordObj obj (l ++ l₂))
  | [], _, _, h => h
  | a :: l, _, _, h => obj a ◁ underPrefix l h

/-- A morphism of words on a prefix. -/
def onPrefix {l₁ l₁' : List α} (h : wordObj obj l₁ ⟶ wordObj obj l₁') (l : List α) :
    wordObj obj (l₁ ++ l) ⟶ wordObj obj (l₁' ++ l) :=
  (appendIso obj l₁ l).hom ≫ h ▷ wordObj obj l ≫ (appendIso obj l₁' l).inv

/-- Splitting a word is natural in the second part. -/
theorem appendIso_hom_naturality_right : ∀ (l : List α) {l₁ l₂ : List α}
    (h : wordObj obj l₁ ⟶ wordObj obj l₂),
    (appendIso obj l l₁).hom ≫ wordObj obj l ◁ h =
      underPrefix l h ≫ (appendIso obj l l₂).hom
  | [], l₁, l₂, h => by
    change (λ_ (wordObj obj l₁)).inv ≫ 𝟙_ C ◁ h = h ≫ (λ_ (wordObj obj l₂)).inv
    simp
  | a :: l, l₁, l₂, h => by
    change (obj a ◁ (appendIso obj l l₁).hom ≫ (α_ _ _ _).inv) ≫ (obj a ⊗ wordObj obj l) ◁ h =
      obj a ◁ underPrefix l h ≫ obj a ◁ (appendIso obj l l₂).hom ≫ (α_ _ _ _).inv
    rw [Category.assoc, ← associator_inv_naturality_right, ← whiskerLeft_comp_assoc,
      appendIso_hom_naturality_right l h, whiskerLeft_comp, Category.assoc]

/-- A prefix from the unit commutes with a morphism behind it. -/
theorem prefixWith_underPrefix {l : List α} (f : 𝟙_ C ⟶ wordObj obj l) {l₁ l₂ : List α}
    (h : wordObj obj l₁ ⟶ wordObj obj l₂) :
    prefixWith f l₁ ≫ underPrefix l h = h ≫ prefixWith f l₂ := by
  rw [← cancel_mono (appendIso obj l l₂).hom]
  simp only [prefixWith, Category.assoc, ← appendIso_hom_naturality_right, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id, ← whisker_exchange, leftUnitor_inv_naturality_assoc]

/-- A prefix from the unit followed by a morphism of the prefix is one prefix. -/
theorem prefixWith_comp {l₁ l₁' : List α} (f : 𝟙_ C ⟶ wordObj obj l₁)
    (h : wordObj obj l₁ ⟶ wordObj obj l₁') (l : List α) :
    prefixWith (f ≫ h) l = prefixWith f l ≫ onPrefix h l := by
  simp [prefixWith, onPrefix]

/-- The empty prefix changes nothing. -/
theorem prefixWith_nil (l : List α) :
    prefixWith (obj := obj) (l₁ := []) (𝟙 (𝟙_ C)) l = 𝟙 (wordObj obj l) := by
  change (λ_ (wordObj obj l)).inv ≫ 𝟙 (𝟙_ C) ▷ wordObj obj l ≫ (λ_ (wordObj obj l)).hom = _
  simp

/-- A morphism under a first point acts on a longer prefix. -/
theorem onPrefix_cons {l₁ l₁' : List α} (a : α) (h : wordObj obj l₁ ⟶ wordObj obj l₁')
    (l : List α) :
    onPrefix (l₁ := a :: l₁) (l₁' := a :: l₁') (obj a ◁ h) l = obj a ◁ onPrefix h l := by
  change (obj a ◁ (appendIso obj l₁ l).hom ≫ (α_ _ _ _).inv) ≫ (obj a ◁ h) ▷ wordObj obj l ≫
    (α_ _ _ _).hom ≫ obj a ◁ (appendIso obj l₁' l).inv = _
  simp [onPrefix]

variable (σ cup)

/-- The cup at `a` in front of a word. -/
def insertPair (a : α) (l : List α) : wordObj obj l ⟶ wordObj obj (a :: σ a :: l) :=
  (λ_ _).inv ≫ cup a ▷ wordObj obj l ≫ (α_ _ _ _).hom

/-- `Insertion σ cup a l l' h`: the word `l'` is `l` with the pair of `a` inserted as two adjacent
points, and `h` is the cup at that place. -/
inductive Insertion (a : α) : (l l' : List α) → (wordObj obj l ⟶ wordObj obj l') → Prop
  | here (l : List α) : Insertion a l (a :: σ a :: l) (insertPair σ cup a l)
  | cons (x : α) {l l' : List α} {h : wordObj obj l ⟶ wordObj obj l'} :
      Insertion a l l' h → Insertion a (x :: l) (x :: l') (obj x ◁ h)

variable {σ cup}

/-- A pair in front of a prefix is a pair in front of the word. -/
theorem onPrefix_insertPair (a : α) (l₁ l : List α) :
    onPrefix (insertPair σ cup a l₁) l = insertPair (obj := obj) σ cup a (l₁ ++ l) := by
  change (appendIso obj l₁ l).hom ≫
    ((λ_ (wordObj obj l₁)).inv ≫ cup a ▷ wordObj obj l₁ ≫ (α_ _ _ _).hom) ▷ wordObj obj l ≫
      (α_ _ _ _).hom ≫ obj a ◁ ((α_ _ _ _).hom ≫ obj (σ a) ◁ (appendIso obj l₁ l).inv) =
    (λ_ (wordObj obj (l₁ ++ l))).inv ≫ cup a ▷ wordObj obj (l₁ ++ l) ≫ (α_ _ _ _).hom
  rw [← cancel_epi (appendIso obj l₁ l).inv, Iso.inv_hom_id_assoc,
    leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  simp

/-- An insertion stays one in front of more points. -/
theorem Insertion.onPrefix {a : α} {l₁ l₁' : List α} {h : wordObj obj l₁ ⟶ wordObj obj l₁'}
    (hi : Insertion σ cup a l₁ l₁' h) (l : List α) :
    Insertion σ cup a (l₁ ++ l) (l₁' ++ l) (LatticeConjectures.Modular.onPrefix h l) := by
  induction hi with
  | here l₁ => rw [onPrefix_insertPair]; exact .here _
  | cons x _ ih => rw [onPrefix_cons]; exact ih.cons x

/-- A pair inserted into `l₁ ++ b :: l₂` is inserted into `l₁`, at its end at the latest, or into
`l₂`. -/
theorem Insertion.split {a b : α} :
    ∀ {l₁ l₂ l' : List α} {h : wordObj obj (l₁ ++ b :: l₂) ⟶ wordObj obj l'},
      Insertion σ cup a (l₁ ++ b :: l₂) l' h →
      ∀ (Q : ∀ m, (wordObj obj (l₁ ++ b :: l₂) ⟶ wordObj obj m) → Prop),
        (∀ m k, Insertion σ cup a l₁ m k →
          Q (m ++ b :: l₂) (LatticeConjectures.Modular.onPrefix k (b :: l₂))) →
        (∀ m k, Insertion σ cup a l₂ m k →
          Q (l₁ ++ b :: m) (LatticeConjectures.Modular.underPrefix l₁ (obj b ◁ k))) →
        Q l' h := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ l' h hi Q h1 h2
    cases hi with
    | here =>
      have := h1 _ _ (Insertion.here [])
      rw [onPrefix_insertPair] at this
      exact this
    | cons _ hk => exact h2 _ _ hk
  | cons x l₁ ih =>
    intro l₂ l' h hi Q h1 h2
    cases hi with
    | here =>
      have := h1 _ _ (Insertion.here (x :: l₁))
      rw [onPrefix_insertPair] at this
      exact this
    | cons _ hk =>
      refine ih hk (fun m k => Q (x :: m) (obj x ◁ k)) (fun m k hm => ?_)
        (fun m k hm => h2 m k hm)
      have := h1 _ _ (hm.cons x)
      rw [onPrefix_cons] at this
      exact this

/-- A cup beside a morphism from the unit, the morphism drawn first or last. -/
theorem cup_comp_whiskerLeft {A B X : C} (η : 𝟙_ C ⟶ A ⊗ B) (g : 𝟙_ C ⟶ X) :
    η ≫ A ◁ ((ρ_ B).inv ≫ B ◁ g) = g ≫ (λ_ X).inv ≫ η ▷ X ≫ (α_ A B X).hom := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  monoidal

/-- An arch round nothing is a pair in front. -/
theorem archHom_nil (a : α) {l : List α} (g : 𝟙_ C ⟶ wordObj obj l) :
    archHom σ cup a (l₁ := []) (𝟙 (𝟙_ C)) g = g ≫ insertPair (obj := obj) σ cup a l := by
  change cup a ≫ obj a ◁ ((ρ_ (obj (σ a))).inv ≫ obj (σ a) ◁ g ≫
    prefixWith (obj := obj) (l₁ := []) (𝟙 (𝟙_ C)) (σ a :: l)) = _
  rw [prefixWith_nil]
  exact (congrArg (fun k => cup a ≫ obj a ◁ ((ρ_ (obj (σ a))).inv ≫ k)) (Category.comp_id _)).trans
    (cup_comp_whiskerLeft (cup a) g)

/-- A morphism of the inside of an arch acts on the arch. -/
theorem archHom_comp_onPrefix (a : α) {l₁ l₁' l₂ : List α} (f : 𝟙_ C ⟶ wordObj obj l₁)
    (h : wordObj obj l₁ ⟶ wordObj obj l₁') (g : 𝟙_ C ⟶ wordObj obj l₂) :
    archHom σ cup a (f ≫ h) g =
      archHom σ cup a f g ≫ obj a ◁ onPrefix h (σ a :: l₂) := by
  simp only [archHom, prefixWith_comp]
  change cup a ≫ obj a ◁ _ = (cup a ≫ obj a ◁ _) ≫ obj a ◁ _
  rw [Category.assoc, ← whiskerLeft_comp, Category.assoc]
  exact congrArg (fun k => cup a ≫ obj a ◁ ((ρ_ (obj (σ a))).inv ≫ k))
    (Category.assoc (obj (σ a) ◁ g) (prefixWith f (σ a :: l₂)) (onPrefix h (σ a :: l₂))).symm

/-- A morphism of the points after an arch acts on the arch. -/
theorem archHom_comp_underPrefix (a : α) {l₁ l₂ l₂' : List α} (f : 𝟙_ C ⟶ wordObj obj l₁)
    (g : 𝟙_ C ⟶ wordObj obj l₂) (h : wordObj obj l₂ ⟶ wordObj obj l₂') :
    archHom σ cup a f (g ≫ h) =
      archHom σ cup a f g ≫
        obj a ◁ underPrefix l₁ (l₁ := σ a :: l₂) (l₂ := σ a :: l₂') (obj (σ a) ◁ h) := by
  simp only [archHom]
  change cup a ≫ obj a ◁ _ = (cup a ≫ obj a ◁ _) ≫ obj a ◁ _
  rw [Category.assoc, ← whiskerLeft_comp, Category.assoc, Category.assoc,
    prefixWith_underPrefix, whiskerLeft_comp (obj (σ a)) g h, Category.assoc]

/-- **Removal in any order.** Inserting an adjacent pair anywhere keeps a morphism of cups one. -/
theorem IsCups.insert {l l' : List α} {f : 𝟙_ C ⟶ wordObj obj l}
    {h : wordObj obj l ⟶ wordObj obj l'} {a : α} (hf : IsCups σ cup l f)
    (hi : Insertion σ cup a l l' h) : IsCups σ cup l' (f ≫ h) := by
  induction hf generalizing l' with
  | nil =>
    cases hi
    exact archHom_nil (σ := σ) (cup := cup) a (l := []) (𝟙 (𝟙_ C)) ▸
      IsCups.arch (l₁ := []) a .nil .nil
  | @arch b l₁ l₂ f g hf hg ihf ihg =>
    cases hi with
    | here =>
      rw [← archHom_nil]
      exact IsCups.arch (l₁ := []) a .nil (IsCups.arch b hf hg)
    | cons _ hk =>
      refine hk.split
        (fun m k => IsCups σ cup (b :: m) (archHom σ cup b f g ≫ obj b ◁ k))
        (fun m k hm => ?_) (fun m k hm => ?_)
      · rw [← archHom_comp_onPrefix]
        exact IsCups.arch b (ihf hm) hg
      · rw [← archHom_comp_underPrefix]
        exact IsCups.arch b hf (ihg hm)

/-- A matched word that is not empty has an adjacent pair. -/
theorem IsCups.exists_insertion {l : List α} {f : 𝟙_ C ⟶ wordObj obj l} (hf : IsCups σ cup l f)
    (hl : l ≠ []) : ∃ (a : α) (l₀ : List α) (f₀ : 𝟙_ C ⟶ wordObj obj l₀)
      (h : wordObj obj l₀ ⟶ wordObj obj l),
      IsCups σ cup l₀ f₀ ∧ Insertion σ cup a l₀ l h ∧ f = f₀ ≫ h := by
  induction hf with
  | nil => exact absurd rfl hl
  | @arch b l₁ l₂ f g hf hg ihf _ =>
    by_cases h₁ : l₁ = []
    · subst h₁
      cases hf
      exact ⟨b, l₂, g, _, hg, .here l₂, archHom_nil b g⟩
    · obtain ⟨a, l₀, f₀, h, hf₀, hi, rfl⟩ := ihf h₁
      exact ⟨a, _, _, _, IsCups.arch b hf₀ hg, (hi.onPrefix _).cons b,
        archHom_comp_onPrefix b f₀ h g⟩

/-- An insertion adds two points. -/
theorem Insertion.length_eq {a : α} {l l' : List α} {h : wordObj obj l ⟶ wordObj obj l'}
    (hi : Insertion σ cup a l l' h) : l'.length = l.length + 2 := by
  induction hi with
  | here => simp
  | cons _ _ ih => simp [ih]

/-- Induction on cups by the insertion of adjacent pairs. -/
theorem IsCups.induction_insertion {P : ∀ l, (𝟙_ C ⟶ wordObj obj l) → Prop}
    (nil : P [] (𝟙 (𝟙_ C)))
    (step : ∀ {a : α} {l l' : List α} {f : 𝟙_ C ⟶ wordObj obj l}
      {h : wordObj obj l ⟶ wordObj obj l'},
      IsCups σ cup l f → Insertion σ cup a l l' h → P l f → P l' (f ≫ h))
    {l : List α} {f : 𝟙_ C ⟶ wordObj obj l} (hf : IsCups σ cup l f) : P l f := by
  induction hn : l.length using Nat.strong_induction_on generalizing l f with
  | _ n ih =>
  by_cases hl : l = []
  · subst hl
    cases hf
    exact nil
  · obtain ⟨a, l₀, f₀, h, hf₀, hi, rfl⟩ := hf.exists_insertion hl
    exact step hf₀ hi (ih _ (hn ▸ hi.length_eq ▸ by omega) hf₀ rfl)

/-- Cups side by side are cups. -/
theorem IsCups.join {l₁ l₂ : List α} {f : 𝟙_ C ⟶ wordObj obj l₁} {g : 𝟙_ C ⟶ wordObj obj l₂}
    (hf : IsCups σ cup l₁ f) (hg : IsCups σ cup l₂ g) :
    IsCups σ cup (l₁ ++ l₂) (LatticeConjectures.Modular.join f g) := by
  refine IsCups.induction_insertion
    (P := fun l f => IsCups σ cup (l ++ l₂) (LatticeConjectures.Modular.join f g))
    ?_ (fun _ hi ih => ?_) hf
  · unfold LatticeConjectures.Modular.join
    rw [prefixWith_nil, Category.comp_id]
    exact hg
  · unfold LatticeConjectures.Modular.join
    rw [prefixWith_comp, ← Category.assoc]
    exact ih.insert (hi.onPrefix l₂)

/-- An arch written with the two parts side by side. -/
theorem archHom_eq (a : α) {l₁ l₂ : List α} (f : 𝟙_ C ⟶ wordObj obj l₁)
    (g : 𝟙_ C ⟶ wordObj obj l₂) :
    archHom σ cup a f g = cup a ≫ obj a ◁ ((λ_ (obj (σ a))).inv ≫
      (f ⊗ₘ ((ρ_ (obj (σ a))).inv ≫ obj (σ a) ◁ g)) ≫
        (appendIso obj l₁ (σ a :: l₂)).inv) := by
  refine congrArg (fun k => cup a ≫ obj a ◁ k) ?_
  change (ρ_ (obj (σ a))).inv ≫ obj (σ a) ◁ g ≫ (λ_ (obj (σ a) ⊗ wordObj obj l₂)).inv ≫
    f ▷ (obj (σ a) ⊗ wordObj obj l₂) ≫ (appendIso obj l₁ (σ a :: l₂)).inv = _
  simp only [tensorHom_def']
  monoidal

end LatticeConjectures.Modular
