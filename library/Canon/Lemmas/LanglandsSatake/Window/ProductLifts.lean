import Canon.Lemmas.LanglandsSatake.Window.Transition
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Monoidal structures computed along windows

Let the objects of a category have lifts to windows with an associative product.  A monoidal
structure is computed along the windows when at windows far apart the lift of a product is the
product of the lifts, naturally, and the associativity constraint is that of the windows.  Two
such monoidal structures have isomorphic products, and the isomorphisms carry the associativity
constraint of one to that of the other.

## Main definitions

* `LanglandsSatake.Window.ProductLifts`

## Main results

* `LanglandsSatake.Window.ProductLifts.exists_comparison`
-/

noncomputable section

universe w v u v' u'

open CategoryTheory

namespace LanglandsSatake.Window

variable {S : ℕ → ℕ → Type u} [∀ a b, Category.{v} (S a b)] (W : Product S) {C : Type u'}
  [Category.{v'} C] {lev : C → ℕ} (L : ∀ a b : ℕ, a ≤ b → (Below lev (b - a) ⥤ S a b))

/-- The lift of an object to a window. -/
abbrev liftObj {a b : ℕ} (h : a ≤ b) {A : C} (hA : lev A ≤ b - a) : S a b :=
  (L _ _ h).obj ⟨A, hA⟩

/-- The lift of a map to a window. -/
abbrev liftMap {a b : ℕ} (h : a ≤ b) {A B : C} (hA : lev A ≤ b - a) (hB : lev B ≤ b - a)
    (f : A ⟶ B) : liftObj L h hA ⟶ liftObj L h hB :=
  (L _ _ h).map (ObjectProperty.homMk f)

/-- At windows far apart the lifts of the products of a monoidal structure are the products of the
lifts, naturally and compatibly with the associativity constraints. -/
structure ProductLifts (M : MonoidalCategory C) where
  /-- The map from the lift of a product to the product of the lifts. -/
  hom (A B : C) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hA : lev A ≤ c - b) (hB : lev B ≤ b - a)
    (hT : lev (M.tensorObj A B) ≤ c - a) :
    liftObj L (hab.trans hbc) hT ⟶ W.prod (liftObj L hbc hA) (liftObj L hab hB)
  exists_isIso (A B : C) : ∃ n, ∀ {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hA : lev A ≤ c - b)
    (hB : lev B ≤ b - a) (hT : lev (M.tensorObj A B) ≤ c - a), a + n ≤ b → b + n ≤ c →
      IsIso (hom A B hab hbc hA hB hT)
  exists_natural {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') : ∃ n, ∀ {a b c : ℕ} (hab : a ≤ b)
    (hbc : b ≤ c) (hA : lev A ≤ c - b) (hA' : lev A' ≤ c - b) (hB : lev B ≤ b - a)
    (hB' : lev B' ≤ b - a) (hT : lev (M.tensorObj A B) ≤ c - a)
    (hT' : lev (M.tensorObj A' B') ≤ c - a), a + n ≤ b → b + n ≤ c →
      liftMap L (hab.trans hbc) hT hT' (M.tensorHom f g) ≫ hom A' B' hab hbc hA' hB' hT' =
        hom A B hab hbc hA hB hT ≫ W.wr (liftMap L hbc hA hA' f) _ ≫
          W.wl _ (liftMap L hab hB hB' g)
  exists_associator (A B D : C) : ∃ n, ∀ {a b c d : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hA : lev A ≤ d - c) (hB : lev B ≤ c - b) (hD : lev D ≤ b - a)
    (hAB : lev (M.tensorObj A B) ≤ d - b) (hBD : lev (M.tensorObj B D) ≤ c - a)
    (hT : lev (M.tensorObj (M.tensorObj A B) D) ≤ d - a)
    (hT' : lev (M.tensorObj A (M.tensorObj B D)) ≤ d - a), a + n ≤ b → b + n ≤ c → c + n ≤ d →
      liftMap L (hab.trans (hbc.trans hcd)) hT hT' (M.associator A B D).hom ≫
          hom A (M.tensorObj B D) (hab.trans hbc) hcd hA hBD hT' ≫
            W.wl _ (hom B D hab hbc hB hD hBD) =
        hom (M.tensorObj A B) D hab (hbc.trans hcd) hAB hD hT ≫
          W.wr (hom A B hbc hcd hA hB hAB) _ ≫ (W.assoc a b c d _ _ _).hom

variable {W L}

section Maps

variable {a b : ℕ} (h : a ≤ b) {A B D : C} (hA : lev A ≤ b - a) (hB : lev B ≤ b - a)

theorem liftMap_comp (hD : lev D ≤ b - a) (f : A ⟶ B) (g : B ⟶ D) :
    liftMap L h hA hD (f ≫ g) = liftMap L h hA hB f ≫ liftMap L h hB hD g :=
  (L _ _ h).map_comp (X := ⟨A, hA⟩) (Y := ⟨B, hB⟩) (Z := ⟨D, hD⟩) (ObjectProperty.homMk f)
    (ObjectProperty.homMk g)

theorem liftMap_id : liftMap L h hA hA (𝟙 A) = 𝟙 _ :=
  (L _ _ h).map_id ⟨A, hA⟩

theorem liftMap_injective (hL : (L _ _ h).FullyFaithful) {f g : A ⟶ B}
    (e : liftMap L h hA hB f = liftMap L h hA hB g) : f = g :=
  congrArg (fun t => t.hom) (hL.map_injective e)

variable [Preadditive C] [∀ a b, Preadditive (S a b)]

section Add

variable [hL : ∀ a b (h : a ≤ b), (L a b h).Additive]

include hL

theorem liftMap_add (f g : A ⟶ B) :
    liftMap L h hA hB (f + g) = liftMap L h hA hB f + liftMap L h hA hB g :=
  (L _ _ h).map_add (X := ⟨A, hA⟩) (Y := ⟨B, hB⟩) (f := ObjectProperty.homMk f)
    (g := ObjectProperty.homMk g)

theorem liftMap_zero : liftMap L h hA hB (0 : A ⟶ B) = 0 :=
  (L _ _ h).map_zero ⟨A, hA⟩ ⟨B, hB⟩

end Add

theorem liftMap_smul {k : Type w} [Semiring k] [Linear k C] [∀ a b, Linear k (S a b)]
    [hL : ∀ a b (h : a ≤ b), (L a b h).Linear k] (r : k) (f : A ⟶ B) :
    liftMap L h hA hB (r • f) = r • liftMap L h hA hB f :=
  (L _ _ h).map_smul (X := ⟨A, hA⟩) (Y := ⟨B, hB⟩) r (ObjectProperty.homMk f)

end Maps

namespace ProductLifts

variable {M M' : MonoidalCategory C} (R : ProductLifts W L M) (R' : ProductLifts W L M')
  (hL : ∀ (a b : ℕ) (h : a ≤ b), (L a b h).FullyFaithful)

include hL in
/-- The product of two maps is known by its lifts. -/
theorem tensorHom_eq {A A' B B' : C} {f : A ⟶ A'} {g : B ⟶ B'}
    {t : M.tensorObj A B ⟶ M.tensorObj A' B'} (ht : ∃ n, ∀ {a b c : ℕ} (hab : a ≤ b)
      (hbc : b ≤ c) (hA : lev A ≤ c - b) (hA' : lev A' ≤ c - b) (hB : lev B ≤ b - a)
      (hB' : lev B' ≤ b - a) (hT : lev (M.tensorObj A B) ≤ c - a)
      (hT' : lev (M.tensorObj A' B') ≤ c - a), a + n ≤ b → b + n ≤ c →
        liftMap L (hab.trans hbc) hT hT' t ≫ R.hom A' B' hab hbc hA' hB' hT' =
          R.hom A B hab hbc hA hB hT ≫ W.wr (liftMap L hbc hA hA' f) _ ≫
            W.wl _ (liftMap L hab hB hB' g)) :
    M.tensorHom f g = t := by
  obtain ⟨n₁, h₁⟩ := ht
  obtain ⟨n₂, h₂⟩ := R.exists_natural f g
  obtain ⟨n₃, h₃⟩ := R.exists_isIso A' B'
  let n := n₁ + n₂ + n₃ + lev A + lev B + lev A' + lev B' + lev (M.tensorObj A B) +
    lev (M.tensorObj A' B')
  have h : 0 ≤ n := by omega
  have h' : n ≤ n + n := by omega
  have hA : lev A ≤ n + n - n := by omega
  have hA' : lev A' ≤ n + n - n := by omega
  have hB : lev B ≤ n - 0 := by omega
  have hB' : lev B' ≤ n - 0 := by omega
  have hT : lev (M.tensorObj A B) ≤ n + n - 0 := by omega
  have hT' : lev (M.tensorObj A' B') ≤ n + n - 0 := by omega
  have := h₃ h h' hA' hB' hT' (by omega) (by omega)
  exact liftMap_injective (h.trans h') hT hT' (hL _ _ _) ((cancel_mono _).1
    ((h₂ h h' hA hA' hB hB' hT hT' (by omega) (by omega)).trans
      (h₁ h h' hA hA' hB hB' hT hT' (by omega) (by omega)).symm))

section Linear

variable [Preadditive C] [∀ a b, Preadditive (S a b)] {A A' B B' : C}

section Add

variable [∀ a b (h : a ≤ b), (L a b h).Additive]

include R hL

theorem tensorHom_add_left [∀ a b c, (W.tensor a b c).Additive] (f f' : A ⟶ A') (g : B ⟶ B') :
    M.tensorHom (f + f') g = M.tensorHom f g + M.tensorHom f' g := by
  obtain ⟨n₁, h₁⟩ := R.exists_natural f g
  obtain ⟨n₂, h₂⟩ := R.exists_natural f' g
  refine R.tensorHom_eq hL ⟨n₁ + n₂, fun hab hbc hA hA' hB hB' hT hT' h h' => ?_⟩
  rw [liftMap_add, liftMap_add, Preadditive.add_comp,
    h₁ hab hbc hA hA' hB hB' hT hT' (by omega) (by omega),
    h₂ hab hbc hA hA' hB hB' hT hT' (by omega) (by omega)]
  simp [Product.wr, Functor.map_add]

theorem tensorHom_add_right [∀ a b c (X : S b c), ((W.tensor a b c).obj X).Additive] (f : A ⟶ A')
    (g g' : B ⟶ B') : M.tensorHom f (g + g') = M.tensorHom f g + M.tensorHom f g' := by
  obtain ⟨n₁, h₁⟩ := R.exists_natural f g
  obtain ⟨n₂, h₂⟩ := R.exists_natural f g'
  refine R.tensorHom_eq hL ⟨n₁ + n₂, fun hab hbc hA hA' hB hB' hT hT' h h' => ?_⟩
  rw [liftMap_add, liftMap_add, Preadditive.add_comp,
    h₁ hab hbc hA hA' hB hB' hT hT' (by omega) (by omega),
    h₂ hab hbc hA hA' hB hB' hT hT' (by omega) (by omega)]
  simp [Product.wl, Functor.map_add]

end Add

variable {k : Type w} [Semiring k] [Linear k C] [∀ a b, Linear k (S a b)]
  [∀ a b (h : a ≤ b), (L a b h).Linear k]

include R hL in
theorem tensorHom_smul_left [∀ a b c, (W.tensor a b c).Linear k] (r : k) (f : A ⟶ A')
    (g : B ⟶ B') : M.tensorHom (r • f) g = r • M.tensorHom f g := by
  obtain ⟨n₁, h₁⟩ := R.exists_natural f g
  refine R.tensorHom_eq hL ⟨n₁, fun hab hbc hA hA' hB hB' hT hT' h h' => ?_⟩
  rw [liftMap_smul, liftMap_smul, Linear.smul_comp, h₁ hab hbc hA hA' hB hB' hT hT' h h']
  simp [Product.wr, Functor.map_smul]

include R hL in
theorem tensorHom_smul_right [∀ a b c (X : S b c), ((W.tensor a b c).obj X).Linear k] (r : k)
    (f : A ⟶ A') (g : B ⟶ B') : M.tensorHom f (r • g) = r • M.tensorHom f g := by
  obtain ⟨n₁, h₁⟩ := R.exists_natural f g
  refine R.tensorHom_eq hL ⟨n₁, fun hab hbc hA hA' hB hB' hT hT' h h' => ?_⟩
  rw [liftMap_smul, liftMap_smul, Linear.smul_comp, h₁ hab hbc hA hA' hB hB' hT hT' h h']
  simp [Product.wl, Functor.map_smul]

variable [∀ a b (h : a ≤ b), (L a b h).Additive] [∀ a b c, (W.tensor a b c).Additive]
  [∀ a b c (X : S b c), ((W.tensor a b c).obj X).Additive] [∀ a b c, (W.tensor a b c).Linear k]
  [∀ a b c (X : S b c), ((W.tensor a b c).obj X).Linear k]
  [hk : ∀ A B : C, Module.Finite k (A ⟶ B)]

include hL hk in
/-- **The lifts are natural for all maps at once.** -/
theorem exists_forall_natural (A A' B B' : C) : ∃ n, ∀ {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hA : lev A ≤ c - b) (hA' : lev A' ≤ c - b) (hB : lev B ≤ b - a) (hB' : lev B' ≤ b - a)
    (hT : lev (M.tensorObj A B) ≤ c - a) (hT' : lev (M.tensorObj A' B') ≤ c - a),
      a + n ≤ b → b + n ≤ c → ∀ (f : A ⟶ A') (g : B ⟶ B'),
        liftMap L (hab.trans hbc) hT hT' (M.tensorHom f g) ≫ R.hom A' B' hab hbc hA' hB' hT' =
          R.hom A B hab hbc hA hB hT ≫ W.wr (liftMap L hbc hA hA' f) _ ≫
            W.wl _ (liftMap L hab hB hB' g) := by
  obtain ⟨s, hs⟩ := (hk A A').fg_top
  obtain ⟨t, ht⟩ := (hk B B').fg_top
  choose n h using fun f : A ⟶ A' => fun g : B ⟶ B' => R.exists_natural f g
  refine ⟨s.sup fun f => t.sup fun g => n f g,
    fun {a b c} hab hbc hA hA' hB hB' hT hT' hab' hbc' f g => ?_⟩
  have hn : ∀ f ∈ s, ∀ g ∈ t, n f g ≤ s.sup fun f => t.sup fun g => n f g := fun f hf g hg =>
    (Finset.le_sup (f := fun g => n f g) hg).trans
      (Finset.le_sup (f := fun f => t.sup fun g => n f g) hf)
  have hf : f ∈ Submodule.span k (s : Set (A ⟶ A')) := hs ▸ Submodule.mem_top
  have hg : g ∈ Submodule.span k (t : Set (B ⟶ B')) := ht ▸ Submodule.mem_top
  induction hf using Submodule.span_induction with
  | mem f hf =>
    induction hg using Submodule.span_induction with
    | mem g hg =>
      have := hn f hf g hg
      exact h f g hab hbc hA hA' hB hB' hT hT' (by omega) (by omega)
    | zero =>
      have e : M.tensorHom f (0 : B ⟶ B') = 0 := by
        simpa using R.tensorHom_add_right hL f (0 : B ⟶ B') 0
      simp [e, liftMap_zero, Product.wl]
    | add g g' _ _ hg hg' =>
      rw [R.tensorHom_add_right hL, liftMap_add, liftMap_add, Preadditive.add_comp, hg, hg']
      simp [Product.wl, Functor.map_add]
    | smul r g _ hg =>
      rw [R.tensorHom_smul_right hL, liftMap_smul, liftMap_smul, Linear.smul_comp, hg]
      simp [Product.wl, Functor.map_smul]
  | zero =>
    have e : M.tensorHom (0 : A ⟶ A') g = 0 := by
      simpa using R.tensorHom_add_left hL (0 : A ⟶ A') 0 g
    simp [e, liftMap_zero, Product.wr]
  | add f f' _ _ hf hf' =>
    rw [R.tensorHom_add_left hL, liftMap_add, liftMap_add, Preadditive.add_comp, hf, hf']
    simp [Product.wr, Functor.map_add]
  | smul r f _ hf =>
    rw [R.tensorHom_smul_left hL, liftMap_smul, liftMap_smul, Linear.smul_comp, hf]
    simp [Product.wr, Functor.map_smul]

end Linear

include hL in
/-- The products of two objects in two monoidal structures are compared at every window. -/
theorem exists_iso (A B : C) : ∃ n, ∀ a b c, ∃ i : M.tensorObj A B ≅ M'.tensorObj A B,
    a + n ≤ b → b + n ≤ c → ∀ (hab : a ≤ b) (hbc : b ≤ c) (hA : lev A ≤ c - b)
      (hB : lev B ≤ b - a) (hT : lev (M.tensorObj A B) ≤ c - a)
      (hT' : lev (M'.tensorObj A B) ≤ c - a),
        liftMap L (hab.trans hbc) hT hT' i.hom ≫ R'.hom A B hab hbc hA hB hT' =
          R.hom A B hab hbc hA hB hT := by
  obtain ⟨n₁, h₁⟩ := R.exists_isIso A B
  obtain ⟨n₂, h₂⟩ := R'.exists_isIso A B
  let n := n₁ + n₂ + lev A + lev B + lev (M.tensorObj A B) + lev (M'.tensorObj A B)
  have key : ∀ a b c, a + n ≤ b → b + n ≤ c → ∃ i : M.tensorObj A B ≅ M'.tensorObj A B,
      ∀ (hab : a ≤ b) (hbc : b ≤ c) (hA : lev A ≤ c - b) (hB : lev B ≤ b - a)
        (hT : lev (M.tensorObj A B) ≤ c - a) (hT' : lev (M'.tensorObj A B) ≤ c - a),
          liftMap L (hab.trans hbc) hT hT' i.hom ≫ R'.hom A B hab hbc hA hB hT' =
            R.hom A B hab hbc hA hB hT := by
    intro a b c hn hn'
    have hab : a ≤ b := by omega
    have hbc : b ≤ c := by omega
    have hA : lev A ≤ c - b := by omega
    have hB : lev B ≤ b - a := by omega
    have hT : lev (M.tensorObj A B) ≤ c - a := by omega
    have hT' : lev (M'.tensorObj A B) ≤ c - a := by omega
    have := h₁ hab hbc hA hB hT (by omega) (by omega)
    have := h₂ hab hbc hA hB hT' (by omega) (by omega)
    refine ⟨(ObjectProperty.ι _).mapIso ((hL _ _ (hab.trans hbc)).preimageIso (X := ⟨_, hT⟩)
      (Y := ⟨_, hT'⟩) (asIso (R.hom A B hab hbc hA hB hT) ≪≫
        (asIso (R'.hom A B hab hbc hA hB hT')).symm)), fun _ _ _ _ _ _ => ?_⟩
    refine (congrArg (· ≫ R'.hom A B hab hbc hA hB hT')
      ((hL _ _ (hab.trans hbc)).map_preimage _)).trans ?_
    simp
  obtain ⟨i₀, -⟩ := key 0 n (n + n) (by omega) (by omega)
  refine ⟨n, fun a b c => ?_⟩
  by_cases h : a + n ≤ b ∧ b + n ≤ c
  · obtain ⟨i, hi⟩ := key a b c h.1 h.2
    exact ⟨i, fun _ _ => hi⟩
  · exact ⟨i₀, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [∀ a b, Preadditive (S a b)]
  [∀ a b, Linear k (S a b)] [∀ a b (h : a ≤ b), (L a b h).Linear k]
  [∀ a b (h : a ≤ b), (L a b h).Additive] [∀ a b c, (W.tensor a b c).Additive]
  [∀ a b c (X : S b c), ((W.tensor a b c).obj X).Additive] [∀ a b c, (W.tensor a b c).Linear k]
  [∀ a b c (X : S b c), ((W.tensor a b c).obj X).Linear k]
  [hk : ∀ A B : C, Module.Finite k (A ⟶ B)]

include R R' hL hk in
/-- **Two monoidal structures computed along the windows are compared by natural isomorphisms of the
products, which carry the associativity constraint of one to that of the other.**  The isomorphisms
may depend on the windows, where they are those of the lifts. -/
theorem exists_comparison : ∃ i : ∀ (A B : C) (_ _ _ : ℕ), M.tensorObj A B ≅ M'.tensorObj A B,
    (∀ A B : C, ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c → ∀ (hab : a ≤ b) (hbc : b ≤ c)
      (hA : lev A ≤ c - b) (hB : lev B ≤ b - a) (hT : lev (M.tensorObj A B) ≤ c - a)
      (hT' : lev (M'.tensorObj A B) ≤ c - a),
        liftMap L (hab.trans hbc) hT hT' (i A B a b c).hom ≫ R'.hom A B hab hbc hA hB hT' =
          R.hom A B hab hbc hA hB hT) ∧
    (∀ A A' B B' : C, ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c → ∀ (f : A ⟶ A') (g : B ⟶ B'),
      M.tensorHom f g ≫ (i A' B' a b c).hom = (i A B a b c).hom ≫ M'.tensorHom f g) ∧
    ∀ A B D : C, ∃ n, ∀ a b c d, a + n ≤ b → b + n ≤ c → c + n ≤ d →
      (M.associator A B D).hom ≫ (i A (M.tensorObj B D) a c d).hom ≫
          M'.whiskerLeft A (i B D a b c).hom =
        (i (M.tensorObj A B) D a b d).hom ≫ M'.whiskerRight (i A B b c d).hom D ≫
          (M'.associator A B D).hom := by
  choose n i hi using R.exists_iso R' hL
  refine ⟨i, fun A B => ⟨n A B, hi A B⟩, fun A A' B B' => ?_, fun A B D => ?_⟩
  · obtain ⟨n₁, h₁⟩ := R.exists_forall_natural hL (k := k) A A' B B'
    obtain ⟨n₂, h₂⟩ := R'.exists_forall_natural hL (k := k) A A' B B'
    obtain ⟨n₃, h₃⟩ := R'.exists_isIso A' B'
    refine ⟨n A B + n A' B' + n₁ + n₂ + n₃ + lev A + lev A' + lev B + lev B' +
      lev (M.tensorObj A B) + lev (M.tensorObj A' B') + lev (M'.tensorObj A B) +
      lev (M'.tensorObj A' B'), fun a b c hn hn' f g => ?_⟩
    have hab : a ≤ b := by omega
    have hbc : b ≤ c := by omega
    have hA : lev A ≤ c - b := by omega
    have hA' : lev A' ≤ c - b := by omega
    have hB : lev B ≤ b - a := by omega
    have hB' : lev B' ≤ b - a := by omega
    have hT : lev (M.tensorObj A B) ≤ c - a := by omega
    have hT' : lev (M.tensorObj A' B') ≤ c - a := by omega
    have hV : lev (M'.tensorObj A B) ≤ c - a := by omega
    have hV' : lev (M'.tensorObj A' B') ≤ c - a := by omega
    have := h₃ hab hbc hA' hB' hV' (by omega) (by omega)
    refine liftMap_injective (hab.trans hbc) hT hV' (hL _ _ _) ?_
    rw [← cancel_mono (R'.hom A' B' hab hbc hA' hB' hV'), liftMap_comp _ hT hT' hV',
      liftMap_comp _ hT hV hV', Category.assoc, Category.assoc,
      hi A' B' a b c (by omega) (by omega) hab hbc hA' hB' hT' hV',
      h₁ hab hbc hA hA' hB hB' hT hT' (by omega) (by omega),
      h₂ hab hbc hA hA' hB hB' hV hV' (by omega) (by omega), ← Category.assoc (liftMap L _ hT hV _),
      hi A B a b c (by omega) (by omega) hab hbc hA hB hT hV]
  · let T₁ := M.tensorObj A B
    let T₂ := M.tensorObj B D
    let V₁ := M'.tensorObj A B
    let V₂ := M'.tensorObj B D
    obtain ⟨n₁, h₁⟩ := R'.exists_forall_natural hL (k := k) A A T₂ V₂
    obtain ⟨n₂, h₂⟩ := R'.exists_forall_natural hL (k := k) T₁ V₁ D D
    obtain ⟨n₃, h₃⟩ := R.exists_associator A B D
    obtain ⟨n₄, h₄⟩ := R'.exists_associator A B D
    obtain ⟨n₅, h₅⟩ := R'.exists_isIso A V₂
    obtain ⟨n₆, h₆⟩ := R'.exists_isIso B D
    refine ⟨n A B + n B D + n T₁ D + n A T₂ + n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + lev A + lev B + lev D +
      lev T₁ + lev T₂ + lev V₁ + lev V₂ + lev (M.tensorObj T₁ D) + lev (M.tensorObj A T₂) +
      lev (M'.tensorObj T₁ D) + lev (M'.tensorObj A T₂) + lev (M'.tensorObj V₁ D) +
      lev (M'.tensorObj A V₂), fun a b c d hn hn' hn'' => ?_⟩
    have hab : a ≤ b := by omega
    have hbc : b ≤ c := by omega
    have hcd : c ≤ d := by omega
    have hA : lev A ≤ d - c := by omega
    have hB : lev B ≤ c - b := by omega
    have hD : lev D ≤ b - a := by omega
    have hT₁ : lev T₁ ≤ d - b := by omega
    have hT₂ : lev T₂ ≤ c - a := by omega
    have hV₁ : lev V₁ ≤ d - b := by omega
    have hV₂ : lev V₂ ≤ c - a := by omega
    have hT : lev (M.tensorObj T₁ D) ≤ d - a := by omega
    have hT' : lev (M.tensorObj A T₂) ≤ d - a := by omega
    have hX : lev (M'.tensorObj T₁ D) ≤ d - a := by omega
    have hX' : lev (M'.tensorObj A T₂) ≤ d - a := by omega
    have hV : lev (M'.tensorObj V₁ D) ≤ d - a := by omega
    have hV' : lev (M'.tensorObj A V₂) ≤ d - a := by omega
    have := h₅ (hab.trans hbc) hcd hA hV₂ hV' (by omega) (by omega)
    have := h₆ hab hbc hB hD hV₂ (by omega) (by omega)
    have : IsIso (W.wl (liftObj L hcd hA) (R'.hom B D hab hbc hB hD hV₂)) :=
      inferInstanceAs (IsIso (((W.tensor a c d).obj _).map _))
    have e₁ := h₁ (hab.trans hbc) hcd hA hA hT₂ hV₂ hX' hV' (by omega) (by omega) (𝟙 A)
      (i B D a b c).hom
    have e₂ := h₂ hab (hbc.trans hcd) hT₁ hV₁ hD hD hX hV (by omega) (by omega) (i A B b c d).hom
      (𝟙 D)
    have e₃ := h₃ hab hbc hcd hA hB hD hT₁ hT₂ hT hT' (by omega) (by omega) (by omega)
    have e₄ := h₄ hab hbc hcd hA hB hD hV₁ hV₂ hV hV' (by omega) (by omega) (by omega)
    have i₁ := hi A T₂ a c d (by omega) (by omega) (hab.trans hbc) hcd hA hT₂ hT' hX'
    have i₂ := hi B D a b c (by omega) (by omega) hab hbc hB hD hT₂ hV₂
    have i₃ := hi T₁ D a b d (by omega) (by omega) hab (hbc.trans hcd) hT₁ hD hT hX
    have i₄ := hi A B b c d (by omega) (by omega) hbc hcd hA hB hT₁ hV₁
    have w₁ : M'.whiskerLeft A (i B D a b c).hom = M'.tensorHom (𝟙 A) (i B D a b c).hom :=
      (MonoidalCategory.id_tensorHom A _).symm
    have w₂ : M'.whiskerRight (i A B b c d).hom D = M'.tensorHom (i A B b c d).hom (𝟙 D) :=
      (MonoidalCategory.tensorHom_id _ D).symm
    rw [liftMap_id, W.wr_id, Category.id_comp] at e₁
    rw [liftMap_id, W.wl_id, Category.comp_id] at e₂
    refine liftMap_injective (hab.trans (hbc.trans hcd)) hT hV' (hL _ _ _) ?_
    rw [← cancel_mono (R'.hom A V₂ (hab.trans hbc) hcd hA hV₂ hV'),
      ← cancel_mono (W.wl _ (R'.hom B D hab hbc hB hD hV₂)), w₁, w₂, liftMap_comp _ hT hT' hV',
      liftMap_comp _ hT' hX' hV', liftMap_comp _ hT hX hV', liftMap_comp _ hX hV hV']
    simp only [Category.assoc]
    rw [e₄, reassoc_of% e₁, reassoc_of% e₂, reassoc_of% i₁, reassoc_of% i₃, ← W.wl_comp, i₂,
      ← W.wr_comp_assoc, i₄, e₃]

end ProductLifts

end LanglandsSatake.Window

end
