/-
Natural families of 2-morphisms are determined by generating objects.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.WeakEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Words

/-!
# Natural families of 2-morphisms and generating objects

Let endomorphisms `Z x`, `Z' x` of the objects `x` of a linear 2-category have natural monoidal
exchanges with all 1-morphisms.  Invertible 2-morphisms `Z x ≅ Z' x` for a generating family of
objects that commute with the exchanges of the 1-morphisms between them extend to all objects.

* `FurtherProofs.MultifusionClassification.eq_of_isCondensate_map`: 2-morphisms to an image of an
  object are determined by the images of the 1-morphisms to generating objects.
* `FurtherProofs.CentralExtension.exists_extension`: the extension.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {B C : LinearTwoCat.{w, u} k}

/-- 2-morphisms agree if they do after whiskering with the 1-morphisms of a condensation. -/
theorem eq_of_sum {x y : B} {n : ℕ} {a : Fin n → B} {f : ∀ t, y ⟶ a t} {g : ∀ t, a t ⟶ y}
    {s : ∀ t, 𝟙 y ⟶ f t ≫ g t} {r : ∀ t, f t ≫ g t ⟶ 𝟙 y} (hs : ∑ t, s t ≫ r t = 𝟙 (𝟙 y))
    {u v : x ⟶ y} {θ η : u ⟶ v} (h : ∀ t, θ ▷ f t = η ▷ f t) : θ = η := by
  have := locallyPreadditive B
  have e (θ : u ⟶ v) : θ = ∑ t, (postcompUnit (s t) x).app u ≫ (θ ▷ f t) ▷ g t ≫
      (postcompCounit (r t) x).app v := by
    have e' (t : Fin n) : (postcompUnit (s t) x).app u ≫ (θ ▷ f t) ▷ g t ≫
        (postcompCounit (r t) x).app v =
          (postcompUnit (s t) x ≫ postcompCounit (r t) x).app u ≫ θ :=
      (congrArg (_ ≫ ·) ((postcompCounit (r t) x).naturality θ)).trans (Category.assoc _ _ _).symm
    simp only [e', ← Preadditive.sum_comp, ← NatTrans.app_sum, sum_postcompUnit hs]
    simp
  rw [e θ, e η]
  simp only [h]

/-- 2-morphisms to an image of a condensate of sums of objects agree if they do after whiskering
with the images of the 1-morphisms to these objects. -/
theorem eq_of_isCondensate_map {F : B → C} (Φ : LinearTwoFun B C F) {α : Sort*} {p : α → B} {y : B}
    (hy : B.IsCondensate p y) {x : C} {u v : x ⟶ F y} {θ η : u ⟶ v}
    (h : ∀ (a : α) (f : y ⟶ p a), θ ▷ (Φ.map y (p a)).obj f = η ▷ (Φ.map y (p a)).obj f) :
    θ = η := by
  obtain ⟨n, a, f, g, s, r, hs⟩ := hy
  have (a b : B) : ((ShortProofs.WeakEquivalence.toPseudofunctor Φ).mapFunctor a b).Additive :=
    (Φ.linear a b).1
  exact eq_of_sum ((ShortProofs.WeakEquivalence.toPseudofunctor Φ).sum_mapUnit hs)
    fun t => h (a t) (f t)

end FurtherProofs.MultifusionClassification

namespace FurtherProofs.CentralExtension

open Cells ShortProofs.HigherFusion.WittBimodule

section

variable {B : Type*} [Bicategory B] {a b a' b' : B}

/-- Commuting squares in terms of words. -/
theorem squareComm_iff {u : a ⟶ a'} {v : b ⟶ b'} {x y : a ⟶ b} {x' y' : a' ⟶ b'}
    {n : u ≫ x' ≅ x ≫ v} {m : u ≫ y' ≅ y ≫ v} {σ : x ⟶ y} {σ' : x' ⟶ y'} :
    SquareComm n m σ σ' ↔ left u (cell σ') * cell m.hom = cell n.hom * right v (cell σ) := by
  rw [left_cell, right_cell, ← cell_comp, ← cell_comp, cell_inj]
  rfl

/-- 2-morphisms between the legs in terms of words. -/
theorem legsComm_iff {x : a ⟶ b} {x' : a' ⟶ b'} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'}
    {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂} {s : u ⟶ u₂} {t : v ⟶ v₂} :
    LegsComm n m s t ↔ right x' (cell s) * cell m.hom = cell n.hom * left x (cell t) := by
  rw [left_cell, right_cell, ← cell_comp, ← cell_comp, cell_inj]
  rfl

/-- The word of a pasted square. -/
theorem cell_pasteNat [Bicategory.Strict B] {c c' : B} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
    {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} (n : u ≫ x₁' ≅ x₁ ≫ v)
    (m : v ≫ x₂' ≅ x₂ ≫ w) :
    cell (pasteNat n m).hom = right x₂' (cell n.hom) * left x₁ (cell m.hom) := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    cell_comp, cell_associator_hom, cell_associator_inv, one_mul, mul_one, left_cell, right_cell]

/-- The word of an average. -/
theorem cell_average [Bicategory.Strict B] {Za Za' : a ⟶ a} {Zb Zb' : b ⟶ b} {F : a ⟶ b} {G : b ⟶ a}
    (n : Za ≫ F ≅ F ≫ Zb) (n' : Za' ≫ F ≅ F ≫ Zb') (ν : Zb ⟶ Zb') (S : 𝟙 a ⟶ F ≫ G)
    (R : F ≫ G ⟶ 𝟙 a) : cell (average n n' ν S R) = left Za (cell S) * right G (cell n.hom *
      left F (cell ν) * cell n'.inv) * left Za' (cell R) := by
  simp only [average, cell_comp, cell_rightUnitor_hom, cell_rightUnitor_inv, cell_associator_hom,
    cell_associator_inv, one_mul, mul_one, left_cell, right_cell, mul_assoc, map_mul]

end

variable {k : Type w} [Field k] {B : LinearTwoCat.{w, u} k} {Z Z' : ∀ x : B, x ⟶ x}
  (n : ∀ {x y : B} (f : x ⟶ y), Z x ≫ f ≅ f ≫ Z y)
  (n' : ∀ {x y : B} (f : x ⟶ y), Z' x ≫ f ≅ f ≫ Z' y)
  (hn : ∀ {x y : B} {f g : x ⟶ y} (θ : f ⟶ g), SquareComm (n f) (n g) θ θ)
  (hn' : ∀ {x y : B} {f g : x ⟶ y} (θ : f ⟶ g), SquareComm (n' f) (n' g) θ θ)
  (hp : ∀ {x y z : B} (f : x ⟶ y) (g : y ⟶ z), pasteNat (n f) (n g) = n (f ≫ g))
  (hp' : ∀ {x y z : B} (f : x ⟶ y) (g : y ⟶ z), pasteNat (n' f) (n' g) = n' (f ≫ g))

include hn hn' hp hp' in
/-- The average of a 2-morphism that commutes with exchanges, whiskered with a 1-morphism. -/
theorem average_whiskerRight {a b y : B} {ν : Z a ⟶ Z' a} {μ : Z b ⟶ Z' b}
    (hν : ∀ c : a ⟶ b, LegsComm (n c) (n' c) ν μ) {F : y ⟶ a} {G : a ⟶ y} (S : 𝟙 y ⟶ F ≫ G)
    (R : F ≫ G ⟶ 𝟙 y) (h : y ⟶ b) :
    average (n F) (n' F) ν S R ▷ h ≫ (n' h).hom =
      ((ρ_ (Z y)).inv ≫ Z y ◁ (S ≫ R) ≫ (ρ_ (Z y)).hom) ▷ h ≫ (n h).hom ≫ h ◁ μ := by
  have e₁ : right h (cell R) = cell ((α_ F G h).inv ≫ R ▷ h ≫ (λ_ h).hom) := by
    simp only [cell_comp, cell_associator_inv, cell_leftUnitor_hom, one_mul, mul_one, right_cell]
  have h₁ := squareComm_iff.1 (hn' ((α_ F G h).inv ≫ R ▷ h ≫ (λ_ h).hom))
  have h₂ := squareComm_iff.1 (hn ((α_ F G h).inv ≫ R ▷ h ≫ (λ_ h).hom))
  have h₃ := congrArg (fun e => cell e.hom) (hp F (G ≫ h))
  have h₄ := congrArg (fun e => cell e.hom) (hp' F (G ≫ h))
  have h₅ := legsComm_iff.1 (hν (G ≫ h))
  rw [← e₁] at h₁ h₂
  simp only [cell_pasteNat] at h₃ h₄
  have h₆ : cell (n' F).inv * cell (n' F).hom = 1 := by
    rw [← cell_comp, Iso.inv_hom_id, cell_id]
  apply cell_injective
  calc cell (average (n F) (n' F) ν S R ▷ h ≫ (n' h).hom)
    _ = right h (left (Z y) (cell S)) * (right (G ≫ h) (cell (n F).hom * left F (cell ν) *
          cell (n' F).inv) * (left (Z' y) (right h (cell R)) * cell (n' h).hom)) := by
      rw [cell_comp, ← right_cell, cell_average, map_mul, map_mul, ← right_comp_apply,
        left_right_apply, mul_assoc, mul_assoc]
    _ = right h (left (Z y) (cell S)) * (right (G ≫ h) (cell (n F).hom) * left F
          (right (G ≫ h) (cell ν) * cell (n' (G ≫ h)).hom)) * right (Z' b) (right h (cell R)) := by
      rw [h₁, ← h₄, map_mul, map_mul, map_mul, left_right_apply]
      simp only [mul_assoc]
      rw [← mul_assoc (right (G ≫ h) (cell (n' F).inv)), ← map_mul, h₆, map_one, one_mul]
    _ = right h (left (Z y) (cell S)) * (cell (n (F ≫ G ≫ h)).hom * (left (F ≫ G ≫ h) (cell μ) *
          right (Z' b) (right h (cell R)))) := by
      rw [h₅, map_mul, left_comp_apply F (G ≫ h), ← h₃]
      simp only [mul_assoc]
    _ = right h (left (Z y) (cell S)) * (left (Z y) (right h (cell R)) * cell (n h).hom) *
          left h (cell μ) := by
      rw [e₁, exchange, ← e₁, ← mul_assoc (cell (n _).hom), ← h₂]
      simp only [mul_assoc]
    _ = _ := by
      simp only [cell_comp, ← right_cell, ← left_cell, cell_rightUnitor_hom, cell_rightUnitor_inv,
        one_mul, mul_one, map_mul, left_right_apply, mul_assoc]

include hn hn' in
/-- 2-morphisms that commute with the exchanges of 1-morphisms commute with those of a summand of
their sum. -/
theorem legsComm_of_sum {a b : B} {ν : Z a ⟶ Z' a} {μ : Z b ⟶ Z' b} {h : a ⟶ b} {N : ℕ}
    {f : Fin N → (a ⟶ b)} {s : ∀ t, h ⟶ f t} {r : ∀ t, f t ⟶ h} (hs : ∑ t, s t ≫ r t = 𝟙 h)
    (hf : ∀ t, LegsComm (n (f t)) (n' (f t)) ν μ) : LegsComm (n h) (n' h) ν μ := by
  have := MultifusionClassification.locallyPreadditive B
  have e (t : Fin N) : Z a ◁ (s t ≫ r t) ≫ ν ▷ h ≫ (n' h).hom =
      Z a ◁ (s t ≫ r t) ≫ (n h).hom ≫ h ◁ μ := by
    have h₁ : _ ≫ _ = _ ≫ _ := hn' (r t)
    have h₂ : _ ≫ _ = _ ≫ _ := hn (r t)
    have h₃ : _ ≫ _ = _ ≫ _ := hf t
    rw [whiskerLeft_comp, Category.assoc, Category.assoc, whisker_exchange_assoc, h₁,
      reassoc_of% h₃, whisker_exchange, reassoc_of% h₂]
  have e' := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin N)) = _) fun t _ => e t
  rw [← Preadditive.sum_comp, ← Preadditive.sum_comp, ← LocallyPreadditive.whiskerLeft_sum, hs,
    whiskerLeft_id, Category.id_comp, Category.id_comp] at e'
  exact e'

section

variable {α : Sort*} {p : α → B} (hB : B.Generates p)

include hn hn' hp hp' hB in
/-- A family of 2-morphisms at generating objects that commutes with all exchanges extends to all
objects. -/
theorem exists_extension_hom {ν : ∀ a, Z (p a) ⟶ Z' (p a)}
    (hν : ∀ (a b : α) (c : p a ⟶ p b), LegsComm (n c) (n' c) (ν a) (ν b)) :
    ∃ v : ∀ y, Z y ⟶ Z' y, ∀ (y : B) (b : α) (h : y ⟶ p b), LegsComm (n h) (n' h) (v y) (ν b) := by
  have := MultifusionClassification.locallyPreadditive B
  choose N a F G S R hSR using hB
  refine ⟨fun y => ∑ t, average (n (F y t)) (n' (F y t)) (ν (a y t)) (S y t) (R y t),
    fun y b h => ?_⟩
  have e (t : Fin (N y)) := average_whiskerRight n n' hn hn' hp hp' (hν (a y t) b) (S y t) (R y t) h
  rw [LegsComm, LocallyPreadditive.sum_whiskerRight, Preadditive.sum_comp,
    Finset.sum_congr rfl fun t _ => e t, ← Preadditive.sum_comp,
    ← LocallyPreadditive.sum_whiskerRight, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    ← LocallyPreadditive.whiskerLeft_sum, hSR]
  simp

include hp hp' hB in
/-- A family of 2-morphisms that commutes with the exchanges of the 1-morphisms to generating
objects commutes with all exchanges. -/
theorem legsComm_of_generates {v : ∀ y, Z y ⟶ Z' y}
    (hv : ∀ (y : B) (a : α) (h : y ⟶ p a), LegsComm (n h) (n' h) (v y) (v (p a))) {x y : B}
    (f : x ⟶ y) : LegsComm (n f) (n' f) (v x) (v y) := by
  refine MultifusionClassification.eq_of_isCondensate (hB y) fun a h => cell_injective ?_
  have h₁ := congrArg (fun e => cell e.hom) (hp f h)
  have h₂ := congrArg (fun e => cell e.hom) (hp' f h)
  have h₃ := legsComm_iff.1 (hv x a (f ≫ h))
  have h₄ := legsComm_iff.1 (hv y a h)
  have h₅ : cell (n' h).hom * cell (n' h).inv = 1 := by
    rw [← cell_comp, Iso.hom_inv_id, cell_id]
  simp only [cell_pasteNat] at h₁ h₂
  have key : right h (cell (v x ▷ f ≫ (n' f).hom)) * left f (cell (n' h).hom) =
      right h (cell ((n f).hom ≫ f ◁ v y)) * left f (cell (n' h).hom) := by
    rw [cell_comp, cell_comp, ← right_cell, ← left_cell, map_mul, map_mul, ← right_comp_apply,
      mul_assoc, h₂, h₃, ← h₁, mul_assoc, mul_assoc, ← left_right_apply, ← map_mul, h₄, map_mul,
      left_comp_apply]
  rw [← right_cell, ← right_cell, ← mul_one (right h _), ← map_one (left f), ← h₅, map_mul,
    ← mul_assoc, key, mul_assoc, ← map_mul, h₅, map_one, mul_one]

include hn hn' hp hp' hB in
/-- **A family of invertible 2-morphisms at generating objects that commutes with all exchanges
extends to all objects.** -/
theorem exists_extension {ν : ∀ a, Z (p a) ≅ Z' (p a)}
    (hν : ∀ (a b : α) (c : p a ⟶ p b), LegsComm (n c) (n' c) (ν a).hom (ν b).hom) :
    ∃ v : ∀ y, Z y ≅ Z' y, (∀ (x y : B) (f : x ⟶ y), LegsComm (n f) (n' f) (v x).hom (v y).hom) ∧
      ∀ a, v (p a) = ν a := by
  obtain ⟨v, hv⟩ := exists_extension_hom n n' hn hn' hp hp' hB hν
  obtain ⟨v', hv'⟩ := exists_extension_hom n' n hn' hn hp' hp hB (ν := fun a => (ν a).inv)
    fun a b c => (hν a b c).inv (ν a) (ν b)
  have e {Z : ∀ x : B, x ⟶ x} (n : ∀ {x y : B} (f : x ⟶ y), Z x ≫ f ≅ f ≫ Z y) {y : B}
      {θ : Z y ⟶ Z y} (h : ∀ (a : α) (f : y ⟶ p a), LegsComm (n f) (n f) θ (𝟙 (Z (p a)))) :
      θ = 𝟙 _ := by
    refine MultifusionClassification.eq_of_isCondensate (hB y) fun a f => ?_
    have h := h a f
    rw [LegsComm, whiskerLeft_id, Category.comp_id] at h
    rw [id_whiskerRight]
    exact (cancel_mono (n f).hom).1 (h.trans (Category.id_comp _).symm)
  have h (a : α) : v (p a) = (ν a).hom := by
    have h := (cancel_mono _).1 ((hv (p a) a (𝟙 _)).trans (hν a a (𝟙 _)).symm)
    exact (whiskerRight_iff _ _).1 h
  refine ⟨fun y => ⟨v y, v' y, e n fun a f => ?_, e n' fun a f => ?_⟩, fun x y f => ?_, fun a => ?_⟩
  · simpa using (hv y a f).comp (hv' y a f)
  · simpa using (hv' y a f).comp (hv y a f)
  · exact legsComm_of_generates n n' hp hp' hB (fun y a f => by rw [h]; exact hv y a f) f
  · exact Iso.ext (h a)

end

end FurtherProofs.CentralExtension
