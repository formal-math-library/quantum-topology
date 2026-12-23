import Canon.Lemmas.ShortProofs.HigherFusion.WittBimodule.Average

/-!
# Extending 2-morphisms that commute with exchanges

Let endomorphisms `Z x`, `Z' x` of the objects `x` of a bicategory have natural monoidal exchanges
with all 1-morphisms.  A 2-morphism `Z o ⟶ Z' o` that commutes with the exchanges of the
endomorphisms of `o` extends to all objects by averages along the parts that meet `o`.

## Main results

* `exists_natural_extension`: the extension commutes with all exchanges.
-/

universe w v u

open CategoryTheory Bicategory ShortProofs.HigherFusion.WittBimodule

namespace FurtherProofs.MultifusionClassification

variable {B : Type u} [Bicategory.{w, v} B] {Z Z' : ∀ x : B, x ⟶ x}
  (n : ∀ {x y : B} (f : x ⟶ y), Z x ≫ f ≅ f ≫ Z y)
  (n' : ∀ {x y : B} (f : x ⟶ y), Z' x ≫ f ≅ f ≫ Z' y)
  (hn : ∀ {x y : B} {f g : x ⟶ y} (θ : f ⟶ g), SquareComm (n f) (n g) θ θ)
  (hn' : ∀ {x y : B} {f g : x ⟶ y} (θ : f ⟶ g), SquareComm (n' f) (n' g) θ θ)
  (hp : ∀ {x y z : B} (f : x ⟶ y) (g : y ⟶ z), pasteNat (n f) (n g) = n (f ≫ g))
  (hp' : ∀ {x y z : B} (f : x ⟶ y) (g : y ⟶ z), pasteNat (n' f) (n' g) = n' (f ≫ g))
  {o : B} {ν : Z o ⟶ Z' o} (hν : ∀ c : o ⟶ o, LegsComm (n c) (n' c) ν ν)

include hp hp' hν in
/-- An average commutes with the exchanges of the 1-morphisms from `o`. -/
theorem legsComm_average {y : B} {F : y ⟶ o} {G : o ⟶ y} {S : 𝟙 y ⟶ F ≫ G} {R : F ≫ G ⟶ 𝟙 y}
    (hSR : ∀ h : o ⟶ y, h ◁ (S ≫ R) = 𝟙 _) (h : o ⟶ y) :
    LegsComm (n h) (n' h) ν (average (n F) (n' F) ν S R) := by
  have h₁ := congrArg Iso.hom (hp h F)
  have h₂ := congrArg Iso.hom (hp' h F)
  have h₃ := hν (h ≫ F)
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    at h₁ h₂
  unfold LegsComm average at *
  symm
  calc
    _ = 𝟙 _ ⊗≫ ((n h).hom ▷ 𝟙 y ≫ (h ≫ Z y) ◁ S) ⊗≫ h ◁ (n F).hom ▷ G ⊗≫ (h ≫ F) ◁ ν ▷ G ⊗≫
        h ◁ (n' F).inv ▷ G ⊗≫ (h ≫ Z' y) ◁ R ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (Z o ≫ h) ◁ S ⊗≫ (((α_ (Z o) h F).inv ≫ (n h).hom ▷ F ≫ (α_ h (Z y) F).hom ≫
        h ◁ (n F).hom ≫ (α_ h F (Z o)).inv) ≫ (h ≫ F) ◁ ν) ▷ G ⊗≫ h ◁ (n' F).inv ▷ G ⊗≫
          (h ≫ Z' y) ◁ R ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (Z o ≫ h) ◁ S ⊗≫ ν ▷ h ▷ F ▷ G ⊗≫ (n' h).hom ▷ F ▷ G ⊗≫
        h ◁ ((n' F).hom ≫ (n' F).inv) ▷ G ⊗≫ (h ≫ Z' y) ◁ R ⊗≫ 𝟙 _ := by
      rw [h₁, ← h₃, ← h₂]; bicategory
    _ = 𝟙 _ ⊗≫ ((Z o ≫ h) ◁ S ≫ (ν ▷ h ≫ (n' h).hom) ▷ (F ≫ G)) ⊗≫
        (h ≫ Z' y) ◁ R ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (ν ▷ h ≫ (n' h).hom) ▷ 𝟙 y ⊗≫ (h ≫ Z' y) ◁ (S ≫ R) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by
      rw [hSR]; bicategory

include hn hn' hp hp' in
/-- An average commutes with the exchanges of all 1-morphisms. -/
theorem legsComm_average_of_factor {x y : B} {F : x ⟶ o} {G : o ⟶ x} {S : 𝟙 x ⟶ F ≫ G}
    {R : F ≫ G ⟶ 𝟙 x} (hSR : ∀ g : x ⟶ o, (S ≫ R) ▷ g = 𝟙 _) {q : y ⟶ o} {p : o ⟶ y}
    {a : Z y ⟶ q ≫ p} {b : q ≫ p ⟶ Z' y} (h : ∀ h : o ⟶ y, LegsComm (n h) (n' h) ν (a ≫ b))
    (f : x ⟶ y) : LegsComm (n f) (n' f) (average (n F) (n' F) ν S R) (a ≫ b) := by
  have h₁ := congrArg Iso.hom (hp F (G ≫ f))
  have h₂ := congrArg Iso.hom (hp' F (G ≫ f))
  have h₃ := h (G ≫ f)
  have h₄ := hn' ((α_ F G f).inv ≫ R ▷ f ≫ (λ_ f).hom)
  have h₅ := hn ((α_ F G f).inv ≫ R ▷ f ≫ (λ_ f).hom)
  have h₆ := hn ((λ_ f).inv ≫ (S ≫ R) ▷ f ≫ (λ_ f).hom)
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    at h₁ h₂
  unfold SquareComm at h₄ h₅ h₆
  unfold LegsComm average at *
  calc
    _ = 𝟙 _ ⊗≫ Z x ◁ S ▷ f ⊗≫ (n F).hom ▷ (G ≫ f) ⊗≫ F ◁ ν ▷ (G ≫ f) ⊗≫
        (n' F).inv ▷ (G ≫ f) ⊗≫ (Z' x ◁ ((α_ F G f).inv ≫ R ▷ f ≫ (λ_ f).hom) ≫ (n' f).hom) := by
      bicategory
    _ = 𝟙 _ ⊗≫ Z x ◁ S ▷ f ⊗≫ (n F).hom ▷ (G ≫ f) ⊗≫ F ◁ ν ▷ (G ≫ f) ⊗≫
        ((n' F).inv ≫ (n' F).hom) ▷ (G ≫ f) ⊗≫ F ◁ (n' (G ≫ f)).hom ⊗≫
          ((α_ F G f).inv ≫ R ▷ f ≫ (λ_ f).hom) ▷ Z' y := by
      rw [h₄, ← h₂]; bicategory
    _ = 𝟙 _ ⊗≫ Z x ◁ S ▷ f ⊗≫ (n F).hom ▷ (G ≫ f) ⊗≫ F ◁ (ν ▷ (G ≫ f) ≫ (n' (G ≫ f)).hom) ⊗≫
          ((α_ F G f).inv ≫ R ▷ f ≫ (λ_ f).hom) ▷ Z' y := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ Z x ◁ S ▷ f ⊗≫ ((α_ _ _ _).inv ≫ (n F).hom ▷ (G ≫ f) ≫ (α_ _ _ _).hom ≫
          F ◁ (n (G ≫ f)).hom ≫ (α_ _ _ _).inv) ⊗≫ ((F ≫ G ≫ f) ◁ (a ≫ b) ≫
            ((α_ F G f).inv ≫ R ▷ f ≫ (λ_ f).hom) ▷ Z' y) := by
      rw [h₃]; bicategory
    _ = 𝟙 _ ⊗≫ Z x ◁ S ▷ f ⊗≫ ((n (F ≫ G ≫ f)).hom ≫
          ((α_ F G f).inv ≫ R ▷ f ≫ (λ_ f).hom) ▷ Z y) ⊗≫ f ◁ (a ≫ b) := by
      rw [h₁, whisker_exchange]; bicategory
    _ = (Z x ◁ ((λ_ f).inv ≫ (S ≫ R) ▷ f ≫ (λ_ f).hom) ≫ (n f).hom) ≫ f ◁ (a ≫ b) := by
      rw [← h₅]; bicategory
    _ = (n f).hom ≫ (((λ_ f).inv ≫ (S ≫ R) ▷ f ≫ (λ_ f).hom) ▷ Z y ≫ f ◁ a) ≫ f ◁ b := by
      rw [h₆]; bicategory
    _ = (n f).hom ⊗≫ f ◁ a ⊗≫ (S ≫ R) ▷ (f ≫ q) ▷ p ⊗≫ f ◁ b := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by
      rw [hSR]; bicategory

include hn hn' hp hp' hν in
/-- **A 2-morphism that commutes with the exchanges of the endomorphisms of `o` extends to a family
that commutes with all exchanges.** -/
theorem exists_natural_extension (hS : ∀ x : B, ∃ (F : x ⟶ o) (G : o ⟶ x) (S : 𝟙 x ⟶ F ≫ G)
    (R : F ≫ G ⟶ 𝟙 x), (∀ g : x ⟶ o, (S ≫ R) ▷ g = 𝟙 _) ∧ ∀ h : o ⟶ x, h ◁ (S ≫ R) = 𝟙 _) :
    ∃ v : ∀ x, Z x ⟶ Z' x, (∀ (x y : B) (f : x ⟶ y), LegsComm (n f) (n' f) (v x) (v y)) ∧
      v o = ν := by
  choose F G S R hR hL using hS
  refine ⟨fun x => average (n (F x)) (n' (F x)) ν (S x) (R x), fun x y f => ?_, ?_⟩
  · have h := legsComm_average n n' hp hp' hν (hL y)
    have h' : average (n (F y)) (n' (F y)) ν (S y) (R y) =
        ((ρ_ (Z y)).inv ≫ Z y ◁ S y ≫ (α_ _ _ _).inv) ≫ (n (F y)).hom ▷ G y ≫
          (F y ◁ ν) ▷ G y ≫ (n' (F y)).inv ▷ G y ≫ (α_ _ _ _).hom ≫ Z' y ◁ R y ≫
            (ρ_ (Z' y)).hom := by
      simp [average]
    beta_reduce
    rw [h'] at h ⊢
    exact legsComm_average_of_factor n n' hn hn' hp hp' (hR x) h f
  · have h₁ := legsComm_average n n' hp hp' hν (hL o) (𝟙 o)
    have h₂ := hν (𝟙 o)
    unfold LegsComm at h₁ h₂
    have h₃ := (cancel_epi _).1 (h₁.symm.trans h₂)
    simpa using h₃

end FurtherProofs.MultifusionClassification
