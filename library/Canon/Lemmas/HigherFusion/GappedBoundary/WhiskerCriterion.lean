/-
Bijectivity of whiskering between two adjoint pairs as invertibility of one 2-morphism.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Canon.Lemmas.HigherFusion.GappedBoundary.WhiskerBijective

/-!
# A criterion for bijective whiskering

Let `f ⊣ g` and `r ⊣ s` in a bicategory, `k` composable with `f`, and `i : r ⟶ f ≫ k`,
`p : f ≫ k ⟶ r`. Sending `t : A ≫ f ⟶ f` to `t` whiskered by `k` between `i` and `p` is bijective
for every endomorphism `A` exactly when the transpose of the image of one universal `t` is
invertible.

* `CategoryTheory.Bicategory.Adjunction.bijective_whisker_iff`: the criterion.
* `CategoryTheory.Bicategory.bijective_whisker_congr`: bijectivity along isomorphic 1-morphisms.
* `CategoryTheory.Bicategory.Adjunction.conjugateEquiv_eq_of_unit`: mates from units.
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- The 2-morphism `t`, whiskered by `k` between `i` and `p`. -/
abbrev whiskerBetween {f : a ⟶ b} {k : b ⟶ c} {r : a ⟶ c} (i : r ⟶ f ≫ k) (p : f ≫ k ⟶ r)
    {A : a ⟶ a} (t : A ≫ f ⟶ f) : A ≫ r ⟶ r :=
  A ◁ i ≫ (α_ _ _ _).inv ≫ t ▷ k ≫ p

/-- A mate is determined by the unit. -/
theorem Adjunction.conjugateEquiv_eq_of_unit {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} (adj₁ : l₁ ⊣ r₁)
    (adj₂ : l₂ ⊣ r₂) {φ : l₂ ⟶ l₁} {ψ : r₁ ⟶ r₂}
    (h : adj₂.unit ≫ φ ▷ r₂ = adj₁.unit ≫ l₁ ◁ ψ) : conjugateEquiv adj₁ adj₂ φ = ψ := by
  rw [conjugateEquiv_apply', ← whiskerLeft_comp_assoc, h]
  calc
    _ = 𝟙 _ ⊗≫ r₁ ◁ adj₁.unit ⊗≫ ((r₁ ≫ l₁) ◁ ψ ≫ adj₁.counit ▷ r₂) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ rightZigzag adj₁.unit adj₁.counit ⊗≫ ψ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [adj₁.right_triangle]; bicategory

/-- Transposing is natural in the source. -/
theorem Adjunction.homEquiv₂_whiskerRight_comp {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r)
    {A A' : a ⟶ b} {h : a ⟶ c} (θ : A ⟶ A') (t : A' ≫ l ⟶ h) :
    adj.homEquiv₂ (θ ▷ l ≫ t) = θ ≫ adj.homEquiv₂ t := by
  rw [Adjunction.homEquiv₂_apply, Adjunction.homEquiv₂_apply]
  calc
    _ = 𝟙 _ ⊗≫ (A ◁ adj.unit ≫ θ ▷ (l ≫ r)) ⊗≫ t ▷ r := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

variable {f : a ⟶ b} {g : b ⟶ a} {k : b ⟶ c} {r : a ⟶ c} {s : c ⟶ a}

/-- **Whiskering between two adjoint pairs is bijective exactly when the transpose of the image
of a universal 2-morphism is invertible.** -/
theorem Adjunction.bijective_whisker_iff (adjf : f ⊣ g) (adjr : r ⊣ s) (i : r ⟶ f ≫ k)
    (p : f ≫ k ⟶ r) {A₁ : a ⟶ a} (t₁ : A₁ ≫ f ⟶ f) (h₁ : IsIso (adjf.homEquiv₂ t₁)) :
    (∀ A : a ⟶ a, Function.Bijective fun t : A ≫ f ⟶ f => whiskerBetween i p t) ↔
      IsIso (adjr.homEquiv₂ (whiskerBetween i p t₁)) := by
  -- both transposes are natural in `A`
  have hr : ∀ {A : a ⟶ a} (θ : A ⟶ A₁),
      adjr.homEquiv₂ (whiskerBetween i p (θ ▷ f ≫ t₁)) =
        θ ≫ adjr.homEquiv₂ (whiskerBetween i p t₁) := fun {A} θ => by
    rw [← adjr.homEquiv₂_whiskerRight_comp θ]
    simp [whiskerBetween, ← whisker_exchange_assoc]
  have e : ∀ A : a ⟶ a, (fun θ : A ⟶ A₁ => θ ≫ adjr.homEquiv₂ (whiskerBetween i p t₁)) =
      adjr.homEquiv₂ ∘ (fun t : A ≫ f ⟶ f => whiskerBetween i p t) ∘
        fun θ : A ⟶ A₁ => θ ▷ f ≫ t₁ := fun A => funext fun θ => (hr θ).symm
  have hb : ∀ A : a ⟶ a, Function.Bijective fun θ : A ⟶ A₁ => θ ▷ f ≫ t₁ := fun A => by
    have e' : (fun θ : A ⟶ A₁ => θ ▷ f ≫ t₁) =
        adjf.homEquiv₂.symm ∘ fun θ : A ⟶ A₁ => θ ≫ adjf.homEquiv₂ t₁ :=
      funext fun θ => by simp [← adjf.homEquiv₂_whiskerRight_comp]
    rw [e']
    exact adjf.homEquiv₂.symm.bijective.comp
      ⟨fun θ θ' h => (cancel_mono (adjf.homEquiv₂ t₁)).1 h,
        fun θ => ⟨θ ≫ inv (adjf.homEquiv₂ t₁), by simp⟩⟩
  refine ⟨fun hK => isIso_of_bijective_comp _ fun A => ?_, fun h A => ?_⟩
  · rw [e A]
    exact adjr.homEquiv₂.bijective.comp ((hK A).comp (hb A))
  · refine (Function.Bijective.of_comp_iff' adjr.homEquiv₂.bijective _).1
      ((Function.Bijective.of_comp_iff _ (hb A)).1 ?_)
    rw [Function.comp_assoc, ← e A]
    exact ⟨fun θ θ' h' => (cancel_mono _).1 h', fun θ =>
        ⟨θ ≫ inv (adjr.homEquiv₂ (whiskerBetween i p t₁)), by simp⟩⟩

/-- Bijectivity of whiskering between two 2-morphisms does not change along isomorphic
1-morphisms. -/
theorem bijective_whisker_congr {f' : a ⟶ b} {k' : b ⟶ c} {r' : a ⟶ c} (ef : f ≅ f')
    (ek : k ≅ k') (er : r ≅ r') (i : r ⟶ f ≫ k) (p : f ≫ k ⟶ r) (A : a ⟶ a)
    (h : Function.Bijective fun t : A ≫ f ⟶ f => whiskerBetween i p t) :
    Function.Bijective fun t : A ≫ f' ⟶ f' =>
      whiskerBetween (er.inv ≫ i ≫ ef.hom ▷ k ≫ f' ◁ ek.hom)
        (f' ◁ ek.inv ≫ ef.inv ▷ k ≫ p ≫ er.hom) t := by
  have e : (fun t : A ≫ f' ⟶ f' =>
      whiskerBetween (er.inv ≫ i ≫ ef.hom ▷ k ≫ f' ◁ ek.hom)
        (f' ◁ ek.inv ≫ ef.inv ▷ k ≫ p ≫ er.hom) t) =
      Iso.homCongr (whiskerLeftIso A er) er ∘ (fun t : A ≫ f ⟶ f => whiskerBetween i p t) ∘
        Iso.homCongr (whiskerLeftIso A ef).symm ef.symm := by
    funext t
    simp [whiskerBetween, Iso.homCongr_apply, ← whisker_exchange_assoc]
  rw [e]
  exact (Iso.homCongr _ _).bijective.comp (h.comp (Iso.homCongr _ _).bijective)

end CategoryTheory.Bicategory
