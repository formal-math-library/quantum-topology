/-
Whiskering between a split corner and its composites.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.WhiskerCriterion

/-!
# Whiskering between corners

Whiskering between two 2-morphisms composes, and is natural in the endomorphism of the source.
A splitting of the whiskering of an idempotent of `k` intertwines whiskering by `k` with whiskering
between the splitting. With a second splitting having the same image, this gives an exact corner
of a composite: a splitting which commutes with all whiskered 2-morphisms and on which whiskering
is bijective.

* `CategoryTheory.Bicategory.whiskerBetween_whiskerBetween`,
  `CategoryTheory.Bicategory.whiskerBetween_loop`: composition and loops.
* `CategoryTheory.Bicategory.exists_exactCorner`: the corner of a composite.
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c d : B} {f : a ⟶ b} {k : b ⟶ c} {r : a ⟶ c}
  {A A' : a ⟶ a}

/-- Whiskering between 2-morphisms composes. -/
theorem whiskerBetween_whiskerBetween {k' : c ⟶ d} {r' : a ⟶ d} (i : r ⟶ f ≫ k) (p : f ≫ k ⟶ r)
    (i' : r' ⟶ r ≫ k') (p' : r ≫ k' ⟶ r') (t : A ≫ f ⟶ f) :
    whiskerBetween i' p' (whiskerBetween i p t) =
      whiskerBetween (i' ≫ i ▷ k' ≫ (α_ _ _ _).hom) ((α_ _ _ _).inv ≫ p ▷ k' ≫ p') t := by
  simp [whiskerBetween]

/-- Whiskering between 2-morphisms is natural in the endomorphism. -/
theorem whiskerRight_comp_whiskerBetween (i : r ⟶ f ≫ k) (p : f ≫ k ⟶ r) (θ : A' ⟶ A)
    (t : A ≫ f ⟶ f) : θ ▷ r ≫ whiskerBetween i p t = whiskerBetween i p (θ ▷ f ≫ t) := by
  simp [whiskerBetween, ← whisker_exchange_assoc]

/-- Whiskering between the two halves of a split loop is the identity. -/
theorem whiskerBetween_loop {m : b ⟶ b} (σ : 𝟙 b ⟶ m) (σ' : m ⟶ 𝟙 b)
    (h : f ◁ σ ≫ f ◁ σ' = 𝟙 _) (t : A ≫ f ⟶ f) :
    whiskerBetween ((ρ_ f).inv ≫ f ◁ σ) (f ◁ σ' ≫ (ρ_ f).hom) t = t := by
  calc
    _ = 𝟙 _ ⊗≫ ((A ≫ f) ◁ σ ≫ t ▷ m) ⊗≫ f ◁ σ' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ t ▷ 𝟙 b ⊗≫ (f ◁ σ ≫ f ◁ σ') ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = t := by rw [h]; bicategory

/-- Whiskered by `k`, the 2-morphism `t` is carried by `i` and `p` to `t'`. -/
def Intertwines (i : r ⟶ f ≫ k) (p : f ≫ k ⟶ r) (t : A ≫ f ⟶ f) (t' : A ≫ r ⟶ r) : Prop :=
  A ◁ i ≫ (α_ _ _ _).inv ≫ t ▷ k = t' ≫ i ∧ (α_ _ _ _).inv ≫ t ▷ k ≫ p = A ◁ p ≫ t'

variable {i : r ⟶ f ≫ k} {p : f ≫ k ⟶ r} {t : A ≫ f ⟶ f} {t' : A ≫ r ⟶ r}

/-- An intertwined 2-morphism is the whiskering between a splitting. -/
theorem Intertwines.eq_whiskerBetween (h : Intertwines i p t t') (hip : i ≫ p = 𝟙 r) :
    whiskerBetween i p t = t' := by
  rw [whiskerBetween, h.2, ← whiskerLeft_comp_assoc, hip]
  simp

/-- The splitting of a whiskered idempotent intertwines. -/
theorem intertwines_of_split (hip : i ≫ p = 𝟙 r) (e : k ⟶ k) (hpi : p ≫ i = f ◁ e)
    (t : A ≫ f ⟶ f) : Intertwines i p t (whiskerBetween i p t) := by
  have hf : A ◁ (f ◁ e) ≫ (α_ _ _ _).inv ≫ t ▷ k = (α_ _ _ _).inv ≫ t ▷ k ≫ f ◁ e := by
    rw [← whisker_exchange]
    bicategory
  have hi : i ≫ f ◁ e = i := by rw [← hpi, reassoc_of% hip]
  have hp : f ◁ e ≫ p = p := by rw [← hpi, Category.assoc, hip, Category.comp_id]
  constructor
  · calc
      _ = A ◁ (i ≫ f ◁ e) ≫ (α_ _ _ _).inv ≫ t ▷ k := by rw [hi]
      _ = A ◁ i ≫ (α_ _ _ _).inv ≫ t ▷ k ≫ p ≫ i := by
        rw [whiskerLeft_comp, Category.assoc, hf, hpi]
      _ = _ := by simp [whiskerBetween]
  · calc
      _ = (α_ _ _ _).inv ≫ t ▷ k ≫ f ◁ e ≫ p := by rw [hp]
      _ = A ◁ (p ≫ i) ≫ (α_ _ _ _).inv ≫ t ▷ k ≫ p := by rw [hpi, reassoc_of% hf]
      _ = _ := by simp [whiskerBetween]

/-- Intertwinings compose. -/
theorem Intertwines.comp {k' : c ⟶ d} {r' : a ⟶ d} {i' : r' ⟶ r ≫ k'} {p' : r ≫ k' ⟶ r'}
    {t'' : A ≫ r' ⟶ r'} (h : Intertwines i p t t') (h' : Intertwines i' p' t' t'') :
    Intertwines (i' ≫ i ▷ k' ≫ (α_ _ _ _).hom) ((α_ _ _ _).inv ≫ p ▷ k' ≫ p') t t'' := by
  constructor
  · calc
      _ = A ◁ i' ≫ (α_ _ _ _).inv ≫ (A ◁ i ≫ (α_ _ _ _).inv ≫ t ▷ k) ▷ k' ≫ (α_ _ _ _).hom := by
        simp
      _ = (A ◁ i' ≫ (α_ _ _ _).inv ≫ t' ▷ k') ≫ i ▷ k' ≫ (α_ _ _ _).hom := by
        rw [h.1]; simp
      _ = _ := by rw [h'.1]; simp
  · calc
      _ = A ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ ((α_ _ _ _).inv ≫ t ▷ k ≫ p) ▷ k' ≫ p' := by
        simp
      _ = A ◁ ((α_ _ _ _).inv ≫ p ▷ k') ≫ (α_ _ _ _).inv ≫ t' ▷ k' ≫ p' := by
        rw [h.2]; simp
      _ = _ := by rw [h'.2]; simp

/-- An intertwined 2-morphism commutes with the idempotent of the splitting. -/
theorem Intertwines.idempotent_comm (h : Intertwines i p t t') :
    A ◁ (p ≫ i) ≫ (α_ _ _ _).inv ≫ t ▷ k = (α_ _ _ _).inv ≫ t ▷ k ≫ p ≫ i := by
  rw [whiskerLeft_comp, Category.assoc, h.1, reassoc_of% h.2]

variable {z s : B} {R : a ⟶ z} {P : z ⟶ s} {P' : s ⟶ z} {k₀ : b ⟶ s} {w : a ⟶ s}

/-- **The exact corner of a composite.** Let `w` split `f ◁ e` as a corner of `f ≫ k₀` with a left
inverse of whiskering, let `R ≫ P` be isomorphic to `w`, let `R` whisker the loop of `P` to one
with a retraction, let the whiskerings into the endomorphisms of `w` have the same image, and let
2-morphisms into `w` be determined at the identity of its source.
Then the composite with `P'` has a corner on `R` commuting with every whiskered 2-morphism, on
which whiskering is bijective. -/
theorem exists_exactCorner (inc : w ⟶ f ≫ k₀) (prj : f ≫ k₀ ⟶ w) (hip : inc ≫ prj = 𝟙 w)
    (e : k₀ ⟶ k₀) (hpi : prj ≫ inc = f ◁ e) {k₀' : s ⟶ b} (τ : 𝟙 b ⟶ k₀ ≫ k₀')
    (τ' : k₀ ≫ k₀' ⟶ 𝟙 b) (hτ : f ◁ (τ ≫ e ▷ k₀') ≫ f ◁ (e ▷ k₀' ≫ τ') = 𝟙 _)
    (j : w ≅ R ≫ P) (η : 𝟙 z ⟶ P ≫ P') (η' : P ≫ P' ⟶ 𝟙 z) (hη : R ◁ η ≫ R ◁ η' = 𝟙 _)
    (hl : ∀ t : 𝟙 a ≫ f ⟶ f, ∃ t' : 𝟙 a ≫ R ⟶ R,
      whiskerBetween inc prj t = whiskerBetween j.hom j.inv t')
    (hr : ∀ t' : 𝟙 a ≫ R ⟶ R, ∃ t : 𝟙 a ≫ f ⟶ f,
      whiskerBetween inc prj t = whiskerBetween j.hom j.inv t')
    (hext : ∀ {A : a ⟶ a} {u u' : A ≫ w ⟶ w},
      (∀ q : 𝟙 a ⟶ A, q ▷ w ≫ u = q ▷ w ≫ u') → u = u') :
    let i := ((ρ_ R).inv ≫ R ◁ η ≫ (α_ _ _ _).inv ≫ j.inv ▷ P') ≫ inc ▷ P' ≫ (α_ _ _ _).hom
    let p := (α_ _ _ _).inv ≫ prj ▷ P' ≫ (j.hom ▷ P' ≫ (α_ _ _ _).hom ≫ R ◁ η' ≫ (ρ_ R).hom)
    i ≫ p = 𝟙 R ∧
      (∀ (A : a ⟶ a) (t : A ≫ f ⟶ f),
        A ◁ (p ≫ i) ≫ (α_ _ _ _).inv ≫ t ▷ (k₀ ≫ P') =
          (α_ _ _ _).inv ≫ t ▷ (k₀ ≫ P') ≫ p ≫ i) ∧
      ∀ A : a ⟶ a, Function.Bijective fun t : A ≫ f ⟶ f => whiskerBetween i p t := by
  intro i p
  let i' := (ρ_ R).inv ≫ R ◁ η ≫ (α_ _ _ _).inv ≫ j.inv ▷ P'
  let p' := j.hom ▷ P' ≫ (α_ _ _ _).hom ≫ R ◁ η' ≫ (ρ_ R).hom
  have hinv : ∀ (A : a ⟶ a) (t' : A ≫ R ⟶ R),
      Intertwines i' p' (whiskerBetween j.hom j.inv t') t' := fun A t' => by
    constructor
    · calc
        _ = 𝟙 _ ⊗≫ ((A ≫ R) ◁ η ≫ t' ▷ (P ≫ P')) ⊗≫ j.inv ▷ P' ⊗≫ 𝟙 _ := by
          simp only [whiskerBetween, i']
          calc
            _ = 𝟙 _ ⊗≫ (A ◁ (R ◁ η)) ⊗≫ A ◁ ((j.inv ≫ j.hom) ▷ P') ⊗≫ t' ▷ P ▷ P' ⊗≫
                j.inv ▷ P' ⊗≫ 𝟙 _ := by bicategory
            _ = _ := by rw [Iso.inv_hom_id]; bicategory
        _ = _ := by rw [whisker_exchange]; simp only [i']; bicategory
    · calc
        _ = 𝟙 _ ⊗≫ A ◁ (j.hom ▷ P') ⊗≫ (t' ▷ (P ≫ P') ≫ R ◁ η') ⊗≫ 𝟙 _ := by
          simp only [whiskerBetween, p']
          calc
            _ = 𝟙 _ ⊗≫ A ◁ (j.hom ▷ P') ⊗≫ t' ▷ P ▷ P' ⊗≫ (j.inv ≫ j.hom) ▷ P' ⊗≫
                R ◁ η' ⊗≫ 𝟙 _ := by bicategory
            _ = _ := by rw [Iso.inv_hom_id]; bicategory
        _ = _ := by rw [← whisker_exchange]; simp only [p']; bicategory
  have hi' : i' ≫ p' = 𝟙 R := by
    calc
      _ = 𝟙 _ ⊗≫ R ◁ η ⊗≫ (j.inv ≫ j.hom) ▷ P' ⊗≫ R ◁ η' ⊗≫ 𝟙 _ := by
        simp only [i', p']; bicategory
      _ = 𝟙 _ ⊗≫ (R ◁ η ≫ R ◁ η') ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
      _ = _ := by rw [hη]; bicategory
  have hone : i ≫ p = 𝟙 R := by
    calc
      _ = i' ≫ (inc ≫ prj) ▷ P' ≫ p' := by simp only [i, p, i', p']; bicategory
      _ = _ := by rw [hip]; simp [hi']
  have hback : ∀ {A : a ⟶ a} (t' : A ≫ R ⟶ R),
      whiskerBetween i' p' (whiskerBetween j.hom j.inv t') = t' := fun {A} t' =>
    (hinv A t').eq_whiskerBetween hi'
  let i₁ := (ρ_ f).inv ≫ f ◁ τ ≫ (α_ _ _ _).inv ≫ prj ▷ k₀'
  let p₁ := inc ▷ k₀' ≫ (α_ _ _ _).hom ≫ f ◁ τ' ≫ (ρ_ f).hom
  have hG : ∀ {A : a ⟶ a} (t : A ≫ f ⟶ f),
      whiskerBetween i₁ p₁ (whiskerBetween inc prj t) = t := fun t => by
    rw [whiskerBetween_whiskerBetween]
    refine Eq.trans ?_ (whiskerBetween_loop (τ ≫ e ▷ k₀') (e ▷ k₀' ≫ τ') hτ t)
    congr 1
    · calc
        _ = 𝟙 _ ⊗≫ f ◁ τ ⊗≫ (prj ≫ inc) ▷ k₀' ⊗≫ 𝟙 _ := by simp only [i₁]; bicategory
        _ = _ := by rw [hpi]; bicategory
    · calc
        _ = 𝟙 _ ⊗≫ (prj ≫ inc) ▷ k₀' ⊗≫ f ◁ τ' ⊗≫ 𝟙 _ := by simp only [p₁]; bicategory
        _ = _ := by rw [hpi]; bicategory
  have hl' : ∀ {A : a ⟶ a} (t : A ≫ f ⟶ f), ∃ t' : A ≫ R ⟶ R,
      whiskerBetween inc prj t = whiskerBetween j.hom j.inv t' := fun {A} t => by
    refine ⟨whiskerBetween i' p' (whiskerBetween inc prj t), hext fun q => ?_⟩
    obtain ⟨t₁, h₁⟩ := hl (q ▷ f ≫ t)
    simp only [whiskerRight_comp_whiskerBetween]
    rw [h₁, hback]
  have hr' : ∀ {A : a ⟶ a} (t' : A ≫ R ⟶ R), ∃ t : A ≫ f ⟶ f,
      whiskerBetween inc prj t = whiskerBetween j.hom j.inv t' := fun {A} t' => by
    refine ⟨whiskerBetween i₁ p₁ (whiskerBetween j.hom j.inv t'), hext fun q => ?_⟩
    obtain ⟨t₁, h₁⟩ := hr (q ▷ R ≫ t')
    simp only [whiskerRight_comp_whiskerBetween]
    rw [← h₁, hG]
  have hmem : ∀ (A : a ⟶ a) (t : A ≫ f ⟶ f), ∃ t', Intertwines i p t t' ∧
      whiskerBetween inc prj t = whiskerBetween j.hom j.inv t' := fun A t => by
    obtain ⟨t', h⟩ := hl' t
    exact ⟨t', (intertwines_of_split hip e hpi t).comp (h ▸ hinv A t'), h⟩
  refine ⟨hone, fun A t => (hmem A t).choose_spec.1.idempotent_comm, fun A => ⟨?_, ?_⟩⟩
  · intro t₁ t₂ h
    obtain ⟨u₁, h₁, e₁⟩ := hmem A t₁
    obtain ⟨u₂, h₂, e₂⟩ := hmem A t₂
    have hu : u₁ = u₂ := (h₁.eq_whiskerBetween hone).symm.trans
      (Eq.trans h (h₂.eq_whiskerBetween hone))
    rw [← hG t₁, ← hG t₂, e₁, e₂, hu]
  · intro t'
    obtain ⟨t, ht⟩ := hr' t'
    refine ⟨t, ?_⟩
    exact ((intertwines_of_split hip e hpi t).comp
      (ht ▸ hinv A t')).eq_whiskerBetween hone

end CategoryTheory.Bicategory
