/-
Whiskered triangle identities, up to invertible changes of the 1-morphisms.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Whiskered triangle identities

For an adjunction `f ⊣ g` the composites of the whiskered unit and counit that occur in
transposition are invertible, also when the 1-morphisms are replaced along invertible
2-morphisms and named composites.

* `HigherFusion.unit_counit_left`, `HigherFusion.unit_counit_right`: the triangle identities
  after whiskering.
* `HigherFusion.counit_transport`: the counit at isomorphic adjoints.
* `HigherFusion.isIso_transpose`, `HigherFusion.exists_isIso_transposeBack`: the invertible
  composites for named composites.
-/

universe w v u

open CategoryTheory Bicategory

namespace HigherFusion

variable {K : Type u} [Bicategory.{w, v} K] {a b c : K}

/-- The left triangle identity, whiskered. -/
theorem unit_counit_left {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) {x : a ⟶ c}
    {d : b ⟶ c} (W : x ⟶ f ≫ d) :
    adj.unit ▷ x ≫ (α_ f g x).hom ≫
        f ◁ (g ◁ W ≫ (α_ g f d).inv ≫ adj.counit ▷ d ≫ (λ_ d).hom) =
      (λ_ x).hom ≫ W := by
  calc
    _ = 𝟙 _ ⊗≫ (adj.unit ▷ x ≫ (f ≫ g) ◁ W) ⊗≫ f ◁ adj.counit ▷ d ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 a ◁ W) ⊗≫ (Bicategory.leftZigzag adj.unit adj.counit) ▷ d ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = _ := by
      rw [adj.left_triangle]
      bicategory

/-- The right triangle identity, whiskered. -/
theorem unit_counit_right {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) {x : a ⟶ c}
    {p : b ⟶ c} (X : g ≫ x ⟶ p) :
    g ◁ (adj.unit ▷ x ≫ (α_ f g x).hom ≫ f ◁ X) ≫ (α_ g f p).inv ≫ adj.counit ▷ p ≫ (λ_ p).hom =
      g ◁ (λ_ x).hom ≫ X := by
  calc
    _ = 𝟙 _ ⊗≫ g ◁ adj.unit ▷ x ⊗≫ ((g ≫ f) ◁ X ≫ adj.counit ▷ p) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (Bicategory.rightZigzag adj.unit adj.counit) ▷ x ⊗≫ 𝟙 b ◁ X ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by
      rw [adj.right_triangle]
      bicategory

variable {f f' : a ⟶ b} {g g' : b ⟶ a} {o o' q q' : a ⟶ a} {η : o ⟶ q} {μ : o' ⟶ q'}

/-- **Transposition at named composites**: for an invertible 2-morphism `W` to `f ≫ d`, the
composite with the counit transposes to an invertible 2-morphism. -/
theorem isIso_transpose (adj : Bicategory.Adjunction f g) {fx : a ⟶ b} {x z r : a ⟶ c}
    {d p' : b ⟶ c} (σ : x ≅ o' ≫ x) (τ₁ : r ≅ q' ≫ x) (τ₂ : r ≅ f' ≫ p') (τ₃ : q ≅ f ≫ g)
    (τ₃' : q' ≅ f' ≫ g') (τ₀ : p' ≅ g' ≫ x) (σx : z ≅ fx ≫ d)
    (assoc : τ₁.hom ≫ τ₃'.hom ▷ x ≫ (α_ f' g' x).hom = τ₂.hom ≫ f' ◁ τ₀.hom)
    (i : o ≅ 𝟙 a) (hη : η = i.hom ≫ adj.unit ≫ τ₃.inv) (e : o ⟶ o') [IsIso e] (k : f ⟶ f')
    (k' : f' ⟶ fx) {cx : f ⟶ fx} [IsIso cx] (hk : k ≫ k' = cx) (l : g ⟶ g') [IsIso l]
    (hμ : e ≫ μ = η ≫ τ₃.hom ≫ (k ▷ g ≫ f' ◁ l) ≫ τ₃'.inv) (W : x ⟶ f ≫ d) [IsIso W]
    {e₀ : p' ⟶ d}
    (he₀ : e₀ = τ₀.hom ≫ inv l ▷ x ≫ g ◁ W ≫ (α_ g f d).inv ≫ adj.counit ▷ d ≫ (λ_ d).hom) :
    IsIso ((σ.hom ≫ μ ▷ x ≫ τ₁.inv) ≫ τ₂.hom ≫ (k' ▷ p' ≫ fx ◁ e₀) ≫ σx.inv) := by
  subst he₀
  have hμ' : μ = inv e ≫ i.hom ≫ adj.unit ≫ (k ▷ g ≫ f' ◁ l) ≫ τ₃'.inv := by
    have h := congrArg (inv e ≫ ·) hμ
    simp only [IsIso.inv_hom_id_assoc, hη, Category.assoc, Iso.inv_hom_id_assoc] at h
    simpa only [Category.assoc] using h
  have h₁₂ : τ₁.inv ≫ τ₂.hom = τ₃'.hom ▷ x ≫ (α_ f' g' x).hom ≫ f' ◁ τ₀.inv := by
    rw [Iso.inv_comp_eq, reassoc_of% assoc, ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id,
      Bicategory.whiskerLeft_id, Category.comp_id]
  let E : g ≫ x ⟶ d := g ◁ W ≫ (α_ g f d).inv ≫ adj.counit ▷ d ≫ (λ_ d).hom
  have key : (k ▷ g ≫ f' ◁ l) ▷ x ≫ (α_ f' g' x).hom ≫ f' ◁ τ₀.inv ≫
      k' ▷ p' ≫ fx ◁ (τ₀.hom ≫ inv l ▷ x ≫ E) = (α_ f g x).hom ≫ f ◁ E ≫ cx ▷ d := by
    rw [whisker_exchange_assoc k' τ₀.inv]
    simp only [← Bicategory.whiskerLeft_comp, Iso.inv_hom_id_assoc]
    calc
      _ = ((k ▷ g) ▷ x ≫ (α_ f' g x).hom) ≫
            (f' ◁ (l ▷ x) ≫ k' ▷ (g' ≫ x)) ≫ fx ◁ (inv l ▷ x ≫ E) := by
        simp
      _ = (α_ f g x).hom ≫ (k ≫ k') ▷ (g ≫ x) ≫ fx ◁ ((l ≫ inv l) ▷ x ≫ E) := by
        rw [whisker_exchange k' (l ▷ x)]
        simp only [comp_whiskerRight, Bicategory.whiskerLeft_comp, whiskerRight_comp,
          Category.assoc, Iso.hom_inv_id_assoc]
      _ = _ := by
        rw [hk, IsIso.hom_inv_id, id_whiskerRight, Category.id_comp, ← whisker_exchange cx E]
  have e' : (σ.hom ≫ μ ▷ x ≫ τ₁.inv) ≫ τ₂.hom ≫
        (k' ▷ p' ≫ fx ◁ (τ₀.hom ≫ inv l ▷ x ≫ E)) ≫ σx.inv =
      σ.hom ≫ (inv e ≫ i.hom) ▷ x ≫ ((λ_ x).hom ≫ W) ≫ cx ▷ d ≫ σx.inv := by
    rw [← unit_counit_left adj W]
    simp only [Category.assoc]
    rw [reassoc_of% h₁₂, hμ']
    simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
    simp only [comp_whiskerRight, Category.assoc] at key
    rw [reassoc_of% key]
  rw [e']
  infer_instance

/-- **Transposition at named composites**: some arrow to `d` transposes to an invertible one. -/
theorem exists_isIso_transpose (adj : Bicategory.Adjunction f g) {fx : a ⟶ b} {x z r : a ⟶ c}
    {d p' : b ⟶ c} (σ : x ≅ o' ≫ x) (τ₁ : r ≅ q' ≫ x) (τ₂ : r ≅ f' ≫ p') (τ₃ : q ≅ f ≫ g)
    (τ₃' : q' ≅ f' ≫ g') (τ₀ : p' ≅ g' ≫ x) (σx : z ≅ fx ≫ d)
    (assoc : τ₁.hom ≫ τ₃'.hom ▷ x ≫ (α_ f' g' x).hom = τ₂.hom ≫ f' ◁ τ₀.hom)
    (i : o ≅ 𝟙 a) (hη : η = i.hom ≫ adj.unit ≫ τ₃.inv) (e : o ⟶ o') [IsIso e] (k : f ⟶ f')
    (k' : f' ⟶ fx) {cx : f ⟶ fx} [IsIso cx] (hk : k ≫ k' = cx) (l : g ⟶ g') [IsIso l]
    (hμ : e ≫ μ = η ≫ τ₃.hom ≫ (k ▷ g ≫ f' ◁ l) ≫ τ₃'.inv) (ω : z ⟶ x) [IsIso ω] :
    ∃ e₀ : p' ⟶ d,
      IsIso ((σ.hom ≫ μ ▷ x ≫ τ₁.inv) ≫ τ₂.hom ≫ (k' ▷ p' ≫ fx ◁ e₀) ≫ σx.inv) :=
  ⟨_, isIso_transpose adj σ τ₁ τ₂ τ₃ τ₃' τ₀ σx assoc i hη e k k' hk l hμ
    (inv ω ≫ σx.hom ≫ inv cx ▷ d) rfl⟩

/-- **Transposition back at named composites**: some counit gives an invertible composite. -/
theorem exists_isIso_transposeBack (adj : Bicategory.Adjunction f g) {x r r' : a ⟶ c}
    {p p' m : b ⟶ c} {m₁ o₁ : b ⟶ b} (σ : x ≅ o ≫ x) (τ₁ : r ≅ q ≫ x) (τ₂ : r ≅ f ≫ p)
    (τ₃ : q ≅ f ≫ g) (τ₀ : p ≅ g ≫ x)
    (assoc : τ₁.hom ≫ τ₃.hom ▷ x ≫ (α_ f g x).hom = τ₂.hom ≫ f ◁ τ₀.hom)
    (ζ₂ : m ≅ g' ≫ r') (ζ₁ : m ≅ m₁ ≫ p') (ζ₀ : r' ≅ f' ≫ p') (ζ₃ : m₁ ≅ g' ≫ f')
    (assoc' : ζ₁.hom ≫ ζ₃.hom ▷ p' ≫ (α_ g' f' p').hom = ζ₂.hom ≫ g' ◁ ζ₀.hom)
    (δ : p' ≅ o₁ ≫ p') (i : o ≅ 𝟙 a) (j : o₁ ≅ 𝟙 b) (hη : η = i.hom ≫ adj.unit ≫ τ₃.inv)
    (κ : g ⟶ g') [IsIso κ] (α : f ⟶ f') [IsIso α] (β : p ⟶ p') [IsIso β] :
    ∃ ε : m₁ ⟶ o₁,
      IsIso ((τ₀.hom ≫ (κ ▷ x ≫ g' ◁ ((σ.hom ≫ η ▷ x ≫ τ₁.inv) ≫ τ₂.hom ≫
          (α ▷ p ≫ f' ◁ β) ≫ ζ₀.inv)) ≫ ζ₂.inv) ≫ ζ₁.hom ≫ ε ▷ p' ≫ δ.inv) := by
  let ε : m₁ ⟶ o₁ := ζ₃.hom ≫ inv κ ▷ f' ≫ g ◁ inv α ≫ adj.counit ≫ j.inv
  refine ⟨ε, ?_⟩
  have h₁₂ : τ₁.inv ≫ τ₂.hom = τ₃.hom ▷ x ≫ (α_ f g x).hom ≫ f ◁ τ₀.inv := by
    rw [Iso.inv_comp_eq, reassoc_of% assoc, ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id,
      Bicategory.whiskerLeft_id, Category.comp_id]
  have h₀₂₁ : g' ◁ ζ₀.inv ≫ ζ₂.inv ≫ ζ₁.hom = (α_ g' f' p').inv ≫ ζ₃.inv ▷ p' := by
    have h := congrArg (fun e => g' ◁ ζ₀.inv ≫ ζ₂.inv ≫ e ≫ (α_ g' f' p').inv ≫ ζ₃.inv ▷ p') assoc'
    simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight, Category.comp_id,
      Iso.inv_hom_id_assoc] at h
    rw [h, ← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
      Category.id_comp]
  let X : g ≫ x ⟶ p' := τ₀.inv ≫ β
  have inner : (σ.hom ≫ η ▷ x ≫ τ₁.inv) ≫ τ₂.hom ≫ (α ▷ p ≫ f' ◁ β) ≫ ζ₀.inv =
      σ.hom ≫ i.hom ▷ x ≫ (adj.unit ▷ x ≫ (α_ f g x).hom ≫ f ◁ X) ≫ α ▷ p' ≫ ζ₀.inv := by
    simp only [Category.assoc]
    rw [reassoc_of% h₁₂, hη]
    simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc, X,
      Bicategory.whiskerLeft_comp, whisker_exchange_assoc α β]
  have e' : (τ₀.hom ≫ (κ ▷ x ≫ g' ◁ ((σ.hom ≫ η ▷ x ≫ τ₁.inv) ≫ τ₂.hom ≫
          (α ▷ p ≫ f' ◁ β) ≫ ζ₀.inv)) ≫ ζ₂.inv) ≫ ζ₁.hom ≫ ε ▷ p' ≫ δ.inv =
      τ₀.hom ≫ g ◁ (σ.hom ≫ i.hom ▷ x) ≫ (g ◁ (λ_ x).hom ≫ X) ≫
        (λ_ p').inv ≫ j.inv ▷ p' ≫ δ.inv := by
    rw [← unit_counit_right adj X, inner, ← whisker_exchange κ]
    simp only [Category.assoc, Bicategory.whiskerLeft_comp, comp_whiskerRight, ε]
    rw [whisker_exchange_assoc κ ζ₀.inv, reassoc_of% h₀₂₁, inv_hom_whiskerRight_assoc]
    congr 6
    rw [← associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc κ, IsIso.hom_inv_id,
      id_whiskerRight, Category.id_comp, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, ← Bicategory.whiskerLeft_comp, IsIso.hom_inv_id,
      Bicategory.whiskerLeft_id, id_whiskerRight, Category.id_comp, Iso.hom_inv_id_assoc]
  rw [e']
  infer_instance

/-- The counit, whiskered by an arrow to `f ≫ d`, in terms of isomorphic adjoints. -/
theorem counit_transport (ε : g ≫ f ⟶ 𝟙 b) (iL : f ≅ f') (iR : g ≅ g') {g₀ : b ⟶ a}
    (n : g₀ ⟶ g) {x x₁ : a ⟶ c} (m : x₁ ⟶ x) {d d' : b ⟶ c} (ψ : x ⟶ f ≫ d) (γ : d ⟶ d') :
    n ▷ x₁ ≫ g ◁ m ≫ g ◁ ψ ≫ (α_ g f d).inv ≫ ε ▷ d ≫ (λ_ d).hom ≫ γ =
      (n ≫ iR.hom) ▷ x₁ ≫ g' ◁ (m ≫ ψ ≫ f ◁ γ ≫ iL.hom ▷ d') ≫ (α_ g' f' d').inv ≫
        (iR.inv ▷ f' ≫ g ◁ iL.inv ≫ ε) ▷ d' ≫ (λ_ d').hom := by
  symm
  calc
    _ = n ▷ x₁ ≫ (iR.hom ▷ x₁ ≫ g' ◁ (m ≫ ψ ≫ f ◁ γ ≫ iL.hom ▷ d')) ≫
          (α_ g' f' d').inv ≫ iR.inv ▷ f' ▷ d' ≫ (g ◁ iL.inv) ▷ d' ≫ ε ▷ d' ≫ (λ_ d').hom := by
      simp only [comp_whiskerRight, Category.assoc]
    _ = n ▷ x₁ ≫ g ◁ (m ≫ ψ ≫ f ◁ γ) ≫ (α_ g f d').inv ≫ ε ▷ d' ≫ (λ_ d').hom := by
      rw [← whisker_exchange, Category.assoc, ← associator_inv_naturality_left_assoc,
        ← comp_whiskerRight_assoc iR.hom, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
        ← associator_inv_naturality_middle_assoc, ← Bicategory.whiskerLeft_comp_assoc]
      simp only [Category.assoc, hom_inv_whiskerRight, Category.comp_id]
    _ = _ := by
      simp only [Bicategory.whiskerLeft_comp, Category.assoc]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]

end HigherFusion
