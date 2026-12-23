import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Invertibility of base-change maps

A square of left adjoints with a 2-cell has as mate the base-change map of the square of right
adjoints.  We prove the formal properties by which invertibility of this map is established:
it pastes in both directions, it does not depend on the adjunctions chosen, it is insensitive to
changing the square by invertible 2-cells, and it is local: if it becomes invertible after
whiskering with a family of 1-morphisms that jointly reflect invertibility, and the squares
pasted below have invertible base-change maps, then it is invertible.

In the application the left adjoints are pullbacks, the right adjoints pushforwards and the
family consists of the restrictions to the members of a cover of the target.
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

section Paste

variable {a b c d e f : B} {g₁ : a ⟶ c} {g₂ : c ⟶ e} {h₁ : b ⟶ d} {h₂ : d ⟶ f}
  {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c} {l₃ : e ⟶ f} {r₃ : f ⟶ e}
  (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : l₃ ⊣ r₃)
  (α : g₁ ≫ l₂ ⟶ l₁ ≫ h₁) (β : g₂ ≫ l₃ ⟶ l₂ ≫ h₂)

/-- The base-change map of a vertical pasting of two squares with invertible base-change maps is
invertible. -/
theorem isIso_mateEquiv_vcomp [IsIso (mateEquiv adj₁ adj₂ α)] [IsIso (mateEquiv adj₂ adj₃ β)] :
    IsIso (mateEquiv adj₁ adj₃ (leftAdjointSquare.vcomp α β)) := by
  rw [mateEquiv_vcomp adj₁ adj₂ adj₃]
  dsimp only [rightAdjointSquare.vcomp]
  infer_instance

/-- If the lower square and the pasted square have invertible base-change maps, then the
base-change map of the upper square becomes invertible after whiskering with the lower side. -/
theorem isIso_mateEquiv_whiskerRight_of_vcomp [IsIso (mateEquiv adj₂ adj₃ β)]
    [IsIso (mateEquiv adj₁ adj₃ (leftAdjointSquare.vcomp α β))] :
    IsIso (mateEquiv adj₁ adj₂ α ▷ g₂) := by
  have h : IsIso (rightAdjointSquare.vcomp (mateEquiv adj₁ adj₂ α) (mateEquiv adj₂ adj₃ β)) := by
    rw [← mateEquiv_vcomp]
    infer_instance
  dsimp only [rightAdjointSquare.vcomp] at h
  rwa [isIso_comp_left_iff, isIso_comp_right_iff] at h

/-- If the upper square and the pasted square have invertible base-change maps, then the
base-change map of the lower square becomes invertible after whiskering with the upper side. -/
theorem isIso_whiskerLeft_mateEquiv_of_vcomp [IsIso (mateEquiv adj₁ adj₂ α)]
    [IsIso (mateEquiv adj₁ adj₃ (leftAdjointSquare.vcomp α β))] :
    IsIso (h₁ ◁ mateEquiv adj₂ adj₃ β) := by
  have h : IsIso (rightAdjointSquare.vcomp (mateEquiv adj₁ adj₂ α) (mateEquiv adj₂ adj₃ β)) := by
    rw [← mateEquiv_vcomp]
    infer_instance
  dsimp only [rightAdjointSquare.vcomp] at h
  simpa only [isIso_comp_left_iff, isIso_comp_right_iff] using h

/-- A vertical pasting of invertible squares is invertible. -/
theorem isIso_vcomp [IsIso α] [IsIso β] : IsIso (leftAdjointSquare.vcomp α β) := by
  dsimp only [leftAdjointSquare.vcomp]
  infer_instance

end Paste

section Local

variable {a b c d : B} {g₁ : a ⟶ c} {h₁ : b ⟶ d} {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : c ⟶ d}
  {r₂ : d ⟶ c} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : g₁ ≫ l₂ ⟶ l₁ ≫ h₁)

/-- **Base change is local on the target.**  If whiskering with the `g₂ i` jointly reflects
invertibility and, for every `i`, both the square below and its pasting with `α` have invertible
base-change maps, then so has `α`. -/
theorem isIso_mateEquiv_of_family {ι : Type*} {e f : ι → B} {g₂ : ∀ i, c ⟶ e i}
    {h₂ : ∀ i, d ⟶ f i} {l₃ : ∀ i, e i ⟶ f i} {r₃ : ∀ i, f i ⟶ e i}
    (adj₃ : ∀ i, l₃ i ⊣ r₃ i)
    (hg : ∀ ⦃x y : b ⟶ c⦄ (γ : x ⟶ y), (∀ i, IsIso (γ ▷ g₂ i)) → IsIso γ)
    (β : ∀ i, g₂ i ≫ l₃ i ⟶ l₂ ≫ h₂ i) (hβ : ∀ i, IsIso (mateEquiv adj₂ (adj₃ i) (β i)))
    (hαβ : ∀ i, IsIso (mateEquiv adj₁ (adj₃ i) (leftAdjointSquare.vcomp α (β i)))) :
    IsIso (mateEquiv adj₁ adj₂ α) :=
  hg _ fun i => by
    have := hβ i
    have := hαβ i
    exact isIso_mateEquiv_whiskerRight_of_vcomp adj₁ adj₂ (adj₃ i) α (β i)

/-- Invertibility of the base-change map does not depend on the adjunctions chosen. -/
theorem isIso_mateEquiv_iff_of_adjunctions {r₁' : b ⟶ a} {r₂' : d ⟶ c} (adj₁' : l₁ ⊣ r₁')
    (adj₂' : l₂ ⊣ r₂') :
    IsIso (mateEquiv adj₁' adj₂' α) ↔ IsIso (mateEquiv adj₁ adj₂ α) := by
  have e₁ : mateEquiv adj₁' adj₂' α =
      conjugateEquiv adj₁' adj₁ (𝟙 l₁) ▷ g₁ ≫ mateEquiv adj₁ adj₂' α := by
    conv_lhs => rw [← show leftAdjointConjugateSquare.vcomp (𝟙 l₁) α = α by
      simp [leftAdjointConjugateSquare.vcomp]]
    rw [conjugateEquiv_mateEquiv_vcomp adj₁' adj₁ adj₂']
    rfl
  have e₂ : mateEquiv adj₁ adj₂' α =
      mateEquiv adj₁ adj₂ α ≫ h₁ ◁ conjugateEquiv adj₂ adj₂' (𝟙 l₂) := by
    conv_lhs => rw [← show leftAdjointSquareConjugate.vcomp α (𝟙 l₂) = α by
      simp [leftAdjointSquareConjugate.vcomp]]
    rw [mateEquiv_conjugateEquiv_vcomp adj₁ adj₂ adj₂']
    rfl
  rw [e₁, e₂, isIso_comp_left_iff, isIso_comp_right_iff]

/-- Changing the square by invertible 2-cells between its vertical sides does not affect
invertibility of the base-change map. -/
theorem isIso_mateEquiv_whisker_iff {g : a ⟶ c} {h : b ⟶ d} (θ : g ⟶ g₁) (φ : h₁ ⟶ h)
    [IsIso θ] [IsIso φ] :
    IsIso (mateEquiv adj₁ adj₂ (θ ▷ l₂ ≫ α ≫ l₁ ◁ φ)) ↔ IsIso (mateEquiv adj₁ adj₂ α) := by
  have e : mateEquiv adj₁ adj₂ (θ ▷ l₂ ≫ α ≫ l₁ ◁ φ) =
      r₁ ◁ θ ≫ mateEquiv adj₁ adj₂ α ≫ φ ▷ r₂ := by
    simp only [mateEquiv_apply']
    calc
      _ = 𝟙 _ ⊗≫ r₁ ◁ (g ◁ adj₂.unit ≫ θ ▷ (l₂ ≫ r₂)) ⊗≫ r₁ ◁ α ▷ r₂ ⊗≫
            ((r₁ ≫ l₁) ◁ φ ≫ adj₁.counit ▷ h) ▷ r₂ ⊗≫ 𝟙 _ := by
        bicategory
      _ = _ := by
        rw [whisker_exchange, whisker_exchange]
        bicategory
  rw [e, isIso_comp_left_iff, isIso_comp_right_iff]

end Local

section Horizontal

variable {a b c d e f : B} {g : a ⟶ d} {h : b ⟶ e} {k : c ⟶ f}
  {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : d ⟶ e} {r₂ : e ⟶ d}
  {l₃ : b ⟶ c} {r₃ : c ⟶ b} {l₄ : e ⟶ f} {r₄ : f ⟶ e}
  (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : l₃ ⊣ r₃) (adj₄ : l₄ ⊣ r₄)
  (α : g ≫ l₂ ⟶ l₁ ≫ h) (β : h ≫ l₄ ⟶ l₃ ≫ k)

/-- The base-change map of a horizontal pasting of two squares with invertible base-change maps
is invertible: base change for a composite of maps follows from base change for the factors. -/
theorem isIso_mateEquiv_hcomp [IsIso (mateEquiv adj₁ adj₂ α)] [IsIso (mateEquiv adj₃ adj₄ β)] :
    IsIso (mateEquiv (adj₁.comp adj₃) (adj₂.comp adj₄) (leftAdjointSquare.hcomp α β)) := by
  rw [mateEquiv_hcomp]
  dsimp only [rightAdjointSquare.hcomp]
  infer_instance

end Horizontal

section Compatible

variable {a b c d : B} {g : a ⟶ c} {h : b ⟶ d} {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : c ⟶ d}
  {r₂ : d ⟶ c} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)

/-- If a pair of 2-cells on the left and on the right adjoints is compatible with the units, the
second is the base-change map of the first. -/
theorem mateEquiv_eq_of_unit (α : g ≫ l₂ ⟶ l₁ ≫ h) (β : r₁ ≫ g ⟶ h ≫ r₂)
    (w : 𝟙 _ ⊗≫ g ◁ adj₂.unit ⊗≫ α ▷ r₂ ⊗≫ 𝟙 (l₁ ≫ h ≫ r₂) =
      (λ_ g).inv ⊗≫ adj₁.unit ▷ g ⊗≫ l₁ ◁ β) :
    mateEquiv adj₁ adj₂ α = β := by
  rw [mateEquiv_eq_iff, Adjunction.homEquiv₁_symm_apply, Adjunction.homEquiv₂_apply]
  refine Eq.trans ?_ (w.symm.trans ?_) <;> bicategory

/-- In a strict bicategory a square of equalities between adjunctions whose units correspond
under the vertical 1-morphisms has an equality as base-change map. -/
theorem mateEquiv_eqToHom_of_unit [Bicategory.Strict B] (el : g ≫ l₂ = l₁ ≫ h)
    (er : r₁ ≫ g = h ≫ r₂) (e₀ : g ≫ 𝟙 c = 𝟙 a ≫ g) (e₁ : g ≫ l₂ ≫ r₂ = (l₁ ≫ r₁) ≫ g)
    (w : g ◁ adj₂.unit ≫ eqToHom e₁ = eqToHom e₀ ≫ adj₁.unit ▷ g) :
    mateEquiv adj₁ adj₂ (eqToHom el) = eqToHom er := by
  refine mateEquiv_eq_of_unit adj₁ adj₂ _ _ ?_
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Strict.associator_eqToIso,
    Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]
  dsimp
  simp only [eqToHom_whiskerRight, whiskerLeft_eqToHom, Category.id_comp, Category.comp_id,
    whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, eqToHom_trans, eqToHom_trans_assoc]
  rw [comp_eqToHom_iff] at w
  simp [w]

end Compatible

section Identity

variable {a b c : B}

/-- A square of isomorphisms on one adjunction, with vertical sides isomorphic to identities, has
an invertible base-change map. -/
theorem isIso_mateEquiv_of_iso_id {g : a ⟶ a} {h : b ⟶ b} {l : a ⟶ b} {r : b ⟶ a} (adj : l ⊣ r)
    (α : g ≫ l ⟶ l ≫ h) [IsIso α] (θ : g ≅ 𝟙 a) (φ : h ≅ 𝟙 b) :
    IsIso (mateEquiv adj adj α) := by
  let α₀ : 𝟙 a ≫ l ⟶ l ≫ 𝟙 b := θ.inv ▷ l ≫ α ≫ l ◁ φ.hom
  rw [← isIso_mateEquiv_whisker_iff adj adj α θ.inv φ.hom]
  have h₀ : IsIso (conjugateEquiv adj adj ((λ_ l).inv ≫ α₀ ≫ (ρ_ l).hom)) := inferInstance
  rw [conjugateEquiv_apply] at h₀
  simpa [α₀] using h₀

/-- Restriction along a composite detects invertibility as iterated restriction does. -/
theorem isIso_comp_whiskerLeft_iff (f : a ⟶ b) (g : b ⟶ c) {d : B} {x y : c ⟶ d} (η : x ⟶ y) :
    IsIso ((f ≫ g) ◁ η) ↔ IsIso (f ◁ g ◁ η) := by
  rw [comp_whiskerLeft, isIso_comp_left_iff, isIso_comp_right_iff]

end Identity

section Monadic

variable {a b c d : B} {g : a ⟶ c} {gR : c ⟶ a} {h : b ⟶ d} {hR : d ⟶ b} {l₁ : a ⟶ b}
  {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adjg : g ⊣ gR)
  (adjh : h ⊣ hR) (α : g ≫ l₂ ≅ l₁ ≫ h)

/-- **Base change along a monadic map.**  Let the vertical sides of an invertible square of left
adjoints have right adjoints, and let the pasting of the square with its transpose compare the
two monads `g ≫ gR` and `h ≫ hR`.  If whiskering with `gR` reflects invertibility and the mate of
this comparison is invertible, then so is the base-change map of the square. -/
theorem isIso_mateEquiv_of_monad
    (hgR : ∀ ⦃x y : b ⟶ c⦄ (γ : x ⟶ y), IsIso (γ ▷ gR) → IsIso γ)
    [IsIso (mateEquiv adj₁ adj₁
      (leftAdjointSquare.vcomp α.hom (mateEquiv adjg adjh α.inv)))] :
    IsIso (mateEquiv adj₁ adj₂ α.hom) := by
  have : IsIso (mateEquiv adj₂ adj₁ (mateEquiv adjg adjh α.inv)) := by
    rw [iterated_mateEquiv_conjugateEquiv]
    infer_instance
  exact hgR _ (isIso_mateEquiv_whiskerRight_of_vcomp adj₁ adj₂ adj₁ α.hom
    (mateEquiv adjg adjh α.inv))

end Monadic

end CategoryTheory.Bicategory
