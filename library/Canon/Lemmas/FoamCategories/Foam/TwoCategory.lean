/-
Calculus of webs and foams in the sl_n foam 2-category.
-/
import Canon.FoamCategories.NFoam

/-!
# Webs and foams as morphisms

Rules for `FoamCat.FoamTwoCategory.word`, `web` and `foam`: a web is its word, every 2-morphism
is the foam of a combination, and sums, composites, whiskering and degrees are read off the
combinations. A web that leaves the labels is zero.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace FoamCat

namespace FoamTwoCategory

variable {k : Type u} [CommRing k] {n : ℕ} {v : Bool}
  {a b c : FoamTwoCategory k n v}

/-- A web is determined by its word. -/
theorem word_injective : Function.Injective (word : (a ⟶ b) → List WebStep) :=
  fun _ _ h => ZeroWords.Hom.ext h

/-- The word of the web of a word is that word. -/
@[simp]
theorem word_web (w : List WebStep)
    (h : wordAct (webAct n) w (eraseObject (label a)) = eraseObject (label b)) :
    word (web w h : a ⟶ b) = w := rfl

/-- The word of an identity is empty. -/
@[simp]
theorem word_id (a : FoamTwoCategory k n v) : word (𝟙 a) = [] := rfl

/-- The word of a composite is the concatenation. -/
@[simp]
theorem word_comp (f : a ⟶ b) (g : b ⟶ c) : word (f ≫ g) = word g ++ word f := rfl

/-- A word that leads to the target or leaves the labels is the word of a web. -/
theorem exists_word_eq (w : List WebStep)
    (h : wordAct (webAct n) w (eraseObject (label a)) = eraseObject (label b) ∨
      wordAct (webAct n) w (eraseObject (label a)) = none) : ∃ f : a ⟶ b, word f = w :=
  ⟨ZeroWords.Hom.mk w h, rfl⟩

/-- A web that leaves the labels is zero. -/
theorem isZero_of_wordAct {f : a ⟶ b}
    (h : wordAct (webAct n) (word f) (eraseObject (label a)) = none) : Limits.IsZero f :=
  ZeroWords.isZero_of_leads h

/-- The combinations of foams between two webs. -/
abbrev cellsBetween (f g : a ⟶ b) : Submodule k (FoamCell k) :=
  cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (eraseObject (label a)) (word f) (word g)

variable {f g h : a ⟶ b} {ρ σ : FoamCell k}

/-- On a combination of foams between the two webs, `foam` is its class. -/
theorem foam_eq_mk (hρ : ρ ∈ cellsBetween f g) :
    foam f g ρ = Hom₂.mk (variantRel k n v) ρ hρ :=
  dif_pos hρ

/-- Outside the combinations of foams between the two webs, `foam` is zero. -/
theorem foam_eq_zero_of_notMem (hρ : ρ ∉ cellsBetween f g) : foam f g ρ = 0 :=
  dif_neg hρ

/-- Every 2-morphism is the foam of a combination. -/
theorem exists_foam (η : f ⟶ g) : ∃ ρ ∈ cellsBetween f g, η = foam f g ρ := by
  obtain ⟨ρ, hρ, h⟩ := Hom₂.exists_mk η
  exact ⟨ρ, hρ, h.trans (foam_eq_mk hρ).symm⟩

/-- Two combinations give the same foam exactly when their difference is a relation. -/
theorem foam_eq_foam_iff (hρ : ρ ∈ cellsBetween f g) (hσ : σ ∈ cellsBetween f g) :
    foam f g ρ = foam f g σ ↔
      ρ - σ ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (variantRel k n v)
        (eraseObject (label a)) (word f) (word g) := by
  rw [foam_eq_mk hρ, foam_eq_mk hσ]
  exact Hom₂.mk_eq_mk_iff

/-- The identity is the empty foam. -/
theorem foam_one (f : a ⟶ b) : foam f f 1 = 𝟙 f :=
  foam_eq_mk (one_mem_cells _ _)

/-- The foam of a sum is the sum of the foams. -/
theorem foam_add (hρ : ρ ∈ cellsBetween f g) (hσ : σ ∈ cellsBetween f g) :
    foam f g (ρ + σ) = foam f g ρ + foam f g σ := by
  rw [foam_eq_mk (add_mem hρ hσ), foam_eq_mk hρ, foam_eq_mk hσ]
  exact Hom₂.mk_add hρ hσ

/-- The foam of a multiple is the multiple of the foam. -/
theorem foam_smul (r : k) (hρ : ρ ∈ cellsBetween f g) :
    foam f g (r • ρ) = r • foam f g ρ := by
  rw [foam_eq_mk (Submodule.smul_mem _ r hρ), foam_eq_mk hρ]
  exact Hom₂.mk_smul r hρ

/-- The foam of zero is zero. -/
theorem foam_zero (f g : a ⟶ b) : foam f g 0 = 0 :=
  foam_eq_mk (zero_mem _)

/-- Foams compose vertically by products. -/
theorem foam_comp (hρ : ρ ∈ cellsBetween f g) (hσ : σ ∈ cellsBetween g h) :
    foam f g ρ ≫ foam g h σ = foam f h (ρ * σ) := by
  rw [foam_eq_mk hρ, foam_eq_mk hσ, foam_eq_mk (f := f) (g := h) (mul_mem_cells hρ hσ)]
  exact Hom₂.comp_mk hρ hσ

/-- Whiskering on the left by a web writes its word after every layer. -/
theorem whiskerLeft_foam (e : a ⟶ b) {f g : b ⟶ c} (hρ : ρ ∈ cellsBetween f g) :
    e ◁ foam f g ρ = foam (e ≫ f) (e ≫ g) (PresentedBicategory.whisk k [] (word e) ρ) := by
  by_cases he : wordAct (webAct n) (word e) (eraseObject (label a)) = eraseObject (label b)
  · have hm : PresentedBicategory.whisk k [] (word e) ρ ∈ cellsBetween (e ≫ f) (e ≫ g) :=
      Hom₂.whisk_mem_cells_of_eq [] (word e) he rfl rfl hρ
    rw [foam_eq_mk hρ, foam_eq_mk hm]
    exact ZeroWords.whiskerLeft_of_leads he _
  · refine (isZero_of_wordAct ?_).eq_of_src _ _
    rw [word_comp, wordAct_append, (wordAct_word e).resolve_left he]
    exact (isZeroRegion_none k n v).wordAct_eq _

/-- Whiskering on the right by a web writes its word before every layer. -/
theorem foam_whiskerRight (e : b ⟶ c) (hρ : ρ ∈ cellsBetween f g) :
    foam f g ρ ▷ e = foam (f ≫ e) (g ≫ e) (PresentedBicategory.whisk k (word e) [] ρ) := by
  have hm : PresentedBicategory.whisk k (word e) [] ρ ∈ cellsBetween (f ≫ e) (g ≫ e) :=
    Hom₂.whisk_mem_cells_of_eq (word e) [] rfl (List.append_nil _) (List.append_nil _) hρ
  rw [foam_eq_mk hρ, foam_eq_mk hm]
  rfl

end FoamTwoCategory

namespace NFoamDiagrams

open FoamTwoCategory

variable {k : Type u} [CommRing k] {n : ℕ} {a b : NFoamDiagrams k n} {f g : a ⟶ b}

/-- A homogeneous combination of foams of degree `d` gives a 2-morphism of degree `d`. -/
theorem foam_mem_deg {ρ : FoamCell k} {d : ℤ}
    (hd : ρ ∈ PreCell.homogeneousPart k FoamGen.degree d) : foam f g ρ ∈ Grading.deg f g d := by
  by_cases hρ : ρ ∈ cellsBetween f g
  · rw [foam_eq_mk hρ]
    exact Hom₂.mk_mem_degree hρ hd
  · rw [foam_eq_zero_of_notMem hρ]
    exact zero_mem _

end NFoamDiagrams

end FoamCat
