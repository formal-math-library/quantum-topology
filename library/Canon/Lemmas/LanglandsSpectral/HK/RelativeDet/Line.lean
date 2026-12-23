import Canon.Lemmas.LanglandsSpectral.HK.RelativeDet.Steps

/-!
# An element of the relative determinant is its map at one stage

For lattices whose agreeing pairs are those of an injective correspondence and whose stages are
directed downwards, the relative determinant is, by taking the map at any one stage, the module of
maps between the determinants of the two quotients there.

## Main results

* `LanglandsSpectral.bijective_atStage`: the value at one stage is a bijection.
* `LanglandsSpectral.span_range_eq_top_of_atStage`: spanning is checked at one stage.
-/

noncomputable section

universe u

open scoped ExteriorAlgebra
open exteriorPower LanglandsStatement LanglandsStatement.RankedDet

namespace LanglandsSpectral

variable (R : Type u) {A : Type u} [CommRing R] [CommRing A] [Algebra R A] {N₀ N₁ : Type u}
  [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁]
  [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] (J : Ideal A) (Γ : Submodule A (N₀ × N₁))

/-- The value at a stage of an element of the relative determinant. -/
def atStage (s : Stage R J Γ) : rankedDetLine R J Γ →ₗ[R]
    (⋀[R]^s.1.2 (N₀ ⧸ s.1.1.map (LinearMap.fst A N₀ N₁)) →ₗ[R]
      ⋀[R]^s.1.2 (N₁ ⧸ s.1.1.map (LinearMap.snd A N₀ N₁))) where
  toFun ω := ω.1 s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value at a stage is the component there. -/
theorem atStage_apply (s : Stage R J Γ) (ω : rankedDetLine R J Γ) :
    atStage R J Γ s ω = ω.1 s :=
  rfl

variable {R J Γ}

/-- Elements of the relative determinant with one value at a stage agree, and every map at a
stage is such a value. -/
theorem existsUnique_family [Nontrivial R] (hΓ₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0)
    (hΓ₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
    (hdir : ∀ s t : Stage R J Γ, ∃ u : Stage R J Γ, u.1.1 ≤ s.1.1 ∧ u.1.1 ≤ t.1.1)
    (s₀ : Stage R J Γ) (φ₀) : ∃! ω : Family R J Γ, IsCompatible ω ∧ ω s₀ = φ₀ := by
  have down := fun {s t : Stage R J Γ} (h : t.1.1 ≤ s.1.1) φ =>
    existsUnique_carries_down hΓ₀ hΓ₁ h (exists_rank_add h).choose_spec φ
  have up := fun {s t : Stage R J Γ} (h : t.1.1 ≤ s.1.1) ψ =>
    existsUnique_carries_up hΓ₀ hΓ₁ h (exists_rank_add h).choose_spec ψ
  have tr := fun {s t u : Stage R J Γ} (hts : t.1.1 ≤ s.1.1) (hut : u.1.1 ≤ t.1.1) {φ ψ χ} =>
    Carries.of_top (φ := φ) (ψ := ψ) (χ := χ) hts hut (exists_rank_add hts).choose_spec
  have h : ∀ s, ∃ φ, ∀ u : Stage R J Γ, u.1.1 ≤ s.1.1 → u.1.1 ≤ s₀.1.1 →
      ∀ ψ, Carries s₀ u φ₀ ψ → Carries s u φ ψ := by
    intro s
    obtain ⟨a, has, ha₀⟩ := hdir s s₀
    obtain ⟨ψa, hψa, -⟩ := down ha₀ φ₀
    obtain ⟨φ, hφ, -⟩ := up has ψa
    refine ⟨φ, fun u hus hu₀ ψ hψ => ?_⟩
    obtain ⟨v, hva, hvu⟩ := hdir a u
    obtain ⟨ψv, hψv, -⟩ := down (hva.trans ha₀) φ₀
    have h₁ := tr ha₀ hva hψa hψv
    have h₂ := tr hu₀ hvu hψ hψv
    obtain ⟨χ, hχ, -⟩ := down (hva.trans has) φ
    obtain rfl := (down hva ψa).unique (tr has hva hφ hχ) h₁
    obtain ⟨ψ', hψ', -⟩ := down hus φ
    exact (up hvu χ).unique (tr hus hvu hψ' hχ) h₂ ▸ hψ'
  choose ω hω using h
  have h₀ : ω s₀ = φ₀ := by
    obtain ⟨ψ, hψ, -⟩ := down (le_refl s₀.1.1) φ₀
    exact (up (le_refl _) ψ).unique (hω s₀ s₀ le_rfl le_rfl ψ hψ) hψ
  refine ⟨ω, ⟨isCompatible_iff.2 fun s t hts => ?_, h₀⟩, fun ω' hω' => funext fun s => ?_⟩
  · obtain ⟨u, hut, hu₀⟩ := hdir t s₀
    obtain ⟨ψ, hψ, -⟩ := down hu₀ φ₀
    obtain ⟨χ, hχ, -⟩ := down hts (ω s)
    exact (up hut ψ).unique (tr hts hut hχ (hω s u (hut.trans hts) hu₀ ψ hψ))
      (hω t u hut hu₀ ψ hψ) ▸ hχ
  · obtain ⟨u, hus, hu₀⟩ := hdir s s₀
    have hc := isCompatible_iff.1 hω'.1
    have hψ : Carries s₀ u φ₀ (ω' u) := hω'.2 ▸ hc s₀ u hu₀
    exact (up hus (ω' u)).unique (hc s u hus) (hω s u hus hu₀ _ hψ)

/-- **The relative determinant at one stage.** Taking the value at a stage is a bijection. -/
theorem bijective_atStage (hΓ₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (hΓ₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
    (hdir : ∀ s t : Stage R J Γ, ∃ u : Stage R J Γ, u.1.1 ≤ s.1.1 ∧ u.1.1 ≤ t.1.1)
    (s₀ : Stage R J Γ) : Function.Bijective (atStage R J Γ s₀) := by
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R (rankedDetLine R J Γ)
    have := Module.subsingleton R (⋀[R]^s₀.1.2 (N₀ ⧸ s₀.1.1.map (LinearMap.fst A N₀ N₁)) →ₗ[R]
      ⋀[R]^s₀.1.2 (N₁ ⧸ s₀.1.1.map (LinearMap.snd A N₀ N₁)))
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun φ => ⟨0, Subsingleton.elim _ _⟩⟩
  refine ⟨fun ω ω' h => Subtype.ext ?_, fun φ => ?_⟩
  · exact (existsUnique_family hΓ₀ hΓ₁ hdir s₀ (ω.1 s₀)).unique ⟨ω.2, rfl⟩ ⟨ω'.2, h.symm⟩
  · exact (existsUnique_family hΓ₀ hΓ₁ hdir s₀ φ).exists.elim fun ω hω =>
      ⟨(⟨ω, hω.1⟩ : rankedDetLine R J Γ), hω.2⟩

/-- A set spans if its image by an injective map does. -/
theorem span_eq_top_of_image {P Q : Type u} [AddCommMonoid P] [Module R P] [AddCommMonoid Q]
    [Module R Q] {f : P →ₗ[R] Q} (hf : Function.Injective f) {S : Set P}
    (h : Submodule.span R (f '' S) = ⊤) : Submodule.span R S = ⊤ :=
  top_unique fun x _ => by
    obtain ⟨y, hy, e⟩ := ((Submodule.map_span f S).trans h).ge (Submodule.mem_top (x := f x))
    exact hf e ▸ hy

/-- A set of elements of the relative determinant spans if its values at a stage span. -/
theorem span_range_eq_top_of_atStage (hΓ₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0)
    (hΓ₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
    (hdir : ∀ s t : Stage R J Γ, ∃ u : Stage R J Γ, u.1.1 ≤ s.1.1 ∧ u.1.1 ≤ t.1.1)
    (s₀ : Stage R J Γ) {S : Set (rankedDetLine R J Γ)}
    (h : Submodule.span R (atStage R J Γ s₀ '' S) = ⊤) : Submodule.span R S = ⊤ :=
  span_eq_top_of_image (bijective_atStage hΓ₀ hΓ₁ hdir s₀).1 h

end LanglandsSpectral
