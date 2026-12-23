/-
Chain homotopies between maps of complexes with relabelled generators.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.Relabel
import Canon.Lemmas.FurtherProofs.FloerNaturality.Composition.Proofs.LowTop

/-!
# Relabelled generators

Relabellings of the generators are equivariant chain maps, and maps are chain homotopic when they
are so after relabelling.

## Main results

* `FurtherProofs.FloerNaturality.isEquivariantChainMap_relabel`: relabellings.
* `FurtherProofs.FloerNaturality.areEquivariantlyHomotopic_relabel`: homotopies.
-/

open Set Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {R G₀ G₁ H₀ H₁ : Type*} [CommRing R] {L : Set ℤ}

/-- The relabelling of the generators in the chains. -/
abbrev relabel (R : Type*) [CommRing R] (L : Set ℤ) (e : G₀ ≃ G₁) :
    (G₀ × L →₀ R) →ₗ[R] (G₁ × L →₀ R) :=
  Finsupp.lmapDomain R R (Prod.map e id)

/-- Relabellings are bijective. -/
theorem bijective_relabel (e : G₀ ≃ G₁) : Bijective (relabel R L e) := by
  convert (Finsupp.domLCongr (R := R) (M := R) (e.prodCongr (Equiv.refl L))).bijective using 1
  funext v
  simp [Finsupp.equivMapDomain_eq_mapDomain]

/-- **Relabellings are equivariant chain maps.** -/
theorem isEquivariantChainMap_relabel (e : G₀ ≃ G₁) {a : G₀ → G₀ → ℤ → R} {b : G₁ → G₁ → ℤ → R}
    (h : ∀ x y n, b (e x) (e y) n = a x y n) :
    IsEquivariantChainMap (lowerLevel R G₀ L) (levelDifferential a L) (lowerLevel R G₁ L)
      (levelDifferential b L) (relabel R L e) := by
  refine ⟨Finsupp.lhom_ext fun p r => ?_, (levelMap_comp_lmapDomain e e h L).symm⟩
  simp only [LinearMap.comp_apply, lowerLevel, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.linearCombination_single, map_smul, Prod.map_snd, id_eq, Prod.map_fst]
  split_ifs with hl <;> simp

/-- **Homotopies are those of the relabelled maps.** -/
theorem areEquivariantlyHomotopic_relabel (e : G₀ ≃ G₁) (e' : H₀ ≃ H₁) {a : G₀ → G₀ → ℤ → R}
    {b : G₁ → G₁ → ℤ → R} {a' : H₀ → H₀ → ℤ → R} {b' : H₁ → H₁ → ℤ → R}
    (h : ∀ x y n, b (e x) (e y) n = a x y n) (h' : ∀ x y n, b' (e' x) (e' y) n = a' x y n)
    {φ φ' : (G₀ × L →₀ R) →ₗ[R] (H₀ × L →₀ R)} {ψ ψ' : (G₁ × L →₀ R) →ₗ[R] (H₁ × L →₀ R)}
    (hφ : ψ ∘ₗ relabel R L e = relabel R L e' ∘ₗ φ)
    (hφ' : ψ' ∘ₗ relabel R L e = relabel R L e' ∘ₗ φ')
    (H : AreEquivariantlyHomotopic (lowerLevel R G₁ L) (levelDifferential b L) (lowerLevel R H₁ L)
      (levelDifferential b' L) ψ ψ') :
    AreEquivariantlyHomotopic (lowerLevel R G₀ L) (levelDifferential a L) (lowerLevel R H₀ L)
      (levelDifferential a' L) φ φ' := by
  refine AreEquivariantlyHomotopic.of_comp_left (isEquivariantChainMap_relabel e' h')
    (bijective_relabel e') ?_
  rw [← hφ, ← hφ']
  exact H.comp_right (isEquivariantChainMap_relabel e h)

end FurtherProofs.FloerNaturality
