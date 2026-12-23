/-
The classes of combinations of sl2 foams by their surfaces in space.
-/
import Canon.Lemmas.FoamCategories.Sl2.FoamClasses
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Universal

/-!
# The classes of combinations of `sl_2` foams and their surfaces

Two combinations of foams of the same degree between two ladders are the same 2-morphism exactly if
their surfaces in space evaluate alike however they are closed off.

## Main result

* `FoamCat.Sl2.FoamDiagrams.foam_eq_foam_iff_surfaceValues`
-/

open CategoryTheory PresentedBicategory GlFoam.Brick

namespace FoamCat.Sl2

variable {m : ℕ} {ℓ : Labels m} {a b : FoamDiagrams m} {f g : a ⟶ b} {ρ σ : Cell m} {n : ℤ}

/-- **Two combinations of foams have the same class exactly if their surfaces evaluate alike.** The
foams go between the ladders `f` and `g` over the labels `ℓ` and have the degree `n`. Their surfaces
in space are closed off in all ways. -/
theorem FoamDiagrams.foam_eq_foam_iff_surfaceValues (ha : a.as = some ℓ)
    (hρ : ρ ∈ cellsDeg a.as f.1 g.1 n) (hσ : σ ∈ cellsDeg a.as f.1 g.1 n) :
    FoamDiagrams.foam f g ρ = FoamDiagrams.foam f g σ ↔
      ∀ (p q : Rows m) (H₀ H : ℤ × ℤ →₀ ℤ) ψ, p.reduceOption = f.1 → q.reduceOption = g.1 →
        (ρ - σ, ψ) ∈ surfaceValues ℓ p q H₀ H → ψ = 0 := by
  obtain ⟨x⟩ := a
  obtain rfl : x = some ℓ := ha
  rw [foam_eq_foam_iff hρ.1 hσ.1, FurtherTheory.Sl2Foam.ideal_listedRelations]
  have h := sub_mem hρ hσ
  exact ⟨fun h' p q H₀ H ψ hp hq hψ => surfaceValues_eq_zero hψ (hp ▸ hq ▸ h'), fun h' =>
    mem_ideal_of_mem
      (Or.inr (Or.inl ((localRelation_iff_surfaceValues h.1 ⟨_, h.2⟩).2 h'))) h.1⟩

end FoamCat.Sl2
