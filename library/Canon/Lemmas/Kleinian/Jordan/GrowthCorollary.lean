/-
Small segments for geometrically finite groups.
-/
import Canon.Lemmas.Kleinian.GeometricallyFinite.HullNearOrbit
import Canon.Lemmas.Kleinian.Jordan.Growth

/-!
# Small segments for geometrically finite groups

Segments between orbit points of a group that is geometrically finite on a closed invariant set
with two points stay near the orbit or in the cusps. So its word length grows at most like the
square root of the squared entries, and the orbit of a point of an invariant open set has small
segments on the sphere.

## Main results

* `Kleinian.Jordan.exists_sq_dist_le_of_isGeometricallyFiniteOn`: the growth.
* `Kleinian.Jordan.hasSmallSegments_of_isGeometricallyFiniteOn`: small segments.
-/

open Set Matrix
open scoped MatrixGroups
open Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace Kleinian.Jordan

variable {H : Type*} [Group H] {D : H → H → ℕ} {Λ X : Set (OnePoint ℂ)}

/-- A set with two points has a chord. -/
theorem chords_nonempty (h : Λ.Nontrivial) : (chords Λ).Nonempty := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  obtain ⟨q, hq, -⟩ := exists_mem_chords_sheetVector_eq hx hy hxy one_pos one_pos
  exact ⟨q, hq⟩

/-- **Growth of geometrically finite groups.** The square of a word length is at most a multiple
of the squared entries, provided the cusps have virtually cyclic stabilisers. -/
theorem exists_sq_dist_le_of_isGeometricallyFiniteOn (hD : IsWordDistance D) (ρ : H →* SL(2, ℂ))
    [DiscreteTopology ρ.range] (hker : {h | ρ h = 1}.Finite)
    (hGF : IsGeometricallyFiniteOn ρ.range Λ X) (hΛ : IsClosed Λ)
    (hinv : ∀ h, ∀ y ∈ Λ, moebiusAtInfinity (ρ h) y ∈ Λ) (htwo : Λ.Nontrivial)
    (hcyc : ∀ x ∈ X, ∃ τ : H, (ρ τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧
      moebiusAtInfinity (ρ τ) x = x ∧
      ∃ R : Set H, R.Finite ∧
        ∀ k, moebiusAtInfinity (ρ k) x = x → ∃ n : ℤ, ∃ r ∈ R, k = τ ^ n * r) :
    ∃ C > 0, ∀ h, (D 1 h : ℝ) ^ 2 ≤ C * entriesNormSq (ρ h) := by
  classical
  choose! τ hpar hfix hR using hcyc
  have hinv' : ∀ γ ∈ ρ.range, ∀ y ∈ Λ, moebiusAtInfinity γ y ∈ Λ := by
    rintro _ ⟨h, rfl⟩
    exact hinv h
  refine exists_sq_dist_le_entriesNormSq hD ρ hker hinv (chords_nonempty htwo) hGF.finite
    (τ := τ) (fun x hx => ⟨hpar x hx, hfix x hx, hGF.isBoundedParabolicPoint x hx, hR x hx⟩)
    fun η hη => ?_
  obtain ⟨C, hC⟩ := hGF.exists_segment_dist_le_or_dist_smul_lt hΛ hinv' htwo
    (τ := fun x => ρ (τ x)) (fun x hx => ⟨⟨τ x, rfl⟩, hpar x hx, hfix x hx⟩) hη
  refine ⟨C, fun h p hp => ?_⟩
  rcases hC (ρ h) ⟨h, rfl⟩ p hp with ⟨δ, ⟨k, rfl⟩, hd⟩ | ⟨x, hx, δ, ⟨k, rfl⟩, hd⟩
  · exact Or.inl ⟨k, hd⟩
  · exact Or.inr ⟨x, hx, k, hd⟩

/-- **Small segments.** The orbit of a point of an invariant open set under a geometrically
finite group with virtually cyclic cusps has small segments on the sphere. -/
theorem hasSmallSegments_of_isGeometricallyFiniteOn {S : Set H}
    (hS : Subgroup.closure S = ⊤) (hfin : S.Finite) (ρ : H →* SL(2, ℂ))
    [DiscreteTopology ρ.range] (hker : {h | ρ h = 1}.Finite)
    (hGF : IsGeometricallyFiniteOn ρ.range Λ X) (hΛ : IsClosed Λ)
    (hinv : ∀ h, ∀ y ∈ Λ, moebiusAtInfinity (ρ h) y ∈ Λ) (htwo : Λ.Nontrivial)
    (hcyc : ∀ x ∈ X, ∃ τ : H, (ρ τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧
      moebiusAtInfinity (ρ τ) x = x ∧
      ∃ R : Set H, R.Finite ∧
        ∀ k, moebiusAtInfinity (ρ k) x = x → ∃ n : ℤ, ∃ r ∈ R, k = τ ^ n * r)
    {W : Set (OnePoint ℂ)} (hW : IsOpen W) (hout : Wᶜ.Nontrivial)
    (hWinv : ∀ h, ∀ x ∈ W, moebiusAtInfinity (ρ h) x ∈ W) {z : ℂ} (hz : (z : OnePoint ℂ) ∈ W) :
    HasSmallSegments (SimpleGraph.mulCayley S).dist
      (fun h => moebiusAtInfinity (ρ h) (z : OnePoint ℂ)) := by
  obtain ⟨C, hC, hgrowth⟩ := exists_sq_dist_le_of_isGeometricallyFiniteOn
    (isWordDistance_dist hS hfin) ρ hker hGF hΛ hinv htwo hcyc
  exact hasSmallSegments_orbit hS hfin ρ hW hout hWinv hz hC hgrowth

end Kleinian.Jordan
