/-
The discs near buildings of rigid regular discs are numbered.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.MapTopology
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NearBuilding
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Numbers
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.RigidSlice

/-!
# Numbered ends of buildings of regular discs

Regular discs with as many equations as symmetries are slices.  The discs near a building of such
discs are numbered by the length of the neck.

## Main results

* `KnotContact.Gluing.MarkedDisc.IsRegular.isSlice`: rigid regular discs are slices.
* `KnotContact.Gluing.IsStar.exists_isNumberedEnd_buildingNhd`: numbered ends for the neighbourhoods
  of buildings.
-/

open Set Filter Topology UpperHalfPlane
open scoped OnePoint

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsEndDisc cylinderMaps)

section

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ι ν : Type*} {V : Cylinders ν}
  {N : Phase → Phase} {δ : ℝ} {k n : ℕ} {k' n' : ι → ℕ} {D : MarkedDisc k n}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k} {c : ν} {e : Fin k → ν}
  {e' : ∀ i, Fin (k' i) → ν} {T : ℝ → Target}

/-- **Rigid regular discs are slices**: their equations tell the symmetries apart. -/
theorem MarkedDisc.IsRegular.isSlice (hD : D.IsRegular 𝒯 L N) (hG : IsGluingSetting 𝒯 L R V N δ)
    (hdisc : D.target ∈ 𝒯 ∧ IsEndDisc D.target L R V D.point c e D.map) {S : Subgroup ℝˣ}
    (hS : S = ⊥ ∧ n = 2 ∨ S = Units.posSubgroup ℝ ∧ n = 3 ∧
      (∀ s : ℝ, 0 < s → (D.target.scale s).IsSame D.target) ∧
        (k = 1 → ∑ i, V.action (e i) < V.action c)) : D.IsSlice N S := by
  obtain ⟨d, hd, h1⟩ := hD.2
  have h2 : 0 < min d δ := lt_min hd hG.pos
  have h3 : min d δ / 2 < min d δ := half_lt_self h2
  obtain ⟨m, C, M, h4⟩ := (h1 _ ⟨half_pos h2, h3.trans_le (min_le_left _ _)⟩).2
  exact MarkedDisc.isSlice hG.toIsSetting hG.isRetraction (half_pos h2)
    (h3.trans_le (min_le_right _ _)) hG.hasRate hdisc.1 hD.1 hdisc.2 h4 hS

end

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ι ν : Type} [Finite ι] {V : Cylinders ν}
  {N : Phase → Phase} {δ δ₀ : ℝ} {k n : ℕ} {k' n' : ι → ℕ} {D : MarkedDisc k n}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k} {c : ν} {e : Fin k → ν}
  {e' : ∀ i, Fin (k' i) → ν} {T : ℝ → Target}

/-- **The discs near a building are numbered** by the length of the neck.  The neighbourhoods `Nb`
are those of buildings with one disc hanging or with discs at all punctures. -/
theorem IsStar.exists_isNumberedEnd_buildingNhd (h : IsStar 𝒯 L R V N δ D E p c e e' T)
    (hG : IsGluingSetting 𝒯 L R V N δ₀) (hδ : δ ∈ Ioo 0 δ₀) {S S₀ S₁ : Subgroup ℝˣ}
    (hD : D.IsSlice N S₀) (hE : ∀ i, (E i).IsSlice N S₁) (hS : S = S₀ ⊓ S₁)
    (hS' : S₀ = Units.posSubgroup ℝ ∧ S₁ = ⊥ ∨ S₁ = Units.posSubgroup ℝ ∧ Nat.card ι = 1)
    {T₀ : Target} (hT₀ : T₀ ∈ 𝒯) (hT : ∀ s b : ℝ, (S₀ = ⊥ → b = 0) → (S₁ = ⊥ → b + s = 0) →
      (T s).IsSame (T₀.scale (Real.exp (-b))))
    {K : ℕ} {e₀ : Fin K → ν} (j : Fin K ≃ StarIndex p k') (he : ∀ x, e₀ x = starEnds p e e' (j x))
    (hj : ∀ x y, x < y → source p k' (j x) < source p k' (j y) ∨
      source p k' (j x) = source p k' (j y) ∧ starPoint p E (j x) < starPoint p E (j y))
    {A : Set HalfMap} (hA : A ⊆ cylinderMaps T₀ L R V c e₀)
    (hA' : ∀ v : ℕ → HalfMap, (∀ m, v m ∈ cylinderMaps T₀ L R V c e₀) →
      TendstoNeck S₀ S₁ (fun i => D.point (p i)) D.map (fun i => (E i).map) v →
        ∀ᶠ m in atTop, v m ∈ A)
    {u₀ : HalfMap} {u₁ : ι → HalfMap} (hu₀ : ∀ z : ℍ, u₀ z = D.map z)
    (hu₁ : ∀ i, ∀ z : ℍ, u₁ i z = (E i).map z) (ha₀ : IsNearlyAffine A T₀ D.target u₀)
    (ha₁ : ∀ i, IsNearlyAffine A T₀ (E i).target (u₁ i)) {Nb : ℝ → Set (MapModuli S A)}
    (hNb : ∀ ε, Nb ε = buildingNhd {b | b ∈ S₀ ∧ (S₁ = ⊥ → (b : ℝ) < ε)}
      {b | b ∈ S₁ ∧ (S₀ = ⊥ → ε⁻¹ < (b : ℝ))} A u₀ u₁
      (fun i => ((D.point (p i) : ℝ) : OnePoint ℝ)) (fun _ => ∞) ε)
    {κ : HalfMap → (ℍ → Phase) → ℤ} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hκ : IsNeckDirection N D E p S₀ S₁ A κ σ) : ∃ G u, IsNumberedEnd S A κ Nb G u σ := by
  obtain rfl : Nb = _ := funext hNb
  obtain ⟨h1, h2⟩ := h.exists_tendstoNeck hG.toIsSetting hS (hD.1.imp And.left And.left) hS' hT₀ hT
    j he hj hA hu₀ hu₁ ha₀ ha₁ (fun _ => rfl) fun _ => rfl
  refine h.exists_isNumberedEnd hG.toIsSetting hG.isConfined hG.isRetraction hδ.1 hδ.2 hG.hasRate hD
    hE hS hS' hT₀ hT j he hj hA hA' (fun ε ε' hε hεε' => ?_) h1 h2 hσ ?_
  · exact buildingNhd_mono (fun b hb => ⟨hb.1, fun h3 => (hb.2 h3).trans_le hεε'⟩)
      (fun b hb => ⟨hb.1, fun h3 => (inv_anti₀ hε hεε').trans_lt (hb.2 h3)⟩) hε hεε'
  · subst hS
    exact hκ

end KnotContact.Gluing

end
