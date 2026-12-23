/-
Buildings in which a disc hangs at the last puncture of a disc that hangs itself.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Regular

/-!
# Branches

Discs with two positive punctures may break so that a disc hangs at a positive puncture of the one
before it.  Then the middle disc is below or above the others.  All necks of such a building have
one length, and every disc hangs at the last puncture of the one before it.

## Main definitions

* `KnotContact.Gluing.IsBranch`: buildings of regular discs with a middle disc.
* `KnotContact.Gluing.BranchIndex p₀ p k'`: the punctures that remain, with
  `KnotContact.Gluing.branchEnds`: their cylinders, `KnotContact.Gluing.branchLevel`: their discs,
  and `KnotContact.Gluing.branchPoint`: their places.
* `KnotContact.Gluing.HasBranch`: maps near such a building, with the length of the necks.
* `KnotContact.Gluing.IsBranchDirection`: the direction in which the necks get longer.
* `KnotContact.Gluing.TendstoBranch`: maps that converge to such a building.
-/

open Set Filter Topology UpperHalfPlane

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsEndDisc)

variable {ι ν : Type*} {k₀ k₁ n₀ n₁ : ℕ} {k' n' : ι → ℕ}

/-- The regular disc `D₁` hangs at the last puncture `p₀` of the regular disc `D₀`, and at the last
puncture of `D₁` at most one regular disc `E i` hangs; the cylinders at the ends are `c`, `e₀`, `e₁`
and `e' i`.  The disc `D₁` is below the others if `σ` is one and above them if `σ` is minus one. -/
structure IsBranch (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (V : Cylinders ν) (N : Phase → Phase)
    (D₀ : MarkedDisc k₀ n₀) (D₁ : MarkedDisc k₁ n₁) (E : ∀ i, MarkedDisc (k' i) (n' i))
    (p₀ : Fin k₀) (p : ι → Fin k₁) (c : ν) (e₀ : Fin k₀ → ν) (e₁ : Fin k₁ → ν)
    (e' : ∀ i, Fin (k' i) → ν) (σ : ℝ) (T : Target) : Prop where
  injective : Function.Injective p
  last : (∀ j, j ≤ p₀) ∧ ∀ i j, j ≤ p i
  mem : T ∈ 𝒯 ∧ D₀.target ∈ 𝒯 ∧ D₁.target ∈ 𝒯 ∧ ∀ i, (E i).target ∈ 𝒯
  isRegular : D₀.IsRegular 𝒯 L N ∧ D₁.IsRegular 𝒯 L N ∧ ∀ i, (E i).IsRegular 𝒯 L N
  strictMono : StrictMono D₀.point ∧ StrictMono D₁.point ∧ ∀ i, StrictMono (E i).point
  isEndDisc : IsEndDisc D₀.target L R V D₀.point c e₀ D₀.map
  isEndDisc_middle : IsEndDisc D₁.target L R V D₁.point (e₀ p₀) e₁ D₁.map
  isEndDisc_last : ∀ i, IsEndDisc (E i).target L R V (E i).point (e₁ (p i)) (e' i) (E i).map
  sign : σ = 1 ∨ σ = -1
  action_pos : 0 < V.action c ∧ 0 < σ * V.action (e₀ p₀) ∧ ∀ i, σ * V.action (e₁ (p i)) < 0
  isSame : T.IsSame D₀.target ∧ ∀ i, T.IsSame (E i).target
  /-- The target is that of the middle disc where covectors are short, and everywhere if this disc
  is above the others or has a free puncture at which its covectors tend to infinity. -/
  isBelow : ∃ b : ℝ, 0 ≤ b ∧ (b = 0 ∨ σ = 1 ∧ ∀ j ∉ range p, 0 < V.action (e₁ j)) ∧
    IsBelow (fun _ => T) D₁.target b

/-- The punctures at which nothing hangs. -/
abbrev BranchIndex (p₀ : Fin k₀) (p : ι → Fin k₁) (k' : ι → ℕ) : Type _ :=
  {j // j ≠ p₀} ⊕ {j // j ∉ range p} ⊕ Σ i, Fin (k' i)

/-- The cylinders at these punctures. -/
def branchEnds (p₀ : Fin k₀) (p : ι → Fin k₁) (e₀ : Fin k₀ → ν) (e₁ : Fin k₁ → ν)
    (e' : ∀ i, Fin (k' i) → ν) : BranchIndex p₀ p k' → ν :=
  Sum.elim (fun j => e₀ j) (Sum.elim (fun j => e₁ j) fun x => e' x.1 x.2)

/-- The number of the disc from which a puncture comes. -/
def branchLevel (p₀ : Fin k₀) (p : ι → Fin k₁) (k' : ι → ℕ) : BranchIndex p₀ p k' → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 2)

/-- The place of a puncture on its disc. -/
def branchPoint (D₀ : MarkedDisc k₀ n₀) (D₁ : MarkedDisc k₁ n₁) (E : ∀ i, MarkedDisc (k' i) (n' i))
    (p₀ : Fin k₀) (p : ι → Fin k₁) : BranchIndex p₀ p k' → ℝ :=
  Sum.elim (fun j => D₀.point j) (Sum.elim (fun j => D₁.point j) fun x => (E x.1).point x.2)

/-- After the symmetries with the parameters `a l`, `b l` the map `u` is near the discs `D₀` and `E
i`, with the covectors multiplied by `exp c`, and near `D₁`, with the covectors multiplied by `exp
(c + σ * R)`; it is normalised there, and `R` is large.  The discs are seen where they hang. -/
structure HasBranchAt (N : Phase → Phase) (ρ : ℝ) (D₀ : MarkedDisc k₀ n₀) (D₁ : MarkedDisc k₁ n₁)
    (E : ∀ i, MarkedDisc (k' i) (n' i)) (p₀ : Fin k₀) (p : ι → Fin k₁) (S : Subgroup ℝˣ) (σ ε : ℝ)
    (u : HalfMap) (R c a₀ b₀ a₁ b₁ : ℝ) (a' b' : ι → ℝ) : Prop where
  inv_lt : ε⁻¹ < R
  eq_zero : S = ⊥ → c = 0
  isNormal : D₀.IsNormal N ρ ε (u.moved a₀ b₀ c)
  isNormal_middle : D₁.IsNormal N ρ ε (u.moved a₁ b₁ (c + σ * R))
  isNormal_last : ∀ i, (E i).IsNormal N ρ ε (u.moved (a' i) (b' i) c)
  near_middle : a₁ - a₀ < -ε⁻¹ ∧ |Real.exp (-a₀) * (b₁ - b₀) - D₀.point p₀| < ε
  near_last : ∀ i, a' i - a₁ < -ε⁻¹ ∧ |Real.exp (-a₁) * (b' i - b₁) - D₁.point (p i)| < ε

/-- The map `u` is near the building, with necks of the length `R`. -/
def HasBranch (N : Phase → Phase) (ρ : ℝ) (D₀ : MarkedDisc k₀ n₀) (D₁ : MarkedDisc k₁ n₁)
    (E : ∀ i, MarkedDisc (k' i) (n' i)) (p₀ : Fin k₀) (p : ι → Fin k₁) (S : Subgroup ℝˣ) (σ ε : ℝ)
    (u : HalfMap) (R : ℝ) : Prop :=
  ∃ c a₀ b₀ a₁ b₁ a' b', HasBranchAt N ρ D₀ D₁ E p₀ p S σ ε u R c a₀ b₀ a₁ b₁ a' b'

/-- By the rule `κ` the arcs in `A` near the building along which the necks get longer have the
direction `d`. -/
def IsBranchDirection (N : Phase → Phase) (D₀ : MarkedDisc k₀ n₀) (D₁ : MarkedDisc k₁ n₁)
    (E : ∀ i, MarkedDisc (k' i) (n' i)) (p₀ : Fin k₀) (p : ι → Fin k₁) (S : Subgroup ℝˣ) (σ : ℝ)
    (A : Set HalfMap) (κ : HalfMap → (ℍ → Phase) → ℤ) (d : ℤ) : Prop :=
  ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ ε in 𝓝[>] 0, ∀ (γ : ℝ → HalfMap) (t R c a₀ b₀ a₁ b₁ : ℝ) (a' b' : ι → ℝ)
    (r χ α₀ β₀ α₁ β₁ : ℝ) (α' β' : ι → ℝ),
    IsSmoothArcAt γ t → (∀ᶠ s in 𝓝 t, γ s ∈ A) → IsCrossing S (γ t) (arcVelocity γ t) →
      HasBranchAt N ρ D₀ D₁ E p₀ p S σ ε (γ t) R c a₀ b₀ a₁ b₁ a' b' → (S = ⊥ → χ = 0) →
        D₀.IsTangent N ρ ((γ t).moved a₀ b₀ c) (movedVelocity γ t a₀ b₀ c α₀ β₀ χ) →
          D₁.IsTangent N ρ ((γ t).moved a₁ b₁ (c + σ * R))
            (movedVelocity γ t a₁ b₁ (c + σ * R) α₁ β₁ (χ + σ * r)) →
              (∀ i, (E i).IsTangent N ρ ((γ t).moved (a' i) (b' i) c)
                (movedVelocity γ t (a' i) (b' i) c (α' i) (β' i) χ)) →
                  0 < (d * κ (γ t) (arcVelocity γ t) : ℝ) * r

/-- After symmetries the maps `u m` converge to the discs of the building, where they hang, and the
logarithm of the factor of the covectors at the middle disc tends to infinity with the sign `σ`. -/
def TendstoBranch (D₀ : MarkedDisc k₀ n₀) (D₁ : MarkedDisc k₁ n₁)
    (E : ∀ i, MarkedDisc (k' i) (n' i)) (p₀ : Fin k₀) (p : ι → Fin k₁) (S : Subgroup ℝˣ) (σ : ℝ)
    (u : ℕ → HalfMap) : Prop :=
  ∃ (R c a₀ b₀ a₁ b₁ : ℕ → ℝ) (a' b' : ℕ → ι → ℝ), Tendsto R atTop atTop ∧
    (S = ⊥ → ∀ m, c m = 0) ∧
    TendstoLocallyUniformlyOn (fun m => (u m).moved (a₀ m) (b₀ m) (c m)) D₀.map atTop
      {z | 0 < z.im} ∧
    TendstoLocallyUniformlyOn (fun m => (u m).moved (a₁ m) (b₁ m) (c m + σ * R m)) D₁.map atTop
      {z | 0 < z.im} ∧
    (∀ i, TendstoLocallyUniformlyOn (fun m => (u m).moved (a' m i) (b' m i) (c m)) (E i).map atTop
      {z | 0 < z.im}) ∧
    Tendsto (fun m => a₁ m - a₀ m) atTop atBot ∧
    Tendsto (fun m => Real.exp (-a₀ m) * (b₁ m - b₀ m)) atTop (𝓝 (D₀.point p₀)) ∧
    ∀ i, Tendsto (fun m => a' m i - a₁ m) atTop atBot ∧
      Tendsto (fun m => Real.exp (-a₁ m) * (b' m i - b₁ m)) atTop (𝓝 (D₁.point (p i)))

end KnotContact.Gluing

end
