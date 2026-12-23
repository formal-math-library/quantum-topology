/-
The holomorphic sections over the moduli space that a comparison gives.
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.Existence

/-!
# The sections of vacua

A comparison turns the vacua of every level into holomorphic sections.  A linear form determines its
section, since every class is glued by a word.

## Main definitions

* `LaszloRoute.IsSectionOf`: the section of a linear form.
* `LaszloRoute.HasVacua`: every section comes from exactly one vacuum.

## Main results

* `LaszloRoute.IsComparison.exists_isSectionOf`: the section of a vacuum.
* `LaszloRoute.IsSectionOf.unique`
-/

noncomputable section

open scoped MatrixGroups
open FurtherTheory.Faithful FlatConnection QuantumRep.SUn

namespace LaszloRoute

variable {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N} {k : ℕ+}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
  {κ : Q.Total → List (RootFactor N) → ℂ}

/-- The section `s` over the irreducible classes has the values of the linear form `φ` at the orbit
vectors of the words that glue the classes, turned by the factors `κ`. -/
def IsSectionOf (hN : 2 ≤ N) (k : ℕ+) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (κ : Q.Total → List (RootFactor N) → ℂ) (φ : Module.Dual ℂ (vacuumModule hN k))
    (s : IrrTotal Q → ℂ) : Prop :=
  ∀ (ρ : Rep g N) (w : List (RootFactor N)) (p : IrrTotal Q), Glues h ρ w →
    Q.proj p.1 = ρ.toModuli → s p = κ p.1 w ^ (k : ℕ) * φ (loopOrbitVector hN k w)

/-- Every holomorphic section is the section of exactly one vacuum. -/
def HasVacua (hN : 2 ≤ N) (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
    (κ : Q.Total → List (RootFactor N) → ℂ) : Prop :=
  ∀ k : ℕ+, ∀ s ∈ Q.verlindeFibre k h hh,
    ∃! φ, φ ∈ vacuaFibre hN k (mirrorMarking h) ∧ IsSectionOf hN k h κ φ s

/-- The section of a vacuum. -/
theorem IsComparison.exists_isSectionOf (hκ : IsComparison Q hN h hh κ)
    {φ : Module.Dual ℂ (vacuumModule hN k)} (hφ : φ ∈ vacuaFibre hN k (mirrorMarking h)) :
    ∃ s ∈ Q.verlindeFibre k h hh, IsSectionOf hN k h κ φ s := by
  obtain ⟨F, hF, hFφ⟩ := hκ.exists_section k φ hφ
  exact ⟨_, hF.2, fun ρ w p hw hp => hFφ ρ w p.1 hw hp⟩

section

variable {φ φ' : Module.Dual ℂ (vacuumModule hN k)} {s s' : IrrTotal Q → ℂ}

/-- The section of a sum. -/
theorem IsSectionOf.add (hs : IsSectionOf hN k h κ φ s) (hs' : IsSectionOf hN k h κ φ' s') :
    IsSectionOf hN k h κ (φ + φ') (s + s') := fun ρ w p hw hp => by
  rw [Pi.add_apply, hs ρ w p hw hp, hs' ρ w p hw hp, LinearMap.add_apply, mul_add]

/-- The section of a multiple. -/
theorem IsSectionOf.smul (hs : IsSectionOf hN k h κ φ s) (a : ℂ) :
    IsSectionOf hN k h κ (a • φ) (a • s) := fun ρ w p hw hp => by
  rw [Pi.smul_apply, hs ρ w p hw hp, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- The section of a linear combination. -/
theorem IsSectionOf.sum_smul {ι : Type*} [Fintype ι] {F : ι → Module.Dual ℂ (vacuumModule hN k)}
    {s : ι → IrrTotal Q → ℂ} (hs : ∀ i, IsSectionOf hN k h κ (F i) (s i)) (y : ι → ℂ) :
    IsSectionOf hN k h κ (∑ i, y i • F i) (∑ i, y i • s i) := fun ρ w p hw hp => by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, LinearMap.sum_apply,
    LinearMap.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hs i ρ w p hw hp, mul_left_comm]

/-- The section of a linear form is determined by it, since every class is glued. -/
theorem IsSectionOf.unique (hs : IsSectionOf hN k h κ φ s) (hs' : IsSectionOf hN k h κ φ s')
    (hh : IsTeichmullerPoint h) : s = s' := funext fun p => by
  have : NeZero N := ⟨Q.rank_pos.ne'⟩
  obtain ⟨ρ, hρ⟩ := Quotient.exists_rep (Q.proj p.1)
  obtain ⟨w, hw⟩ := exists_glues Q.two_le_genus hh ρ
  rw [hs ρ w p hw hρ.symm, hs' ρ w p hw hρ.symm]

end

end LaszloRoute

end
