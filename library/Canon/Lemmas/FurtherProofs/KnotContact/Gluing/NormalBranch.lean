/-
Discs near a branch are compared after symmetries that normalise them.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Branch
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Numbers

/-!
# Normalised discs near a branch

A disc near a branch is normalised at the first disc of the branch by an affine map and a scaling
that keeps the target.  So discs near a branch agree up to the symmetries if the normalised ones
agree.

## Main results

* `KnotContact.Gluing.HasBranchAt.affine`: the normalised map.
* `KnotContact.Gluing.HasBranch.isMoved`: discs near a branch.
-/

open Set Filter Topology UpperHalfPlane

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting cylinderMaps)

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ι ν : Type*} {V : Cylinders ν}
  {N : Phase → Phase} {k₀ k₁ n₀ n₁ : ℕ} {k' n' : ι → ℕ} {D₀ : MarkedDisc k₀ n₀}
  {D₁ : MarkedDisc k₁ n₁} {E : ∀ i, MarkedDisc (k' i) (n' i)} {p₀ : Fin k₀} {p : ι → Fin k₁} {c : ν}
  {σ ρ ε s : ℝ} {T : Target} {S : Subgroup ℝˣ} {K : ℕ} {e : Fin K → ν} {u v : HalfMap}

/-- A map near a branch becomes normalised at its first disc by a symmetry. -/
theorem HasBranchAt.affine {r a₀ b₀ a₁ b₁ : ℝ} {a' b' : ι → ℝ}
    (h : HasBranchAt N ρ D₀ D₁ E p₀ p S σ ε u s r a₀ b₀ a₁ b₁ a' b')
    (hD : D₀.IsSpread ∧ D₁.IsSpread ∧ ∀ i, (E i).IsSpread) :
    HasBranchAt N ρ D₀ D₁ E p₀ p S σ ε (u.affine (a₀, b₀, r)) s 0 0 0 (a₁ - a₀)
      (Real.exp (-a₀) * (b₁ - b₀)) (fun i => a' i - a₀) fun i => Real.exp (-a₀) * (b' i - b₀) := by
  have hε : 0 < ε := (abs_nonneg _).trans_lt h.near_middle.2
  have key {k n : ℕ} {D : MarkedDisc k n} (hD : D.IsSpread) {a b t : ℝ}
      (h : D.IsNormal N ρ ε (u.moved a b (r + t))) :
      D.IsNormal N ρ ε ((u.affine (a₀, b₀, r)).moved (a - a₀) (Real.exp (-a₀) * (b - b₀)) t) := by
    refine h.congr hD hε fun z hz => ?_
    rw [moved_affine _ _ _ _ _ hz, add_sub_cancel, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul, sub_add_cancel]
  have key' {k n : ℕ} {D : MarkedDisc k n} (hD : D.IsSpread) {a b : ℝ}
      (h : D.IsNormal N ρ ε (u.moved a b r)) := key hD (t := 0) (by rwa [add_zero])
  refine ⟨h.inv_lt, fun _ => rfl, ?_, ?_, fun i => key' (hD.2.2 i) (h.isNormal_last i), ?_,
    fun i => ?_⟩
  · simpa only [sub_self, mul_zero] using key' hD.1 h.isNormal
  · rw [zero_add]
    exact key hD.2.1 h.isNormal_middle
  · simpa only [sub_zero, neg_zero, Real.exp_zero, one_mul] using h.near_middle
  · rw [sub_sub_sub_cancel_right, ← mul_sub, sub_sub_sub_cancel_right, ← mul_assoc, ← Real.exp_add,
      neg_sub, sub_add_eq_add_sub, add_neg_cancel, zero_sub]
    exact h.near_last i

/-- **Discs near a branch agree up to the symmetries** if those agree that are normalised. -/
theorem HasBranch.isMoved (hV : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    (hD : D₀.IsSpread ∧ D₁.IsSpread ∧ ∀ i, (E i).IsSpread)
    (hS : S = ⊥ ∨ S = Units.posSubgroup ℝ ∧ ∀ s : ℝ, 0 < s → (T.scale s).IsSame T)
    (h : ∀ u ∈ cylinderMaps T L R V c e, ∀ v ∈ cylinderMaps T L R V c e,
      ∀ a₁ b₁ a' b' α₁ β₁ α' β', HasBranchAt N ρ D₀ D₁ E p₀ p S σ ε u s 0 0 0 a₁ b₁ a' b' →
        HasBranchAt N ρ D₀ D₁ E p₀ p S σ ε v s 0 0 0 α₁ β₁ α' β' → u = v)
    (hu : u ∈ cylinderMaps T L R V c e) (hv : v ∈ cylinderMaps T L R V c e)
    (hus : HasBranch N ρ D₀ D₁ E p₀ p S σ ε u s) (hvs : HasBranch N ρ D₀ D₁ E p₀ p S σ ε v s) :
    HalfMap.IsMoved S u v := by
  obtain ⟨r, a₀, b₀, a₁, b₁, a', b', hus⟩ := hus
  obtain ⟨r', α₀, β₀, α₁, β₁, α', β', hvs⟩ := hvs
  have key {u : HalfMap} (hu : u ∈ cylinderMaps T L R V c e) {a b r : ℝ} (hr : S = ⊥ → r = 0) :
      u.affine (a, b, r) ∈ cylinderMaps T L R V c e := by
    refine Compactness.Target.IsSame.cylinderMaps_subset ?_ (hV.affine_mem_cylinderMaps hT hu _)
    obtain hS | ⟨-, hS⟩ := hS
    · rw [hr hS, neg_zero, Real.exp_zero, Target.scale_one]
      exact .refl T
    · exact hS _ (Real.exp_pos _)
  exact isMoved_of_affine_eq (hS.imp_right And.left)
    (h _ (key hu hus.eq_zero) _ (key hv hvs.eq_zero) _ _ _ _ _ _ _ _ (hus.affine hD) (hvs.affine hD))
    fun h => (hus.eq_zero h).trans (hvs.eq_zero h).symm

end KnotContact.Gluing

end
