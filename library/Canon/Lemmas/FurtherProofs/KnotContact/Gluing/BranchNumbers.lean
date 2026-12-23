/-
The discs near a branch are numbered by the length of the necks.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.NumberedEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BranchLength
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BranchUniqueness
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.GluedBranch

/-!
# The discs near a branch are numbered

There are discs with all long necks near a branch, discs that converge to the branch have necks,
those with necks of one length are moved by symmetries, and the length of the necks is smooth along
arcs.  So the length numbers the classes of the discs near the branch.

## Main results

* `KnotContact.Gluing.IsBranch.exists_isNumberedEnd`
-/

open Set Filter Topology UpperHalfPlane

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders cylinderMaps)

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ι ν : Type} [Finite ι] {V : Cylinders ν}
  {N : Phase → Phase} {δ : ℝ} {k₀ k₁ n₀ n₁ : ℕ} {k' n' : ι → ℕ} {D₀ : MarkedDisc k₀ n₀}
  {D₁ : MarkedDisc k₁ n₁} {E : ∀ i, MarkedDisc (k' i) (n' i)} {p₀ : Fin k₀} {p : ι → Fin k₁} {c : ν}
  {e₀ : Fin k₀ → ν} {e₁ : Fin k₁ → ν} {e' : ∀ i, Fin (k' i) → ν} {σ : ℝ} {T : Target}

/-- **The discs near a branch are numbered** by the length of the necks. -/
theorem IsBranch.exists_isNumberedEnd (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T)
    (hG : IsGluingSetting 𝒯 L R V N δ) {S : Subgroup ℝˣ} (hD₀ : D₀.IsSlice N S)
    (hD₁ : D₁.IsSlice N (Units.posSubgroup ℝ)) (hE : ∀ i, (E i).IsSlice N S)
    (hS : S = ⊥ ∨ IsEmpty ι ∧ ∀ s : ℝ, 0 < s → (T.scale s).IsSame T) {K : ℕ} {e : Fin K → ν}
    (j : Fin K ≃ BranchIndex p₀ p k')
    (he : ∀ x, e x = branchEnds p₀ p e₀ e₁ e' (j x)) (hj : ∀ x y, x < y →
      branchLevel p₀ p k' (j x) < branchLevel p₀ p k' (j y) ∨
        branchLevel p₀ p k' (j x) = branchLevel p₀ p k' (j y) ∧
          branchPoint D₀ D₁ E p₀ p (j x) < branchPoint D₀ D₁ E p₀ p (j y))
    {A : Set HalfMap} (hA : A ⊆ cylinderMaps T L R V c e)
    (hA' : ∀ v : ℕ → HalfMap, (∀ m, v m ∈ cylinderMaps T L R V c e) →
      TendstoBranch D₀ D₁ E p₀ p S σ v → ∀ᶠ m in atTop, v m ∈ A)
    {Nb : ℝ → Set (MapModuli S A)} (hmono : ∀ ε ε', 0 < ε → ε ≤ ε' → Nb ε ⊆ Nb ε')
    (hNb : ∀ v : ℕ → A, (∀ ε > 0, ∀ᶠ m in atTop, MapModuli.mk S (v m) ∈ Nb ε) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoBranch D₀ D₁ E p₀ p S σ fun m => v (φ m))
    (hNb' : ∀ v : ℕ → A, TendstoBranch D₀ D₁ E p₀ p S σ (fun m => v m) →
      ∀ ε > 0, ∀ᶠ m in atTop, MapModuli.mk S (v m) ∈ Nb ε)
    {κ : HalfMap → (ℍ → Phase) → ℤ} {d : ℤ} (hd : d = 1 ∨ d = -1)
    (hκ : IsBranchDirection N D₀ D₁ E p₀ p S σ A κ d) : ∃ G u, IsNumberedEnd S A κ Nb G u d := by
  have hlim : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun m => mem_Ioi.2 Nat.one_div_pos_of_nat⟩
  have hmoved := h.eventually_isMoved hG (hD₀.1.elim (fun h0 => .inl h0.1) fun h0 =>
    hS.imp_right fun h1 => ⟨h0.1, h1.2⟩) j he hj
  replace hS := hS.imp_right And.left
  obtain ⟨ρ, ⟨hρ₁, hρ₂, hρ₃⟩, hρ⟩ := ((hmoved.and ((h.eventually_velocity (c₁ := c) (e := e)
    hG.toIsSetting hG.isRetraction hD₀ hD₁ hE hS h.mem.1).and hκ)).and self_mem_nhdsWithin).exists
  obtain ⟨u, hu⟩ := h.exists_forall_hasBranch hG j he hj S hρ
  have huA : ∀ᶠ s in atTop, u s ∈ A := by
    by_contra hcon
    have h1 (m : ℕ) := ((not_eventually.1 hcon).and_eventually
      (hu (1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat)).exists
    choose s h1 h2 using h1
    obtain ⟨m, hm⟩ := (hA' _ (fun m => (h2 m).1)
      (tendstoBranch_of_hasBranch hlim fun m => (h2 m).2)).exists
    exact h1 m hm
  refine ⟨HasBranch N ρ D₀ D₁ E p₀ p S σ, u, hd, fun ε hε => ?_, ?_, fun ε hε => ?_,
    fun ε hε => ?_, ?_⟩
  · filter_upwards [huA, hu ε hε] with s h1 h2 using ⟨h1, h2.2⟩
  · obtain ⟨ε₁, h1, hε₁⟩ := (hρ₁.and self_mem_nhdsWithin).exists
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (hu ε₁ hε₁)
    filter_upwards [Ioc_mem_nhdsGT hε₁, tendsto_inv_nhdsGT_zero.eventually_ge_atTop s₀]
      with ε h2 h3 v hv s hs
    obtain ⟨h4, h5⟩ := hs₀ s (h3.trans hs.inv_lt.le)
    exact h1 _ h4 v (hA hv) s h5 (hs.mono h2.1 h2.2)
  · by_contra hcon
    push Not at hcon
    choose v hv hv' using fun m : ℕ => hcon (1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat
    obtain ⟨φ, -, hφ⟩ := hNb v fun ε' hε' => by
      filter_upwards [(tendsto_nhdsWithin_iff.1 hlim).1.eventually_le_const hε'] with m hm
      exact hmono _ _ Nat.one_div_pos_of_nat hm (hv m)
    obtain ⟨m, s, hm⟩ := (h.eventually_hasBranch hG hD₀ hD₁ hE hS (fun m => hA (v (φ m)).2) hφ hρ
      hε).exists
    exact hv' _ _ hm.inv_lt hm
  · by_contra hcon
    push Not at hcon
    choose v s hs hv using fun m : ℕ => hcon (1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat
    obtain ⟨m, hm⟩ := (hNb' v (tendstoBranch_of_hasBranch hlim hs) ε hε).exists
    exact hv m hm
  · filter_upwards [hρ₂, hρ₃] with ε h1 h2 γ t₀ s hγ hγA hcr hs
    obtain ⟨x, a₀, b₀, a₁, b₁, a', b', hn⟩ := hs
    obtain ⟨r, r', χ, α₀, β₀, α₁, β₁, α', β', hr, hr', hrn, hχ, ht₀, ht₁, ht⟩ :=
      h1 γ t₀ s x a₀ b₀ a₁ b₁ a' b' hγ (hA hγA.self_of_nhds) hn
    exact ⟨r, r', hr, hr', hrn, h2 γ t₀ s x a₀ b₀ a₁ b₁ a' b' r' χ α₀ β₀ α₁ β₁ α' β' hγ hγA hcr hn
      hχ ht₀ ht₁ ht⟩

end KnotContact.Gluing

end
