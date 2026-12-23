/-
The length of the necks of discs near a branch.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Branch
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NormalDiscs

/-!
# The length of the necks near a branch

Discs near a branch are normalised at each disc of the branch, and all necks have one length.  Along
an arc of discs this length is smooth.

## Main results

* `KnotContact.Gluing.IsBranch.eventually_velocity`: its derivative along arcs.
-/

open Filter Set Topology

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting cylinderMaps)

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ι ν : Type*} [Finite ι] {V : Cylinders ν}
  {N : Phase → Phase} {k₀ k₁ n₀ n₁ : ℕ} {k' n' : ι → ℕ} {D₀ : MarkedDisc k₀ n₀}
  {D₁ : MarkedDisc k₁ n₁} {E : ∀ i, MarkedDisc (k' i) (n' i)} {p₀ : Fin k₀} {p : ι → Fin k₁}
  {c c₁ : ν} {e₀ : Fin k₀ → ν} {e₁ : Fin k₁ → ν} {e' : ∀ i, Fin (k' i) → ν} {σ : ℝ} {T T₀ : Target}
  {S : Subgroup ℝˣ} {K : ℕ} {e : Fin K → ν}

/-- **The length of the necks is smooth along arcs**, with their velocity as derivative. -/
theorem IsBranch.eventually_velocity (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T)
    (hV : IsSetting 𝒯 L R V) (hN : IsRetraction L N) (hD₀ : D₀.IsSlice N S)
    (hD₁ : D₁.IsSlice N (Units.posSubgroup ℝ)) (hE : ∀ i, (E i).IsSlice N S)
    (hS : S = ⊥ ∨ IsEmpty ι) (hT₀ : T₀ ∈ 𝒯) :
    ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ ε in 𝓝[>] 0, ∀ (γ : ℝ → HalfMap) (t₀ R' s a₀ b₀ a₁ b₁ : ℝ) (a' b' : ι → ℝ),
      IsSmoothArcAt γ t₀ → γ t₀ ∈ cylinderMaps T₀ L R V c₁ e →
        HasBranchAt N ρ D₀ D₁ E p₀ p S σ ε (γ t₀) R' s a₀ b₀ a₁ b₁ a' b' →
          ∃ (r : ℝ → ℝ) (r' χ α₀ β₀ α₁ β₁ : ℝ) (α' β' : ι → ℝ),
            r t₀ = R' ∧ HasStrictDerivAt r r' t₀ ∧
            (∀ᶠ t in 𝓝 t₀, HasBranch N ρ D₀ D₁ E p₀ p S σ ε (γ t) (r t)) ∧ (S = ⊥ → χ = 0) ∧
            D₀.IsTangent N ρ ((γ t₀).moved a₀ b₀ s) (movedVelocity γ t₀ a₀ b₀ s α₀ β₀ χ) ∧
            D₁.IsTangent N ρ ((γ t₀).moved a₁ b₁ (s + σ * R'))
              (movedVelocity γ t₀ a₁ b₁ (s + σ * R') α₁ β₁ (χ + σ * r')) ∧
            ∀ i, (E i).IsTangent N ρ ((γ t₀).moved (a' i) (b' i) s)
              (movedVelocity γ t₀ (a' i) (b' i) s (α' i) (β' i) χ) := by
  have hσ : σ * σ = 1 := by
    obtain h1 | h1 := h.sign <;> simp [h1]
  filter_upwards [hD₀.eventually_exists_velocity (c := c₁) (e := e) hV hN h.isRegular.1.1
    h.mem.2.1 h.isEndDisc hT₀, hD₁.eventually_exists_velocity (c := c₁) (e := e) hV hN
      h.isRegular.2.1.1 h.mem.2.2.1 h.isEndDisc_middle hT₀, eventually_all.2 fun i =>
        (hE i).eventually_exists_velocity (c := c₁) (e := e) hV hN (h.isRegular.2.2 i).1
          (h.mem.2.2.2 i) (h.isEndDisc_last i) hT₀] with ρ H₀ H₁ H
  filter_upwards [H₀, H₁, eventually_all.2 H] with ε H₀ H₁ H γ t₀ R' s a₀ b₀ a₁ b₁ a' b' hγ hγ' hn
  obtain ⟨fa, fb, fc, da, db, dc, ⟨hfa, hfb, hfc⟩, ⟨hda, hdb, hdc⟩, hfc0, hfn, hft⟩ :=
    H₀ γ t₀ a₀ b₀ s hγ hγ' hn.isNormal
  obtain ⟨ga, gb, gc, ea, eb, ec, ⟨hga, hgb, hgc⟩, ⟨hea, heb, hec⟩, -, hgn, hgt⟩ :=
    H₁ γ t₀ a₁ b₁ (s + σ * R') hγ hγ' hn.isNormal_middle
  choose ha hb hc pa pb pc hh₀ hh₁ hhc0 hhn hht using fun i =>
    H i γ t₀ (a' i) (b' i) s hγ hγ' (hn.isNormal_last i)
  have hder {f : ℝ → ℝ} {f' : ℝ} (h : ∀ t, f t = 0) (h' : HasStrictDerivAt f f' t₀) : f' = 0 := by
    rw [funext h] at h'
    exact h'.hasDerivAt.unique (hasDerivAt_const t₀ 0)
  have hc' (i) : hc i = fc ∧ pc i = dc := by
    obtain hS | hS := hS
    · exact ⟨funext fun t => (hhc0 i hS t).trans (hfc0 hS t).symm,
        (hder (hhc0 i hS) (hh₁ i).2.2).trans (hder (hfc0 hS) hdc).symm⟩
    · exact hS.elim i
  refine ⟨fun t => R' + σ * (gc t - fc t), σ * (ec - dc), dc, da, db, ea, eb, pa, pb,
    by simp [hfc, hgc], ((hec.sub hdc).const_mul σ).const_add R', ?_, fun h => hder (hfc0 h) hdc,
    hft, ?_, fun i => (hc' i).2 ▸ hht i⟩
  · have h1 := (((hec.sub hdc).const_mul σ).const_add R').hasDerivAt.continuousAt
    have hca := hda.hasDerivAt.continuousAt
    have hcb := hdb.hasDerivAt.continuousAt
    have hcc := hea.hasDerivAt.continuousAt
    have hcd := heb.hasDerivAt.continuousAt
    have hce i := (hh₁ i).1.hasDerivAt.continuousAt
    have hcf i := (hh₁ i).2.1.hasDerivAt.continuousAt
    have h2 : ContinuousAt (fun t => a₁ + ga t - (a₀ + fa t)) t₀ := by fun_prop
    have h3 : ContinuousAt (fun t => |Real.exp (-(a₀ + fa t)) * (Real.exp a₁ * gb t + b₁ -
      (Real.exp a₀ * fb t + b₀)) - D₀.point p₀|) t₀ := by fun_prop
    have h4 i : ContinuousAt (fun t => a' i + ha i t - (a₁ + ga t)) t₀ := by
      have := hce i
      fun_prop
    have h5 i : ContinuousAt (fun t => |Real.exp (-(a₁ + ga t)) * (Real.exp (a' i) * hb i t + b' i -
        (Real.exp a₁ * gb t + b₁)) - D₁.point (p i)|) t₀ := by
      have := hcf i
      fun_prop
    filter_upwards [h1.tendsto.eventually_const_lt (by simpa [hgc, hfc] using hn.inv_lt),
      h2.tendsto.eventually_lt_const (by simpa [hga, hfa] using hn.near_middle.1),
      h3.tendsto.eventually_lt_const (by simpa [hfa, hfb, hgb] using hn.near_middle.2),
      eventually_all.2 fun i => (h4 i).tendsto.eventually_lt_const
        (by simpa [hga, (hh₀ i).1] using (hn.near_last i).1),
      eventually_all.2 fun i => (h5 i).tendsto.eventually_lt_const
        (by simpa [hga, hgb, (hh₀ i).2.1] using (hn.near_last i).2), hfn, hgn, eventually_all.2 hhn]
      with t h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨s + fc t, _, _, _, _, _, _, {
      inv_lt := h1
      eq_zero := fun h => by rw [hn.eq_zero h, hfc0 h, add_zero]
      isNormal := h6
      isNormal_middle := by
        rwa [show s + fc t + σ * (R' + σ * (gc t - fc t)) = s + σ * R' + gc t by
          linear_combination (gc t - fc t) * hσ]
      isNormal_last := fun i => (hc' i).1 ▸ h8 i
      near_middle := ⟨h2, h3⟩
      near_last := fun i => ⟨h4 i, h5 i⟩ }⟩
  · rw [← mul_assoc, hσ, one_mul, add_sub_cancel]
    exact hgt

end KnotContact.Gluing

end
