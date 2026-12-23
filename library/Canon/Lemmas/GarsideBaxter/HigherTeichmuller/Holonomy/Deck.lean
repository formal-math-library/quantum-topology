/-
The fundamental group of a hyperbolic surface as a group of deck transformations.
-/
import Canon.Lemmas.Manifold3.ColourCover.DeckHom
import Canon.Lemmas.Teichmuller.ShearHolonomy

/-!
# The holonomy of a uniformised surface

A quotient `p : ℍ → X` of the hyperbolic plane by a Fuchsian group `Δ` embeds the fundamental group
of `X` in `PSL₂(ℝ)`, as the group of deck transformations.

## Main results

* `FurtherNotions.discreteTopology_map_mk`: the deck transformations are discrete.
* `FurtherNotions.exists_deckHom`
-/

open scoped MatrixGroups UpperHalfPlane
open Topology Matrix

namespace FurtherNotions

variable {X : Type*} [TopologicalSpace X] {p : ℍ → X} {Δ : Subgroup SL(2, ℝ)}

/-- A matrix preserves a uniformisation exactly when it belongs to the Fuchsian group up to sign. -/
theorem forall_apply_smul_iff (hp : Teichmuller.IsUniformization Δ p) (M : SL(2, ℝ)) :
    (∀ z, p (M • z) = p z) ↔ M ∈ Δ ∨ -M ∈ Δ := by
  constructor
  · intro h
    obtain ⟨g, hg, hgM⟩ := (hp.2.2.2 UpperHalfPlane.I (M • UpperHalfPlane.I)).1 (h _).symm
    have hfix : (g⁻¹ * M) • UpperHalfPlane.I = UpperHalfPlane.I := by
      rw [mul_smul, ← hgM, inv_smul_smul]
    have hpg : ∀ u, p ((g⁻¹ * M) • u) = p u := fun u => by
      rw [mul_smul, ← h u]
      exact ((hp.2.2.2 _ _).2 ⟨g⁻¹, inv_mem hg, rfl⟩).symm
    rcases Teichmuller.sl2_eq_one_or_neg_one_of_isLocalHomeomorph p hp.2.2.1 _ hpg _ hfix with
      h1 | h1
    · rw [inv_mul_eq_one.1 h1] at hg
      exact .inl hg
    · refine .inr ?_
      rw [inv_mul_eq_iff_eq_mul] at h1
      rw [h1]
      simpa using hg
  · rintro (h | h) z
    · exact ((hp.2.2.2 _ _).2 ⟨M, h, rfl⟩).symm
    · exact ((hp.2.2.2 _ _).2 ⟨-M, h, Teichmuller.neg_smul_eq M z⟩).symm

/-- The deck transformations of a uniformised surface are a discrete subgroup of `PSL₂(ℝ)`. -/
theorem discreteTopology_map_mk (hp : Teichmuller.IsUniformization Δ p) :
    DiscreteTopology (Δ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))) := by
  obtain ⟨U, hU, hI, hinj⟩ := hp.2.2.1.isLocallyInjective UpperHalfPlane.I
  refine discreteTopology_of_isOpen_singleton_one (isOpen_induced_iff.2
    ⟨QuotientGroup.mk '' {M : SL(2, ℝ) | M • UpperHalfPlane.I ∈ U}, QuotientGroup.isOpenMap_coe _
      (hU.preimage (continuous_id.smul continuous_const)), ?_⟩)
  ext ⟨_, M, hM, rfl⟩
  refine ⟨fun ⟨N, hN, e⟩ => Subtype.ext ?_, fun h =>
    ⟨1, by simpa using hI, (congrArg Subtype.val h).symm⟩⟩
  have hMU : M • UpperHalfPlane.I ∈ U := by
    rcases Teichmuller.sl2_mk_eq_mk_iff.1 e with rfl | rfl
    · exact hN
    · rwa [Set.mem_ofPred_eq, Teichmuller.neg_smul_eq] at hN
  have hpM := (forall_apply_smul_iff hp M).2 (.inl hM)
  rcases Teichmuller.sl2_eq_one_or_neg_one_of_isLocalHomeomorph p hp.2.2.1 M hpM _
    (hinj hMU hI (hpM _)) with rfl | rfl
  · rfl
  · exact Teichmuller.sl2_mk_eq_mk_iff.2 (.inr rfl)

/-- **The holonomy of a uniformised surface.**  The fundamental group of `X = ℍ / Δ` is embedded in
`PSL₂(ℝ)` as the group of deck transformations: a loop that lifts to a path from `M z₀` to `z₀` goes
to `M`. -/
theorem exists_deckHom (hp : Teichmuller.IsUniformization Δ p) (z₀ : ℍ) :
    ∃ ψ : FundamentalGroup X (p z₀) →* PSL(2, ℝ), Function.Injective ψ ∧
      ψ.range = Δ.map (QuotientGroup.mk' _) ∧
      ∀ (M : SL(2, ℝ)) (c : Path (M • z₀) z₀) (l : Path (p z₀) (p z₀)), (∀ z, p (M • z) = p z) →
        (∀ t, l t = p (c t)) → ψ (FundamentalGroup.fromPath (.mk l)) = M := by
  let _ : MulAction PSL(2, ℝ) ℍ := MulAction.compHom ℍ ProjectiveSpecialLinearGroup.toPGL
  have hact : ∀ (M : SL(2, ℝ)) (z : ℍ), (M : PSL(2, ℝ)) • z = M • z := fun M z =>
    UpperHalfPlane.pglMk_smul _ z
  set D : Subgroup PSL(2, ℝ) := Δ.map (QuotientGroup.mk' _)
  have hD : ∀ g : D, ∃ M ∈ Δ, (M : PSL(2, ℝ)) = g := fun g => g.2
  have hq : IsQuotientCoveringMap p D := by
    refine { hp.2.1 with
      continuous_const_smul := fun g => ?_
      apply_eq_iff_mem_orbit := ?_
      disjoint := fun z => ?_ }
    · obtain ⟨M, -, hM⟩ := hD g
      have : (fun z : ℍ => g • z) = fun z => M • z := funext fun z => by
        rw [Subgroup.smul_def, ← hM, hact]
      rw [this]
      exact continuous_const_smul M
    · intro z w
      rw [eq_comm, hp.2.2.2]
      constructor
      · rintro ⟨M, hM, rfl⟩
        exact ⟨⟨M, M, hM, rfl⟩, hact M w⟩
      · rintro ⟨g, rfl⟩
        obtain ⟨M, hMΔ, hM⟩ := hD g
        exact ⟨M, hMΔ, by rw [← hact, hM]; rfl⟩
    · obtain ⟨U, hU, hzU, hinj⟩ := hp.2.2.1.isLocallyInjective z
      refine ⟨U, hU.mem_nhds hzU, fun g => ?_⟩
      rintro ⟨_, ⟨u, hu, rfl⟩, hgu⟩
      obtain ⟨M, hMΔ, hM⟩ := hD g
      have hpM := (forall_apply_smul_iff hp M).2 (.inl hMΔ)
      have hg : g • u = M • u := by rw [Subgroup.smul_def, ← hM, hact]
      dsimp only at hgu
      rw [hg] at hgu
      rcases Teichmuller.sl2_eq_one_or_neg_one_of_isLocalHomeomorph p hp.2.2.1 M hpM u
        (hinj hgu hu (hpM u)) with rfl | rfl
      · exact Subtype.ext hM.symm
      · exact Subtype.ext (hM.symm.trans (Teichmuller.sl2_mk_eq_mk_iff.2 (.inr rfl)))
  have hval : ∀ (M : SL(2, ℝ)) (c : Path (M • z₀) z₀) (l : Path (p z₀) (p z₀)),
      (∀ z, p (M • z) = p z) → (∀ t, l t = p (c t)) →
        (hq.deckHom z₀ (FundamentalGroup.fromPath (.mk l)) : PSL(2, ℝ)) = M := by
    intro M c l hM hl
    have hMD : (M : PSL(2, ℝ)) ∈ D := by
      rcases (forall_apply_smul_iff hp M).1 hM with h | h
      · exact ⟨M, h, rfl⟩
      · exact ⟨-M, h, Teichmuller.sl2_mk_eq_mk_iff.2 (.inr rfl)⟩
    set h : D := ⟨M, hMD⟩
    have hh : ∀ z : ℍ, h⁻¹ • z = M⁻¹ • z := fun z => by
      rw [← hact]
      rfl
    let c' : Path z₀ (h⁻¹ • z₀) := (c.map (continuous_const_smul M⁻¹)).cast
      (inv_smul_smul M z₀).symm (hh z₀)
    rw [hq.deckHom_mk c' l fun t => ?_, inv_inv]
    rw [hl, ← hM]
    exact congrArg p (smul_inv_smul M (c t))
  refine ⟨D.subtype.comp (hq.deckHom z₀), Subtype.val_injective.comp (hq.deckHom_injective z₀), ?_,
    hval⟩
  refine le_antisymm ?_ ?_
  · rintro _ ⟨γ, rfl⟩
    exact (hq.deckHom z₀ γ).2
  · rintro _ ⟨M, hM, rfl⟩
    have hpM := (forall_apply_smul_iff hp M).2 (.inl hM)
    let c : Path (M • z₀) z₀ := (PathConnectedSpace.joined _ _).somePath
    exact ⟨_, hval M c ((c.map hp.2.2.1.continuous).cast (hpM z₀).symm rfl) hpM fun t => rfl⟩

end FurtherNotions
