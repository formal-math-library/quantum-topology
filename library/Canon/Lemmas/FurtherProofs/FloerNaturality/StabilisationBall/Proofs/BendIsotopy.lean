/-
A side which is a torus with a hole in a flat chart is a bend up to an isotopy.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Position.Proofs.SurfacesAtPoint
import Canon.Lemmas.FurtherTheory.FloerNaturality.Steps.Proofs.SideFunctor
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.Proofs.CapSplitting
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.Proofs.GenusOneSplittings
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.SphereIsotopy

/-!
# Sides of genus one in a flat chart

Let a side `U` be the lower half space in a chart onto three-space, and let a side `U'` of a free
splitting, equal to `U` off the chart, be there the lower side of a function which is the third
coordinate outside a ball and has a cap of genus one.  By Waldhausen's theorem relative to the
pole an isotopy with compact support in the chart carries the standard bend of `U` to `U'`.

## Main definitions and results

* `FurtherProofs.StabilisationBall.IsGenusChart`: the setting.
* `FurtherProofs.StabilisationBall.IsGenusChart.exists_isBendIn`.
-/

noncomputable section

open Set Metric Filter Function Topology Canon Bridge.HeegaardStable WaldhausenSphere
  FurtherTheory.FloerNaturality
open Canon.BirthModel hiding scale Space
open scoped Manifold ContDiff

namespace FurtherProofs.StabilisationBall

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M]

/-- In the chart `ψ` onto space the side of `k` is the lower half space and the sides of `k'` are
those of `κ`, which is the third coordinate outside a ball and has a cap of genus one; the sides
of `k` and `k'` agree off the chart. -/
structure IsGenusChart (ψ : OpenPartialHomeomorph M Space) (κ : Space → ℝ) (k k' : M → ℝ) :
    Prop where
  mem_maximalAtlas : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M
  target_eq : ψ.target = univ
  exists_isFlatOutside : ∃ R, IsFlatOutside κ R
  hasGenus : HasGenus (cap κ) 1
  neg_iff : ∀ x ∈ ψ.source, k x < 0 ↔ ψ x 2 < 0
  sign_iff : ∀ x ∈ ψ.source, (k' x < 0 ↔ κ (ψ x) < 0) ∧ (0 < k' x ↔ 0 < κ (ψ x))
  neg_iff_of_notMem : ∀ x ∉ ψ.source, k' x < 0 ↔ k x < 0

/-- **A side of genus one in a flat chart** is a bend up to an isotopy with support in the chart. -/
theorem IsGenusChart.exists_isBendIn {ψ : OpenPartialHomeomorph M Space} {κ : Space → ℝ}
    {k k' : M → ℝ} (h : IsGenusChart ψ κ k k') (hk' : IsFreeSplitting k') :
    ∃ (ψ' : OpenPartialHomeomorph M Space) (V : Set M) (Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (L : Set M),
      ψ'.source = ψ.source ∧ ψ'.target = univ ∧ IsBendIn ψ' {x | k x < 0} V ∧ IsCompact L ∧
      L ⊆ ψ.source ∧ IsIsotopyOn L ∅ Φ ∧ Φ 1 '' V = {x | k' x < 0} := by
  obtain ⟨hψ, ht, ⟨R, hκ⟩, hg, hin, hin', hout⟩ := h
  obtain ⟨R₀, hb⟩ := exists_isFlatOutside_bendFun
  obtain ⟨hb₁, hb₂⟩ := isFreeSplitting_cap_bendFun
  have hc := isFreeSplitting_cap hk' ht hκ hin' hg
  obtain ⟨Ψ₀, hΨ₀, hs₀⟩ := exists_isotopy_of_hasGenus_one hb₁ hb₂ hc hg
  obtain ⟨Ψ, hΨ, hrest, hsign⟩ := hΨ₀.exists_atRest hs₀ hc.contMDiff hc.regular
    hc.isConnected_zeros.isPreconnected (cap_of_pole pole_apply) (cap_of_pole pole_apply) (by
      filter_upwards [hb.eventually_cap_eq pole_apply, hκ.eventually_cap_eq pole_apply] with x h1 h2
      rw [h1, h2])
  obtain ⟨Φ, L, hL, hLψ, hΦ, hΦψ⟩ := exists_isIsotopyOn_chart hψ ht hΨ hrest
  let V : Set M := {x | (x ∈ ψ.source ∧ bendFun (ψ x) < 0) ∨ (x ∉ ψ.source ∧ k x < 0)}
  have hV : ∀ x ∈ ψ.source, x ∈ V ↔ bendFun (ψ x) < 0 := fun x hx => by simp [V, hx]
  have hV' : ∀ x ∉ ψ.source, x ∈ V ↔ k x < 0 := fun x hx => by simp [V, hx]
  have hmem : ∀ x, x ∈ V ↔ k' (Φ 1 x) < 0 := fun x => by
    by_cases hx : x ∈ ψ.source
    · obtain ⟨h1, h2⟩ := hΦψ 1 x hx
      rw [hV x hx, (hin' _ h1).1, ← cap_stereoInv_neg_iff, ← cap_stereoInv_neg_iff, h2,
        ← sign_eq_neg_one_iff, ← sign_eq_neg_one_iff, hsign]
    · rw [hV' x hx, hΦ.eq_of_notMem 1 x fun h => hx (hLψ h), hout x hx]
  have hs := scale_pos
  have hneg : ∀ t, scale * t < 0 ↔ t < 0 := fun t =>
    ⟨fun h => by nlinarith, fun h => mul_neg_of_pos_of_neg hs h⟩
  refine ⟨ψ.transHomeomorph modelCoord.symm, V, Φ, L, by simp, by simp [ht],
    ⟨?_, ?_, fun x hx => ?_, fun x hx => ?_⟩, hL, hLψ, hΦ, ?_⟩
  · exact (ψ.transHomeomorph modelCoord.symm).mem_maximalAtlas_of_contMDiffOn
      (contDiff_modelCoord_symm.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hψ))
      ((contMDiffOn_symm_of_mem_maximalAtlas hψ).comp contDiff_modelCoord.contMDiff.contMDiffOn
        fun y _ => ht ▸ mem_univ (modelCoord y))
  · simp [ht]
  · have hx' : x ∈ ψ.source := by simpa using hx
    have h1 : ψ.transHomeomorph modelCoord.symm x = modelCoord.symm (ψ x) := rfl
    rw [h1, hV x hx', mem_ofPred_eq, hin x hx', bendFun, hneg, ← hneg (flat 1 (-1) _),
      ← (modelCoord_apply _).2.2, modelCoord.apply_symm_apply]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · exact hV' x (by simpa using hx)
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hmem x).1 hx
    · intro hy
      have h1 : Φ 1 ((Φ 1).symm y) = y := (Φ 1).apply_symm_apply y
      exact ⟨(Φ 1).symm y, (hmem _).2 (by rwa [h1]), h1⟩

end FurtherProofs.StabilisationBall

end
