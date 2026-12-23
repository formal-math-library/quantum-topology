/-
Compact simple simply connected Lie groups as groups of matrices.
-/
import Canon.Gauge.SimpleGroup
import Canon.Lemmas.Gauge.CompactSimpleGroup

/-!
# Simply connected compact simple Lie groups

The compact, simply connected Lie groups with simple Lie algebra are, up to isomorphism, the groups
of complex matrices with the property `Gauge.IsCompactSimplyConnectedSimple`.

## Main results

* `Gauge.exists_isSimple_iff_isCompactSimplyConnectedSimple`
-/

open Function
open scoped Manifold ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace Gauge

/-- **Compact, simple, simply connected Lie groups.**  A topological group is a compact, simply
connected Lie group with simple Lie algebra exactly when it is isomorphic to a group of complex
matrices with the property `Gauge.IsCompactSimplyConnectedSimple`. -/
theorem exists_isSimple_iff_isCompactSimplyConnectedSimple {G : Type*} [Group G]
    [TopologicalSpace G] :
    (CompactSpace G ∧ SimplyConnectedSpace G ∧
      ∃ (d : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) G) (_ : LieGroup (𝓡 d) ∞ G)
        (_ : LieGroup (𝓡 d) (minSmoothness ℝ 3) G),
        LieAlgebra.IsSimple ℝ (GroupLieAlgebra (𝓡 d) G)) ↔
      ∃ (n : ℕ) (K : Submonoid (Matrix (Fin n) (Fin n) ℂ)),
        IsCompactSimplyConnectedSimple K ∧ Nonempty (G ≃ₜ* K) := by
  constructor
  · rintro ⟨hc, hs, h⟩
    obtain ⟨n, K, hK, ⟨e⟩⟩ :=
      exists_isSimple_iff_isCompactSimpleUnitaryGroup.1 ⟨hc, inferInstance, h⟩
    exact ⟨n, K, ⟨fun g hg => (Unitary.toUnits ⟨g, hK.mem_unitaryGroup g hg⟩).isUnit,
      isCompact_iff_compactSpace.2 e.toHomeomorph.compactSpace,
      e.symm.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace,
      hK.exists_mul_ne_mul, hK.eq_bot_or_eq_of_ideal⟩, ⟨e⟩⟩
  · rintro ⟨n, K, hK, ⟨e⟩⟩
    let ι : G →* Matrix (Fin n) (Fin n) ℂ := K.subtype.comp e.toMulEquiv.toMonoidHom
    have hι : Continuous ι := continuous_subtype_val.comp e.continuous
    have hinj : Injective ι := Subtype.val_injective.comp e.injective
    have hr : MonoidHom.mrange ι = K := by
      ext g
      refine ⟨?_, fun hg => ⟨e.symm ⟨g, hg⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
      rintro ⟨x, rfl⟩
      exact (e x).2
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
    have hc : CompactSpace G := e.toHomeomorph.symm.compactSpace
    have := hK.simplyConnectedSpace
    have : T2Space G := e.toHomeomorph.symm.t2Space
    obtain ⟨d, hC, hG⟩ := LieGroup.exists_lieGroup_of_injective hι hinj
    have hG' : LieGroup (𝓡 d) (minSmoothness ℝ 3) G :=
      LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)
    refine ⟨hc, e.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace, d, hC, hG, hG',
      (LieGroup.isSimple_iff_of_injective hι hinj).2 ?_⟩
    rw [hr]
    exact ⟨hK.exists_mul_ne_mul, hK.eq_bot_or_eq_of_ideal⟩

end Gauge

end
