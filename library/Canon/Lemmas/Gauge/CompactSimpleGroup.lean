/-
Compact simple Lie groups as groups of unitary matrices.
-/
import Canon.Gauge.PrincipalTriple
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Compact
import Canon.Lemmas.Geometry.Manifold.LieGroup.WessZuminoForm
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.PolyakovWiegmann
import Canon.Lemmas.Goldman.Ergodicity.OneParameter
import Canon.Lemmas.Lie.CompactMatrixGroup

/-!
# Compact simple Lie groups

The compact connected Lie groups with simple Lie algebra are, up to isomorphism, the closed
connected groups of unitary matrices with simple Lie algebra.

## Main results

* `LieGroup.repDeriv_lie`: the differential of a representation is a map of Lie algebras.
* `LieGroup.isSimple_iff_of_injective`: the Lie algebra in a faithful representation.
* `Gauge.exists_isSimple_iff_isCompactSimpleUnitaryGroup`: the compact simple Lie groups.
-/

open Function Set
open scoped Manifold ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G : Type*}
  [TopologicalSpace G] [CompactSpace G] [T2Space G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι : G →* A}

/-- The differential of a representation of a compact Lie group is a map of Lie algebras. -/
theorem repDeriv_lie (hι : Continuous ι) (X Y : GroupLieAlgebra 𝓘(ℝ, E) G) :
    repDeriv (E := E) ι (⁅X, Y⁆ : GroupLieAlgebra 𝓘(ℝ, E) G) =
      repDeriv (E := E) ι X * repDeriv (E := E) ι Y -
        repDeriv (E := E) ι Y * repDeriv (E := E) ι X := by
  have h := repDeriv_structureForm hι (@id E X) (@id E Y)
  rw [← neg_sub, ← neg_eq_iff_eq_neg, ← map_neg, ← lieBracketCLM_eq_neg_structureForm] at h
  exact (congrArg (fun Z : E => repDeriv (E := E) ι Z) (lieBracketCLM_apply X Y)).symm.trans h

/-- **The Lie algebra in a faithful representation** is simple exactly when the Lie algebra of the
group is. -/
theorem isSimple_iff_of_injective [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] (hι : Continuous ι)
    (hinj : Injective ι) :
    LieAlgebra.IsSimple ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) ↔
      (∃ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι), ∃ Y ∈ Gauge.lieAlgebra (MonoidHom.mrange ι),
        X * Y ≠ Y * X) ∧
      ∀ I : Submodule ℝ A, (I : Set A) ⊆ Gauge.lieAlgebra (MonoidHom.mrange ι) →
        (∀ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι), ∀ Y ∈ I, X * Y - Y * X ∈ I) →
        I = ⊥ ∨ (I : Set A) = Gauge.lieAlgebra (MonoidHom.mrange ι) := by
  let f : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℝ] A := (repDeriv (E := E) ι).toLinearMap
  have hf : ∀ X Y, f ⁅X, Y⁆ = f X * f Y - f Y * f X := repDeriv_lie hι
  have hfi : Injective f := repDeriv_injective (E := E) hι hinj
  have hfr : range f = Gauge.lieAlgebra (MonoidHom.mrange ι) := range_repDeriv (E := E) hι hinj
  simp only [← hfr, forall_mem_range, exists_range_iff]
  constructor
  · intro h
    refine ⟨?_, fun I hI hIi => ?_⟩
    · by_contra! h0
      refine h.non_abelian ⟨fun X Y => hfi ?_⟩
      rw [hf, h0, sub_self, map_zero]
    · let J : LieIdeal ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
        { I.comap f with
          lie_mem := fun {X Y} hY => by
            change f ⁅X, Y⁆ ∈ I
            rw [hf]
            exact hIi X (f Y) hY }
      have hJ : I = Submodule.map f J.toSubmodule := by
        refine le_antisymm (fun x hx => ?_) (Submodule.map_le_iff_le_comap.2 le_rfl)
        obtain ⟨X, rfl⟩ := hI hx
        exact ⟨X, hx, rfl⟩
      rcases h.eq_bot_or_eq_top J with h1 | h1
      · left
        rw [hJ, h1]
        simp
      · right
        rw [hJ, h1, LieSubmodule.top_toSubmodule, Submodule.map_top, LinearMap.coe_range]
  · rintro ⟨⟨X, Y, hXY⟩, h⟩
    refine ⟨fun J => ?_, fun h0 => hXY ?_⟩
    · rcases h (J.toSubmodule.map f) (by
        rintro _ ⟨X, -, rfl⟩
        exact ⟨X, rfl⟩) (by
        rintro X _ ⟨Y, hY, rfl⟩
        exact ⟨⁅X, Y⁆, J.lie_mem hY, hf X Y⟩) with h1 | h1
      · exact .inl ((LieSubmodule.toSubmodule_eq_bot J).1
          (Submodule.map_injective_of_injective hfi (h1.trans (Submodule.map_bot f).symm)))
      · exact .inr ((LieSubmodule.toSubmodule_eq_top J).1 (Submodule.map_injective_of_injective hfi
          (SetLike.coe_injective (h1.trans (by rw [Submodule.map_top, LinearMap.coe_range])))))
    · have h2 := hf X Y
      rw [h0.trivial X Y, map_zero] at h2
      exact sub_eq_zero.1 h2.symm

end LieGroup

namespace Gauge

/-- **Compact simple Lie groups.**  A topological group is a compact connected Lie group with simple
Lie algebra exactly when it is isomorphic to a compact simple group of unitary matrices. -/
theorem exists_isSimple_iff_isCompactSimpleUnitaryGroup {G : Type*} [Group G]
    [TopologicalSpace G] :
    (CompactSpace G ∧ ConnectedSpace G ∧
      ∃ (d : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) G) (_ : LieGroup (𝓡 d) ∞ G)
        (_ : LieGroup (𝓡 d) (minSmoothness ℝ 3) G),
        LieAlgebra.IsSimple ℝ (GroupLieAlgebra (𝓡 d) G)) ↔
      ∃ (n : ℕ) (K : Submonoid (Matrix (Fin n) (Fin n) ℂ)),
        IsCompactSimpleUnitaryGroup K ∧ Nonempty (G ≃ₜ* K) := by
  constructor
  · rintro ⟨hc, hcon, d, hC, hG, hG', h⟩
    have : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
    have : T1Space G := ChartedSpace.t1Space (EuclideanSpace ℝ (Fin d)) G
    obtain ⟨n, ι, hι, hinj, hu⟩ :=
      LieGroup.exists_injective_unitary_representation (EuclideanSpace ℝ (Fin d)) G
    obtain ⟨h1, h2⟩ := (LieGroup.isSimple_iff_of_injective hι hinj).1 h
    have hr : Bijective ι.mrangeRestrict :=
      ⟨fun a b h => hinj (congrArg Subtype.val h), ι.mrangeRestrict_surjective⟩
    have hrc : Continuous ι.mrangeRestrict := hι.subtype_mk _
    refine ⟨n, MonoidHom.mrange ι,
      ⟨?_, (isCompact_range hι).isClosed, isConnected_range hι, h1, h2⟩,
      ⟨{ MulEquiv.ofBijective ι.mrangeRestrict hr with
          continuous_toFun := hrc
          continuous_invFun := (hrc.homeoOfEquivCompactToT2
            (f := Equiv.ofBijective _ hr)).symm.continuous }⟩⟩
    rintro _ ⟨g, rfl⟩
    exact hu g
  · rintro ⟨n, K, hK, ⟨e⟩⟩
    let ι : G →* Matrix (Fin n) (Fin n) ℂ := K.subtype.comp e.toMulEquiv.toMonoidHom
    have hι : Continuous ι := continuous_subtype_val.comp e.continuous
    have hinj : Injective ι := Subtype.val_injective.comp e.injective
    have hr : MonoidHom.mrange ι = K := by
      ext g
      refine ⟨?_, fun hg => ⟨e.symm ⟨g, hg⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
      rintro ⟨x, rfl⟩
      exact (e x).2
    have : CompactSpace K := isCompact_iff_compactSpace.1
      ((isCompact_iff_isClosed_of_subset_unitaryGroup hK.mem_unitaryGroup).2 hK.isClosed)
    have hc : CompactSpace G := e.toHomeomorph.symm.compactSpace
    have : ConnectedSpace K := isConnected_iff_connectedSpace.1 hK.isConnected
    have hcon : ConnectedSpace G := e.toHomeomorph.symm.surjective.connectedSpace
      e.toHomeomorph.symm.continuous
    have : T2Space G := e.toHomeomorph.symm.t2Space
    obtain ⟨d, hC, hG⟩ := LieGroup.exists_lieGroup_of_injective hι hinj
    have hG' : LieGroup (𝓡 d) (minSmoothness ℝ 3) G :=
      LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)
    refine ⟨hc, hcon, d, hC, hG, hG', (LieGroup.isSimple_iff_of_injective hι hinj).2 ?_⟩
    rw [hr]
    exact ⟨hK.exists_mul_ne_mul, hK.eq_bot_or_eq_of_ideal⟩

end Gauge

end
