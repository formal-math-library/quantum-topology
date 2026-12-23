/-
Partial homeomorphisms near a compact set.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphChart

/-!
# Local diffeomorphisms injective on a compact set

A map which is a local diffeomorphism at the points of a compact set and injective on it is a
partial homeomorphism near the set, smooth both ways.

## Main results

* `FurtherProofs.KuperbergFramed.exists_openPartialHomeomorph_of_isCompact`: the statement;
* `FurtherProofs.KuperbergFramed.isLocalDiffeomorphAt_of_injective_fderiv`: the inverse function
  theorem for a map of a vector space.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace G N] {n : WithTop ℕ∞}

/-- **A local diffeomorphism injective on a compact set** is a partial homeomorphism near the set,
smooth both ways. -/
theorem exists_openPartialHomeomorph_of_isCompact [Nonempty M] {f : M → N} {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hinj : InjOn f K)
    (hf : ∀ x ∈ K, IsLocalDiffeomorphAt I J n f x) :
    ∃ e : OpenPartialHomeomorph M N, K ⊆ e.source ∧ e.source ⊆ U ∧ ⇑e = f ∧
      ContMDiffOn I J n e e.source ∧ ContMDiffOn J I n e.symm e.target := by
  obtain ⟨T, hT, hTinj⟩ := hinj.exists_mem_nhdsSet hK
    (fun x hx => (hf x hx).contMDiffAt.continuousAt) fun x hx => by
      obtain ⟨Φ, hxΦ, hΦ⟩ := hf x hx
      exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ,
        fun a ha b hb e => Φ.injOn ha hb (by rwa [← hΦ ha, ← hΦ hb])⟩
  set W : Set M := {x | IsLocalDiffeomorphAt I J n f x}
  have hW : IsOpen W := isOpen_iff_mem_nhds.2 fun x ⟨Φ, hxΦ, hΦ⟩ =>
    mem_of_superset (Φ.open_source.mem_nhds hxΦ) fun y hy => ⟨Φ, hy, hΦ⟩
  obtain ⟨e, hes, -, hef, he, he'⟩ := Manifold.exists_openPartialHomeomorph_of_injOn
    (U := interior T ∩ W ∩ U) ((isOpen_interior.inter hW).inter hU)
    (hTinj.mono fun x hx => interior_subset hx.1.1) fun x hx => hx.1.2
  exact ⟨e, fun x hx => hes.superset ⟨⟨subset_interior_iff_mem_nhdsSet.2 hT hx, hf x hx⟩, hKU hx⟩,
    fun x hx => (hes.subset hx).2, hef, he, he'⟩

/-- A smooth map of a vector space to itself with injective differential at a point is a local
diffeomorphism there. -/
theorem isLocalDiffeomorphAt_of_injective_fderiv {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f : V → V} {x : V} {U : Set V} (hU : U ∈ 𝓝 x)
    (hf : ContDiffOn ℝ ∞ f U) (hinj : Injective (fderiv ℝ f x)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ f x := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [eventually_mem_nhds_iff.2 hU] with y hy using (hf.contDiffAt hy).contMDiffAt
  · rw [mfderiv_eq_fderiv]
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ f x).toLinearMap)).1 hinj⟩

end FurtherProofs.KuperbergFramed
