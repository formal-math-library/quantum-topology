/-
The map of symmetric products induced by a biholomorphism is holomorphic.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.Manifold.ChartTransport

/-!
# Maps of symmetric products

* `SymmetricProductSpace.contMDiff_map`: a biholomorphism `S → S'` of Riemann surfaces induces a
  holomorphic map `Sym^d(S) → Sym^d(S')`.
-/

open scoped Manifold ContDiff

namespace SymmetricProductSpace

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']

/-- A biholomorphism of Riemann surfaces induces a holomorphic map of their symmetric products: in
the charts given by a chart of the first surface and its image it is the identity. -/
theorem contMDiff_map (e : S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S') (d : ℕ) :
    ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
      (map e : SymmetricProductSpace S d → SymmetricProductSpace S' d) := by
  intro s
  obtain ⟨hφ, hs⟩ := Classical.choose_spec (exists_mem_maximalAtlas_forall_mem_source s)
  set φ := Classical.choose (exists_mem_maximalAtlas_forall_mem_source s)
  have hφ' := Manifold.chartMap_mem_maximalAtlas e le_rfl hφ
  set φ' := Manifold.chartMap e.toHomeomorph φ
  have hcomp : (φ' : S' → ℂ) ∘ e = φ := funext fun x => congrArg φ (e.toHomeomorph.symm_apply_apply x)
  have hs' : map e s ∈ (chart (d := d) φ').source := by
    intro y hy
    rw [points_map] at hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    rw [Manifold.chartMap_source]
    exact ⟨x, hs x hx, rfl⟩
  have h1 : chart φ ∈ atlas (Fin d → ℂ) (SymmetricProductSpace S d) := ⟨φ, hφ, rfl⟩
  have h2 : chart φ' ∈ atlas (Fin d → ℂ) (SymmetricProductSpace S' d) := ⟨φ', hφ', rfl⟩
  have h3 : s ∈ (chart φ).source := hs
  rw [contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas h1)
    (IsManifold.subset_maximalAtlas h2) h3 hs']
  have hc := continuousOn_map (d := d) isOpen_univ e.continuous.continuousOn
  refine ⟨(continuousOn_univ.1 (hc.mono fun s _ x _ => Set.mem_univ x)).continuousAt, ?_⟩
  have key : ∀ z ∈ (chart (d := d) φ).target,
      chart φ' (map e ((chart (d := d) φ).symm z)) = z := by
    intro z hz
    change coefficients φ' (map e _) = z
    rw [coefficients_map, hcomp]
    exact (chart φ).right_inv hz
  have hz : chart φ s ∈ (chart (d := d) φ).target :=
    (chart φ).map_source h3
  refine (contDiffWithinAt_id (𝕜 := ℂ)).congr_of_eventuallyEq ?_ (key _ hz)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((chart φ).open_target.mem_nhds hz)] with z hz
  exact key z hz

end SymmetricProductSpace
