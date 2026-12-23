import Canon.Lemmas.ComparisonTheorems.CobordismCategory.NearbyEmbeddings
import Canon.Lemmas.FurtherNotions.EmbeddedCut.SmallMoves

/-!
# Embeddings after small moves of the source

Embeddings `j q` of a compact manifold tend to `j₀`, and maps `θ q` of the manifold to itself tend
to the identity with all derivatives and are the identity near the boundary. Then the embeddings
`j q ∘ θ q` tend to `j₀`, too.

## Main results

* `FurtherNotions.EmbeddedCut.tendsto_emb_comp_moves`: the composites.
-/

open Set Function Topology Filter Manifold Published2.ManifoldSpace
open ComparisonTheorems.CobordismCategory CobordismProgram.Topological
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.EmbeddedCut

variable {V F H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : Type*} {l : Filter P} {j g : P → Emb V I M} {j₀ : Emb V I M}

/-- Embeddings near `j₀` tend to it with all derivatives in every chart, at interior points. -/
theorem tendstoJets_emb_chart (hj : Tendsto j l (𝓝 j₀)) {x : M} {y : F}
    (hy : (extChartAt I x).target ∈ 𝓝 y) :
    TendstoJets ⊤ l (fun q => (j q).1 ∘ (extChartAt I x).symm)
      (j₀.1 ∘ (extChartAt I x).symm) y := by
  set φ := extChartAt I x
  set m := φ.symm y
  have hms : m ∈ φ.source := φ.map_target (mem_of_mem_nhds hy)
  have hm : I.IsInteriorPoint m := by
    rw [I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x)
      (by rwa [← extChartAt_source I])]
    refine mem_interior_iff_mem_nhds.2 ?_
    change φ.target ∈ 𝓝 (φ m)
    rwa [φ.right_inv (mem_of_mem_nhds hy)]
  have hsym {z : F} (hz : φ.target ∈ 𝓝 z) : ContMDiffAt 𝓘(ℝ, F) I ∞ φ.symm z :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt hz
  have h1 : ∀ᶠ z in 𝓝 y, φ.target ∈ 𝓝 z := eventually_mem_nhds_iff.2 hy
  have h2 : ∀ᶠ z in 𝓝 y, φ.symm z ∈ (extChartAt I m).source :=
    (hsym hy).continuousAt.eventually (extChartAt_source_mem_nhds (I := I) m)
  have ht : TendstoJets ⊤ l (fun _ => extChartAt I m ∘ φ.symm) (extChartAt I m ∘ φ.symm) y := by
    refine .of_eventually ?_
    filter_upwards [h1, h2] with z hz1 hz2
    exact contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_extChartAt' (by rwa [← extChartAt_source I])).comp z (hsym hz1))
  have h := tendstoJets_emb j₀ hm
  have h3 : TendstoJets ⊤ l (fun q => (j q).1 ∘ (extChartAt I m).symm)
      (j₀.1 ∘ (extChartAt I m).symm) ((extChartAt I m ∘ φ.symm) y) :=
    ⟨h.contDiffAt, (hj.prodMap tendsto_id).eventually h.eventually_contDiffAt,
      fun k hk => (h.tendsto k hk).comp (hj.prodMap tendsto_id)⟩
  have h4 {f : M → V} {z : F} (hz : φ.symm z ∈ (extChartAt I m).source) :
      ((f ∘ (extChartAt I m).symm) ∘ extChartAt I m ∘ φ.symm) z = (f ∘ φ.symm) z :=
    congrArg f ((extChartAt I m).left_inv hz)
  exact (h3.comp ht).congr ((tendsto_snd.eventually h2).mono fun z hz => h4 hz)
    (h2.mono fun z hz => h4 hz)

variable {θ : P → M → M} {K : Set M}

/-- **Embeddings after small moves of the source**: if `j q` tends to `j₀` and the maps `θ q` tend
to the identity with all derivatives and are the identity outside a closed set of interior points,
then `j q ∘ θ q` tends to `j₀`. -/
theorem tendsto_emb_comp_moves (hj : Tendsto j l (𝓝 j₀)) (hK : IsClosed K)
    (hKi : ∀ x ∈ K, I.IsInteriorPoint x) (hθK : ∀ᶠ q in l, ∀ x ∉ K, θ q x = x)
    (hθ : ∀ x, Tendsto (fun z : P × M => θ z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 x))
    (hjets : ∀ (x : M) (y : F), (extChartAt I x).target ∈ 𝓝 y →
      TendstoJets ⊤ l (fun q => extChartAt I x ∘ θ q ∘ (extChartAt I x).symm) id y)
    (hg : ∀ᶠ q in l, ∀ x, (g q).1 x = (j q).1 (θ q x)) : Tendsto g l (𝓝 j₀) := by
  let _ := smoothMapTopology V I M
  rw [nhds_induced, tendsto_comap_iff, smoothMapTopology, nhds_iInf, tendsto_iInf]
  rintro ⟨x, k⟩
  rw [nhds_induced, tendsto_comap_iff]
  let φ := extChartAt I x
  refine tendsto_continuousMap fun (y : φ.target) ↦ ?_
  have hsymm : Tendsto (fun z : φ.target => φ.symm z) (𝓝 y) (𝓝 (φ.symm y)) :=
    (continuousOn_iff_continuous_domRestrict.1 (continuousOn_extChartAt_symm x)).tendsto y
  by_cases hy : φ.symm y ∈ K
  · -- near the interior points of `K` all derivatives converge
    have ht : φ.target ∈ 𝓝 (y : F) := by
      have h := (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x)
        (by rw [← extChartAt_source I]; exact φ.map_target y.2)).1 (hKi _ hy)
      change φ (φ.symm y) ∈ interior φ.target at h
      rwa [φ.right_inv y.2, mem_interior_iff_mem_nhds] at h
    have hJ : TendstoJets ⊤ l (fun q => (g q).1 ∘ φ.symm) (j₀.1 ∘ φ.symm) y := by
      refine (TendstoJets.comp (g := id) (tendstoJets_emb_chart hj ht) (hjets x y ht)).congr ?_ .rfl
      have h1 : Tendsto (fun z : P × F => (z.1, φ.symm z.2)) (l ×ˢ 𝓝 (y : F))
          (l ×ˢ 𝓝 (φ.symm y)) := tendsto_fst.prodMk
        (((continuousOn_extChartAt_symm x).continuousAt ht).tendsto.comp tendsto_snd)
      filter_upwards [tendsto_fst.eventually hg, h1.eventually ((hθ (φ.symm y)).eventually
        ((isOpen_extChartAt_source x).mem_nhds (φ.map_target y.2)))] with z hz hz'
      exact (congrArg (j z.1).1 (φ.left_inv hz')).trans (hz _).symm
    have hk {f : Emb V I M} {z : F} (hz : φ.target ∈ 𝓝 z) :
        iteratedFDerivWithin ℝ k (f.1 ∘ φ.symm) φ.target z =
          iteratedFDeriv ℝ k (f.1 ∘ φ.symm) z :=
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_extChartAt_target x)
        (((contMDiffOn_iff_contDiffOn.1 (f.1.contMDiff.comp_contMDiffOn
          (contMDiffOn_extChartAt_symm x))).contDiffAt hz).of_le (mod_cast le_top))
        (mem_of_mem_nhds hz)
    have h2 := (hJ.tendsto k le_top).comp
      (tendsto_id.prodMap (continuous_subtype_val.tendsto y) : Tendsto _ (l ×ˢ 𝓝 y) _)
    rw [← hk ht] at h2
    refine h2.congr' ?_
    filter_upwards [tendsto_snd.eventually
      (continuousAt_subtype_val.eventually (eventually_mem_nhds_iff.2 ht))] with z hz
    exact (hk hz).symm
  · -- near the other points nothing is moved
    have h1 := ((continuous_emb_iff.1 (continuous_id (X := Emb V I M)) x k).tendsto (j₀, y))
    rw [nhds_prod_eq] at h1
    refine (h1.comp (hj.prodMap tendsto_id)).congr' ?_
    filter_upwards [tendsto_fst.eventually (hg.and hθK),
      tendsto_snd.eventually (hsymm.eventually (hK.isOpen_compl.mem_nhds hy))] with z hz hz'
    have h2 {w : F} (hw : φ.symm w ∉ K) :
        ((j z.1).1 ∘ φ.symm) w = ((g z.1).1 ∘ φ.symm) w := by
      rw [Function.comp_apply, Function.comp_apply, hz.1, hz.2 _ hw]
    refine Filter.EventuallyEq.iteratedFDerivWithin_eq ?_ (h2 hz') k
    filter_upwards [(continuousOn_extChartAt_symm (I := I) x (z.2 : F) z.2.2).eventually
      (hK.isOpen_compl.mem_nhds hz')] with w hw using h2 hw

end FurtherNotions.EmbeddedCut
