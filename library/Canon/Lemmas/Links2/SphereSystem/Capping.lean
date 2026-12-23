/-
Homeomorphisms between the complements of finite sets extend.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Extension of homeomorphisms over finitely many points

Let `F` be a finite subset of a compact Hausdorff space `X` whose points have arbitrarily small
neighbourhoods `V` for which `V \ {x}` is connected, as is the case in a manifold of dimension at
least two.  A homeomorphism between the complements of two such finite subsets extends to the whole
spaces.

* `Published2.SphereSystem.exists_le_nhds`: a filter that converges to a finite set and is
  connected converges to one of its points.
* `Published2.SphereSystem.nonempty_homeomorph_of_compl`: the spaces are homeomorphic.
* `Published2.SphereSystem.exists_isConnected_diff_singleton`: the condition on neighbourhoods for
  3-manifolds.
* `Published2.SphereSystem.exists_isOpenEmbedding_prod`: disjoint coordinate domains around finitely
  many points.
-/

open Set Filter Topology

namespace Published2.SphereSystem

/-- Let `l` be a filter that converges to a finite set `G`, and suppose that `l` is connected: of
two disjoint open sets whose union belongs to `l`, one belongs to `l`.  Then `l` converges to a
point. -/
theorem exists_le_nhds {Y : Type*} [TopologicalSpace Y] [T2Space Y] {G : Set Y} (hG : G.Finite)
    {l : Filter Y} [l.NeBot] (hl : l ≤ 𝓝ˢ G)
    (h : ∀ U V : Set Y, IsOpen U → IsOpen V → Disjoint U V → U ∪ V ∈ l → U ∈ l ∨ V ∈ l) :
    ∃ g, l ≤ 𝓝 g := by
  induction G, hG using Set.Finite.induction_on with
  | empty =>
    rw [nhdsSet_empty, le_bot_iff] at hl
    exact (NeBot.ne ‹_› hl).elim
  | @insert a G ha hG ih =>
    obtain ⟨U, V, hU, hV, haU, hGV, hUV⟩ :=
      SeparatedNhds.of_finite (finite_singleton a) hG (disjoint_singleton_left.2 ha)
    rw [nhdsSet_insert] at hl
    have h1 : V ∈ 𝓝ˢ G := hV.mem_nhdsSet.2 hGV
    have h2 : U ∈ 𝓝 a := hU.mem_nhds (haU rfl)
    rcases h U V hU hV hUV (hl ⟨mem_of_superset h2 subset_union_left,
      mem_of_superset h1 subset_union_right⟩) with h3 | h3
    · refine ⟨a, fun s hs => ?_⟩
      filter_upwards [h3, hl ⟨mem_of_superset hs subset_union_left,
        mem_of_superset h1 subset_union_right⟩] with y hyU hy
      exact hy.resolve_right (disjoint_left.1 hUV hyU)
    · refine ih fun s hs => ?_
      filter_upwards [h3, hl ⟨mem_of_superset h2 subset_union_left,
        mem_of_superset hs subset_union_right⟩] with y hyV hy
      exact hy.resolve_left (disjoint_right.1 hUV hyV)

/-- If the points of a Hausdorff space have small neighbourhoods that remain connected without the
point, then near each point such neighbourhoods can be found that avoid a finite set `F`. -/
theorem exists_isConnected_diff {X : Type*} [TopologicalSpace X] [T2Space X] {F : Set X}
    (hF : F.Finite) (hX : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x})) (x : X)
    {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x}) ∧ V \ {x} ⊆ Fᶜ := by
  obtain ⟨V, hV, hVU, hVx⟩ := hX x (U ∩ (F \ {x})ᶜ)
    (inter_mem hU ((hF.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)))
  exact ⟨V, hV, hVU.trans inter_subset_left, hVx, fun y hy hyF => (hVU hy.1).2 ⟨hyF, hy.2⟩⟩

/-- Let `F` be a finite subset of a compact Hausdorff space `X`, and `h` a homeomorphism of its
complement onto that of a finite subset of `Y`.  If the points of `X` have small neighbourhoods that
remain connected without the point, then `h` extends continuously to `X`. -/
theorem exists_tendsto_of_compl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    [T2Space Y] [CompactSpace Y] {F : Set X} {G : Set Y} (hF : F.Finite) (hG : G.Finite)
    (hX : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x}))
    (h : (Fᶜ : Set X) ≃ₜ (Gᶜ : Set Y)) (x : X) :
    ∃ y, Tendsto (fun z => (h z : Y)) (comap Subtype.val (𝓝 x)) (𝓝 y) := by
  by_cases hx : x ∈ F
  swap
  · refine ⟨h ⟨x, hx⟩, ?_⟩
    rw [← nhds_subtype (Fᶜ) ⟨x, hx⟩]
    exact (continuous_subtype_val.comp h.continuous).tendsto _
  have hne : (comap (Subtype.val : (Fᶜ : Set X) → X) (𝓝 x)).NeBot := by
    refine comap_neBot fun U hU => ?_
    obtain ⟨V, -, hVU, ⟨⟨y, hy⟩, -⟩, hVF⟩ := exists_isConnected_diff hF hX x hU
    exact ⟨⟨y, hVF hy⟩, hVU hy.1⟩
  refine exists_le_nhds hG (l := map (fun z => (h z : Y)) (comap Subtype.val (𝓝 x)))
    (fun s hs => ?_) fun U V hU hV hUV hl => ?_
  · obtain ⟨O, hO, hGO, hOs⟩ := mem_nhdsSet_iff_exists.1 hs
    have h1 : IsCompact ((Subtype.val : (Gᶜ : Set Y) → Y) ⁻¹' Oᶜ) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
      · exact hO.isClosed_compl.isCompact
      · rw [Subtype.range_coe]
        exact compl_subset_compl.2 hGO
    have h2 : IsClosed (Subtype.val '' (h.symm '' (Subtype.val ⁻¹' Oᶜ))) :=
      ((h1.image h.symm.continuous).image continuous_subtype_val).isClosed
    refine ⟨_, h2.isOpen_compl.mem_nhds ?_, fun z hz => hOs (by_contra fun hzO =>
      hz ⟨z, ⟨h z, hzO, h.symm_apply_apply z⟩, rfl⟩)⟩
    rintro ⟨z, -, rfl⟩
    exact z.2 hx
  · obtain ⟨W, hW, hWl⟩ := hl
    obtain ⟨T, hT, hTW, hTc, hTF⟩ := exists_isConnected_diff hF hX x hW
    have : PreconnectedSpace (T \ {x} : Set X) := Subtype.preconnectedSpace hTc.isPreconnected
    have h1 : Continuous fun z : (T \ {x} : Set X) => (h ⟨z, hTF z.2⟩ : Y) := by fun_prop
    refine ((isPreconnected_range h1).subset_or_subset hU hV hUV ?_).imp (fun h2 => ?_) fun h2 => ?_
    · rintro _ ⟨z, rfl⟩
      exact hWl (hTW z.2.1)
    · exact ⟨T, hT, fun z hz => h2 ⟨⟨z, hz, fun hzx => z.2 (hzx ▸ hx)⟩, rfl⟩⟩
    · exact ⟨T, hT, fun z hz => h2 ⟨⟨z, hz, fun hzx => z.2 (hzx ▸ hx)⟩, rfl⟩⟩

/-- A homeomorphism between the complements of finite subsets of two compact Hausdorff spaces
extends to the whole spaces, if their points have small neighbourhoods that remain connected without
the point. -/
theorem nonempty_homeomorph_of_compl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y] {F : Set X} {G : Set Y}
    (hF : F.Finite) (hG : G.Finite)
    (hX : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x}))
    (hY : ∀ y : Y, ∀ U ∈ 𝓝 y, ∃ V ∈ 𝓝 y, V ⊆ U ∧ IsConnected (V \ {y}))
    (h : (Fᶜ : Set X) ≃ₜ (Gᶜ : Set Y)) : Nonempty (X ≃ₜ Y) := by
  have hF' : Dense Fᶜ := fun x => mem_closure_iff_nhds.2 fun U hU => by
    obtain ⟨V, -, hVU, ⟨⟨y, hy⟩, -⟩, hVF⟩ := exists_isConnected_diff hF hX x hU
    exact ⟨y, hVU hy.1, hVF hy⟩
  have hG' : Dense Gᶜ := fun x => mem_closure_iff_nhds.2 fun U hU => by
    obtain ⟨V, -, hVU, ⟨⟨y, hy⟩, -⟩, hVF⟩ := exists_isConnected_diff hG hY x hU
    exact ⟨y, hVU hy.1, hVF hy⟩
  have h1 := hF'.isDenseInducing_val.continuous_extend (exists_tendsto_of_compl hF hG hX h)
  have h2 := hG'.isDenseInducing_val.continuous_extend (exists_tendsto_of_compl hG hF hY h.symm)
  have h3 : ∀ z : (Fᶜ : Set X), hF'.isDenseInducing_val.extend (fun z => (h z : Y)) z = h z :=
    hF'.isDenseInducing_val.extend_eq (by fun_prop)
  have h4 : ∀ z : (Gᶜ : Set Y), hG'.isDenseInducing_val.extend (fun z => (h.symm z : X)) z =
      h.symm z := hG'.isDenseInducing_val.extend_eq (by fun_prop)
  refine ⟨⟨⟨_, _, fun x => ?_, fun y => ?_⟩, h1, h2⟩⟩
  · refine congrFun ((h2.comp h1).ext_on hF' continuous_id fun z hz => ?_) x
    exact (congrArg _ (h3 ⟨z, hz⟩)).trans ((h4 _).trans
      (congrArg Subtype.val (h.symm_apply_apply _)))
  · refine congrFun ((h1.comp h2).ext_on hG' continuous_id fun z hz => ?_) y
    exact (congrArg _ (h4 ⟨z, hz⟩)).trans ((h3 _).trans
      (congrArg Subtype.val (h.apply_symm_apply _)))

/-- Every neighbourhood of a point of a 3-manifold contains a copy of Euclidean space centred at the
point. -/
theorem exists_isOpenEmbedding {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (x : M) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → M, IsOpenEmbedding ψ ∧ ψ 0 = x ∧ range ψ ⊆ U := by
  let φ := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hx : x ∈ φ.source := mem_chart_source _ x
  have h1 : φ.target ∩ φ.symm ⁻¹' U ∈ 𝓝 (φ x) := by
    refine inter_mem (φ.open_target.mem_nhds (φ.map_source hx))
      ((φ.continuousAt_symm (φ.map_source hx)).preimage_mem_nhds ?_)
    rwa [φ.left_inv hx]
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 h1
  have hball : ∀ y, OpenPartialHomeomorph.univBall (φ x) r y ∈ Metric.ball (φ x) r := fun y =>
    OpenPartialHomeomorph.univBall_target (φ x) hr ▸
      (OpenPartialHomeomorph.univBall (φ x) r).map_source (by simp)
  let ψ := (OpenPartialHomeomorph.univBall (φ x) r).trans φ.symm
  refine ⟨ψ, ψ.isOpenEmbedding (eq_univ_of_forall fun y => ⟨by simp, (hrU (hball y)).1⟩), ?_, ?_⟩
  · change φ.symm (OpenPartialHomeomorph.univBall (φ x) r 0) = x
    rw [OpenPartialHomeomorph.univBall_apply_zero, φ.left_inv hx]
  · rintro _ ⟨y, rfl⟩
    exact (hrU (hball y)).2

/-- The points of a 3-manifold have small neighbourhoods that remain connected without the point. -/
theorem exists_isConnected_diff_singleton {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (x : M) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x}) := by
  obtain ⟨ψ, hψ, rfl, hψU⟩ := exists_isOpenEmbedding x hU
  refine ⟨range ψ, hψ.isOpen_range.mem_nhds ⟨0, rfl⟩, hψU, ?_⟩
  have h : range ψ \ {ψ 0} = ψ '' {0}ᶜ := by
    rw [← image_singleton, image_compl_eq_range_sdiff_image hψ.injective]
  rw [h]
  refine (isConnected_compl_singleton_of_one_lt_rank ?_ 0).image _ hψ.continuous.continuousOn
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- A finite subset of a Hausdorff 3-manifold is the set of the centres of disjoint copies of
Euclidean space. -/
theorem exists_isOpenEmbedding_prod {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {F : Set M} (hF : F.Finite) :
    ∃ e : F × EuclideanSpace ℝ (Fin 3) → M, IsOpenEmbedding e ∧ ∀ x, e (x, 0) = x := by
  obtain ⟨U, hU, hUF⟩ := hF.t2_separation
  choose ψ hψ hψ0 hψU using fun x : F =>
    exists_isOpenEmbedding (x : M) ((hU x).2.mem_nhds (hU x).1)
  have := hF.to_subtype
  refine ⟨fun p => ψ p.1 p.2, .of_continuous_injective_isOpenMap ?_ ?_ ?_, hψ0⟩
  · exact continuous_prod_of_discrete_left.2 fun x => (hψ x).continuous
  · rintro ⟨x, z⟩ ⟨y, w⟩ h
    have hxy : x = y := by
      by_contra hxy
      exact disjoint_left.1 (hUF x.2 y.2 fun h => hxy (Subtype.ext h)) (hψU x ⟨z, rfl⟩)
        (hψU y ⟨w, h.symm⟩)
    subst hxy
    exact Prod.ext rfl ((hψ x).injective h)
  · exact isOpenMap_prod_of_discrete_left.2 fun x => (hψ x).isOpenMap

end Published2.SphereSystem
