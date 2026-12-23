/-
A push of a manifold off a layer along its boundary.
-/
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Models.InvarianceOfDomain.Final
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Pushing a manifold inwards

A collar of the boundary makes room for a layer: the manifold is embedded in itself off the layer,
the boundary going to the top of the layer, and the boundary is the bottom of the layer.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsPush`: a layer with the push off it.

## Main results

* `FloerTheory.BorderedUniqueness.exists_isPush`: the boundary of a compact manifold has one.
* `FloerTheory.BorderedUniqueness.isOpen_image_manifold`: invariance of domain for maps into a
  manifold with boundary.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {F M : Type*} [TopologicalSpace F] [TopologicalSpace M]

/-- The map `Κ` of `F × [0, 1]` is a layer along the image of `ψ`, with `Κ (z, 0) = ψ z`, and `h`
embeds the space onto what is not below the top, carrying `ψ z` to `Κ (z, 1)`. -/
structure IsPush (ψ : F → M) (Κ : F × ℝ → M) (h : M → M) : Prop where
  /-- The layer is continuous. -/
  continuousOn_layer : ContinuousOn Κ (univ ×ˢ Icc (0 : ℝ) 1)
  /-- It is injective. -/
  injOn_layer : InjOn Κ (univ ×ˢ Icc (0 : ℝ) 1)
  /-- Its bottom is the boundary. -/
  apply_zero : ∀ z, Κ (z, 0) = ψ z
  /-- The push is an embedding. -/
  isEmbedding : Topology.IsEmbedding h
  /-- The boundary goes to the top. -/
  apply_boundary : ∀ z, h (ψ z) = Κ (z, 1)
  /-- The push misses the layer below the top. -/
  disjoint : Disjoint (range h) (Κ '' (univ ×ˢ Ico (0 : ℝ) 1))
  /-- The push and the layer cover the space. -/
  exists_eq : ∀ y, y ∈ range h ∨ y ∈ Κ '' (univ ×ˢ Ico (0 : ℝ) 1)

variable {ψ : F → M} {Κ : F × ℝ → M} {h : M → M}

/-- A point of the layer is pushed only at the top, from the boundary. -/
theorem IsPush.apply_eq_layer_iff (hp : IsPush ψ Κ h) {y : M} {z : F} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : h y = Κ (z, t) ↔ t = 1 ∧ y = ψ z := by
  refine ⟨fun he => ?_, fun ⟨h1, h2⟩ => by rw [h1, h2, hp.apply_boundary]⟩
  rcases ht.2.lt_or_eq with hlt | rfl
  · exact absurd ⟨(z, t), ⟨mem_univ z, ht.1, hlt⟩, he.symm⟩
      (disjoint_left.1 hp.disjoint (mem_range_self y))
  · exact ⟨rfl, hp.isEmbedding.injective (he.trans (hp.apply_boundary z).symm)⟩

variable {n : ℕ} [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- An injective map of an open subset of a Euclidean space into a manifold with boundary of the
same dimension is open. -/
theorem isOpen_image_manifold {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = n + 1) {U : Set E} {f : E → M}
    (hU : IsOpen U) (hc : ContinuousOn f U) (hi : InjOn f U) :
    IsOpen (f '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  set c := extChartAt (𝓡∂ (n + 1)) (f x)
  set V : Set E := U ∩ f ⁻¹' c.source
  have hV : IsOpen V := hc.isOpen_inter_preimage hU (isOpen_extChartAt_source _)
  have hxV : x ∈ V := ⟨hx, mem_extChartAt_source _⟩
  have hcV : ContinuousOn (c ∘ f) V :=
    (continuousOn_extChartAt _).comp (hc.mono inter_subset_left) fun y hy => hy.2
  have hiV : InjOn (c ∘ f) V := fun a ha b hb e => hi ha.1 hb.1 (c.injOn ha.2 hb.2 e)
  have hoI : IsOpen (c ∘ f '' V) :=
    InvarianceOfDomain.isOpen_image_of_injOn (by rw [hE, finrank_euclideanSpace_fin]) hV hcV hiV
  have hsub : c ∘ f '' V ⊆ c.target := by
    rintro _ ⟨a, ha, rfl⟩
    exact c.map_source ha.2
  have himage : f '' V = c.source ∩ c ⁻¹' (c ∘ f '' V) := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨ha.2, a, ha, rfl⟩
    · obtain ⟨a, ha, he⟩ := hy.2
      exact ⟨a, ha, c.injOn ha.2 hy.1 he⟩
  have hopen : IsOpen (f '' V) := by
    rw [himage]
    exact (continuousOn_extChartAt _).isOpen_inter_preimage (isOpen_extChartAt_source _) hoI
  exact mem_of_superset (hopen.mem_nhds (mem_image_of_mem f hxV)) (image_mono inter_subset_left)

variable [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- **The boundary of a compact manifold has a layer with a push off it.** -/
theorem exists_isPush (hψ : Topology.IsEmbedding ψ)
    (hψr : range ψ = (𝓡∂ (n + 1)).boundary M) :
    ∃ (Κ : F × ℝ → M) (h : M → M), IsPush ψ Κ h := by
  classical
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) ((𝓡∂ (n + 1)).boundary M) :=
    BoundaryChart.boundaryChartedSpace (n + 1) M
  obtain ⟨c, -, hc, hc0, -⟩ := exists_collar_boundary_halfSpace (m := n) (M := M)
  let g : F ≃ₜ (𝓡∂ (n + 1)).boundary M := hψ.toHomeomorph.trans (Homeomorph.setCongr hψr)
  have hg : ∀ z, (g z : M) = ψ z := fun z => rfl
  let Κ : F × ℝ → M := fun p => c (halfLineMk p.2, g p.1)
  have hΚc : Continuous Κ := hc.continuous.comp
    ((continuous_halfLineMk.comp continuous_snd).prodMk (g.continuous.comp continuous_fst))
  have hΚi : InjOn Κ (univ ×ˢ Ici (0 : ℝ)) := fun p hp q hq e => by
    obtain ⟨e1, e2⟩ := Prod.mk.injEq _ _ _ _ ▸ hc.injective e
    refine Prod.ext (g.injective e2) ?_
    rw [← halfLineCoord_mk_of_nonneg hp.2, e1, halfLineCoord_mk_of_nonneg hq.2]
  have hinj : ∀ {z z' : F} {t t' : ℝ}, 0 ≤ t → 0 ≤ t' → Κ (z, t) = Κ (z', t') → z = z' ∧ t = t' :=
    fun {z z' t t'} ht ht' e =>
      Prod.mk.injEq _ _ _ _ ▸ hΚi (show (z, t) ∈ univ ×ˢ Ici (0 : ℝ) from ⟨mem_univ _, ht⟩)
        (show (z', t') ∈ univ ×ˢ Ici (0 : ℝ) from ⟨mem_univ _, ht'⟩) e
  have : CompactSpace ((𝓡∂ (n + 1)).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ (n + 1)) (M := M) (n := ∞) (by simp)).isCompact
  have : CompactSpace F := g.symm.compactSpace
  -- the profile of the push
  let θ : ℝ → ℝ := fun t => max t (1 + t / 2)
  have hθc : Continuous θ := by fun_prop
  have hθm : StrictMono θ := fun a b hab =>
    max_lt (hab.trans_le (le_max_left _ _)) (lt_max_of_lt_right (by linarith))
  have hθ2 : θ 2 = 2 := by norm_num [θ]
  have hθ0 : θ 0 = 1 := by norm_num [θ]
  have hθ1 : ∀ t, 0 ≤ t → 1 ≤ θ t := fun t ht => hθ0 ▸ hθm.monotone ht
  -- the two parts
  set K : Set M := Κ '' (univ ×ˢ Icc (0 : ℝ) 2) with hK
  set O : Set M := Κ '' (univ ×ˢ Ico (0 : ℝ) 2) with hO
  have hKc : IsClosed K := ((isCompact_univ.prod isCompact_Icc).image hΚc).isClosed
  have hOo : IsOpen O := by
    have : O = c '' {p | halfLineCoord p.1 < 2} := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
        exact ⟨(halfLineMk t, g z), (halfLineCoord_mk_of_nonneg ht.1).trans_lt ht.2, rfl⟩
      · rintro _ ⟨⟨t, x⟩, ht, rfl⟩
        refine ⟨(g.symm x, halfLineCoord t), ⟨mem_univ _, halfLineCoord_nonneg t, ht⟩, ?_⟩
        show c (halfLineMk (halfLineCoord t), g (g.symm x)) = c (t, x)
        rw [halfLineMk_coord, g.apply_symm_apply]
    rw [this]
    exact hc.isOpenMap _ (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
  have hval : ∀ x, ∃ y, ∀ z t, t ∈ Icc (0 : ℝ) 2 → Κ (z, t) = x → y = Κ (z, θ t) := fun x => by
    by_cases hx : x ∈ K
    · obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hx
      refine ⟨Κ (z, θ t), fun z' t' ht' e => ?_⟩
      obtain ⟨rfl, rfl⟩ := hinj ht'.1 ht.1 e
      rfl
    · exact ⟨x, fun z t ht e => absurd ⟨(z, t), ⟨mem_univ z, ht⟩, e⟩ hx⟩
  choose f hf using hval
  let h : M → M := fun x => if x ∈ K then f x else x
  have hhK : ∀ z, ∀ t ∈ Icc (0 : ℝ) 2, h (Κ (z, t)) = Κ (z, θ t) := fun z t ht =>
    (if_pos ⟨(z, t), ⟨mem_univ z, ht⟩, rfl⟩).trans (hf _ z t ht rfl)
  have hho : ∀ x ∉ O, h x = x := fun x hx => by
    by_cases hxK : x ∈ K
    · obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hxK
      have ht2 : t = 2 := ht.2.antisymm
        (not_lt.1 fun hlt => hx ⟨(z, t), ⟨mem_univ z, ht.1, hlt⟩, rfl⟩)
      rw [hhK z t ht, ht2, hθ2]
    · exact if_neg hxK
  have hOK : O ⊆ K := image_mono (prod_mono Subset.rfl Ico_subset_Icc_self)
  have hhc : Continuous h := by
    rw [← continuousOn_univ, ← show K ∪ Oᶜ = univ from
      eq_univ_of_forall fun x => (em (x ∈ O)).imp (fun hx => hOK hx) id]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hKc hOo.isClosed_compl
    · let P : (univ ×ˢ Icc (0 : ℝ) 2 : Set (F × ℝ)) → K := fun p => ⟨Κ p, mem_image_of_mem Κ p.2⟩
      have hP : Continuous P := (hΚc.comp continuous_subtype_val).subtype_mk _
      have hPs : Function.Surjective P := fun ⟨_, p, hp, rfl⟩ => ⟨⟨p, hp⟩, rfl⟩
      have : CompactSpace (univ ×ˢ Icc (0 : ℝ) 2 : Set (F × ℝ)) :=
        isCompact_iff_compactSpace.1 (isCompact_univ.prod isCompact_Icc)
      rw [continuousOn_iff_continuous_domRestrict]
      refine (hP.isClosedMap.isQuotientMap hP hPs).continuous_iff.2 ?_
      exact (hΚc.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        (hθc.comp (continuous_snd.comp continuous_subtype_val)))).congr fun p =>
          (hhK p.1.1 p.1.2 p.2.2).symm
    · exact continuousOn_id.congr hho
  have hout : ∀ x ∉ K, ∀ z t, t ∈ Icc (0 : ℝ) 2 → x ≠ Κ (z, t) := fun x hx z t ht e =>
    hx ⟨(z, t), ⟨mem_univ z, ht⟩, e.symm⟩
  have hθI : ∀ t ∈ Icc (0 : ℝ) 2, θ t ∈ Icc (1 : ℝ) 2 := fun t ht =>
    ⟨hθ1 t ht.1, hθ2 ▸ hθm.monotone ht.2⟩
  have hhi : Function.Injective h := by
    intro x y e
    by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
    · obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hx
      obtain ⟨⟨z', t'⟩, ⟨-, ht'⟩, rfl⟩ := hy
      rw [hhK z t ht, hhK z' t' ht'] at e
      obtain ⟨rfl, e2⟩ := hinj (zero_le_one.trans (hθI t ht).1)
        (zero_le_one.trans (hθI t' ht').1) e
      rw [hθm.injective e2]
    · obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hx
      rw [hhK z t ht, hho y fun hm => hy (hOK hm)] at e
      exact absurd e.symm (hout y hy z _ ⟨zero_le_one.trans (hθI t ht).1, (hθI t ht).2⟩)
    · obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hy
      rw [hhK z t ht, hho x fun hm => hx (hOK hm)] at e
      exact absurd e (hout x hx z _ ⟨zero_le_one.trans (hθI t ht).1, (hθI t ht).2⟩)
    · rwa [hho x fun hm => hx (hOK hm), hho y fun hm => hy (hOK hm)] at e
  refine ⟨Κ, h, ⟨hΚc.continuousOn, hΚi.mono (prod_mono Subset.rfl Icc_subset_Ici_self),
    fun z => ?_, (hhc.isClosedEmbedding hhi).isEmbedding, fun z => ?_, ?_, fun y => ?_⟩⟩
  · exact (hc0 (g z)).trans (hg z)
  · rw [← (hc0 (g z)).trans (hg z), show c (halfLineMk 0, g z) = Κ (z, 0) from rfl,
      hhK z 0 ⟨le_rfl, zero_le_two⟩, hθ0]
  · rw [disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨⟨z, t⟩, ⟨-, ht⟩, e⟩
    by_cases hx : x ∈ K
    · obtain ⟨⟨z', t'⟩, ⟨-, ht'⟩, rfl⟩ := hx
      rw [hhK z' t' ht'] at e
      have := (hinj ht.1 (zero_le_one.trans (hθI t' ht').1) e).2
      linarith [ht.2, (hθI t' ht').1]
    · rw [hho x fun hm => hx (hOK hm)] at e
      exact hout x hx z t ⟨ht.1, by linarith [ht.2]⟩ e.symm
  · by_cases hy : y ∈ K
    · obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hy
      rcases lt_or_ge t 1 with h1 | h1
      · exact .inr ⟨(z, t), ⟨mem_univ z, ht.1, h1⟩, rfl⟩
      · obtain ⟨s, hs, hst⟩ : t ∈ θ '' Icc 0 2 :=
          intermediate_value_Icc zero_le_two hθc.continuousOn ⟨hθ0.le.trans h1, ht.2.trans hθ2.ge⟩
        exact .inl ⟨Κ (z, s), by rw [hhK z s hs, hst]⟩
    · exact .inl ⟨y, hho y fun hm => hy (hOK hm)⟩

end FloerTheory.BorderedUniqueness

end
