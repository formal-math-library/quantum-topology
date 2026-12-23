/-
The genus of a capped Seifert surface.
-/
import Canon.Lemmas.FloerAnalysis.IND.RegionEulerModel
import Canon.Lemmas.Knot.SeifertOutsideTube
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.MiddleCircle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.TraceCurve
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.FibreType
import Canon.Lemmas.Surface.ClosedType

/-!
# The genus of a capped Seifert surface

A Seifert surface of genus `g` is capped off inside a closure of the knot. The closed surface is cut
along the curve in which it meets the surface of the closure, and along the two lines in which the
Seifert surface meets the strip. What is left is the Seifert surface outside of a tube, and an open
square. So the Euler characteristic is `-2 g`, and the genus is `g + 1`.

## Main results

* `InstantonKnot.IsCappedFibre.isConnected`: the capped surface is connected.
* `InstantonKnot.IsCappedFibre.isOfType`: its genus.
-/

open Set Function Topology AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {C : γ.Closure oY}
  {Z : Type} [TopologicalSpace Z] [T2Space Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {K : Knot.Link (𝓡 3) Z 1} {T : Knot.Tube K} {j : M → Z} {F : Set Z}
  {a : C(unitInterval, C.T)} {θ : Y → ℂ}

omit [T2Space Y] in
/-- The product piece meets the surface of the closure at the top and at the bottom. -/
theorem inclT_mem_surface_iff {t : Icc (-1 : ℝ) 1} {y : C.T} :
    C.inclT (t, y) ∈ C.surface ↔ (t : ℝ) = 1 ∨ (t : ℝ) = -1 := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra! ht
    have ht' : |(t : ℝ)| < 1 :=
      abs_lt.2 ⟨lt_of_le_of_ne t.2.1 ht.2.symm, lt_of_le_of_ne t.2.2 ht.1⟩
    rcases h with ⟨x, hx, he⟩ | ⟨p, hp, he⟩
    · obtain ⟨i, z, -, rfl⟩ := exists_edge_of_lt ht' he
      exact (abs_lt.1 ht').2.not_ge ((γ.mem_rPlus_iff i _).1 hx)
    · rw [eq_of_inclT_eq ht' he] at hp
      exact ht.1 hp
  · rintro (h | h)
    · exact .inr ⟨_, h, rfl⟩
    · exact C.top_eq_bottom.superset (.inr ⟨_, h, rfl⟩)

omit [T2Space Y] in
/-- An inner point of the sutured manifold is glued to no other point of it. -/
theorem eq_of_inclM_eq {x x' : M} (hx : x ∉ (𝓡∂ 3).boundary M) (h : C.inclM x' = C.inclM x) :
    x' = x := by
  have hb := γ.boundary_eq.superset
  by_cases h1 : x' ∈ γ.rPlus
  · exact C.injOn_inclM_plus (disjoint_left.1 γ.disjoint_rPlus_rMinus h1)
      (fun h => hx (hb (.inl (.inl (.inr h))))) h
  · exact C.injOn_inclM_minus h1 (fun h => hx (hb (.inl (.inl (.inl h))))) h

omit [T2Space Y] in
/-- An inner point of the sutured manifold is not glued to the product piece. -/
theorem inclT_ne_inclM {x : M} (hx : x ∉ (𝓡∂ 3).boundary M) (p : Icc (-1 : ℝ) 1 × C.T) :
    C.inclT p ≠ C.inclM x := fun h => by
  have hb := γ.boundary_eq.superset
  have h1 : ∃ i z, p.2 = C.edge i z ∧ x = γ.collar i (z, (p.1 : ℝ)) := by
    by_cases h1 : (p.1 : ℝ) = -1
    · exact C.meet_minus x (fun h => hx (hb (.inl (.inl (.inl h))))) p.1 (by rw [h1]; norm_num) p.2
        h.symm
    · exact C.meet_plus x (fun h => hx (hb (.inl (.inl (.inr h))))) p.1 h1 p.2 h.symm
  obtain ⟨i, z, -, rfl⟩ := h1
  exact hx (γ.collar_subset i ⟨_, rfl⟩)

/-- A capped Seifert surface is connected. -/
theorem IsCappedFibre.isConnected (h : IsCappedFibre C T j F a θ) {i : Fin γ.numAnnuli} {z : Circle}
    (h0 : a 0 = C.edge i z) : IsConnected {y | θ y = 1} := by
  obtain ⟨σ, -, -, hσF⟩ := h.exists_radius
  have h1 : IsConnected (j ⁻¹' F) := by
    have h2 := h.isSeifertSurface.isConnected_inter_exterior hσF
    rw [← h.range_incl, ← image_preimage_eq_inter_range] at h2
    exact ⟨h2.nonempty.of_image, h.isEmbedding_incl.isInducing.isPreconnected_image.1
      h2.isPreconnected⟩
  have h2 : IsConnected {p : Icc (-1 : ℝ) 1 × C.T | p.2 ∈ range a} := by
    have := Subtype.connectedSpace (isConnected_Icc (neg_le_self (zero_le_one (α := ℝ))))
    have := (isConnected_univ (α := Icc (-1 : ℝ) 1)).prod (isConnected_range a.continuous)
    rwa [univ_prod] at this
  have h3 : {y | θ y = 1} =
      C.inclM '' (j ⁻¹' F) ∪ C.inclT '' {p : Icc (-1 : ℝ) 1 × C.T | p.2 ∈ range a} := by
    ext y
    refine (h.eq_one_iff y).trans ⟨?_, ?_⟩
    · rintro ⟨x | p, hx, rfl⟩
      exacts [.inl ⟨x, hx, rfl⟩, .inr ⟨p, hx, rfl⟩]
    · rintro (⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩)
      exacts [⟨.inl x, hx, rfl⟩, ⟨.inr p, hp, rfl⟩]
  rw [h3]
  refine IsConnected.union ⟨C.inclM (γ.collar i (z, 0)), ⟨_, ?_, rfl⟩, ?_⟩
    (h1.image _ C.inclM.continuous.continuousOn) (h2.image _ C.inclT.continuous.continuousOn)
  · exact h.collar_mem (by simp) ⟨0, h0⟩
  · exact ⟨(⟨0, by norm_num⟩, a 0), ⟨0, rfl⟩, by rw [h0, C.glue]⟩

/-- **The genus of a capped Seifert surface** is one more than the genus of the surface. -/
theorem IsCappedFibre.isOfType (h : IsCappedFibre C T j F a θ) (hγ : γ.tori = ∅) {g : ℕ}
    (hg : Surface.IsOfType F g 1 0) {i k : Fin γ.numAnnuli} (hik : i ≠ k) {z w : Circle}
    (h0 : a 0 = C.edge i z) (h1 : a 1 = C.edge k w) :
    Surface.IsOfType {y | θ y = 1} (g + 1) 0 0 := by
  have := C.isOfType.compactSpace
  have : CompactSpace Y := by
    refine isCompact_univ_iff.1 (C.cover ▸ ?_)
    exact (isCompact_range C.inclM.continuous).union (isCompact_range C.inclT.continuous)
  obtain ⟨n, hn⟩ := exists_isOfType_fibre oY h.isCircleMap
    (fun y hy => mfderiv_ne_zero_of_angularForm_ne_zero (h.regular y hy)) (h.isConnected h0)
  obtain ⟨⟨N, hN⟩, hχ⟩ := hn.eulerCharacteristic_eq_of_compact
  set X : Set Y := {y | θ y = 1}
  have hP := hn.isPlanarAt_of_closed
  choose e he using id hP
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X :=
    { atlas := range e, chartAt := e, mem_chart_source := he, chart_mem_atlas := mem_range_self }
  obtain ⟨σ, hσ, hσp, hσF⟩ := h.exists_radius
  -- the curve on the surface of the closure
  obtain ⟨f, u, hh, -⟩ := exists_isHeight_eq hγ
  obtain ⟨-, κ, -, -, -, -, hκi, hκr, -⟩ :=
    h.exists_trace hγ hh hik h0 h1 (c := ⟨1, by norm_num⟩) (.inl rfl)
  let c (z : Circle) : X := ⟨κ z, (hκr.subset ⟨z, rfl⟩).1⟩
  have hc : range c = {x | x.1 ∈ C.surface} := by
    refine Subset.antisymm (range_subset_iff.2 fun z => (hκr.subset ⟨z, rfl⟩).2) fun x hx => ?_
    obtain ⟨z, hz⟩ := hκr.superset ⟨x.2, hx⟩
    exact ⟨z, Subtype.ext hz⟩
  have hK := Surface.lowersEuler_circle hN (c := c) (κ.continuous.subtype_mk _) fun z w h =>
    hκi (congrArg Subtype.val h)
  -- the lines over the ends of the arc
  let r : ℝ → Icc (-1 : ℝ) 1 := projIcc (-1) 1 (by norm_num)
  have hr : ∀ t ∈ Icc (-1 : ℝ) 1, (r t : ℝ) = t := fun t ht =>
    congrArg Subtype.val (projIcc_of_mem _ ht)
  let l (s : unitInterval) (t : ℝ) : X :=
    ⟨C.inclT (r t, a s), (h.eq_one_iff _).2 ⟨.inr (r t, a s), ⟨s, rfl⟩, rfl⟩⟩
  have hl (s : unitInterval) : Continuous (l s) :=
    (C.inclT.continuous.comp (by fun_prop)).subtype_mk _
  have hi (s : unitInterval) : InjOn (l s) (Ioc (-1) 1) := fun t ht t' ht' h => by
    have h2 := C.injOn_inclT_plus (by simpa [hr t (Ioc_subset_Icc_self ht)] using ht.1.ne')
      (by simpa [hr t' (Ioc_subset_Icc_self ht')] using ht'.1.ne') (congrArg Subtype.val h)
    rw [← hr t (Ioc_subset_Icc_self ht), ← hr t' (Ioc_subset_Icc_self ht'), (Prod.mk.inj h2).1]
  have hi' (s : unitInterval) : InjOn (l s) (Ico (-1) 1) := fun t ht t' ht' h => by
    have h2 := C.injOn_inclT_minus (by simpa [hr t (Ico_subset_Icc_self ht)] using ht.2.ne)
      (by simpa [hr t' (Ico_subset_Icc_self ht')] using ht'.2.ne) (congrArg Subtype.val h)
    rw [← hr t (Ico_subset_Icc_self ht), ← hr t' (Ico_subset_Icc_self ht'), (Prod.mk.inj h2).1]
  have hlc (s : unitInterval) : ∀ t ∈ Icc (-1 : ℝ) 1, l s t ∈ range c ↔ t = 1 ∨ t = -1 :=
    fun t ht => by
      rw [hc, mem_ofPred_eq, inclT_mem_surface_iff, hr t ht]
  have hll {s s' : unitInterval} {t t' : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
      (h : l s' t' = l s t) : s' = s ∧ r t' = r t := by
    have h2 := eq_of_inclT_eq (by rw [hr t (Ioo_subset_Icc_self ht)]; exact abs_lt.2 ht)
      (congrArg Subtype.val h)
    exact ⟨‹IsCappedFibre C T j F a θ›.isEmbedding_arc.injective (Prod.mk.inj h2).2,
      (Prod.mk.inj h2).1⟩
  have hK1 := hK.union_line hN (hl 0).continuousOn (hi 0) (hi' 0) (hlc 0)
  have hK2 := hK1.union_line hN (hl 1).continuousOn (hi 1) (hi' 1) fun t ht => by
    rw [mem_union, hlc 1 t ht, or_iff_left_iff_imp]
    rintro ⟨t', ht', h⟩
    by_contra! ht1
    exact zero_ne_one (hll ⟨lt_of_le_of_ne ht.1 ht1.2.symm, lt_of_le_of_ne ht.2 ht1.1⟩ h).1
  set L : Set X := range c ∪ l 0 '' Icc (-1) 1 ∪ l 1 '' Icc (-1) 1
  obtain ⟨N', hW⟩ := hK2.exists_isHomologyFinite
  have hX : ∀ x : ↥Lᶜ, Surface.IsPlanarAt x := fun x =>
    (Surface.isPlanarAt_subtype_iff hK2.isClosed.isOpen_compl).1 (hP x)
  -- the part outside of the tube
  have hb (x : M) : x ∈ (𝓡∂ 3).boundary M ↔ j x ∈ T.closedTube := by
    refine (isBoundaryPoint_iff_mem_frontier h.isEmbedding_incl h.contMDiff_incl
      h.bijective_mfderiv x).trans ?_
    rw [frontier, Set.mem_sdiff, h.range_incl, T.interior_exterior, mem_compl_iff, not_not,
      and_iff_right (subset_closure (h.range_incl ▸ mem_range_self x))]
  have hm (y : ↥(F \ T.closedTube)) : ∃ x, j x = y := by
    rw [← mem_range, h.range_incl]
    exact interior_subset (T.interior_exterior ▸ y.2.2)
  choose m hm using hm
  have hmb (y : ↥(F \ T.closedTube)) : m y ∉ (𝓡∂ 3).boundary M := by
    rw [hb, hm]
    exact y.2.2
  have hs (x : M) (hx : x ∉ (𝓡∂ 3).boundary M) : C.inclM x ∉ C.surface := by
    rintro (⟨x', hx', he⟩ | ⟨p, -, he⟩)
    · obtain rfl := eq_of_inclM_eq hx he
      exact hx (γ.boundary_eq.superset (.inl (.inl (.inl hx'))))
    · exact inclT_ne_inclM hx p he
  have hLm (x : M) (hx : x ∉ (𝓡∂ 3).boundary M) (hx' : θ (C.inclM x) = 1) :
      (⟨C.inclM x, hx'⟩ : X) ∉ L := by
    rintro ((h' | ⟨t, -, h'⟩) | ⟨t, -, h'⟩)
    · exact hs x hx (hc.subset h')
    all_goals exact inclT_ne_inclM hx _ (congrArg Subtype.val h')
  have hF (x : M) (hx : j x ∈ F) : θ (C.inclM x) = 1 := (h.eq_one_iff _).2 ⟨.inl x, hx, rfl⟩
  let φ (y : ↥(F \ T.closedTube)) : ↥Lᶜ :=
    ⟨⟨C.inclM (m y), hF _ (hm y ▸ y.2.1)⟩, hLm _ (hmb y) _⟩
  have hφ : IsOpenEmbedding φ := by
    have h2 : Continuous φ := by
      refine Continuous.subtype_mk (Continuous.subtype_mk (C.inclM.continuous.comp ?_) _) _
      refine h.isEmbedding_incl.continuous_iff.2 ?_
      rw [show j ∘ m = Subtype.val from funext hm]
      exact continuous_subtype_val
    have h3 : Injective φ := fun y y' h' => Subtype.ext <| by
      rw [← hm, ← hm]
      exact congrArg j (eq_of_inclM_eq (hmb y') (congrArg (fun x => x.1.1) h'))
    have h4 : IsOpenEmbedding (inclusion (sdiff_subset : F \ T.closedTube ⊆ F)) := by
      refine ⟨.inclusion _, ?_⟩
      convert T.isClosed_closedTube.isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ F)))
      ext x
      simp
    refine .of_continuous_injective_isOpenMap h2 h3 <| Brouwer.isOpenMap_of_continuous_of_injective
      (E := EuclideanSpace ℝ (Fin 2)) rfl continuous_id injective_id (fun y => ?_) hX h2 h3
    refine (Surface.isPlanarAt_iff_of_isOpenEmbedding h4).1
      ((h.isSeifertSurface.isPlanarAt_iff _).2 fun h' => y.2.2 (T.carrier_subset_closedTube h'))
  -- the strip
  have hLt (s : unitInterval) (hs : s ≠ 0 ∧ s ≠ 1) (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      l s t ∉ L := by
    rintro ((h' | ⟨t', -, h'⟩) | ⟨t', -, h'⟩)
    · rcases (hlc s t (Ioo_subset_Icc_self ht)).1 h' with rfl | rfl
      exacts [ht.2.false, ht.1.false]
    · exact hs.1 (hll ht h').1.symm
    · exact hs.2 (hll ht h').1.symm
  let ψ (p : ↥(Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) : ↥Lᶜ :=
    ⟨l ⟨p.1.2, Ioo_subset_Icc_self p.2.2⟩ p.1.1, hLt _
      ⟨fun h => p.2.2.1.ne' (congrArg Subtype.val h), fun h => p.2.2.2.ne (congrArg Subtype.val h)⟩
      _ p.2.1⟩
  have hψ : IsOpenEmbedding ψ := by
    have h2 : Continuous ψ := by
      refine Continuous.subtype_mk (Continuous.subtype_mk (C.inclT.continuous.comp ?_) _) _
      fun_prop
    have h3 : Injective ψ := fun p p' h' => by
      obtain ⟨h4, h5⟩ := hll p'.2.1 (congrArg Subtype.val h')
      refine Subtype.ext (Prod.ext ?_ (congrArg Subtype.val h4))
      rw [← hr _ (Ioo_subset_Icc_self p.2.1), ← hr _ (Ioo_subset_Icc_self p'.2.1), h5]
    refine .of_continuous_injective_isOpenMap h2 h3 <| Brouwer.isOpenMap_of_continuous_of_injective
      (E := ℝ × ℝ) (F := EuclideanSpace ℝ (Fin 2)) (by simp) continuous_id injective_id
      (fun p => ?_) hX h2 h3
    have := Nonempty.intro p
    exact ⟨(isOpen_Ioo.prod isOpen_Ioo).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _,
      trivial⟩
  have hφψ : IsCompl (range φ) (range ψ) := by
    refine ⟨disjoint_left.2 ?_, codisjoint_iff_le_sup.2 ?_⟩
    · rintro _ ⟨y, rfl⟩ ⟨p, hp⟩
      exact inclT_ne_inclM (hmb y) _ (congrArg (fun x => x.1.1) hp)
    · rintro ⟨⟨y, hy⟩, hyL⟩ -
      have hyS : y ∉ C.surface := fun h' => hyL (.inl (.inl (hc.superset h')))
      have hyl (t : Icc (-1 : ℝ) 1) (s : unitInterval) (hs : s = 0 ∨ s = 1) :
          y ≠ C.inclT (t, a s) := by
        rintro rfl
        have h2 : (⟨_, hy⟩ : X) = l s t := Subtype.ext (by simp only [l, r, projIcc_val])
        rcases hs with rfl | rfl
        exacts [hyL (.inl (.inr ⟨t, t.2, h2.symm⟩)), hyL (.inr ⟨t, t.2, h2.symm⟩)]
      obtain ⟨x | ⟨t, _⟩, hx, rfl⟩ := (h.eq_one_iff y).1 hy
      · by_cases hxb : x ∈ (𝓡∂ 3).boundary M
        · exfalso
          rw [γ.boundary_eq, hγ, union_empty] at hxb
          rcases hxb with (hxb | hxb) | hxb
          · exact hyS (.inl ⟨x, hxb, rfl⟩)
          · exact hyS (C.top_eq_bottom.superset (.inl ⟨x, hxb, rfl⟩))
          · obtain ⟨i', ⟨z', t⟩, ht, rfl⟩ := mem_iUnion.1 hxb
            obtain ⟨s, hs⟩ := h.edge_mem_range (abs_lt.2 ht) hx
            exact hyl ⟨t, Ioo_subset_Icc_self ht⟩ s (h.eq_zero_or_one_of_edge hs)
              (by rw [hs, C.glue]; rfl)
        · refine .inl ⟨⟨j x, hx, fun h' => hxb ((hb x).2 h')⟩, Subtype.ext (Subtype.ext ?_)⟩
          exact congrArg C.inclM (h.isEmbedding_incl.injective (hm _))
      · obtain ⟨s, rfl⟩ := hx
        have ht : (t : ℝ) ≠ 1 ∧ (t : ℝ) ≠ -1 := by
          rw [← not_or, ← inclT_mem_surface_iff (C := C) (y := a s)]
          exact hyS
        have hs : s ≠ 0 ∧ s ≠ 1 := by
          rw [← not_or]
          exact fun hs => hyl t s hs rfl
        refine .inr ⟨⟨(t, s), ⟨lt_of_le_of_ne t.2.1 ht.2.symm, lt_of_le_of_ne t.2.2 ht.1⟩,
          lt_of_le_of_ne s.2.1 fun h' => hs.1 (Subtype.ext h'.symm),
          lt_of_le_of_ne s.2.2 fun h' => hs.2 (Subtype.ext h')⟩, Subtype.ext (Subtype.ext ?_)⟩
        simp only [ψ, l, r, projIcc_val]
        rfl
  have : ContractibleSpace ↥(Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    ((convex_Ioo _ _).prod (convex_Ioo _ _)).contractibleSpace ⟨(0, 1 / 2), by norm_num⟩
  obtain ⟨-, h2⟩ := h.isSeifertSurface.eulerCharacteristic_diff_closedTube hg hσ hσp hσF
  obtain ⟨f1, h4⟩ := FloerAnalysis.MorseCount.euler_contractible
    ↥(Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
  have h3 := Surface.eulerCharacteristic_of_isCompl hW f1 hφ hψ hφψ
  rw [h2, hK2.eq, hχ, h4] at h3
  convert hn
  push_cast at h3
  omega

end FurtherProofs.InstantonKnot
