/-
Surgery along 2-spheres in a closed 3-manifold, from maps that miss finitely many points.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Published3.Manifold3.SphereReduction
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# Surgery maps that miss finitely many points

Let `M` and `N` be compact Hausdorff spaces, and let the complement of finitely many disjoint
2-spheres with collars in `M` be embedded in `N` as an open subset that misses only finitely many
points, at which `N` is a 3-manifold.  Then each side of each sphere tends to one of these points
and is a punctured ball around it.  So `N` is the result of surgery along the spheres.

## Main results

* `Published3.isSphereSurgeryMap_of_finite`.
-/

open Filter Metric Set Topology

namespace Published3

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {U : Set M} {f : M → N}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M}

/-- The 2-sphere is connected. -/
private theorem connectedSpace_sphere : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  isConnected_iff_connectedSpace.1 (isConnected_sphere (by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    simp) 0 zero_le_one)

/-- One side of a sphere tends to one of the missing points. -/
theorem exists_tendsto_end [T2Space M] [T2Space N] [CompactSpace N]
    (hf : IsOpenEmbedding (U.domRestrict f)) (hF : (f '' U)ᶜ.Finite) (hg : Continuous g)
    (h0 : ∀ x, g (x, 0) ∉ U) (hpos : ∀ x t, 0 < t → g (x, t) ∈ U) :
    ∃ p ∈ (f '' U)ᶜ, Tendsto (f ∘ g) (comap Prod.snd (𝓝[>] 0)) (𝓝 p) := by
  set L : Filter (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) := comap Prod.snd (𝓝[>] (0 : ℝ))
  have hlt : {q | 0 < q.2} ∈ L := preimage_mem_comap self_mem_nhdsWithin
  have key : ∀ w : Ultrafilter (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ), (w : Filter _) ≤ L →
      ∃ y ∈ (f '' U)ᶜ, Tendsto (f ∘ g) w (𝓝 y) := by
    intro w hw
    obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds (w.map (f ∘ g)) (by simp)
    refine ⟨y, ?_, hy⟩
    rintro ⟨m, hm, rfl⟩
    have hgm : Tendsto g w (𝓝 m) := fun s hs => by
      have hs' : (Subtype.val ⁻¹' s : Set U) ∈ 𝓝 ⟨m, hm⟩ := continuousAt_subtype_val hs
      rw [hf.isInducing.nhds_eq_comap] at hs'
      obtain ⟨t, ht, hts⟩ := hs'
      rw [mem_map]
      filter_upwards [hw hlt, mem_map.1 (hy ht)] with q hq hqt
      exact hts (show (⟨g q, hpos q.1 q.2 hq⟩ : U) ∈ U.domRestrict f ⁻¹' t from hqt)
    obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds (w.map Prod.fst) (by simp)
    have hw0 : Tendsto id (w : Filter _) (𝓝 (x, (0 : ℝ))) := Tendsto.prodMk_nhds hx
      ((tendsto_comap.mono_left hw).mono_right nhdsWithin_le_nhds)
    have := tendsto_nhds_unique ((hg.tendsto (x, 0)).comp hw0) hgm
    exact h0 x (this ▸ hm)
  obtain ⟨V, hV, hd⟩ := hF.t2_separation
  have hVL : (f ∘ g) ⁻¹' (⋃ y ∈ (f '' U)ᶜ, V y) ∈ L := mem_iff_ultrafilter.2 fun w hw => by
    obtain ⟨y, hy, hwy⟩ := key w hw
    exact mem_of_superset (hwy ((hV y).2.mem_nhds (hV y).1))
      (preimage_mono (subset_biUnion_of_mem hy))
  obtain ⟨t, ht, htV⟩ := hVL
  obtain ⟨ε, hε, hεt⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ht
  have := connectedSpace_sphere
  have hA : IsPreconnected ((f ∘ g) '' (univ ×ˢ Ioo 0 ε)) :=
    (isPreconnected_univ.prod isPreconnected_Ioo).image _
      ((continuousOn_iff_continuous_domRestrict.2 hf.continuous).comp hg.continuousOn
        fun q hq => hpos q.1 q.2 hq.2.1)
  have hAV : (f ∘ g) '' (univ ×ˢ Ioo 0 ε) ⊆ ⋃ y ∈ (f '' U)ᶜ, V y :=
    image_subset_iff.2 fun q hq => htV (hεt hq.2)
  obtain ⟨x₀⟩ := this.toNonempty
  have hx₀ : (x₀, ε / 2) ∈ univ ×ˢ Ioo 0 ε := ⟨trivial, half_pos hε, half_lt_self hε⟩
  obtain ⟨y, hy, hyV⟩ := mem_iUnion₂.1 (hAV ⟨_, hx₀, rfl⟩)
  have hdis : Disjoint (V y) (⋃ z ∈ (f '' U)ᶜ \ {y}, V z) :=
    disjoint_iUnion₂_right.2 fun z hz => hd hy hz.1 (Ne.symm hz.2)
  have hAy : (f ∘ g) '' (univ ×ˢ Ioo 0 ε) ⊆ V y :=
    hA.subset_left_of_subset_union (hV y).2 (isOpen_biUnion fun z _ => (hV z).2) hdis
      (hAV.trans (iUnion₂_subset fun z hz => by
        by_cases hzy : z = y
        · exact hzy ▸ subset_union_left
        · exact subset_union_of_subset_right
            (subset_biUnion_of_mem (u := V) (show z ∈ _ \ _ from ⟨hz, hzy⟩)) _))
      ⟨_, ⟨_, hx₀, rfl⟩, hyV⟩
  refine ⟨y, hy, (tendsto_iff_ultrafilter _ _ _).2 fun w hw => ?_⟩
  obtain ⟨z, hz, hwz⟩ := key w hw
  obtain rfl : z = y := by
    by_contra hzy
    have hAw := hw (preimage_mem_comap (m := Prod.snd) (Ioo_mem_nhdsGT hε))
    obtain ⟨q, hq, hqz⟩ := w.nonempty_of_mem (inter_mem hAw (hwz ((hV z).2.mem_nhds (hV z).1)))
    exact Set.disjoint_left.1 (hd hz hy hzy) hqz (hAy ⟨q, ⟨trivial, hq⟩, rfl⟩)
  exact hwz

/-- One side of a sphere is a punctured ball around the point to which it tends. -/
theorem exists_ball_of_tendsto (hU : IsOpen U) (hf : IsOpenEmbedding (U.domRestrict f))
    (hg : IsOpenEmbedding g) (hpos : ∀ x t, 0 < t → g (x, t) ∈ U) {p : N} (hp : p ∈ (f '' U)ᶜ)
    (hgp : Tendsto (f ∘ g) (comap Prod.snd (𝓝[>] 0)) (𝓝 p))
    {φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))} (hφ : p ∈ φ.source) :
    ∃ b : EuclideanSpace ℝ (Fin 3) → N, IsOpenEmbedding b ∧ b 0 = p ∧
      ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ), 0 < t →
        b (t • x) = f (g (x, t)) := by
  classical
  let P := homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))
  let b : EuclideanSpace ℝ (Fin 3) → N := fun v =>
    if hv : v = 0 then p else f (g ((P ⟨v, hv⟩).1, (P ⟨v, hv⟩).2))
  have hb0 : b 0 = p := dif_pos rfl
  have hb : ∀ v : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))), b v = f (g ((P v).1, (P v).2)) :=
    fun v => dif_neg v.2
  let G : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) → U := fun v =>
    ⟨g ((P v).1, (P v).2), hpos _ _ (P v).2.2⟩
  have hG : IsOpenEmbedding G := .of_comp _ hU.isOpenEmbedding_subtypeVal
    (hg.comp ((IsOpenEmbedding.id.prodMap isOpen_Ioi.isOpenEmbedding_subtypeVal).comp
      P.isOpenEmbedding))
  have hbG : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))).domRestrict b = U.domRestrict f ∘ G :=
    funext hb
  have hbo : IsOpenEmbedding (({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))).domRestrict b) :=
    hbG ▸ hf.comp hG
  have hbt : ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ), 0 < t →
      b (t • x) = f (g (x, t)) := fun x t ht => by
    have h0 : t • (x : EuclideanSpace ℝ (Fin 3)) ∈ ({0}ᶜ : Set _) :=
      smul_ne_zero ht.ne' (ne_zero_of_mem_unit_sphere x)
    have e : P ⟨_, h0⟩ = (x, ⟨t, ht⟩) := P.symm.injective (by
      rw [P.symm_apply_apply]
      exact Subtype.ext (by simp [P]))
    have h := hb ⟨_, h0⟩
    rwa [e] at h
  have hcont : Continuous b := by
    refine continuous_iff_continuousAt.2 fun v => ?_
    by_cases hv : v = 0
    · subst hv
      refine continuousAt_iff_punctured_nhds.2 fun s hs => ?_
      rw [hb0] at hs
      obtain ⟨t, ht, hts⟩ := hgp hs
      obtain ⟨ε, hε, hεt⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ht
      rw [mem_map]
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hε)]
        with v hv hvε
      have h2 : ((P ⟨v, hv⟩).2 : ℝ) = ‖v‖ := by simp [P]
      rw [mem_preimage, hb ⟨v, hv⟩]
      exact hts (hεt (by rw [h2]; exact ⟨norm_pos_iff.2 hv, mem_ball_zero_iff.1 hvε⟩))
    · exact (continuousOn_iff_continuous_domRestrict.2 hbo.continuous).continuousAt
        (isOpen_compl_singleton.mem_nhds hv)
  have hinj : Function.Injective b := by
    have hne : ∀ v ≠ 0, b v ≠ p := fun v hv h => hp ⟨_, (G ⟨v, hv⟩).2, (hb ⟨v, hv⟩).symm.trans h⟩
    intro v w h
    by_cases hv : v = 0 <;> by_cases hw : w = 0
    · rw [hv, hw]
    · exact (hne w hw (by rw [← h, hv, hb0])).elim
    · exact (hne v hv (by rw [h, hw, hb0])).elim
    · exact congrArg Subtype.val (@hbo.injective ⟨v, hv⟩ ⟨w, hw⟩ h)
  refine ⟨b, .of_continuous_injective_isOpenMap hcont hinj (.of_nhds_le fun v => ?_), hb0, hbt⟩
  by_cases hv : v = 0
  · subst hv
    refine le_map fun s hs => ?_
    have hW : IsOpen (interior s ∩ b ⁻¹' φ.source) :=
      isOpen_interior.inter (φ.open_source.preimage hcont)
    have hO := Brouwer.isOpen_image_of_injOn hW (f := φ ∘ b)
      (φ.continuousOn.comp hcont.continuousOn fun v hv => hv.2)
      fun v hv w hw h => hinj (φ.injOn hv.2 hw.2 h)
    rw [← hb0] at hφ
    refine mem_of_superset ((φ.isOpen_inter_preimage hO).mem_nhds
      ⟨hφ, 0, ⟨mem_interior_iff_mem_nhds.2 hs, hφ⟩, rfl⟩) ?_
    rintro y ⟨hy, v, hv, hvy⟩
    exact ⟨v, interior_subset hv.1, φ.injOn hv.2 hy hvy⟩
  · have h := hbo.map_nhds_eq ⟨v, hv⟩
    rw [← (isOpen_compl_singleton.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨v, hv⟩ :
      map Subtype.val (𝓝 (⟨v, hv⟩ : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))))) = 𝓝 v), map_map]
    exact h.ge

/-- **Surgery maps between closed 3-manifolds.**  Let `M` and `N` be compact, and let `f : M → N` be
an open embedding off finitely many disjoint 2-spheres with collars, which misses only finitely many
points, all with charts in `ℝ³`.  Then `f` is the map of surgery along the spheres. -/
theorem isSphereSurgeryMap_of_finite {ι : Type*} [Finite ι] [T2Space M] [CompactSpace M] [T2Space N]
    [CompactSpace N] {c : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M}
    (hc : ∀ i, IsOpenEmbedding (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hf : IsOpenEmbedding ((cutSpheres c)ᶜ.domRestrict f)) (hF : (f '' (cutSpheres c)ᶜ)ᶜ.Finite)
    (hN : ∀ y ∈ (f '' (cutSpheres c)ᶜ)ᶜ,
      ∃ φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)), y ∈ φ.source) :
    IsSphereSurgeryMap c f := by
  have hU : IsOpen (cutSpheres c)ᶜ := (isClosed_iUnion_of_finite fun j =>
    (isCompact_range ((hc j).continuous.comp (.prodMk_left 0))).isClosed).isOpen_compl
  have hmem : ∀ i q, c i q ∈ cutSpheres c ↔ q.2 = 0 := by
    intro i q
    refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, q.1, congrArg (c i) (Prod.ext rfl h.symm)⟩⟩
    obtain ⟨j, x, hx⟩ := mem_iUnion.1 h
    obtain rfl : j = i := by
      by_contra hij
      exact Set.disjoint_left.1 (hd hij) ⟨_, hx⟩ ⟨q, rfl⟩
    exact (congrArg Prod.snd ((hc j).injective hx)).symm
  let σ : Bool → ℝ ≃ₜ ℝ := fun e => cond e (.refl ℝ) (.neg ℝ)
  have hσ0 : ∀ e t, σ e t = 0 ↔ t = 0 := fun e t => by cases e <;> simp [σ]
  have hσσ : ∀ e t, σ e (σ e t) = t := fun e t => by cases e <;> simp [σ]
  have key : ∀ k : ι × Bool, ∃ b : EuclideanSpace ℝ (Fin 3) → N, IsOpenEmbedding b ∧
      b 0 ∈ (f '' (cutSpheres c)ᶜ)ᶜ ∧
      Tendsto (f ∘ c k.1 ∘ Prod.map id (σ k.2)) (comap Prod.snd (𝓝[>] 0)) (𝓝 (b 0)) ∧
      ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ), 0 < t →
        b (t • x) = f (c k.1 (x, σ k.2 t)) := fun k => by
    have hg : IsOpenEmbedding (c k.1 ∘ Prod.map id (σ k.2)) :=
      (hc k.1).comp (IsOpenEmbedding.id.prodMap (σ k.2).isOpenEmbedding)
    have hpos : ∀ x t, 0 < t → (c k.1 ∘ Prod.map id (σ k.2)) (x, t) ∈ (cutSpheres c)ᶜ :=
      fun x t ht h => ht.ne' ((hσ0 _ _).1 ((hmem _ _).1 h))
    obtain ⟨p, hp, hgp⟩ := exists_tendsto_end hf hF hg.continuous
      (fun x h => h ((hmem _ _).2 ((hσ0 _ _).2 rfl))) hpos
    obtain ⟨φ, hφ⟩ := hN p hp
    obtain ⟨b, hb, rfl, hbt⟩ := exists_ball_of_tendsto hU hf hg hpos hp hgp hφ
    exact ⟨b, hb, hp, hgp, hbt⟩
  choose b hb hb0 hbt hbf using key
  refine ⟨inferInstance, hc, hd, hf, b, hb,
    fun i x t ht => ⟨hbf (i, true) x t ht, hbf (i, false) x t ht⟩,
    Subset.antisymm (fun y hy => ?_) (range_subset_iff.2 hb0)⟩
  -- the point `y` is a limit of points that come from `M`
  obtain ⟨φ, hφ⟩ := hN y hy
  have hne : (𝓝[≠] y).NeBot := ⟨fun h => not_isOpen_singleton (φ y) (image_singleton (f := φ) ▸
    φ.isOpen_image_of_subset_source ((isOpen_singleton_iff_punctured_nhds y).2 h)
      (singleton_subset_iff.2 hφ))⟩
  have hcl : y ∈ closure (f '' (cutSpheres c)ᶜ) := by
    refine mem_closure_iff_nhdsWithin_neBot.2 (hne.mono (nhdsWithin_le_iff.2 ?_))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((hF.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h : y ∈ _ \ {y} => h.2 rfl)]
      with z hz hz'
    exact not_not.1 fun h => hz' ⟨h, hz⟩
  obtain ⟨u, hu, huy⟩ := mem_closure_iff_ultrafilter.1 hcl
  let v := Ultrafilter.ofComapInfPrincipal hu
  have hvf : Tendsto f v (𝓝 y) := by
    rw [Tendsto, ← Ultrafilter.coe_map, Ultrafilter.ofComapInfPrincipal_eq_of_map hu]
    exact huy
  -- these points come near one of the spheres
  obtain ⟨m, -, hm⟩ := isCompact_univ.ultrafilter_le_nhds v (by simp)
  have hmS : m ∈ cutSpheres c := by
    by_contra hmU
    exact hy ⟨m, hmU, tendsto_nhds_unique (((continuousOn_iff_continuous_domRestrict.2
      hf.continuous).continuousAt (hU.mem_nhds hmU)).mono_left hm) hvf⟩
  obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hmS
  have hr : range (c i) ∈ v := hm ((hc i).isOpen_range.mem_nhds ⟨_, rfl⟩)
  let w := v.comap (hc i).injective hr
  have hw : comap (c i) v ≤ 𝓝 (x, 0) :=
    (comap_mono hm).trans_eq ((hc i).isInducing.nhds_eq_comap _).symm
  have hw0 : {q | 0 < q.2} ∪ {q | q.2 < 0} ∈ w :=
    mem_of_superset (preimage_mem_comap (Ultrafilter.ofComapInfPrincipal_mem hu)) fun q hq =>
      (lt_or_gt_of_ne (mt (hmem i q).2 hq)).symm
  -- from one side
  obtain ⟨e, he⟩ : ∃ e, {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ | 0 < σ e q.2} ∈ w :=
    (Ultrafilter.union_mem_iff.1 hw0).elim (fun h => ⟨true, h⟩)
      fun h => ⟨false, by simpa [σ] using h⟩
  refine ⟨(i, e), tendsto_nhds_unique ?_ hvf⟩
  have h1 : Tendsto (Prod.map id (σ e)) (comap (c i) v) (comap Prod.snd (𝓝[>] 0)) := by
    refine tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨?_, he⟩)
    have h := ((σ e).continuous.comp continuous_snd).tendsto (x, (0 : ℝ))
    rw [Function.comp_apply, (hσ0 e 0).2 rfl] at h
    exact h.mono_left hw
  have h2 : (f ∘ c i ∘ Prod.map id (σ e)) ∘ Prod.map id (σ e) = f ∘ c i :=
    funext fun q => congrArg (fun t => f (c i (q.1, t))) (hσσ e q.2)
  have h3 := (hbt (i, e)).comp h1
  rw [h2] at h3
  rw [← map_comap_of_mem hr]
  exact tendsto_map'_iff.2 h3

end Published3
