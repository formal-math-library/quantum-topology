/-
The components of a surface in a closed 3-manifold.
-/
import Canon.InstantonFloer.Admissible.FibreSurface
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Duals
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.DualCollar

/-!
# The components of a surface in a closed 3-manifold

A closed oriented surface in a closed 3-manifold is given by a map to the circle.  Each component is
given by such a map as well, and the map of the surface is homotopic to the product of these.

## Main results

* `InstantonFloer.Admissible.FibreSurface.exists_components`: the components.
* `InstantonFloer.Admissible.FibreSurface.sameClassOn_prod`: the map of a disjoint union.
-/

open scoped Manifold ContDiff
open Set Filter Topology TopologicalSpace FurtherProofs.InstantonKnot FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Products of homotopic maps to the circle are homotopic. -/
theorem SameClassOn.prod {Y ι : Type*} [TopologicalSpace Y] {s : Set Y} (F : Finset ι)
    {θ η : ι → Y → ℂ} (h : ∀ i, SameClassOn s (θ i) (η i)) :
    SameClassOn s (fun y => ∏ i ∈ F, θ i y) fun y => ∏ i ∈ F, η i y := by
  choose f hf h using h
  refine ⟨fun y => ∑ i ∈ F, f i y, continuousOn_finsetSum _ fun i _ => hf i, fun y hy => ?_⟩
  simp only [Finset.prod_congr rfl fun i _ => h i y hy, Finset.prod_mul_distrib,
    Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

end FurtherProofs.InstantonKnot

namespace InstantonFloer.Admissible.FibreSurface

section Parts

variable {S Y : Type} [TopologicalSpace S] {u : S × ℝ → Y}

/-- The collar of an open part of a surface. -/
private def part (u : S × ℝ → Y) (K : Opens S) (p : K × ℝ) : Y :=
  u (p.1, p.2)

variable [TopologicalSpace Y]

private theorem isOpenEmbedding_part (hu : IsOpenEmbedding u) (K : Opens S) :
    IsOpenEmbedding (part u K) :=
  hu.comp (K.isOpen.isOpenEmbedding_subtypeVal.prodMap .id)

/-- A map to the circle whose fibre is a part of a surface is dual to the collar of the part if it
is above the axis on the same side as a map that is dual to the surface. -/
private theorem isDual_part (hu : IsOpenEmbedding u) {θ η : Y → ℂ} (h : IsDual θ u)
    (hη : Continuous η) (h1 : ∀ y, ‖η y‖ = 1) {K : Opens S}
    (h0 : ∀ y, η y = 1 ↔ ∃ p ∈ K, u (p, 0) = y)
    (hs : ∀ y, η y = 1 → ∀ᶠ x in 𝓝 y, 0 < (η x).im ↔ 0 < (θ x).im) : IsDual η (part u K) := by
  have ht (p) : Tendsto (fun t => u (p, t)) (𝓝 0) (𝓝 (u (p, 0))) :=
    (hu.continuous.comp (.prodMk_right p)).tendsto 0
  have h2 (p : K) : η (u (p, 0)) = 1 := (h0 _).2 ⟨p, p.2, rfl⟩
  refine ⟨hη, h1, fun y => (h0 y).trans
    ⟨fun ⟨p, hp, h3⟩ => ⟨⟨p, hp⟩, h3⟩, fun ⟨p, h3⟩ => ⟨p, p.2, h3⟩⟩, fun p => ?_, fun p => ?_⟩
  · filter_upwards [h.im_pos p, nhdsWithin_le_nhds ((ht p).eventually (hs _ (h2 p)))] with t ht hst
    exact hst.2 ht
  · have hre : ∀ᶠ x in 𝓝 (u (p, 0)), 0 < (η x).re :=
      continuousAt_const.eventually_lt (Complex.continuous_re.comp hη).continuousAt (by simp [h2])
    filter_upwards [h.im_neg p, nhdsWithin_le_nhds ((ht p).eventually (hs _ (h2 p))),
      nhdsWithin_le_nhds ((ht p).eventually hre), self_mem_nhdsWithin] with t ht hst hre ht0
    refine lt_of_le_of_ne (not_lt.1 fun h' => (hst.1 h').not_gt ht) fun him => ?_
    have h3 := Complex.sq_norm_sub_sq_im (η (u (p, t)))
    change (η (u (p, t))).im = 0 at him
    rw [h1, him] at h3
    obtain ⟨q, -, hq⟩ := (h0 (u (p, t))).1 (Complex.ext (by rw [Complex.one_re]; nlinarith) him)
    exact (mem_Iio.1 ht0).ne (congrArg Prod.snd (hu.injective hq)).symm

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

private theorem exists_isDual_part [CompactSpace S] [T2Space Y] (hu : IsOpenEmbedding u)
    (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u) {K : Opens S}
    (hK : IsClosed (K : Set S)) :
    ∃ θ : Y → ℂ, IsDual θ (part u K) ∧ IsCircleMap θ ∧
      (∀ y, θ y = 1 → Manifold.angularForm (𝓡 3) θ y ≠ 0) ∧ ∀ y ∉ range (part u K), θ y = -1 := by
  have := isCompact_iff_compactSpace.1 hK.isCompact
  obtain ⟨θ, h1, h2, h3, h4⟩ := exists_isDual (isOpenEmbedding_part hu K) (fun p =>
    ((Manifold.isLocalDiffeomorph_subtype_val K p.1).prodMap
      ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph p.2)).comp (𝓡 3) Y (hs _)) one_pos
  exact ⟨θ, h1, h2, h3, fun y hy => h4 y fun ⟨p, _, hp⟩ => hy ⟨p, hp⟩⟩

/-- If a surface is cut into parts, then a map that is dual to it is homotopic to the product of
maps that are dual to the parts. -/
private theorem sameClassOn_prod_part [CompactSpace S] [T2Space Y] (hu : IsOpenEmbedding u)
    (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u) {θ : Y → ℂ} (hd : IsDual θ u)
    {ι : Type*} [Fintype ι] {K : ι → Opens S} (hK : ∀ i, IsClosed (K i : Set S))
    (hK1 : ∀ s, ∃! i, s ∈ K i) {η : ι → Y → ℂ} (hη : ∀ i, IsDual (η i) (part u (K i))) :
    SameClassOn univ θ fun y => ∏ i, η i y := by
  choose ζ hζ _ _ hζ1 using fun i => exists_isDual_part hu hs (hK i)
  refine SameClassOn.trans ?_
    (.prod _ fun i => (hζ i).sameClassOn (isOpenEmbedding_part hu _) (hη i))
  -- the product of these maps, with a sign, is dual to the whole surface
  let ξ : Y → ℂ := fun y => (-1) ^ (Fintype.card ι + 1) * ∏ i, ζ i y
  have hζv {i j} (h : i ≠ j) (p) : ζ i (part u (K j) p) = -1 := hζ1 i _ fun ⟨q, hq⟩ => by
    have h1 : (q.1 : S) = p.1 := congrArg Prod.fst (hu.injective hq)
    exact h ((hK1 p.1).unique (h1 ▸ q.1.2) p.1.2)
  have hξv (i) (p) : ξ (part u (K i) p) = ζ i (part u (K i) p) := by
    classical
    have h1 : ∏ j, ζ j (part u (K i) p) =
        ζ i (part u (K i) p) * (-1) ^ (Fintype.card ι - 1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.prod_congr rfl fun j hj =>
        hζv (Finset.ne_of_mem_erase hj) p, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨i⟩).ne'
    simp only [ξ, h1, hn, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    rw [mul_left_comm, ← pow_add, Even.neg_one_pow ⟨n + 1, by omega⟩, mul_one]
  have hξ0 {y} (hy : ∀ i, y ∉ range (part u (K i))) : ξ y = -1 := by
    simp only [ξ]
    rw [Finset.prod_congr rfl fun j _ => hζ1 j y (hy j), Finset.prod_const, Finset.card_univ,
      ← pow_add, Odd.neg_one_pow ⟨Fintype.card ι, by omega⟩]
  have hξ : IsDual ξ u := by
    refine ⟨continuous_const.mul (continuous_finsetProd _ fun i _ => (hζ i).continuous),
      fun y => by simp [ξ, norm_prod, (hζ _).norm_eq_one], fun y => ⟨fun h => ?_, ?_⟩, fun s => ?_,
      fun s => ?_⟩
    · by_cases hy : ∀ i, y ∉ range (part u (K i))
      · rw [hξ0 hy] at h
        norm_num at h
      · push Not at hy
        obtain ⟨i, q, rfl⟩ := hy
        obtain ⟨p, hp⟩ := ((hζ i).eq_one_iff _).1 ((hξv i q).symm.trans h)
        exact ⟨p.1, hp⟩
    · rintro ⟨s, rfl⟩
      obtain ⟨i, hi, -⟩ := hK1 s
      exact (hξv i (⟨s, hi⟩, 0)).trans (((hζ i).eq_one_iff _).2 ⟨_, rfl⟩)
    · obtain ⟨i, hi, -⟩ := hK1 s
      exact ((hζ i).im_pos ⟨s, hi⟩).mono fun t ht => (hξv i (⟨s, hi⟩, t)).symm ▸ ht
    · obtain ⟨i, hi, -⟩ := hK1 s
      exact ((hζ i).im_neg ⟨s, hi⟩).mono fun t ht => (hξv i (⟨s, hi⟩, t)).symm ▸ ht
  exact (hd.sameClassOn hu hξ).trans (SameClassOn.const_mul (by simp) univ _).symm

end Parts

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {R : FibreSurface (𝓡 3) Y}

/-- A surface is the middle of an open collar to which its map is dual. -/
private theorem exists_collar (R : FibreSurface (𝓡 3) Y) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S)
      (_ : CompactSpace S) (u : S × ℝ → Y), IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u ∧
        IsOpenEmbedding u ∧ IsDual R.map u := by
  have hE : IsCircleMap R.map := ⟨R.2.2.1, R.2.2.2.1⟩
  obtain ⟨S, _, _, _, _, _, J, ρ, hρ, hρ1, hJ, hi, hl, hEJ, hx⟩ := exists_fibreTube hE.contMDiff
    hE.norm_eq_one fun y hy => mfderiv_ne_zero hy (R.2.2.2.2 y hy)
  have hJ' : IsCollar R.map J ρ := ⟨hρ, hJ, hi, hl, hEJ, hx⟩
  exact ⟨S, _, _, inferInstance, _,
    hJ'.exists_openCollar hρ1 hE.contMDiff.continuous hE.norm_eq_one⟩

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
private theorem mem_carrier {y : Y} : y ∈ R.carrier ↔ R.map y = 1 :=
  Set.ext_iff.1 R.2.1 y

/-- **The map of a disjoint union.**  If a closed oriented surface is the union of finitely many
disjoint ones, with the same sides, then its map to the circle is homotopic to the product of
theirs. -/
theorem sameClassOn_prod {ι : Type*} [Fintype ι] {C : ι → FibreSurface (𝓡 3) Y}
    (hC : Pairwise fun i j => Disjoint (C i).carrier (C j).carrier)
    (hR : ⋃ i, (C i).carrier = R.carrier)
    (hs : ∀ i, ∀ y ∈ (C i).carrier, ∀ᶠ x in 𝓝 y, 0 < ((C i).map x).im ↔ 0 < (R.map x).im) :
    SameClassOn univ R.map fun y => ∏ i, (C i).map y := by
  obtain ⟨S, _, _, _, u, hu, he, hd⟩ := R.exists_collar
  have hcl (i) : IsClosed {s | u (s, 0) ∈ (C i).carrier} := by
    simp only [mem_carrier]
    exact isClosed_eq ((C i).2.2.1.continuous.comp (he.continuous.comp (.prodMk_left 0)))
      continuous_const
  have huR (s) : ∃! i, u (s, 0) ∈ (C i).carrier := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hR.ge (mem_carrier.2 ((hd.eq_one_iff _).2 ⟨s, rfl⟩)))
    exact ⟨i, hi, fun j hj => by_contra fun h => disjoint_left.1 (hC h) hj hi⟩
  -- the parts of the surface
  let K : ι → Opens S := fun i => ⟨{s | u (s, 0) ∈ (C i).carrier}, by
    classical
    have h1 : {s | u (s, 0) ∈ (C i).carrier} =
        (⋃ j ∈ Finset.univ.erase i, {s | u (s, 0) ∈ (C j).carrier})ᶜ := by
      ext s
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      refine ⟨fun h j hj hj' => Finset.ne_of_mem_erase hj ((huR s).unique hj' h), fun h => ?_⟩
      obtain ⟨j, hj, -⟩ := huR s
      by_cases hij : j = i
      · exact hij ▸ hj
      · exact (h j (Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩) hj).elim
    rw [h1]
    exact (isClosed_biUnion_finset fun j _ => hcl j).isOpen_compl⟩
  refine sameClassOn_prod_part he hu hd (K := K) hcl huR fun i => isDual_part he hd
    (C i).2.2.1.continuous (C i).2.2.2.1 (fun y => ⟨fun hy => ?_, ?_⟩) fun y hy =>
      hs i y (mem_carrier.2 hy)
  · obtain ⟨s, rfl⟩ := (hd.eq_one_iff y).1 (mem_carrier.1 (hR.le (mem_iUnion_of_mem i
      (mem_carrier.2 hy))))
    exact ⟨s, mem_carrier.2 hy, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact mem_carrier.1 hs

/-- **The components of a closed oriented surface** in a closed 3-manifold are finitely many closed
connected oriented surfaces `C i`: they are disjoint, make up the surface, and have the same
sides. -/
theorem exists_components (R : FibreSurface (𝓡 3) Y) :
    ∃ (ι : Type) (_ : Fintype ι) (C : ι → FibreSurface (𝓡 3) Y),
      (∀ i, IsConnected (C i).carrier) ∧
      (Pairwise fun i j => Disjoint (C i).carrier (C j).carrier) ∧
      ⋃ i, (C i).carrier = R.carrier ∧
      ∀ i, ∀ y ∈ (C i).carrier, ∀ᶠ x in 𝓝 y, 0 < ((C i).map x).im ↔ 0 < (R.map x).im := by
  obtain ⟨S, _, _, _, u, hu, he, hd⟩ := R.exists_collar
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  let K : ConnectedComponents S → Opens S := fun i => ⟨ConnectedComponents.mk ⁻¹' {i},
    (isOpen_discrete {i}).preimage ConnectedComponents.continuous_coe⟩
  choose θ hθ hθc hθr hθ1 using fun i => exists_isDual_part he hu (K := K i)
    ((isClosed_discrete {i}).preimage ConnectedComponents.continuous_coe)
  let C : ConnectedComponents S → FibreSurface (𝓡 3) Y := fun i =>
    .ofMap (hθc i).contMDiff (hθc i).norm_eq_one (hθr i)
  have hC {i y} : y ∈ (C i).carrier ↔ ∃ s : S, ConnectedComponents.mk s = i ∧ u (s, 0) = y :=
    ((hθ i).eq_one_iff y).trans
      ⟨fun ⟨p, hp⟩ => ⟨p, p.2, hp⟩, fun ⟨s, hs, hy⟩ => ⟨⟨s, hs⟩, hy⟩⟩
  refine ⟨_, .ofFinite _, C, fun i => ?_, fun i j h => disjoint_left.2 fun y hi hj => ?_, ?_,
    fun i y hy => ?_⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe i
    convert (isConnected_connectedComponent (x := x)).image (fun s => u (s, 0))
      (he.continuous.comp (.prodMk_left 0)).continuousOn
    ext y
    rw [hC, ← connectedComponents_preimage_singleton]
    rfl
  · obtain ⟨s, hs, rfl⟩ := hC.1 hi
    obtain ⟨t, ht, h1⟩ := hC.1 hj
    exact h (hs.symm.trans ((congrArg ConnectedComponents.mk
      (congrArg Prod.fst (he.injective h1)).symm).trans ht))
  · ext y
    simp only [mem_iUnion, hC, mem_carrier, hd.eq_one_iff]
    exact ⟨fun ⟨i, s, _, hs⟩ => ⟨s, hs⟩, fun ⟨s, hs⟩ => ⟨_, s, rfl, hs⟩⟩
  · obtain ⟨s, rfl, rfl⟩ := hC.1 hy
    have hv := isOpenEmbedding_part he (K (ConnectedComponents.mk s))
    let p : K (ConnectedComponents.mk s) := ⟨s, rfl⟩
    change ∀ᶠ x in 𝓝 (part u _ (p, 0)), 0 < (θ _ x).im ↔ 0 < (R.map x).im
    have h1 : Tendsto (fun q : K (ConnectedComponents.mk s) × ℝ => ((q.1 : S), q.2)) (𝓝 (p, 0))
        (𝓝 (s, 0)) :=
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).tendsto (p, 0)
    rw [← hv.map_nhds_eq, eventually_map]
    filter_upwards [(hθ _).eventually_im hv p, h1.eventually (hd.eventually_im he s)] with q hq hq'
    obtain h0 | h0 | h0 := lt_trichotomy q.2 0
    · exact iff_of_false (hq.2 h0).not_gt (hq'.2 h0).not_gt
    · have h2 : θ _ (part u _ q) = 1 :=
        ((hθ _).eq_one_iff _).2 ⟨q.1, congrArg (part u _) (Prod.ext rfl h0.symm)⟩
      have h3 : R.map (part u _ q) = 1 :=
        (hd.eq_one_iff _).2 ⟨(q.1 : S), congrArg u (Prod.ext rfl h0.symm)⟩
      simp [h2, h3]
    · exact iff_of_true (hq.1 h0) (hq'.1 h0)

end InstantonFloer.Admissible.FibreSurface
