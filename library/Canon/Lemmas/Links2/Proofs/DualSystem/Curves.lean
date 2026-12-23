/-
Circles dual to an action on a tree: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Links2.Proofs.DualSystem.Lift
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DualCurves.Basic
import Canon.Published2.DualSystem.Basic

/-!
# Dual circles

`Canon.DualCurves` is a finite family of disjoint smooth circles on a surface, each with a band
about it, whose complement is labelled by the vertices of a tree. Officially a subset of the surface
is dual to the action on the tree; it only has bicollars, and its labels are not part of the data.
The two notions agree for the circles of finitely many disjoint bands.

## Main results

* `Published2.Links.DualSystem.isDual`: the circles of `Canon.DualCurves` are officially dual.
* `Published2.Links.DualSystem.isDual_iff`: bands with officially dual circles are those of some
  `Canon.DualCurves`.
-/

noncomputable section

open Filter Hyperbolic Set Topology
open scoped Manifold

namespace Published2.Links.DualSystem

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

/-! ### The circles -/

section Band

variable {e : ℝ × ℝ → M}

/-- The circle of a band is compact. -/
theorem isCompact_core (he : Canon.IsAnnularBand (𝓡 2) e) : IsCompact (e '' (univ ×ˢ {0})) := by
  have h : e '' (univ ×ˢ {0}) = e '' (Icc (0 : ℝ) 1 ×ˢ {0}) := by
    refine (image_mono (prod_mono (subset_univ _) subset_rfl)).antisymm' ?_
    rintro _ ⟨⟨x, s⟩, ⟨-, rfl⟩, rfl⟩
    refine ⟨(Int.fract x, 0), ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, rfl⟩, ?_⟩
    have := he.apply_add_int (Int.fract x) 0 ⌊x⌋
    rw [Int.fract_add_floor] at this
    exact this.symm
  rw [h]
  exact (isCompact_Icc.prod isCompact_singleton).image he.contMDiff.continuous

end Band

variable {ι : Type*} {e : ι → ℝ × ℝ → M} (he : ∀ c, Canon.IsAnnularBand (𝓡 2) (e c))
  (hd : Pairwise (Function.onFun Disjoint fun c => range (e c)))

include he hd in
/-- A point of a band lies on a circle only if its height is zero. -/
theorem mem_bandCores_iff {c : ι} {x s : ℝ} : e c (x, s) ∈ Canon.bandCores e ↔ s = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨c', ⟨y, t⟩, ⟨-, rfl⟩, h⟩ := mem_iUnion.1 h
    obtain rfl : c = c' := by
      by_contra hne
      exact (hd hne).notMem_of_mem_left (mem_range_self _) ⟨_, h⟩
    exact ((he c).injective_mod _ _ h).1.symm
  · rintro rfl
    exact mem_iUnion.2 ⟨c, (x, 0), ⟨trivial, rfl⟩, rfl⟩

include he hd in
/-- The circles have bicollars. -/
theorem isLocallyBicollared_bandCores : LocallyFlat.IsLocallyBicollared (Canon.bandCores e) := by
  intro x hx
  obtain ⟨c, ⟨y, t⟩, ⟨-, rfl⟩, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨b, hb, hbe⟩ := (he c).exists_isOpenEmbedding_circle
  have hsurj : ∀ z : Circle × ℝ, ∃ u : ℝ, b z = e c (u, z.2) := fun z => by
    refine ⟨Complex.arg (z.1 : ℂ) / (2 * Real.pi), ?_⟩
    rw [← hbe, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
  have hrange : range b = range (e c) := by
    refine (range_subset_iff.2 fun z => ?_).antisymm (range_subset_iff.2 fun q => ⟨_, hbe q.1 q.2⟩)
    obtain ⟨u, hu⟩ := hsurj z
    exact ⟨_, hu.symm⟩
  have h0 : IsEmbedding fun z : Circle => b (z, 0) :=
    hb.isEmbedding.comp (Topology.IsEmbedding.of_leftInverse (f := Prod.fst) (fun _ => rfl)
      continuous_fst (by fun_prop))
  have hcore : range (fun z : Circle => b (z, 0)) = Canon.bandCores e ∩ range (e c) := by
    refine (range_subset_iff.2 fun z => ?_).antisymm ?_
    · obtain ⟨u, hu⟩ := hsurj (z, 0)
      rw [hu]
      exact ⟨(mem_bandCores_iff he hd).2 rfl, mem_range_self _⟩
    · rintro _ ⟨h, ⟨u, s⟩, rfl⟩
      obtain rfl := (mem_bandCores_iff he hd).1 h
      exact ⟨_, hbe u 0⟩
  let θ : (Canon.bandCores e ∩ range (e c) : Set M) ≃ₜ Circle :=
    (Homeomorph.setCongr hcore.symm).trans h0.toHomeomorph.symm
  refine ⟨range (e c), hrange ▸ hb.isOpen_range, mem_range_self _, ⟨⟨⟨fun p => b (θ p.1, p.2),
    hb.continuous.comp (by fun_prop)⟩, hb.comp (θ.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding,
    fun z => congrArg Subtype.val (h0.toHomeomorph.apply_symm_apply ⟨z, hcore.ge z.2⟩)⟩⟩⟩

/-! ### The labels -/

section Label

variable {V : Type*} {T : SimpleGraph V} (U : UniversalCovering M) (e₀ : U.E)
  [MulAction (FundamentalGroup M (U.proj e₀)) V] (D : Canon.DualCurves T (U.proj e₀))

/-- The circles form a closed set. -/
theorem isClosed_bandCores [T2Space M] : IsClosed (Canon.bandCores D.band) :=
  isClosed_iUnion_of_finite fun c => (isCompact_core (D.isAnnularBand c)).isClosed

open Classical in
/-- The label of a point of the universal covering: outside the circles that of its path class, on
them the first end of the edge. -/
def label (x : U.E) : V :=
  if h : U.proj x ∈ Canon.bandCores D.band then (D.edge.toFun _ h (pathClass U e₀ x)).1
  else D.vertex.toFun _ h (pathClass U e₀ x)

/-- The labels are equivariant. -/
theorem label_smul (g : U.Γ) (x : U.E) :
    label U e₀ D (g • x) = (loopClass U e₀ g)⁻¹ • label U e₀ D x := by
  have h := proj_smul U g x
  by_cases hx : U.proj x ∈ Canon.bandCores D.band
  · have hx' : U.proj (g • x) ∈ Canon.bandCores D.band := h ▸ hx
    rw [label, label, dif_pos hx, dif_pos hx', labelling_smul e₀ D.edge g hx hx', Prod.smul_fst]
  · have hx' : U.proj (g • x) ∉ Canon.bandCores D.band := h ▸ hx
    rw [label, label, dif_neg hx, dif_neg hx']
    exact labelling_smul e₀ D.vertex g hx hx'

/-- Outside the circles the labels are locally constant. -/
theorem eventually_label_eq [T2Space M] {x : U.E} (hx : U.proj x ∉ Canon.bandCores D.band) :
    ∀ᶠ y in 𝓝 x, U.proj y ∉ Canon.bandCores D.band ∧ label U e₀ D y = label U e₀ D x := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  have := (isCoveringMap_proj U).locallyPathConnectedSpace
  have hO : IsOpen (U.proj ⁻¹' (Canon.bandCores D.band)ᶜ) :=
    (isClosed_bandCores U e₀ D).isOpen_compl.preimage (isCoveringMap_proj U).continuous
  filter_upwards [(hO.pathComponentIn x).mem_nhds (mem_pathComponentIn_self hx)] with y hy
  obtain ⟨γ, hγ⟩ := hy
  have hy : U.proj y ∉ Canon.bandCores D.band := γ.target ▸ hγ 1
  refine ⟨hy, ?_⟩
  rw [label, label, dif_neg hx, dif_neg hy]
  exact labelling_eq_of_path e₀ D.vertex γ hγ hx hy

/-- Near a circle the labels are the ends of its edge, and both occur. -/
theorem exists_map_label_eq {x : U.E} (hx : U.proj x ∈ Canon.bandCores D.band) :
    ∃ a b, T.Adj a b ∧
      map (label U e₀ D) (𝓝[U.proj ⁻¹' (Canon.bandCores D.band)ᶜ] x) = 𝓟 {a, b} := by
  obtain ⟨c, ⟨u, s⟩, ⟨-, rfl⟩, hux⟩ := mem_iUnion.1 hx
  set ab := D.edge.toFun _ hx (pathClass U e₀ x)
  refine ⟨ab.1, ab.2, D.adj _ _ _, ?_⟩
  obtain ⟨φ, hxφ, hφ⟩ := (isCoveringMap_proj U).isLocalHomeomorph x
  have hcont := (D.isAnnularBand c).contMDiff.continuous
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 (hcont.continuousAt.eventually
    (φ.open_target.mem_nhds (show D.band c (u, 0) ∈ φ.target by
      rw [hux, hφ]
      exact φ.map_source hxφ)))
  set B := Metric.ball ((u, 0) : ℝ × ℝ) r
  let σ : ℝ × ℝ → U.E := fun q => φ.symm (D.band c q)
  have hσ : ∀ q ∈ B, U.proj (σ q) = D.band c q := fun q hq =>
    (congrFun hφ _).trans (φ.right_inv (hB q hq))
  have hσx : σ (u, 0) = x := by
    show φ.symm (D.band c (u, 0)) = x
    rw [hux, congrFun hφ x]
    exact φ.left_inv hxφ
  have hσc : ContinuousOn σ B := φ.continuousOn_symm.comp hcont.continuousOn hB
  -- paths in the covering over straight paths of the band
  have hpath : ∀ p ∈ B, ∀ q ∈ B, ∃ γ : Path (σ p) (σ q), ∀ t,
      γ t = σ (AffineMap.lineMap p q (t : ℝ)) ∧ AffineMap.lineMap p q (t : ℝ) ∈ B := by
    intro p hp q hq
    have hB' : ∀ t : unitInterval, AffineMap.lineMap p q (t : ℝ) ∈ B := fun t =>
      (convex_ball _ _).lineMap_mem hp hq t.2
    exact ⟨⟨⟨fun t => σ (AffineMap.lineMap p q (t : ℝ)), hσc.comp_continuous
      (by fun_prop) hB'⟩, by simp, by simp⟩, fun t => ⟨rfl, hB' t⟩⟩
  have key : ∀ q ∈ B, (q.2 < 0 → label U e₀ D (σ q) = ab.1) ∧
      (0 < q.2 → label U e₀ D (σ q) = ab.2) := by
    rintro ⟨v, s⟩ hq
    have hv : ((v, 0) : ℝ × ℝ) ∈ B := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq ⊢
      exact ⟨hq.1, by simpa using hr⟩
    have hcore : ∀ w, D.band c (w, 0) ∈ Canon.bandCores D.band := fun w =>
      (mem_bandCores_iff D.isAnnularBand D.pairwise_disjoint).2 rfl
    have h0 : U.proj (σ (v, 0)) ∈ Canon.bandCores D.band := (hσ _ hv).symm ▸ hcore v
    obtain ⟨γ₁, h₁⟩ := hpath (u, 0) (Metric.mem_ball_self hr) (v, 0) hv
    obtain ⟨γ₂, h₂⟩ := hpath (v, 0) hv (v, s) hq
    have hedge : D.edge.toFun _ h0 (pathClass U e₀ (σ (v, 0))) = ab :=
      labelling_eq_of_path e₀ D.edge (γ₁.cast hσx.symm rfl) (fun t => by
        show U.proj (γ₁ t) ∈ _
        rw [(h₁ t).1, hσ _ (h₁ t).2]
        have : AffineMap.lineMap ((u, 0) : ℝ × ℝ) (v, 0) (t : ℝ) =
            (AffineMap.lineMap u v (t : ℝ), 0) := by
          ext <;> simp [AffineMap.lineMap_apply]
        exact this ▸ hcore _) hx h0
    let P := (pathClass U e₀ (σ (v, 0))).cast rfl (hσ _ hv).symm
    have hP : D.edge.toFun _ (hcore v) P = ab :=
      (labelling_cast e₀ D.edge (hσ _ hv).symm h0 _).trans hedge
    have hvertex : ∀ hs : D.band c (v, s) ∉ Canon.bandCores D.band,
        label U e₀ D (σ (v, s)) = D.vertex.toFun _ hs
          (P.trans (.mk (Canon.bandSegment (D.isAnnularBand c) v s))) := by
      intro hs
      have hs' : U.proj (σ (v, s)) ∉ Canon.bandCores D.band := (hσ _ hq).symm ▸ hs
      have hη : ∀ t, Canon.bandSegment (D.isAnnularBand c) v s t = U.proj (γ₂ t) := fun t => by
        rw [(h₂ t).1, hσ _ (h₂ t).2]
        refine congrArg (D.band c) (Prod.ext ?_ ?_) <;> simp [AffineMap.lineMap_apply]
      rw [label, dif_neg hs', ← pathClass_trans U e₀ γ₂ (hσ _ hv).symm (hσ _ hq).symm _ hη]
      exact (labelling_cast e₀ D.vertex (hσ _ hq).symm hs' _).symm
    have hne : s ≠ 0 → D.band c (v, s) ∉ Canon.bandCores D.band := fun h =>
      (mem_bandCores_iff D.isAnnularBand D.pairwise_disjoint).not.2 h
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hvertex (hne h.ne), (D.vertex_band c v s (hcore v) _ P).1 h, hP]
    · rw [hvertex (hne h.ne'), (D.vertex_band c v s (hcore v) _ P).2 h, hP]
  have hBu : B ∈ 𝓝 ((u, 0) : ℝ × ℝ) := Metric.ball_mem_nhds _ hr
  refine le_antisymm (le_principal_iff.2 ?_) (le_map_iff.2 fun W hW => mem_principal.2 ?_)
  · have hN : φ.source ∩ φ ⁻¹' (D.band c '' B) ∈ 𝓝 x := by
      refine inter_mem (φ.open_source.mem_nhds hxφ) (φ.continuousAt hxφ ?_)
      rw [← congrFun hφ x, ← hux]
      exact (D.isAnnularBand c).isLocalDiffeomorph.isOpenMap.image_mem_nhds hBu
    refine mem_map.2 ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hN, self_mem_nhdsWithin] with y hy hyC
    obtain ⟨hyφ, q, hq, hqy⟩ := hy
    obtain rfl : σ q = y := (congrArg φ.symm hqy).trans (φ.left_inv hyφ)
    have hq0 : q.2 ≠ 0 := fun h => hyC (by
      show U.proj (σ q) ∈ _
      rw [hσ q hq]
      exact (mem_bandCores_iff D.isAnnularBand D.pairwise_disjoint).2 h)
    rcases hq0.lt_or_gt with h | h
    exacts [.inl ((key q hq).1 h), .inr ((key q hq).2 h)]
  · have hlim : ∀ l : Filter ℝ, l ≤ 𝓝[≠] 0 → ∀ᶠ t in l, σ (u, t) ∈ W ∧ ((u, t) : ℝ × ℝ) ∈ B := by
      intro l hl
      have hu : Tendsto (fun t : ℝ => ((u, t) : ℝ × ℝ)) (𝓝 0) (𝓝 (u, 0)) :=
        (Continuous.prodMk_right u).tendsto 0
      have hσu : Tendsto (fun t => σ (u, t)) (𝓝 0) (𝓝 x) := by
        have := (hσc.continuousAt hBu).tendsto.comp hu
        rwa [hσx] at this
      filter_upwards [hl (mem_nhdsWithin_of_mem_nhds
        (hσu.eventually (mem_nhdsWithin_iff_eventually.1 hW))),
        hl (mem_nhdsWithin_of_mem_nhds (hu hBu)), hl self_mem_nhdsWithin] with t h1 h2 h3
      refine ⟨h1 fun h => h3 ?_, h2⟩
      rw [hσ _ h2] at h
      exact (mem_bandCores_iff D.isAnnularBand D.pairwise_disjoint).1 h
    rintro _ (rfl | rfl)
    · obtain ⟨t, ⟨hW, hB⟩, ht⟩ := ((hlim (𝓝[<] 0) (nhdsWithin_mono _ fun _ h => ne_of_lt h)).and
        self_mem_nhdsWithin).exists
      exact ⟨_, hW, (key _ hB).1 ht⟩
    · obtain ⟨t, ⟨hW, hB⟩, ht⟩ := ((hlim (𝓝[>] 0) (nhdsWithin_mono _ fun _ h => ne_of_gt h)).and
        self_mem_nhdsWithin).exists
      exact ⟨_, hW, (key _ hB).2 ht⟩

/-- **Dual circles.** The fundamental group of a surface acts on a tree without inversions, and the
group of a universal covering acts on it in the same way. Then the circles of `Canon.DualCurves` are
dual to the action in the official sense. -/
theorem isDual [T2Space M] [MulAction U.Γ V]
    (hΓ : ∀ (g : U.Γ) (v : V), g • v = (loopClass U e₀ g)⁻¹ • v) (hT : T.IsTree)
    (hadj : Canon.TreeSplitting.PreservesAdj (FundamentalGroup M (U.proj e₀)) T)
    (hinv : Canon.TreeSplitting.NoInversion (FundamentalGroup M (U.proj e₀)) T) :
    Published2.DualSystem.IsDual U T (Canon.bandCores D.band) where
  isTree := hT
  adj_smul g a b h := by
    rw [hΓ, hΓ]
    exact hadj _ h
  not_inverts g a b h := by
    rw [hΓ, hΓ]
    exact fun h' => hinv _ h h'.1 h'.2
  isLocallyBicollared := isLocallyBicollared_bandCores D.isAnnularBand D.pairwise_disjoint
  exists_label := ⟨label U e₀ D, fun g x => (label_smul U e₀ D g x).trans (hΓ _ _).symm,
    fun _ => eventually_label_eq U e₀ D, fun _ => exists_map_label_eq U e₀ D⟩

end Label

/-! ### The labels of the proofs from the official ones -/

section Sides

variable {V : Type*} {T : SimpleGraph V} {U : UniversalCovering M} {ℓ : U.E → V} {y : U.E}
  {a b a' b' : V}

/-- The labels `a` and `b` are those of the two sides of a circle at the point `y` of the covering:
a lift of the band of the circle passes through `y`, with the label `a` below the circle and `b`
above it. -/
def HasSides (e : ι → ℝ × ℝ → M) (ℓ : U.E → V) (y : U.E) (a b : V) : Prop :=
  ∃ (c : ι) (B : C(ℝ × ℝ, U.E)) (u : ℝ), (∀ q, U.proj (B q) = e c q) ∧ B (u, 0) = y ∧
    ∀ q : ℝ × ℝ, (q.2 < 0 → ℓ (B q) = a) ∧ (0 < q.2 → ℓ (B q) = b)

/-- A lift of a band is an open map. -/
theorem isOpenMap_lift {e : ℝ × ℝ → M} (he : Canon.IsAnnularBand (𝓡 2) e) {B : C(ℝ × ℝ, U.E)}
    (hB : ∀ q, U.proj (B q) = e q) : IsOpenMap B := by
  obtain rfl : U.proj ∘ B = e := funext hB
  exact (he.isLocalDiffeomorph.isLocalHomeomorph.of_comp (g := U.proj)
    (isCoveringMap_proj U).isLocalHomeomorph B.continuous).isOpenMap

include he hd in
/-- The labels of the two sides of a circle are determined by the point. -/
theorem HasSides.unique (h : HasSides e ℓ y a b) (h' : HasSides e ℓ y a' b') : a = a' ∧ b = b' := by
  obtain ⟨c, B, u, hB, hu, hab⟩ := h
  obtain ⟨c', B', u', hB', hu', hab'⟩ := h'
  have hcc : e c (u, 0) = e c' (u', 0) := by rw [← hB, ← hB', hu, hu']
  obtain rfl : c = c' := by
    by_contra hne
    exact (hd hne).notMem_of_mem_left (mem_range_self _) ⟨_, hcc.symm⟩
  obtain ⟨-, m, hm⟩ := (he c).injective_mod _ _ hcc
  have hm : u' = u + m := hm
  have h : ⇑B = fun q => B' (q.1 + m, q.2) := by
    refine (isCoveringMap_proj U).eq_of_comp_eq B.continuous (by fun_prop) (funext fun q => ?_)
      (u, 0) (by rw [hu, ← hm, hu'])
    exact (hB q).trans (((he c).apply_add_int q.1 q.2 m).symm.trans (hB' _).symm)
  constructor
  · rw [← (hab (0, -1)).1 (by simp), h]
    exact (hab' _).1 (by simp)
  · rw [← (hab (0, 1)).2 (by simp), h]
    exact (hab' _).2 (by simp)

include he hd in
/-- Near a point over a circle all points over the circles have the same labels on their sides. -/
theorem HasSides.eventually (h : HasSides e ℓ y a b) :
    ∀ᶠ z in 𝓝[U.proj ⁻¹' Canon.bandCores e] y, HasSides e ℓ z a b := by
  obtain ⟨c, B, u, hB, rfl, hab⟩ := h
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpenMap_lift (he c) hB).range_mem_nhds (u, 0)),
    self_mem_nhdsWithin] with z hz hzC
  obtain ⟨⟨v, s⟩, rfl⟩ := hz
  have hs : e c (v, s) ∈ Canon.bandCores e := hB (v, s) ▸ hzC
  obtain rfl := (mem_bandCores_iff he hd).1 hs
  exact ⟨c, B, v, hB, rfl, hab⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] in
/-- A covering transformation moves the labels of the two sides of a circle. -/
theorem HasSides.smul [MulAction U.Γ V] (hℓ : ∀ (g : U.Γ) (x : U.E), ℓ (g • x) = g • ℓ x)
    (h : HasSides e ℓ y a b) (g : U.Γ) : HasSides e ℓ (g • y) (g • a) (g • b) := by
  have := (isQuotientCoveringMap_proj U).toContinuousConstSMul
  obtain ⟨c, B, u, hB, rfl, hab⟩ := h
  refine ⟨c, ⟨fun q => g • B q, by fun_prop⟩, u, fun q => (proj_smul U g _).trans (hB q), rfl,
    fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
  · exact (hℓ g _).trans (congrArg _ ((hab q).1 hq))
  · exact (hℓ g _).trans (congrArg _ ((hab q).2 hq))

include he hd in
/-- If the labels are locally constant outside the circles and change at them from one end of an
edge to the other, then each lift of a band has the label of one end of an edge below the circle and
that of the other end above it. -/
theorem exists_lift_band
    (hout : ∀ x, U.proj x ∉ Canon.bandCores e →
      ∀ᶠ y in 𝓝 x, U.proj y ∉ Canon.bandCores e ∧ ℓ y = ℓ x)
    (hin : ∀ x, U.proj x ∈ Canon.bandCores e → ∃ a b, T.Adj a b ∧
      map ℓ (𝓝[U.proj ⁻¹' (Canon.bandCores e)ᶜ] x) = 𝓟 {a, b})
    {c : ι} {u : ℝ} (hu : U.proj y = e c (u, 0)) :
    ∃ a b, T.Adj a b ∧ ∃ B : C(ℝ × ℝ, U.E), (∀ q, U.proj (B q) = e c q) ∧ B (u, 0) = y ∧
      ∀ q : ℝ × ℝ, (q.2 < 0 → ℓ (B q) = a) ∧ (0 < q.2 → ℓ (B q) = b) := by
  obtain ⟨B, ⟨hBu, hB⟩, -⟩ := (isCoveringMap_proj U).existsUnique_continuousMap_lifts
    ⟨e c, (he c).contMDiff.continuous⟩ (u, 0) y hu
  have hB : ∀ q, U.proj (B q) = e c q := fun q => congrFun hB q
  have hmem : ∀ q : ℝ × ℝ, q.2 ≠ 0 → U.proj (B q) ∉ Canon.bandCores e := fun q hq => by
    rw [hB]
    exact (mem_bandCores_iff he hd).not.2 hq
  have hconst : ∀ S : Set ℝ, Convex ℝ S → 0 ∉ S → ∀ q q' : ℝ × ℝ, q.2 ∈ S → q'.2 ∈ S →
      ℓ (B q) = ℓ (B q') := fun S hS h0 q q' hq hq' => by
    refine eq_of_forall_eventually_eq (S := Prod.snd ⁻¹' S) (f := ℓ ∘ B)
      (hS.linear_preimage (LinearMap.snd ℝ ℝ ℝ)).isPreconnected (fun x hx => ?_) hq hq'
    refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [B.continuous.continuousAt.eventually (hout (B x) (hmem x fun h => h0 (h ▸ hx)))]
      with z hz using hz.2
  have h1 : ∀ q : ℝ × ℝ, q.2 < 0 → ℓ (B q) = ℓ (B (0, -1)) := fun q hq =>
    hconst (Iio 0) (convex_Iio 0) (by simp) _ _ hq (by simp)
  have h2 : ∀ q : ℝ × ℝ, 0 < q.2 → ℓ (B q) = ℓ (B (0, 1)) := fun q hq =>
    hconst (Ioi 0) (convex_Ioi 0) (by simp) _ _ hq (by simp)
  obtain ⟨a, b, hab, hmap⟩ := hin y (hu ▸ (mem_bandCores_iff he hd).2 rfl)
  refine ⟨_, _, ?_, B, hB, hBu, fun q => ⟨h1 q, h2 q⟩⟩
  have hlim : ∀ F : Filter ℝ, F ≤ 𝓝[≠] 0 →
      Tendsto (fun s => ℓ (B (u, s))) F (𝓟 {a, b}) := fun F hF => by
    rw [← hmap]
    refine tendsto_map.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun s : ℝ => B (u, s)) (𝓝 0) (𝓝 (B (u, 0))) :=
        (B.continuous.comp (Continuous.prodMk_right u)).tendsto 0
      rw [hBu] at this
      exact this.mono_left (hF.trans nhdsWithin_le_nhds)
    · filter_upwards [hF self_mem_nhdsWithin] with s hs using hmem (u, s) hs
  have ha : ℓ (B (0, -1)) ∈ ({a, b} : Set V) := by
    obtain ⟨s, hs, hs'⟩ := ((tendsto_principal.1 (hlim (𝓝[<] 0)
      (nhdsWithin_mono _ fun _ h => ne_of_lt h))).and self_mem_nhdsWithin).exists
    exact h1 (u, s) hs' ▸ hs
  have hb : ℓ (B (0, 1)) ∈ ({a, b} : Set V) := by
    obtain ⟨s, hs, hs'⟩ := ((tendsto_principal.1 (hlim (𝓝[>] 0)
      (nhdsWithin_mono _ fun _ h => ne_of_gt h))).and self_mem_nhdsWithin).exists
    exact h2 (u, s) hs' ▸ hs
  have hsub : ({a, b} : Set V) ⊆ {ℓ (B (0, -1)), ℓ (B (0, 1))} := by
    rw [← mem_principal, ← hmap, mem_map]
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (hBu ▸ (isOpenMap_lift (he c) hB).range_mem_nhds (u, 0)), self_mem_nhdsWithin] with z hz hzC
    obtain ⟨q, rfl⟩ := hz
    have hq : q.2 ≠ 0 := fun h => hzC (by
      show U.proj (B q) ∈ _
      rw [hB]
      exact (mem_bandCores_iff he hd).2 h)
    rcases hq.lt_or_gt with h | h
    exacts [.inl (h1 q h), .inr (h2 q h)]
  have hne : ℓ (B (0, -1)) ≠ ℓ (B (0, 1)) := fun h => by
    rw [h, pair_eq_singleton] at hsub
    exact hab.ne ((hsub (.inl rfl)).trans (hsub (.inr rfl)).symm)
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (ha.trans hb.symm) hne
  · rwa [ha, hb]
  · rw [ha, hb]
    exact hab.symm
  · exact absurd (ha.trans hb.symm) hne

end Sides

/-- **Dual circles.** The fundamental group of a surface and the group of a universal covering act
in the same way on the vertices of a graph. The circles of finitely many disjoint bands are dual to
the action in the official sense exactly when the graph is a tree, the group acts on it without
inversions and the bands are those of some `Canon.DualCurves`. -/
theorem isDual_iff [T2Space M] {V : Type*} {T : SimpleGraph V} (U : UniversalCovering M) (e₀ : U.E)
    [MulAction (FundamentalGroup M (U.proj e₀)) V] [MulAction U.Γ V]
    (hΓ : ∀ (g : U.Γ) (v : V), g • v = (loopClass U e₀ g)⁻¹ • v) {n : ℕ} {e : Fin n → ℝ × ℝ → M}
    (he : ∀ c, Canon.IsAnnularBand (𝓡 2) (e c))
    (hd : Pairwise (Function.onFun Disjoint fun c => range (e c))) :
    Published2.DualSystem.IsDual U T (Canon.bandCores e) ↔
      T.IsTree ∧ Canon.TreeSplitting.PreservesAdj (FundamentalGroup M (U.proj e₀)) T ∧
      Canon.TreeSplitting.NoInversion (FundamentalGroup M (U.proj e₀)) T ∧
      ∃ D : Canon.DualCurves T (U.proj e₀),
        (⟨D.card, D.band⟩ : Σ n, Fin n → ℝ × ℝ → M) = ⟨n, e⟩ := by
  constructor
  · intro h
    have hsurj : ∀ g : FundamentalGroup M (U.proj e₀), ∃ γ : U.Γ, ∀ v : V, g • v = γ • v := by
      intro g
      obtain ⟨γ, hγ, -⟩ := exists_loopClass_eq U e₀ g⁻¹
      exact ⟨γ, fun v => by rw [hΓ, hγ, inv_inv]⟩
    obtain ⟨ℓ, hℓ, hout, hin⟩ := h.exists_label
    have := h.isTree.1.nonempty
    have hsides : ∀ y, U.proj y ∈ Canon.bandCores e → ∃ a b, T.Adj a b ∧ HasSides e ℓ y a b := by
      intro y hy
      obtain ⟨c, ⟨u, s⟩, ⟨-, rfl⟩, hu⟩ := mem_iUnion.1 hy
      obtain ⟨a, b, hab, B, hB⟩ := exists_lift_band he hd hout hin hu.symm
      exact ⟨a, b, hab, c, B, u, hB⟩
    choose! a b hab hs using hsides
    refine ⟨h.isTree, fun g x y hxy => ?_, fun g x y hxy => ?_, ?_⟩
    · obtain ⟨γ, hγ⟩ := hsurj g
      rw [hγ, hγ]
      exact h.adj_smul γ _ _ hxy
    · obtain ⟨γ, hγ⟩ := hsurj g
      rw [hγ, hγ]
      exact fun h1 h2 => h.not_inverts γ _ _ hxy ⟨h1, h2⟩
    let vertex : Canon.Labelling (fun (g : FundamentalGroup M (U.proj e₀)) (v : V) => g • v)
        (Canon.bandCores e)ᶜ :=
      labellingOf U e₀ _ ℓ (fun g x _ => (hℓ g x).trans (hΓ _ _)) fun x hx =>
        mem_nhdsWithin_of_mem_nhds ((hout x hx).mono fun _ h => h.2)
    let edge : Canon.Labelling (fun (g : FundamentalGroup M (U.proj e₀)) (v : V × V) => g • v)
        (Canon.bandCores e) :=
      labellingOf U e₀ _ (fun y => (a y, b y)) (fun g x hx => by
        have h1 := (hs x hx).smul hℓ g
        have h2 := hs (g • x) (by rwa [proj_smul])
        obtain ⟨h3, h4⟩ := h2.unique he hd h1
        rw [h3, h4, hΓ, hΓ]
        rfl) fun x hx => by
        filter_upwards [(hs x hx).eventually he hd, self_mem_nhdsWithin] with y hy hyC
        obtain ⟨h3, h4⟩ := (hs y hyC).unique he hd hy
        rw [h3, h4]
    refine ⟨⟨n, e, he, hd, vertex, edge, fun x hx p => ?_, fun c x s h0 hs' p => ?_⟩, rfl⟩
    · exact hab _ ((proj_endPoint U e₀ p).symm ▸ hx)
    · obtain ⟨a', b', -, B, hB, hx, hab'⟩ := exists_lift_band he hd hout hin
        (proj_endPoint U e₀ p)
      obtain ⟨h1, h2⟩ := (hs _ ((proj_endPoint U e₀ p).symm ▸ h0)).unique he hd
        ⟨c, B, x, hB, hx, hab'⟩
      let γ : Path (endPoint U e₀ p) (B (x, s)) :=
        ⟨⟨fun t => B (x, AffineMap.lineMap 0 s (t : ℝ)), by fun_prop⟩, by simp [hx], by simp⟩
      have h3 : endPoint U e₀ (p.trans (.mk (Canon.bandSegment (he c) x s))) = B (x, s) :=
        endPoint_trans U e₀ p γ _ fun t => by
          show _ = U.proj (B _)
          rw [hB]
          refine congrArg (e c) (Prod.ext rfl ?_)
          simp [AffineMap.lineMap_apply]
      show (s < 0 → ℓ (endPoint U e₀ _) = a _) ∧ (0 < s → ℓ (endPoint U e₀ _) = b _)
      rw [h3, h1, h2]
      exact hab' (x, s)
  · rintro ⟨hT, hadj, hinv, D, hD⟩
    obtain ⟨rfl, h⟩ := Sigma.mk.inj hD
    obtain rfl := eq_of_heq h
    exact isDual U e₀ D hΓ hT hadj hinv

end Published2.Links.DualSystem
