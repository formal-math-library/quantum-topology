/-
Cutting a dotted surface at several levels of a window.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.NeckValue
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Pieces
import Canon.Lemmas.FurtherNotions.AnnularCobordism.PlanarCut
import Canon.Lemmas.FurtherNotions.AnnularCobordism.SphereWindow
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Window

/-!
# Cutting at several levels

In a window let a dotted surface be compact, with one piece above each of its points but finitely
many, where there are two.  If the levels of a finite set lie between these exceptional points, and
the surface is a product near them, then all its circles at these levels may be cut.  The caps bring
new peaks just below the levels.  When no points are left on the levels, each component of the
surface has at most one exceptional point, so it is a sphere.

## Main definitions

* `FurtherNotions.AnnularCobordism.IsTame`: there are few exceptional points and peaks.

## Main results

* `FurtherNotions.AnnularCobordism.IsTame.isOfType`: the components off the levels are spheres.
* `FurtherNotions.AnnularCobordism.cls_mem_of_isTame`: the circles at the levels may be cut.
-/

open Set TopologicalSpace Function Filter Topology Jordan Module
open scoped ContDiff

noncomputable section

namespace FurtherNotions.AnnularCobordism

open DottedSurface

variable {M : Opens ℂ} {C D : Curve M} {k : Type*} [CommRing k]

/-- The height on the compact set `T` has at the points of `E` two pieces above, elsewhere one,
apart from finitely many peaks which are less than `η` below some level of `A`. -/
structure IsTame (A : Set ℝ) (η : ℝ) (E T : Set (ℂ × ℝ)) : Prop where
  isCompact : IsCompact T
  exists_peaks : ∃ D : Set (ℂ × ℝ), D.Finite ∧
    (∀ x ∈ D, IsPeak Prod.snd T x ∧ ∃ a ∈ A, x.2 ∈ Ioo (a - η) a) ∧
    ∀ x ∈ T, x ∉ D → x ∈ E ∧ HasPieces 2 Prod.snd T x ∨
      HasPieces 1 Prod.snd T x ∧ ∃ᶠ y in 𝓝 x, y ∈ T ∧ x.2 < y.2

/-- Cutting a neck at a level of `A` keeps the set tame. -/
theorem IsTame.cut {A : Set ℝ} {η : ℝ} {E T T' : Set (ℂ × ℝ)} (hT : IsTame A η E T)
    (hT' : IsClosed T') {g : ℂ × ℝ → ℂ × ℝ} (hg : IsOpenEmbedding g)
    (hmono : ∀ p q, (g p).2 < (g q).2 ↔ p.2 < q.2) (h₁ : g ⁻¹' T = neck) (h₂ : g ⁻¹' T' = caps)
    (hoff : T \ range g = T' \ range g) {a : ℝ} (ha : a ∈ A)
    (htip : (g (0, -1 / 4)).2 ∈ Ioo (a - η) a) : IsTame A η E T' := by
  set B : Set (ℂ × ℝ) := g '' (Metric.closedBall (0 : ℂ) 2 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2))
  have hB : IsCompact B := ((isCompact_closedBall _ _).prod isCompact_Icc).image hg.continuous
  have hTT : ∀ y ∉ B, y ∈ T' ↔ y ∈ T := fun y hy => by
    by_cases hyg : y ∈ range g
    · obtain ⟨q, rfl⟩ := hyg
      have h3 := mem_caps_iff fun hq => hy (mem_image_of_mem g hq)
      rwa [← h₁, ← h₂] at h3
    · have h3 := Set.ext_iff.1 hoff y
      simp only [Set.mem_sdiff, hyg, not_false_eq_true, and_true] at h3
      exact h3.symm
  have hnear : ∀ x ∉ B, ∀ᶠ y in 𝓝 x, y ∈ T' ↔ y ∈ T := fun x hx =>
    eventually_of_mem (hB.isClosed.isOpen_compl.mem_nhds hx) hTT
  obtain ⟨D, hD, hDp, hDT⟩ := hT.exists_peaks
  refine ⟨(hT.isCompact.union hB).of_isClosed_subset hT' fun y hy => ?_,
    insert (g (0, -1 / 4)) (D \ B), hD.sdiff.insert _, fun x hx => ?_, fun x hx hxD => ?_⟩
  · by_cases hyB : y ∈ B
    · exact Or.inr hyB
    · exact Or.inl ((hTT y hyB).1 hy)
  · rcases hx with rfl | hx
    · refine ⟨?_, a, ha, htip⟩
      rw [IsPeak, ← hg.map_nhds_eq, eventually_map]
      exact isPeak_caps.mono fun q hq h3 h4 => (hmono _ _).2 (hq (h₂ ▸ h3) fun h => h4 (h ▸ rfl))
    · refine ⟨?_, (hDp x hx.1).2⟩
      filter_upwards [(hDp x hx.1).1, hnear x hx.2] with y h3 h4 h5 using h3 (h4.1 h5)
  · by_cases hxB : x ∈ B
    · obtain ⟨q, -, rfl⟩ := hxB
      have hq : q ∈ caps := h₂ ▸ hx
      obtain ⟨h3, h4⟩ := hasPieces_caps hq fun h => hxD (Or.inl (h ▸ rfl))
      refine Or.inr ⟨(hasPieces_comp_iff hg.isInducing (eventually_of_mem
        (hg.isOpen_range.mem_nhds (mem_range_self q)) fun y hy _ => hy)).1 ?_, ?_⟩
      · rw [h₂]
        exact h3.of_lt_iff fun y => hmono q y
      · rw [← hg.map_nhds_eq, frequently_map]
        exact h4.mono fun y hy => ⟨h₂.symm.subset hy.1, (hmono _ _).2 hy.2⟩
    · have hxT := (hTT x hxB).1 hx
      rcases hDT x hxT fun h => hxD (Or.inr ⟨h, hxB⟩) with h3 | h3
      · exact Or.inl ⟨h3.1, h3.2.congr (hnear x hxB)⟩
      · exact Or.inr ⟨h3.1.congr (hnear x hxB), (h3.2.and_eventually (hnear x hxB)).mono
          fun y hy => ⟨hy.2.2 hy.1.1, hy.1.2⟩⟩

/-- The levels `A` separate the heights of the points of `E`, which are not less than `η` below a
level, and the distance of two levels is at least `η`. -/
structure IsSeparating (A : Set ℝ) (η : ℝ) (E : Set (ℂ × ℝ)) : Prop where
  exists_between : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → ∃ a ∈ A, a ∈ Ioo x.2 y.2 ∨ a ∈ Ioo y.2 x.2
  notMem_Ioo : ∀ x ∈ E, ∀ a ∈ A, x.2 ∉ Ioo (a - η) a
  le_sub : ∀ a ∈ A, ∀ a' ∈ A, a < a' → a ≤ a' - η

/-- **The components of a tame surface off the levels are spheres.** -/
theorem IsTame.isOfType {A : Set ℝ} {η : ℝ} {E T : Set (ℂ × ℝ)} (hT : IsTame A η E T)
    (hE : IsSeparating A η E) (hs : IsHypersurface T) (hA : ∀ x ∈ T, x.2 ∉ A) (x : T) :
    Surface.IsOfType (connectedComponent x) 0 0 0 := by
  classical
  have hfin : finrank ℝ (ℂ × ℝ) = 3 := by
    rw [finrank_prod, Complex.finrank_real_complex, finrank_self]
  obtain ⟨g, hg⟩ := hs.exists_isOfType hfin hT.isCompact x
  suffices g = 0 by rwa [this] at hg
  have := hs.locallyConnectedSpace hfin hT.isCompact.isClosed
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT.isCompact
  have : CompactSpace (connectedComponent x) :=
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : PreconnectedSpace (connectedComponent x) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponent
  set j : connectedComponent x → ℂ × ℝ := fun y => y.1.1
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hjT : j ⁻¹' T = univ := eq_univ_of_forall fun y => y.1.2
  have hr : ∀ y, ∀ᶠ z in 𝓝 (j y), z ∈ T → z ∈ range j := fun y => by
    have h1 : connectedComponent x ∈ 𝓝 y.1 := isOpen_connectedComponent.mem_nhds y.2
    rw [nhds_subtype_eq_comap, mem_comap] at h1
    obtain ⟨V, hV, hVx⟩ := h1
    filter_upwards [hV] with z hz hzT using ⟨⟨⟨z, hzT⟩, hVx hz⟩, rfl⟩
  set f : connectedComponent x → ℝ := fun y => (j y).2
  have hf : Continuous f := continuous_snd.comp hj.continuous
  -- the component is on one side of each level
  have hside : ∀ a ∈ A, ∀ y z, f y < a → f z < a := fun a ha y z hy => by
    by_contra hz
    obtain ⟨w, hw⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨y, hy.le⟩ ⟨z, not_lt.1 hz⟩
    exact hA _ w.1.2 (by rw [show w.1.1.2 = a from hw]; exact ha)
  obtain ⟨D, hD, hDp, hDT⟩ := hT.exists_peaks
  have hpiece : ∀ {m : ℕ} {y}, HasPieces m Prod.snd T (j y) → HasPieces m f univ y :=
    fun {m y} h => hjT ▸ (hasPieces_comp_iff hj.isInducing (hr y)).2 h
  have hup : ∀ {y}, HasPieces 1 Prod.snd T (j y) ∧ (∃ᶠ z in 𝓝 (j y), z ∈ T ∧ (j y).2 < z.2) →
      Manifold3.Sweep.HasOnePiece f y ∧ y ∈ closure {z | f y < f z} := fun {y} h => by
    refine ⟨hasOnePiece_iff.2 (hpiece h.1), mem_closure_iff_frequently.2 ?_⟩
    rw [hj.isInducing.nhds_eq_comap, frequently_comap]
    refine (h.2.and_eventually (hr y)).mono fun z hz => ?_
    obtain ⟨w, hw⟩ := hz.2 hz.1.1
    exact ⟨w, hw, by simpa [f, hw] using hz.1.2⟩
  -- at most one point has two pieces above
  have hsub : {y | j y ∈ E}.Subsingleton := fun y hy z hz => by
    by_contra hyz
    obtain ⟨a, ha, h1 | h1⟩ := hE.exists_between _ hy _ hz (hj.injective.ne hyz)
    · exact lt_asymm h1.2 (hside a ha y z h1.1)
    · exact lt_asymm h1.2 (hside a ha z y h1.1)
  set C := hsub.finite.toFinset.filter fun y => Manifold3.Sweep.HasTwoPieces f y
  have hC1 : C.card ≤ 1 := Finset.card_le_one.2 fun y hy z hz =>
    hsub (by simpa using (Finset.mem_filter.1 hy).1) (by simpa using (Finset.mem_filter.1 hz).1)
  have hreg : ∀ y, j y ∉ D → y ∉ C → Manifold3.Sweep.HasOnePiece f y ∧
      y ∈ closure {z | f y < f z} := fun y hy hyC => by
    rcases hDT (j y) y.1.2 hy with h1 | h1
    · exact absurd (Finset.mem_filter.2 ⟨by simpa using h1.1, hasTwoPieces_iff.2 (hpiece h1.2)⟩) hyC
    · exact hup h1
  have hpeak : ∀ y ∈ (hD.preimage hj.injective.injOn).toFinset, IsPeak f univ y := fun y hy => by
    have h1 := hj.continuous.continuousAt.eventually (hDp (j y) (by simpa using hy)).1
    filter_upwards [h1] with z hz _ hzy using hz z.1.2 (hj.injective.ne hzy)
  rcases ((hD.preimage hj.injective.injOn).toFinset).eq_empty_or_nonempty with he | ⟨y₀, hy₀⟩
  · have hno : ∀ y, j y ∉ D := fun y hy =>
      Finset.notMem_empty y (he ▸ by simpa using hy)
    obtain ⟨b, hb⟩ := (isCompact_range hf).bddAbove
    exact eq_zero_of_peaks hf hg _ C hpeak (fun y hy => (Finset.mem_filter.1 hy).2) hC1 (b := b)
      (fun y hy => absurd (hb (mem_range_self y)) (not_le.2 hy)) fun y _ => hreg y (hno y)
  · obtain ⟨-, a, ha, h1⟩ := hDp (j y₀) (by simpa using hy₀)
    have hlt : ∀ y, f y < a := fun y => hside a ha y₀ y h1.2
    refine eq_zero_of_peaks hf hg _ C hpeak (fun y hy => (Finset.mem_filter.1 hy).2) hC1
      (b := a - η) (fun y hy hyD => hreg y (by simpa using hyD) fun hyC => ?_) fun y hy => ?_
    · exact hE.notMem_Ioo (j y) (by simpa using (Finset.mem_filter.1 hyC).1) a ha ⟨hy, hlt y⟩
    · refine hreg y fun hyD => ?_
      obtain ⟨-, a', ha', h2⟩ := hDp (j y) hyD
      rcases lt_trichotomy a a' with h3 | rfl | h3
      · linarith [hE.le_sub a ha a' ha' h3, h2.1, hlt y]
      · exact not_lt.2 hy h2.1
      · linarith [hE.le_sub a' ha' a ha h3, h1.1, hside a' ha' y y₀ h2.2]

/-- Agreement off a window is transitive. -/
theorem DottedSurface.AgreeOff.trans {b : ℂ × ℝ → ℂ × ℝ} {U V W : DottedSurface C D}
    (h : U.AgreeOff b V) (h' : V.AgreeOff b W) : U.AgreeOff b W := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- Surfaces that agree off a smaller window agree off a window. -/
theorem DottedSurface.AgreeOff.mono {b b' : ℂ × ℝ → ℂ × ℝ} {U V : DottedSurface C D}
    (h : U.AgreeOff b V) (hb : range b ⊆ range b') : U.AgreeOff b' V := by
  have key : ∀ {A A' : Set (ℂ × ℝ)}, A \ range b = A' \ range b → A \ range b' = A' \ range b' :=
    fun {A A'} hA => by rw [← union_eq_self_of_subset_left hb, ← sdiff_sdiff, hA, sdiff_sdiff]
  exact ⟨key h.1, key h.2⟩

/-- A window of the whole space may precede a window. -/
theorem IsWindow.precomp {O : Set (ℂ × ℝ)} {b g : ℂ × ℝ → ℂ × ℝ} (hb : IsWindow O b)
    (hg : IsWindow univ g) : IsWindow O (b ∘ g) :=
  hg.comp hb.contDiff hb.injective hb.bijective_fderiv fun q _ =>
    hb.range_subset (mem_range_self q)

/-- A translation of the heights is a window. -/
theorem isWindow_shift (a : ℝ) : IsWindow univ fun q : ℂ × ℝ => (q.1, a + q.2) where
  contDiff := contDiff_fst.prodMk (contDiff_const.add contDiff_snd)
  injective p q h := Prod.ext (Prod.mk.inj h).1 (add_left_cancel (Prod.mk.inj h).2)
  bijective_fderiv q := by
    have h1 : HasFDerivAt (fun q : ℂ × ℝ => (q.1, a + q.2))
        ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod (ContinuousLinearMap.snd ℝ ℂ ℝ)) q :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_add a)
    rw [h1.fderiv, ContinuousLinearMap.fst_prod_snd]
    exact bijective_id
  range_subset := subset_univ _

/-- **Cutting at several levels.**  In the window `b` let the dotted surface `W` have a tame height,
and let it be near each level of `A` the product with disjoint circles.  Its class lies in each
submodule that contains the classes of the surfaces with a tame height which agree with `W` off the
window and have no points on these levels. -/
theorem cls_mem_of_isTame (S : Submodule k (Mor k C D)) {b : ℂ × ℝ → ℂ × ℝ}
    (hb : IsWindow (slab M) b) (A : Finset ℝ) {η : ℝ} {E : Set (ℂ × ℝ)}
    (hA : ∀ a ∈ A, ∀ a' ∈ A, a < a' → a ≤ a' - η) (W : DottedSurface C D)
    (hS : ∀ V : DottedSurface C D, W.AgreeOff b V → IsTame A η E (b ⁻¹' V.carrier) →
      (∀ q, b q ∈ V.carrier → q.2 ∉ A) → cls k V ∈ S)
    (hW : IsTame A η E (b ⁻¹' W.carrier)) {𝒞 : ℝ → Set (Set ℂ)} (hf : ∀ a ∈ A, (𝒞 a).Finite)
    (hd : ∀ a ∈ A, (𝒞 a).PairwiseDisjoint id) (h : ∀ a ∈ A, ∀ K ∈ 𝒞 a, IsSmoothCircle K) {δ : ℝ}
    (hδ : 0 < δ) (hδη : 2 * δ ≤ η)
    (hprod : ∀ a ∈ A, IsProductNear (fun q => b (q.1, a + q.2)) (⋃₀ 𝒞 a) δ W) : cls k W ∈ S := by
  classical
  induction hn : ∑ a ∈ A, (𝒞 a).ncard generalizing 𝒞 W δ with
  | zero =>
    refine hS W ⟨rfl, rfl⟩ hW fun q hq hqA => ?_
    have h1 := (hprod q.2 hqA q.1 0 (by simpa using hδ)).1
    rw [(ncard_eq_zero (hf _ hqA)).1 (Finset.sum_eq_zero_iff.1 hn _ hqA)] at h1
    simp [hq] at h1
  | succ n ih =>
    obtain ⟨a, ha, han⟩ : ∃ a ∈ A, (𝒞 a).ncard ≠ 0 := by
      by_contra! h0
      rw [Finset.sum_eq_zero h0] at hn
      exact absurd hn (by simp)
    obtain ⟨K, hK, hKd⟩ := exists_innermost (hf a ha) (nonempty_of_ncard_ne_zero han) (hd a ha)
      (h a ha)
    have hcl : IsClosed (⋃₀ (𝒞 a \ {K})) := (isCurveAt_sUnion (hf a ha).sdiff
      ((hd a ha).subset sdiff_subset) fun L hL => h a ha L hL.1).1.isClosed
    have hU : ⋃₀ 𝒞 a = ⋃₀ (𝒞 a \ {K}) ∪ K := by
      rw [union_comm _ K, ← sUnion_insert K, insert_sdiff_singleton, insert_eq_of_mem hK]
    have hWa := hprod a ha
    rw [hU] at hWa
    have hba : IsWindow (slab M) fun q => b (q.1, a + q.2) := hb.precomp (isWindow_shift a)
    obtain ⟨φ, δ', hf', hδ', hδδ, -, hfW⟩ := exists_discWindow (C := C) (D := D) hba hcl
      (h a ha K hK) hKd hδ
    obtain ⟨hneck, hcut⟩ := hfW W hWa
    -- the window in the coordinates of `b`
    set g : ℂ × ℝ → ℂ × ℝ := fun q => (φ q.1, a + δ / 2 * Real.arctan q.2)
    have hbg : neckWindow (fun q => b (q.1, a + q.2)) φ δ = b ∘ g := rfl
    rw [hbg] at hf' hneck hcut
    have hg : IsOpenEmbedding g := .of_comp g hb.isOpenEmbedding hf'.isOpenEmbedding
    have hgt : ∀ q, |(g q).2 - a| < δ := fun q => by
      rw [show (g q).2 - a = δ / 2 * Real.arctan q.2 from add_sub_cancel_left _ _]
      exact abs_mul_arctan_lt hδ q.2
    have key : ∀ (V : DottedSurface C D) (p : ℂ × ℝ), 1 / 8 < |p.2| → V.LooksLike (b ∘ g) caps {p} →
        W.AgreeOff (b ∘ g) V → cls k V ∈ S := fun V p hp hV hWV => by
      have hWVb : W.AgreeOff b V := hWV.mono (range_comp_subset_range g b)
      have hoff : ∀ q ∉ range g, (b q ∈ V.carrier ↔ b q ∈ W.carrier) ∧
          (b q ∈ V.dots ↔ b q ∈ W.dots) := fun q hq => by
        have hq' : b q ∉ range (b ∘ g) := fun ⟨r, hr⟩ => hq ⟨r, hb.injective hr⟩
        have h1 := Set.ext_iff.1 hWV.1 (b q)
        have h2 := Set.ext_iff.1 hWV.2 (b q)
        simp only [Set.mem_sdiff, hq', not_false_eq_true, and_true] at h1 h2
        exact ⟨h1.symm, h2.symm⟩
      have hup : ∀ a' ∈ A, Function.update 𝒞 a (𝒞 a \ {K}) a' ⊆ 𝒞 a' := fun a' _ => by
        rcases eq_or_ne a' a with rfl | hne
        · rw [Function.update_self]
          exact sdiff_subset
        · rw [Function.update_of_ne hne]
      refine ih V (fun U hU => hS U (hWVb.trans hU)) ?_
        (𝒞 := Function.update 𝒞 a (𝒞 a \ {K})) (fun a' ha' => (hf a' ha').subset (hup a' ha'))
        (fun a' ha' => (hd a' ha').subset (hup a' ha'))
        (fun a' ha' L hL => h a' ha' L (hup a' ha' hL))
        hδ' (by linarith) (fun a' ha' => ?_) ?_
      · refine hW.cut (V.isClosed.preimage hb.contDiff.continuous) hg (fun p q => ?_) hneck.1 hV.1
          ?_ ha ?_
        · show a + δ / 2 * Real.arctan p.2 < a + δ / 2 * Real.arctan q.2 ↔ _
          rw [add_lt_add_iff_left, mul_lt_mul_iff_right₀ (half_pos hδ),
            Real.arctan_strictMono.lt_iff_lt]
        · ext q
          exact and_congr_left fun hq => (hoff q hq).1.symm
        · have h1 := abs_lt.1 (hgt (0, -1 / 4))
          refine ⟨by linarith, ?_⟩
          show a + δ / 2 * Real.arctan (-1 / 4) < a
          have h2 : Real.arctan (-1 / 4) < 0 := by
            rw [← Real.arctan_zero]
            exact Real.arctan_strictMono (by norm_num)
          nlinarith
      · rcases eq_or_ne a' a with rfl | hne
        · rw [Function.update_self]
          exact hcut V p hp hV hWV
        · rw [Function.update_of_ne hne]
          intro x s hs
          have h1 : (x, a' + s) ∉ range g := fun ⟨q, hq⟩ => by
            have h2 := abs_lt.1 (hgt q)
            have h3 := abs_lt.1 hs
            rw [hq] at h2
            rcases lt_or_gt_of_ne hne with h4 | h4
            · linarith [hA a' ha' a ha h4, h2.1, h3.2]
            · linarith [hA a ha a' ha' h4, h2.2, h3.1]
          have h2 := hprod a' ha' x s (hs.trans hδδ)
          exact ⟨(hoff _ h1).1.trans h2.1, fun h3 => h2.2 ((hoff _ h1).2.1 h3)⟩
      · rw [← Finset.add_sum_erase _ _ ha, Function.update_self, ncard_sdiff_singleton_of_mem hK]
        rw [← Finset.add_sum_erase _ _ ha] at hn
        have h1 : ∑ x ∈ A.erase a, (Function.update 𝒞 a (𝒞 a \ {K}) x).ncard =
            ∑ x ∈ A.erase a, (𝒞 x).ncard := Finset.sum_congr rfl fun x hx => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
        omega
    obtain ⟨W₁, W₂, h₁, h₂, a₁, a₂, hsum⟩ := exists_neckCut (k := k) W hf' hneck capCentre_mem.1
      (by norm_num) capCentre_mem.2 (by norm_num)
    rw [hsum]
    exact S.add_mem (key W₁ _ (by norm_num) h₁ a₁) (key W₂ _ (by norm_num) h₂ a₂)

end FurtherNotions.AnnularCobordism
