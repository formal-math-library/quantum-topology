/-
The crossings of the trajectories from the ends of a region in normal position.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.StraightEnds
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.HeightPoint
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.PieceFunction
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Curves
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Sides

/-!
# The ends of a region in normal position

The trajectories from the sutures at which a region in normal position ends cross the surface in
the annuli.  Over the angles between neighbouring edges the crossings form an arc of the trace of
the surface on an annulus, from `R₊` at an edge `A` to `R₋` at an edge `B`; so neighbouring edges
are of different kinds.  Over a whole end they would form a boundary curve of the surface in the
open annulus, and a good surface has none.

## Main results

* `Sutured.BalancedDiagram.IsAdaptedTo.not_same_kind`: neighbouring edges are of different kinds.
* `Sutured.BalancedDiagram.IsAdaptedTo.inside_ne_univ`: the region contains no whole end.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology Manifold FarFloer.Sutured

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ}

/-- The trajectory from a point of a suture stays in the annuli. -/
theorem mem_annuli_of_reaches_suture {i : Fin γ.numAnnuli} {z : Circle} {t : ℝ} {w : M}
    (h : CurveReaches D.field (γ.suture i z) t w) : w ∈ γ.annuli := by
  have hgl := D.isGradientLike
  have hb := hgl.2.2.2.2.2.2.1
  have h0 : D.height (γ.suture i z) = 0 := hb.2.2.2 i z
  have hq : D.field (γ.suture i z) ≠ 0 := field_ne_zero_of_height_eq_zero h0
  obtain ⟨c, hc, hc0, hct⟩ := id h
  -- before the last time the height is not extreme
  have hann : ∀ s ∈ uIcc 0 t, s ≠ t → c s ∈ γ.annuli := fun s hs hst => by
    have hs' : CurveReaches D.field (γ.suture i z) s (c s) :=
      ⟨c, hc.mono (uIcc_subset_uIcc_left hs), hc0, rfl⟩
    have hlt : |D.height (c s)| < 1 := by
      rcases mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h3 := height_lt_of_reaches_of_lt hq (lt_of_le_of_ne h2 hst) hs' h
        have h4 : 0 ≤ D.height (c s) := by
          rcases h1.eq_or_lt with h5 | h5
          · rw [← h5, hc0, h0]
          · exact h0 ▸ (height_lt_of_reaches h5 hq hs').le
        exact abs_lt.2 ⟨by linarith, h3.trans_le (hb.1 w).2⟩
      · have h3 := height_lt_of_reaches_of_lt hq (lt_of_le_of_ne h1 hst.symm) h hs'
        have h4 : D.height (c s) ≤ 0 := by
          rcases h2.eq_or_lt with h5 | h5
          · rw [h5, hc0, h0]
          · have h6 : CurveReaches D.field (γ.suture i z) 0 (γ.suture i z) :=
              ⟨c, hc.mono (by rw [uIcc_self]; exact singleton_subset_iff.2 left_mem_uIcc), hc0, hc0⟩
            exact h0 ▸ (height_lt_of_reaches_of_lt hq h5 hs' h6).le
        exact abs_lt.2 ⟨(hb.1 w).1.trans_lt h3, by linarith⟩
    have hbd : c s ∈ (𝓡∂ 3).boundary M := by
      have := mem_interior_iff_of_reaches hs' (by rw [h0]; norm_num) hlt
      rw [← ModelWithCorners.compl_interior] at *
      exact fun hi => (ModelWithCorners.compl_interior (I := 𝓡∂ 3) (M := M)).superset
        (γ.collar_subset i (mem_range_self _)) (this.2 hi)
    obtain ⟨j, x, r, hr, hjx⟩ := hgl.mem_annulus_of_boundary D.tori_eq_empty hbd hlt.ne
    exact mem_iUnion.2 ⟨j, (x, r), Ioo_subset_Icc_self hr, hjx⟩
  rcases eq_or_ne t 0 with rfl | ht
  · rw [← hct, hc0]
    exact mem_iUnion.2 ⟨i, (z, 0), by norm_num, rfl⟩
  rw [← hct]
  have hcl : t ∈ closure (uIcc 0 t \ {t}) := by
    rcases ht.lt_or_gt with h1 | h1
    · have h2 : Ioo t 0 ⊆ uIcc 0 t \ {t} := fun s hs =>
        ⟨mem_uIcc.2 (Or.inr ⟨hs.1.le, hs.2.le⟩), hs.1.ne'⟩
      exact closure_mono h2 (by rw [closure_Ioo h1.ne]; exact left_mem_Icc.2 h1.le)
    · have h2 : Ioo 0 t ⊆ uIcc 0 t \ {t} := fun s hs =>
        ⟨mem_uIcc.2 (Or.inl ⟨hs.1.le, hs.2.le⟩), hs.2.ne⟩
      exact closure_mono h2 (by rw [closure_Ioo h1.ne]; exact right_mem_Icc.2 h1.le)
  have hsub : c '' (uIcc 0 t \ {t}) ⊆ γ.annuli := image_subset_iff.2 fun s hs => hann s hs.1 hs.2
  exact closure_minimal hsub GoodSurface.isClosed_annuli
    (((hc.continuousOn t right_mem_uIcc).mono sdiff_subset).mem_closure_image hcl)

/-- A connected part of the annuli lies in one annulus. -/
theorem subset_annulus {K : Set M} (hK : IsPreconnected K) (hs : K ⊆ γ.annuli) {q : M}
    (hq : q ∈ K) {i : Fin γ.numAnnuli} (hi : q ∈ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) :
    K ⊆ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := by
  have hcl : ∀ j, IsClosed (γ.collar j '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) := fun j => by
    rw [show {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1 : ℝ) 1 by ext p; simp]
    exact ((isCompact_univ.prod isCompact_Icc).image (γ.collar j).contMDiff.continuous).isClosed
  have heq : ∀ {j k : Fin γ.numAnnuli} {p : M}, j ≠ k →
      p ∈ γ.collar j '' {p | p.2 ∈ Icc (-1 : ℝ) 1} →
      p ∉ γ.collar k '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := fun hjk hj hk =>
    disjoint_left.1 (γ.collar_disjoint hjk) (image_subset_range _ _ hj) (image_subset_range _ _ hk)
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hK _
    (⋃ j : {j // j ≠ i}, γ.collar j '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) (hcl i)
    (isClosed_iUnion_of_finite fun j => hcl j) (fun p hp => ?_) ?_).resolve_right fun h => ?_
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hs hp)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)
  · refine eq_empty_of_forall_notMem fun p ⟨_, hp, hp'⟩ => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp'
    exact heq j.2 hj hp
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (h hq)
    exact heq j.2 hj hi

/-- A circle in the trace of a surface on the annuli misses `R₊` and `R₋`. -/
theorem notMem_surfaceR_of_circle {S : DecomposingSurface γ} {K : Set M} (e : K ≃ₜ Circle)
    (hK : K ⊆ S.carrier ∩ γ.annuli) {q : M} (hq : q ∈ K) : q ∉ γ.surfaceR := by
  obtain ⟨τ, hτ⟩ := Circle.exp_surjective (e ⟨q, hq⟩)
  have h := GoodSurface.notMem_surfaceR_of_path S (a := τ - 1) (b := τ + 1) (τ := τ)
    ⟨by linarith, by linarith⟩ (c := fun s => ((e.symm (Circle.exp s) : K) : M))
    (continuous_subtype_val.comp (e.symm.continuous.comp Circle.exp.continuous)).continuousOn
    (fun s hs s' hs' hss => Circle.exp_injOn_Icc (by linarith [Real.two_le_pi])
      (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hs') (e.symm.injective (Subtype.ext hss)))
    fun s _ => hK (e.symm _).2
  simpa only [hτ, e.symm_apply_apply] using h

variable {C : SurfaceCut D.Surface} {S : DecomposingSurface γ} (ha : D.IsAdaptedTo C S)

include ha

namespace IsAdaptedTo

/-- **The crossings from an end.**  The trajectories from the points of a suture at which the region
ends cross the surface in the annuli, on `R₊` at an edge `A` and on `R₋` at an edge `B`. -/
theorem exists_endCrossings (G : StraightEnds C (Fin γ.numAnnuli)) {i : Fin γ.numAnnuli} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (hG : ∀ θ : ℝ, Tendsto (fun z => D.inclusion (G.collars.map i z))
      (𝓝[Surface.collarStrip] (θ * Complex.I)) (𝓝 (γ.collar i (Circle.exp (σ * θ), 0)))) :
    ∃ y : ℝ → M, ContinuousOn y (closure (G.inside i)) ∧
      (∀ θ ∈ closure (G.inside i), y θ ∈ S.carrier ∩ γ.annuli) ∧
      (∀ θ ∈ closure (G.inside i), ∀ θ' ∈ closure (G.inside i),
        y θ = y θ' ↔ Circle.exp θ = Circle.exp θ') ∧
      ∀ c θ, (∃ x ∈ G.line c i, Circle.exp θ = Circle.exp x) →
        y θ ∈ bif c then γ.rPlus else γ.rMinus := by
  set q : ℝ → M := fun θ => γ.suture i (Circle.exp (σ * θ))
  have hqc : Continuous q := (γ.collar i).contMDiff.continuous.comp
    ((Circle.exp.continuous.comp (continuous_const.mul continuous_id)).prodMk continuous_const)
  have hq0 : ∀ θ, D.height (q θ) = 0 := fun θ => D.isGradientLike.2.2.2.2.2.2.1.2.2.2 _ _
  have hexp : ∀ θ θ' : ℝ, Circle.exp (σ * θ) = Circle.exp (σ * θ') ↔
      Circle.exp θ = Circle.exp θ' := fun θ θ' => by
    rcases hσ with rfl | rfl
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, Circle.exp_neg, Circle.exp_neg, inv_inj]
  -- the vertical line over an angle
  have hline : ∀ θ : ℝ, ∃ l : Filter ℂ, l.NeBot ∧
      (∀ᶠ z in l, z ∈ Surface.collarStrip ∧ z.im = θ) ∧
      Tendsto (fun z => D.inclusion (G.collars.map i z)) l (𝓝 (q θ)) := fun θ => by
    have h1 : Tendsto (fun r : ℝ => (r : ℂ) + θ * Complex.I) (𝓝[>] 0) (𝓝 (θ * Complex.I)) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0, (r : ℂ) + θ * Complex.I ∈ Surface.collarStrip :=
      (show ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsGT one_pos).mono fun r hr => by
        show ((r : ℂ) + θ * Complex.I).re ∈ Ioo 0 1
        simpa using hr
    refine ⟨map (fun r : ℝ => (r : ℂ) + θ * Complex.I) (𝓝[>] 0), inferInstance, ?_,
      (hG θ).mono_left (tendsto_nhdsWithin_iff.2 ⟨h1, h2⟩)⟩
    rw [eventually_map]
    exact h2.mono fun r hr => ⟨hr, by simp⟩
  have hcl : ∀ θ ∈ closure (G.inside i), q θ ∈ closure (D.inclusion '' C.region) := fun θ hθ => by
    obtain ⟨l, hl, hlθ, hlim⟩ := hline θ
    exact mem_closure_of_tendsto hlim (hlθ.mono fun z hz => mem_image_of_mem _
      ((G.mem_region i z hz.1).2 (hz.2.symm ▸ hθ)))
  obtain ⟨B, hB⟩ := ha.exists_crossing_of_mem_closure
  have : Nonempty M := ⟨q 0⟩
  choose! t ht y hy hr using fun θ (hθ : θ ∈ closure (G.inside i)) => hB _ (hcl θ hθ)
  refine ⟨y, fun θ hθ => ?_, fun θ hθ => ⟨hy θ hθ, mem_annuli_of_reaches_suture (hr θ hθ)⟩,
    fun θ hθ θ' hθ' => ⟨fun h => ?_, fun h => ?_⟩, fun c θ hc => ?_⟩
  · exact (ha.tendsto_crossing (eventually_nhdsWithin_of_forall fun θ' hθ' =>
      ⟨hcl θ' hθ', hy θ' hθ', hr θ' hθ'⟩) (hqc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hy θ hθ) (hr θ hθ)).2
  · have h1 := (eq_of_reaches_level (hq0 θ) (hq0 θ')
      ((h ▸ hr θ hθ).trans D.isGradientLike.1 (hr θ' hθ').symm)).2
    exact (hexp θ θ').1 (Prod.mk.inj ((γ.collar_isEmbedding i).injective h1)).1
  · have h1 : q θ = q θ' := congrArg (γ.suture i) ((hexp θ θ').2 h)
    exact (ha.crossing_unique (hy θ hθ) (hy θ' hθ') (hr θ hθ) (h1 ▸ hr θ' hθ')).2
  · have hθ : θ ∈ closure (G.inside i) :=
      frontier_subset_closure ((G.frontier_inside i θ).2 ⟨c, hc⟩)
    obtain ⟨l, hl, hlθ, hlim⟩ := hline θ
    have hedge : ∀ p ∈ edgeOf C c, p ∈ C.region ∧ ∃ a : ℝ × M, a.2 ∈ S.carrier ∧
        CurveReaches D.field (D.inclusion p) a.1 a.2 ∧ a.2 ∈ bif c then γ.rPlus else γ.rMinus := by
      have hsub : C.edgeA ∪ C.edgeB ⊆ C.region :=
        ha.frontier_eq ▸ C.isClosed_region.frontier_subset
      intro p hp
      cases c
      · obtain ⟨a, har, -, haS, haR⟩ := ha.begins_edgeB p hp
        exact ⟨hsub (Or.inr hp), a, haS, har, haR⟩
      · obtain ⟨a, har, -, haS, haR⟩ := ha.ends_edgeA p hp
        exact ⟨hsub (Or.inl hp), a, haS, har, haR⟩
    choose! hreg a haS har hah using hedge
    have hin : ∀ᶠ z in l, G.collars.map i z ∈ edgeOf C c := hlθ.mono fun z hz =>
      (G.mem_edge c i z hz.1).2 (hz.2.symm ▸ hc)
    have h1 := (ha.tendsto_crossing (hin.mono fun z hz =>
      ⟨subset_closure (mem_image_of_mem _ (hreg _ hz)), haS _ hz, har _ hz⟩) hlim
      (hy θ hθ) (hr θ hθ)).2
    have hclosed : IsClosed (bif c then γ.rPlus else γ.rMinus) := by
      cases c
      exacts [γ.isClosed_rMinus, γ.isClosed_rPlus]
    exact hclosed.mem_of_tendsto h1 (hin.mono fun z hz => hah _ hz)

/-- **Neighbouring edges are of different kinds.** -/
theorem not_same_kind (G : StraightEnds C (Fin γ.numAnnuli)) {i : Fin γ.numAnnuli} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (hG : ∀ θ : ℝ, Tendsto (fun z => D.inclusion (G.collars.map i z))
      (𝓝[Surface.collarStrip] (θ * Complex.I)) (𝓝 (γ.collar i (Circle.exp (σ * θ), 0))))
    {a b : ℝ} (hab : a < b) (hb : b < a + 2 * Real.pi) (hin : Ioo a b ⊆ G.inside i) {c : Bool}
    (hca : ∃ x ∈ G.line c i, Circle.exp a = Circle.exp x) :
    ¬ ∃ x ∈ G.line c i, Circle.exp b = Circle.exp x := fun hcb => by
  obtain ⟨y, hyc, hyS, hyi, hyR⟩ := ha.exists_endCrossings G hσ hG
  have hcl : Icc a b ⊆ closure (G.inside i) := by
    rw [← closure_Ioo hab.ne]
    exact closure_mono hin
  have hne : y a ≠ y b := fun h => hab.ne (Circle.exp_injOn_Icc (by linarith)
    (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le)
    ((hyi a (hcl (left_mem_Icc.2 hab.le)) b (hcl (right_mem_Icc.2 hab.le))).1 h))
  have hY : IsPreconnected (y '' Icc a b) := isPreconnected_Icc.image y (hyc.mono hcl)
  have hYa : y a ∈ y '' Icc a b := mem_image_of_mem y (left_mem_Icc.2 hab.le)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hyS a (hcl (left_mem_Icc.2 hab.le))).2
  have hYj := subset_annulus hY (image_subset_iff.2 fun θ hθ => (hyS θ (hcl hθ)).2) hYa hj
  set T := S.tube '' {p | p.2 = 0} ∩ γ.collar j '' {p | p.2 ∈ Icc (-1 : ℝ) 1}
  have hYT : y '' Icc a b ⊆ T := fun q hq => ⟨by
    obtain ⟨θ, hθ, rfl⟩ := hq
    exact (hyS θ (hcl hθ)).1, hYj hq⟩
  set K := connectedComponentIn T (y a)
  have hKT : K ⊆ S.carrier ∩ γ.annuli := fun q hq =>
    ⟨(connectedComponentIn_subset _ _ hq).1,
      mem_iUnion.2 ⟨j, (connectedComponentIn_subset _ _ hq).2⟩⟩
  have hYK : y '' Icc a b ⊆ K := hY.subset_connectedComponentIn hYa hYT
  have hKb : y b ∈ K := hYK (mem_image_of_mem y (right_mem_Icc.2 hab.le))
  have hsurf : ∀ q, q ∈ (bif c then γ.rPlus else γ.rMinus) → q ∈ γ.surfaceR := fun q hq => by
    cases c
    exacts [Or.inr hq, Or.inl hq]
  rcases S.isDecomposingTube.2.2.2.2.2.2 j (y a) (hYT hYa) with ⟨⟨h, z, z', h0, h1⟩, -⟩ | hcirc
  swap
  · obtain ⟨e⟩ := hcirc.1
    exact notMem_surfaceR_of_circle e hKT (hYK hYa) (hsurf _ (hyR c a hca))
  -- on an arc only the end points are on an edge
  have hend : ∀ s : unitInterval, (h s : M) ∈ γ.surfaceR → s = 0 ∨ s = 1 := fun s hs => by
    by_contra hcon
    push Not at hcon
    refine GoodSurface.notMem_surfaceR_of_path S (a := 0) (b := 1) (τ := s)
      ⟨lt_of_le_of_ne s.2.1 fun h => hcon.1 (Subtype.ext h.symm),
        lt_of_le_of_ne s.2.2 fun h => hcon.2 (Subtype.ext h)⟩
      (c := fun r => (h (projIcc 0 1 zero_le_one r) : M))
      (continuous_subtype_val.comp (h.continuous.comp continuous_projIcc)).continuousOn
      (fun r hr r' hr' hrr => ?_) (fun r _ => hKT (h _).2) ?_
    · have h2 := h.injective (Subtype.ext hrr)
      exact (strictMonoOn_projIcc zero_le_one).injOn (Ioo_subset_Icc_self hr)
        (Ioo_subset_Icc_self hr') h2
    · simpa only [projIcc_val] using hs
  have ha' := hend (h.symm ⟨y a, hYK hYa⟩) (by rw [h.apply_symm_apply]; exact hsurf _ (hyR c a hca))
  have hb' := hend (h.symm ⟨y b, hKb⟩) (by rw [h.apply_symm_apply]; exact hsurf _ (hyR c b hcb))
  have hm : (h 0 : M) ∈ γ.rMinus := by rw [h0, γ.mem_rMinus_iff]
  have hp : (h 1 : M) ∈ γ.rPlus := by rw [h1, γ.mem_rPlus_iff]
  have key : ∀ p p' : M, p ∈ γ.rMinus → p' ∈ γ.rPlus → p ∈ (bif c then γ.rPlus else γ.rMinus) →
      p' ∉ (bif c then γ.rPlus else γ.rMinus) := fun p p' hp hp' h h' => by
    cases c
    exacts [disjoint_left.1 γ.disjoint_rPlus_rMinus hp' h',
      disjoint_left.1 γ.disjoint_rPlus_rMinus h hp]
  rw [h.symm_apply_eq, h.symm_apply_eq] at ha' hb'
  rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
  · exact hne (congrArg Subtype.val (ha'.trans hb'.symm))
  · exact key _ _ hm hp (ha' ▸ hyR c a hca) (hb' ▸ hyR c b hcb)
  · exact key _ _ hm hp (hb' ▸ hyR c b hcb) (ha' ▸ hyR c a hca)
  · exact hne (congrArg Subtype.val (ha'.trans hb'.symm))

/-- **A region under a good surface contains no whole end.** -/
theorem inside_ne_univ (hS : S.IsGood) (G : StraightEnds C (Fin γ.numAnnuli))
    {i : Fin γ.numAnnuli} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hG : ∀ θ : ℝ, Tendsto (fun z => D.inclusion (G.collars.map i z))
      (𝓝[Surface.collarStrip] (θ * Complex.I)) (𝓝 (γ.collar i (Circle.exp (σ * θ), 0)))) :
    G.inside i ≠ univ := fun hu => by
  obtain ⟨y, hyc, hyS, hyi, -⟩ := ha.exists_endCrossings G hσ hG
  simp only [hu, closure_univ, mem_univ, forall_const] at hyc hyS hyi
  rw [continuousOn_univ] at hyc
  -- the crossings form a circle
  have hq : IsQuotientMap Circle.exp := isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap
    Circle.exp.continuous Circle.exp_surjective
  set g : Circle → M := fun z => y (Complex.arg z)
  have hg : ∀ θ, g (Circle.exp θ) = y θ := fun θ => (hyi _ _).2 (Circle.exp_arg _)
  have hgc : Continuous g := hq.continuous_iff.2 ((funext hg : g ∘ Circle.exp = y) ▸ hyc)
  have hgi : Injective g := fun z z' h => by
    rw [← Circle.exp_arg z, ← Circle.exp_arg z']
    exact (hyi _ _).1 h
  let e : range g ≃ₜ Circle := (hgc.isClosedEmbedding hgi).isEmbedding.toHomeomorph.symm
  have hK : range g ⊆ S.carrier ∩ γ.annuli := by
    rintro _ ⟨z, rfl⟩
    exact hyS _
  have hbd : range g ⊆ S.carrier ∩ (𝓡∂ 3).boundary M := fun q hq => ⟨(hK hq).1, by
    obtain ⟨j, p, -, rfl⟩ := mem_iUnion.1 (hK hq).2
    exact γ.collar_subset j (mem_range_self p)⟩
  obtain ⟨x, hx⟩ := (GoodSurface.range_curvePoint S).superset (hbd (mem_range_self 1))
  have hx' : GoodSurface.curvePoint S x ∈ range g := hx ▸ mem_range_self 1
  have he := GoodSurface.eq_curve_of_homeomorph_circle S e
    (GoodSurface.subset_curve S (isPreconnected_range hgc) hbd hx')
  have hgood := ((GoodSurface.isGood_iff_badCurves_eq_empty S).1 hS).2
  obtain ⟨⟨q, hq, hqR⟩, -⟩ := not_not.1 fun h => eq_empty_iff_forall_notMem.1 hgood _ ⟨x, rfl, h⟩
  exact notMem_surfaceR_of_circle e hK (he.superset hq) (Or.inl hqR)

end IsAdaptedTo

end Sutured.BalancedDiagram
