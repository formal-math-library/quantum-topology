/-
Balanced diagrams of a connected manifold have connected surfaces.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Sutured.DiagramOfField.Reach
import Canon.Lemmas.Sutured.Moves.IsotopedDiagram

/-!
# The surface of a diagram of a connected manifold

Along a height flow with no zero on the middle level, the points whose orbits meet that level
form an open set, and crossing retracts it onto the level.  When every level has only finitely
many other points, that open set is connected whenever the manifold is, so the middle level is
connected.  For a balanced diagram the other points lie on the orbits that tend to a lower zero
or come from an upper one, two for each zero on a level, so the surface of every balanced
diagram of a connected manifold is connected.

## Main results

* `Sutured.IsHeightFlow.isConnected_middle_level`
* `Sutured.BalancedDiagram.connectedSpace_surface`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Sutured

/-- A subset with small preconnected nonempty traces near all points of a preconnected set
containing it is preconnected. -/
private theorem isPreconnected_of_small_traces {X : Type*} [TopologicalSpace X] {C G : Set X}
    (hC : IsPreconnected C) (hGC : G ⊆ C)
    (hloc : ∀ z ∈ C, ∀ O ∈ 𝓝 z,
      ∃ N ∈ 𝓝 z, N ⊆ O ∧ (N ∩ G).Nonempty ∧ IsPreconnected (N ∩ G)) : IsPreconnected G := by
  intro U V hU hV hcov hGU hGV
  have hdense : C ⊆ closure (G ∩ U) ∪ closure (G ∩ V) := fun z hz => by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_left.2 hcov]
    refine mem_closure_iff_nhds.2 fun O hO => ?_
    obtain ⟨N, -, hNO, ⟨y, hyN, hyG⟩, -⟩ := hloc z hz O hO
    exact ⟨y, hNO hyN, hyG⟩
  obtain ⟨z, hzC, hzU, hzV⟩ := isPreconnected_closed_iff.1 hC _ _ isClosed_closure isClosed_closure
    hdense (hGU.mono fun y hy => ⟨hGC hy.1, subset_closure hy⟩)
    (hGV.mono fun y hy => ⟨hGC hy.1, subset_closure hy⟩)
  obtain ⟨N, hN, -, -, hNG⟩ := hloc z hzC univ univ_mem
  obtain ⟨a, ha, haG, haU⟩ := mem_closure_iff_nhds.1 hzU N hN
  obtain ⟨b, hb, hbG, hbV⟩ := mem_closure_iff_nhds.1 hzV N hN
  exact (hNG U V hU hV (fun y hy => hcov hy.2) ⟨a, ⟨ha, haG⟩, haU⟩ ⟨b, ⟨hb, hbG⟩, hbV⟩).mono
    fun y hy => ⟨hy.1.2, hy.2⟩

/-- An open subset of the product of an interval and a disc that contains all but finitely many
points at each time is preconnected. -/
private theorem isPreconnected_of_finite_slices {I : Set ℝ} (hI : IsPreconnected I) {z₀ : ℂ}
    {r : ℝ} {G : Set (ℝ × ℂ)} (hG : IsOpen G) (hsub : G ⊆ I ×ˢ ball z₀ r)
    (hfin : ∀ t ∈ I, (ball z₀ r \ {z | (t, z) ∈ G}).Finite) : IsPreconnected G := by
  have hslice : ∀ t ∈ I, IsPreconnected ((fun z => (t, z)) '' {z | (t, z) ∈ G}) := fun t ht => by
    have h1 : IsPreconnected (ball z₀ r \ (ball z₀ r \ {z | (t, z) ∈ G})) :=
      Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) (by simp [Complex.rank_real_complex])
        isOpen_ball (convex_ball _ _).isPreconnected
        (fun _ _ => BoundarylessManifold.isInteriorPoint) (hfin t ht)
    rw [sdiff_sdiff_right_self,
      inter_eq_right.2 (fun z hz => (hsub hz).2 : {z | (t, z) ∈ G} ⊆ ball z₀ r)] at h1
    exact h1.image _ (Continuous.prodMk_right t).continuousOn
  intro U V hU hV hcov ⟨p, hpG, hpU⟩ ⟨q, hqG, hqV⟩
  have hcovI : I ⊆ Prod.fst '' (G ∩ U) ∪ Prod.fst '' (G ∩ V) := fun t ht => by
    obtain ⟨z, hz⟩ : ∃ z, (t, z) ∈ G := by
      by_contra hno
      have hinf : (ball z₀ r).Infinite := by
        have hr : z₀ ∈ ball z₀ r := mem_ball_self ((dist_nonneg).trans_lt (hsub hpG).2)
        exact infinite_of_mem_nhds z₀ (isOpen_ball.mem_nhds hr)
      exact hinf ((hfin t ht).subset fun z hz => ⟨hz, fun h => hno ⟨z, h⟩⟩)
    exact (hcov hz).imp (fun h => ⟨_, ⟨hz, h⟩, rfl⟩) fun h => ⟨_, ⟨hz, h⟩, rfl⟩
  obtain ⟨t, ht, ⟨⟨s, a⟩, ha, rfl⟩, ⟨⟨s', b⟩, hb, hbs⟩⟩ := hI _ _
    (isOpenMap_fst _ (hG.inter hU)) (isOpenMap_fst _ (hG.inter hV)) hcovI
    ⟨p.1, (hsub hpG).1, p, ⟨hpG, hpU⟩, rfl⟩ ⟨q.1, (hsub hqG).1, q, ⟨hqG, hqV⟩, rfl⟩
  obtain rfl : s' = s := hbs
  refine (hslice s' ht U V hU hV (image_subset_iff.2 fun z hz => hcov hz)
    ⟨_, ⟨a, ha.1, rfl⟩, ha.2⟩ ⟨_, ⟨b, hb.1, rfl⟩, hb.2⟩).mono ?_
  rintro _ ⟨⟨z, hz, rfl⟩, h⟩
  exact ⟨hz, h⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

namespace IsHeightFlow

variable {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}

/-- The middle level of a height flow on a connected manifold is connected, when it has no zero,
the zeros inside are finitely many and each level has finitely many points that are no zeros and
whose orbits miss the middle one. -/
theorem isConnected_middle_level [ConnectedSpace M] (h : IsHeightFlow v g Θ)
    (hZ : {q | q ∈ (𝓡∂ 3).interior M ∧ v q = 0}.Finite)
    (h0 : ∀ q ∈ (𝓡∂ 3).interior M, g q = 0 → v q ≠ 0)
    (hfin : ∀ c, {q | q ∈ (𝓡∂ 3).interior M ∧ v q ≠ 0 ∧ g q = c ∧
      ¬ ∃ t, g (Θ t q) = 0}.Finite) :
    IsConnected {q | q ∈ (𝓡∂ 3).interior M ∧ g q = 0} := by
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  set W := (𝓡∂ 3).interior M
  have hWo : IsOpen W := Brouwer.isOpen_manifoldInterior (𝓡∂ 3)
  have hW : IsPreconnected W := isPreconnected_of_small_traces
    isPreconnected_univ (subset_univ W) fun z _ O hO => by
      obtain ⟨V, hV, hVO, hVc⟩ := exists_nhds_isPreconnected_interior_subset z hO
      obtain ⟨y, hy⟩ :=
        (𝓡∂ 3).dense_interior.inter_open_nonempty _ isOpen_interior
          ⟨z, mem_interior_iff_mem_nhds.2 hV⟩
      exact ⟨V, hV, hVO, ⟨y, interior_subset hy.1, hy.2⟩, hVc⟩
  set X := W \ {q | q ∈ W ∧ v q = 0}
  have hXo : IsOpen X := hWo.sdiff hZ.isClosed
  have hX : IsPreconnected X := Manifold.isPreconnected_diff_finite (I := 𝓡∂ 3)
    (by simp [← Module.finrank_eq_rank, finrank_euclideanSpace]) hWo hW (fun x hx => hx) hZ
  have hXv : ∀ q ∈ X, v q ≠ 0 := fun q hq h1 => hq.2 ⟨hq.1, h1⟩
  -- the points whose orbits cross
  set H := {q | q ∈ X ∧ ∃ t, g (Θ t q) = 0}
  have hHo : IsOpen H := isOpen_iff_mem_nhds.2 fun q hq => Filter.inter_mem (hXo.mem_nhds hq.1)
    ((h.eventually_levelTime_mem (hXv q hq.1) hq.2 one_pos).mono fun _ hp => hp.1)
  have hloc : ∀ z ∈ X, ∀ O ∈ 𝓝 z,
      ∃ N ∈ 𝓝 z, N ⊆ O ∧ (N ∩ H).Nonempty ∧ IsPreconnected (N ∩ H) := by
    intro z hz O hO
    have hdz : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g z ≠ 0 := fun he => by
      have := h.mfderiv_pos z (hXv z hz)
      rw [he] at this
      exact lt_irrefl _ this
    obtain ⟨Φ, hzs, -, -, -, hfst⟩ := exists_levelChart h.contMDiff_height hz.1 hdz
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
      (Φ.open_target.mem_nhds (Φ.map_source hzs))
      ((Φ.symm.continuousAt (Φ.map_source hzs)).preimage_mem_nhds
        (by rw [Φ.left_inv hzs]; exact Filter.inter_mem hO (hXo.mem_nhds hz))))
    set B := ball (Φ z) r with hB
    have hBt : B ⊆ Φ.target := fun p hp => (hball hp).1
    set G := B ∩ (Φ.target ∩ Φ.symm ⁻¹' H)
    have hGo : IsOpen G := isOpen_ball.inter (Φ.symm.isOpen_inter_preimage hHo)
    have hGsub : G ⊆ ball (Φ z).1 r ×ˢ ball (Φ z).2 r := by
      rw [ball_prod_same]; exact inter_subset_left
    have hslices : ∀ t ∈ ball (Φ z).1 r, (ball (Φ z).2 r \ {u | (t, u) ∈ G}).Finite := by
      intro t ht
      have hmem : ∀ u ∈ ball (Φ z).2 r, (t, u) ∈ B := fun u hu => by
        rw [hB, ← ball_prod_same]; exact ⟨ht, hu⟩
      refine ((hfin t).subset ?_).of_finite_image (f := fun u => Φ.symm (t, u))
        fun u hu u' hu' he =>
        congrArg Prod.snd (Φ.symm.injOn (hBt (hmem u hu.1)) (hBt (hmem u' hu'.1)) he)
      rintro _ ⟨u, ⟨hu, hun⟩, rfl⟩
      have hX' : Φ.symm (t, u) ∈ X := (hball (hmem u hu)).2.2
      have hlevel : g (Φ.symm (t, u)) = t := by
        rw [← hfst _ (Φ.map_target (hBt (hmem u hu))), Φ.right_inv (hBt (hmem u hu))]
      exact ⟨hX'.1, hXv _ hX', hlevel, fun hex =>
        hun ⟨hmem u hu, hBt (hmem u hu), hX', hex⟩⟩
    have himg : Φ.source ∩ Φ ⁻¹' B ∩ H = Φ.symm '' G := by
      ext q
      constructor
      · rintro ⟨⟨hqs, hqB⟩, hqH⟩
        exact ⟨Φ q, ⟨hqB, Φ.map_source hqs, by rwa [mem_preimage, Φ.left_inv hqs]⟩, Φ.left_inv hqs⟩
      · rintro ⟨p, ⟨hpB, hpt, hpH⟩, rfl⟩
        exact ⟨⟨Φ.map_target hpt, by rwa [mem_preimage, Φ.right_inv hpt]⟩, hpH⟩
    refine ⟨Φ.source ∩ Φ ⁻¹' B,
      (Φ.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hzs, mem_ball_self hr⟩, ?_, ?_, ?_⟩
    · rintro q ⟨hqs, hqB⟩
      have h1 := (hball hqB).2.1
      rwa [Φ.left_inv hqs] at h1
    · rw [himg]
      refine Nonempty.image _ ?_
      by_contra hne
      refine infinite_of_mem_nhds (Φ z).2 (ball_mem_nhds _ hr)
        ((hslices _ (mem_ball_self hr)).subset fun u hu => ⟨hu, fun hu' => hne ⟨_, hu'⟩⟩)
    · rw [himg]
      exact (isPreconnected_of_finite_slices (convex_ball _ _).isPreconnected hGo hGsub
        hslices).image _ (Φ.continuousOn_symm.mono fun p hp => hp.2.1)
  have hH : IsConnected H := by
    refine ⟨?_, isPreconnected_of_small_traces hX (fun q hq => hq.1) hloc⟩
    obtain ⟨z, hz⟩ := ((ModelWithCorners.infinite_interior (𝓡∂ 3) (M := M)).sdiff hZ).nonempty
    obtain ⟨N, -, -, hne, -⟩ := hloc z hz univ univ_mem
    exact hne.mono inter_subset_right
  have himage : (fun q => Θ (levelTime g Θ 0 q) q) '' H = {q | q ∈ W ∧ g q = 0} := by
    ext q
    constructor
    · rintro ⟨p, ⟨hp, hex⟩, rfl⟩
      exact ⟨(h.mem_interior_iff _ p).2 hp.1, apply_levelTime hex⟩
    · rintro ⟨hqi, hq0⟩
      have hv := h0 q hqi hq0
      have ht : g (Θ 0 q) = 0 := by rw [h.map_zero, hq0]
      exact ⟨q, ⟨⟨hqi, fun he => hv he.2⟩, 0, ht⟩,
        show Θ (levelTime g Θ 0 q) q = q by rw [h.levelTime_eq hv ht, h.map_zero]⟩
  rw [← himage]
  exact hH.image _ fun q hq =>
    (h.continuousAt_flow_levelTime (hXv q hq.1) hq.2).continuousWithinAt

end IsHeightFlow

variable [CompactSpace M] {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}

/-- Every balanced diagram of a connected manifold has a connected surface. -/
theorem BalancedDiagram.connectedSpace_surface [ConnectedSpace M] (D : BalancedDiagram γ) :
    ConnectedSpace D.Surface := by
  have hgl := D.isGradientLike
  obtain ⟨-, hf, -, hzero, hlz, huz, -, -, -⟩ := id hgl
  have hlt : ∀ q, D.field q = 0 → |D.height q| < 1 := fun q hq => hgl.abs_lt_one_of_zero hq
  have hZw : {q | D.field q = 0}.Finite :=
    ((finite_range D.lowerZero).union (finite_range D.upperZero)).subset fun q hq => (hzero q).1 hq
  obtain ⟨s, ⟨hs0, hsz⟩, hs1⟩ :
      ∃ s : ℝ, (0 < s ∧ ∀ q, D.field q = 0 → |D.height q| < s) ∧ s < 1 :=
    ((((eventually_gt_nhds one_pos).and (hZw.eventually_all.2 fun q hq =>
      eventually_gt_nhds (hlt q hq))).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin : ∀ᶠ x in 𝓝[<] (1 : ℝ), _).exists
  obtain ⟨v, Θ, h, hvw, hv0⟩ := hgl.exists_heightFlow D.tori_eq_empty hs0.le hs1 hlt
  have hband : IsOpen {q | |D.height q| < s} := isOpen_lt hf.continuous.abs continuous_const
  have hzw : ∀ q, v q = 0 → |D.height q| < 1 →
      q ∈ range D.lowerZero ∪ range D.upperZero := fun q hq hq1 =>
    (hzero q).1 (((hv0 q).1 hq).resolve_left (not_le.2 hq1))
  have hvz : ∀ q, D.field q = 0 → v q = 0 := fun q hq => (hv0 q).2 (Or.inr hq)
  have hconn := h.isConnected_middle_level
    (((finite_range D.lowerZero).union (finite_range D.upperZero)).subset fun q hq =>
      hzw q hq.2 (h.abs_lt_one q hq.1))
    (fun q hq hq0 hv => by
      rcases hzw q hv (h.abs_lt_one q hq) with ⟨i, rfl⟩ | ⟨j, rfl⟩
      exacts [(hlz i).2.ne hq0, (huz j).2.ne' hq0])
    fun c => by
      have hA : ∀ i, {q | v q ≠ 0 ∧ D.height q = c ∧
          Tendsto (fun t => Θ t q) atTop (𝓝 (D.lowerZero i))}.Finite := fun i => by
        have h0 := (hzero _).2 (Or.inl ⟨i, rfl⟩)
        obtain ⟨Φ, hΦ, -⟩ := (hlz i).1.exists_isSaddleChart (v := v) hband (hsz _ h0)
          fun q hq => hvw q (le_of_lt hq)
        exact (hΦ.finite_descending_level h (hvz _ h0) c).1
      have hB : ∀ j, {q | -v q ≠ 0 ∧ -D.height q = -c ∧
          Tendsto (fun t => Θ (-t) q) atTop (𝓝 (D.upperZero j))}.Finite := fun j => by
        have h0 := (hzero _).2 (Or.inr ⟨j, rfl⟩)
        obtain ⟨Φ, hΦ, -⟩ := (huz j).1.exists_isSaddleChart_neg (v := fun q => -v q) hband
          (hsz _ h0) fun q hq => congrArg Neg.neg (hvw q (le_of_lt hq))
        exact (hΦ.finite_descending_level h.neg (neg_eq_zero.2 (hvz _ h0)) (-c)).1
      refine ((finite_iUnion hA).union (finite_iUnion hB)).subset ?_
      rintro q ⟨hqi, hq, hqc, hno⟩
      have hq1 := abs_lt.1 (h.abs_lt_one q hqi)
      rcases le_total 0 (D.height q) with hle | hle
      · -- above the surface the orbit comes from an upper zero
        have hzeros : {p | v p = 0 ∧ D.height p ∈ Icc 0 (D.height q)}.Finite :=
          ((finite_range D.lowerZero).union (finite_range D.upperZero)).subset fun p hp =>
            hzw p hp.1 (abs_lt.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)
        obtain ⟨p, hp, hpI, hlim⟩ :=
          (h.exists_time_or_tendsto_atBot hq hle hzeros).resolve_left hno
        rcases hzw p hp (abs_lt.2 ⟨by linarith [hpI.1], by linarith [hpI.2]⟩) with
          ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact absurd hpI.1 (not_le.2 (hlz i).2)
        · exact Or.inr (mem_iUnion.2 ⟨j, neg_ne_zero.2 hq, by rw [hqc],
            hlim.comp tendsto_neg_atTop_atBot⟩)
      · -- below it the orbit tends to a lower zero
        have hzeros : {p | -v p = 0 ∧ -D.height p ∈ Icc 0 (-D.height q)}.Finite :=
          ((finite_range D.lowerZero).union (finite_range D.upperZero)).subset fun p hp =>
            hzw p (neg_eq_zero.1 hp.1) (abs_lt.2 ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩)
        obtain ⟨p, hp, hpI, hlim⟩ :=
          (h.neg.exists_time_or_tendsto_atBot (q := q) (c := 0) (neg_ne_zero.2 hq)
            (neg_nonneg.2 hle) hzeros).resolve_left
              fun ⟨t, ht⟩ => hno ⟨-t, neg_eq_zero.1 ht⟩
        rcases hzw p (neg_eq_zero.1 hp) (abs_lt.2 ⟨by linarith [hpI.2], by linarith [hpI.1]⟩) with
          ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact Or.inl (mem_iUnion.2 ⟨i, hq, hqc,
            by simpa [comp_def] using hlim.comp tendsto_neg_atTop_atBot⟩)
        · linarith [hpI.1, (huz j).2]
  rw [← D.range_inclusion] at hconn
  obtain ⟨_, z, rfl⟩ := hconn.nonempty
  have hp : IsPreconnected (univ : Set D.Surface) := by
    rw [← D.isEmbedding.isInducing.isPreconnected_image, image_univ]
    exact hconn.isPreconnected
  exact { toPreconnectedSpace := ⟨hp⟩, toNonempty := ⟨z⟩ }

end Sutured

end
