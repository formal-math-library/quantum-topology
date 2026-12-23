/-
A round cut which a marking draws in a chart, and the marking without this cut.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnPoints
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnCut

/-!
# Markings with and without a drawn cut

A chart which draws a marking with one round cut also draws a marking without this cut.  So the two
moves which change cuts are made of drawn cuts.

## Main results

* `FurtherTheorems.MaximalMarkings.IsDrawnBelow.isDrawnCut`: markings with and without a cut.
* `FurtherTheorems.MaximalMarkings.isDrawnCut_of_isDrawnBelow`: those which an F-move joins.
* `FurtherTheorems.MaximalMarkings.IsDrawnBelow.exists_without`: a drawn cut may be left out.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M N : Marking X} {R b r : ℝ} {a : Finset ℂ} {φ : ℂ → S} {D D' : Set (Set ℂ)}

/-- A connected set which a chart carries into the closure of the inside of a round cut, and which
enters this inside, lies inside the cut. -/
theorem IsRoundCut.subset_closedBall {C : Set (Set S)} {V : Set S} (h : IsRoundCut R a b r)
    (hφ : IsPieceChart X C V R a φ) {s : Set ℂ} (hs : s ⊆ holedDisc R a) (hsc : IsPreconnected s)
    (hsU : φ '' s ⊆ closure (φ '' (openHoledDisc R a ∩ ball (b : ℂ) r)))
    (hne : (φ '' s ∩ φ '' (openHoledDisc R a ∩ ball (b : ℂ) r)).Nonempty) :
    s ⊆ closedBall (b : ℂ) r := by
  have ho := BordismPresentation.isOpen_openHoledDisc R a
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hsc (closedBall (b : ℂ) r)
    ((openHoledDisc R a)ᶜ \ ball (b : ℂ) r) isClosed_closedBall
    (ho.isClosed_compl.sdiff isOpen_ball) (fun z hz => ?_) ?_).resolve_right fun hsF => ?_
  · by_contra hzF
    have hzb : z ∉ closedBall (b : ℂ) r := fun h => hzF (.inl h)
    have hzo : z ∈ openHoledDisc R a := by_contra fun h =>
      hzF (.inr ⟨h, fun h => hzb (ball_subset_closedBall h)⟩)
    obtain ⟨_, ⟨u, ⟨huo, hub⟩, rfl⟩, v, ⟨hvo, hvb⟩, e⟩ := mem_closure_iff.1
      (hsU (mem_image_of_mem φ hz)) _ (isOpen_image_of_isPieceChart hφ
        (ho.sdiff isClosed_closedBall) sdiff_subset) (mem_image_of_mem φ ⟨hzo, hzb⟩)
    exact hub (ball_subset_closedBall (hφ.2.1 hvo huo e ▸ hvb))
  · exact eq_empty_of_forall_notMem fun z hz =>
      hz.2.2.1 (h.subset (le_antisymm hz.2.1 (not_lt.1 hz.2.2.2)))
  · obtain ⟨_, ⟨z, hz, rfl⟩, hzU⟩ := hne
    exact (hsF hz).1 (mem_open_of_apply_mem hφ (hs hz) (image_mono inter_subset_left hzU))

/-- The cuts of a marking are the one drawn in a chart and those outside. -/
theorem IsDrawnBelow.curves_eq {K : Set ℂ} (hN : IsDrawnBelow N R a {K} D φ) :
    N.curves = insert (φ '' K) {c ∈ N.curves | ¬ c ⊆ φ '' openHoledDisc R a} := by
  rw [insert_eq, ← (hN.2.2.2.1.trans image_singleton)]
  ext c
  simp only [mem_union, mem_ofPred_eq]
  tauto

/-- The circle which is drawn is a round cut of the disc with holes. -/
theorem IsDrawnBelow.isRoundCut (hN : IsDrawnBelow N R a {sphere (b : ℂ) r} D φ) :
    IsRoundCut R a b r := by
  have hcirc : IsSimpleClosedCurve (φ '' sphere (b : ℂ) r) :=
    N.isSimpleClosedCurve _ (hN.curves_eq.superset (mem_insert _ _))
  obtain ⟨⟨-, -, ha, hd, -⟩, -, hsub, -⟩ := hN
  exact ⟨ha, hd, not_le.1 fun h => hcirc.infinite ((subsingleton_sphere (b : ℂ) h).image φ).finite,
    by simpa using hsub⟩

/-- **Markings with and without a drawn cut.**  If two markings agree outside a chart, which draws
one with a round cut and the other one without, then they differ by one drawn cut. -/
theorem IsDrawnBelow.isDrawnCut (hN : IsDrawnBelow N R a {sphere (b : ℂ) r} D φ)
    (h : Marking.AgreeOutside (φ '' openHoledDisc R a) N M) (hM : IsDrawnBelow M R a ∅ D' φ)
    (hp : φ (b - r * Complex.I) ∈ N.points) : IsDrawnCut R a φ b r N M := by
  have hb := hN.isRoundCut
  have hcN := hN.curves_eq
  obtain ⟨⟨G, D', ha, hd, v, hv, hv', -, -⟩, -, -, -, heN⟩ := hN
  obtain ⟨-, hφ, -, hcM, heM⟩ := hM
  rw [image_empty] at hcM
  set O := φ '' openHoledDisc R a with hO
  have hM' : {c ∈ M.curves | ¬ c ⊆ O} = M.curves := sep_eq_self_iff_mem_true.2 fun c hc hcO =>
    hcM.subset ⟨hc, hcO⟩
  rw [hM'] at hφ
  have hc : N.curves = insert (φ '' sphere (b : ℂ) r) M.curves := hcN.trans (by rw [h.2.2.1, hM'])
  have hMO : ∀ d ∈ M.curves, ∀ x ∈ d, x ∉ O := fun d hd x hx hxO =>
    (mem_region.1 (subset_region hφ.2.2.1 hxO)).2 d hd hx
  refine ⟨⟨⟨half_lt_of_vertex hv hv', ha, hd⟩, hφ, fun A hA => (heM A hA).imp fun s hs =>
    ⟨hs.1, hs.2.1, hs.2.2.1⟩⟩, hb, hc, Subset.antisymm (fun x hx => ?_)
      (insert_subset hp fun x hx => ?_), h.2.2.2.2.1, fun A hA => (heN A hA).imp fun s hs =>
        ⟨hs.1, hs.2.1, hs.2.2.1⟩⟩
  · obtain ⟨d, hd, hxd⟩ := N.points_subset hx
    rcases hc.subset hd with rfl | hdM
    · exact .inl ((N.existsUnique_point _ hd).unique ⟨hx, hxd⟩
        ⟨hp, mem_image_of_mem φ (by simp [abs_of_pos hb.pos])⟩)
    · exact .inr (h.2.2.2.1.subset ⟨hx, hMO d hdM x hxd⟩).1
  · obtain ⟨d, hd, hxd⟩ := M.points_subset hx
    exact (h.2.2.2.1.superset ⟨hx, hMO d hd x hxd⟩).1

/-- The distinguished edge inside a cut which an F-move removes leads to the lowest point of the
cut. -/
theorem IsDrawnBelow.apply_lowest_mem_points (hN : IsDrawnBelow N R a {sphere (b : ℂ) r}
    {s | -R * Complex.I ∈ s ∨ b - r * Complex.I ∈ s ∧ s ⊆ closedBall (b : ℂ) r} φ) :
    φ (b - r * Complex.I) ∈ N.points := by
  have := X.t2Space
  have hb := hN.isRoundCut
  have hc := hN.curves_eq
  obtain ⟨-, hφ, -, -, heN⟩ := hN
  have hpb : (b - r * Complex.I : ℂ) ∈ sphere (b : ℂ) r := by simp [abs_of_pos hb.pos]
  have hU : IsCutComponent I N.curves (φ '' (openHoledDisc R a ∩ ball (b : ℂ) r)) :=
    hc ▸ (hb.isCutComponent_iff hφ).2 (.inr (.inl rfl))
  rcases isPieceStar N hU with
    ⟨R', a', _, _, ψ, ⟨ha', -, w, hw, hw', rfl, rfl⟩, hψ, hψU, -, hD'⟩ | ⟨hT, -⟩
  · have hA := hD'.superset (mem_image_of_mem _ (mem_singleton (segment ℝ w (-R' * Complex.I))))
    have hAe := N.distinguished_subset hA.1
    obtain ⟨s, hs, hsc, hsA, hsD⟩ := heN _ ⟨hAe, hA.2.mono (inter_subset_inter_right _
      (image_mono inter_subset_left))⟩
    have hsb := hb.subset_closedBall hφ (hs.trans inter_subset_left) hsc
      (hsA ▸ ((isPieceStar N hU).edges.2 _ ⟨hAe, hA.2⟩).2) (hsA ▸ hA.2)
    rcases hsD.1 hA.1 with hR | ⟨hs', -⟩
    · have := (hb.of_dist_le (hsb hR)).1
      rw [dist_zero_right, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real] at this
      exact absurd this (not_lt.2 (le_abs_self R))
    · exact mem_points_of_mem_edge N hAe (hc.superset (mem_insert _ _))
        (hsA ▸ mem_image_of_mem φ hs') (mem_image_of_mem φ hpb)
  · have hcl : IsClopen (φ '' (openHoledDisc R a ∩ ball (b : ℂ) r)) :=
      ⟨(isCompact_iff_compactSpace.2 hT.compactSpace).isClosed,
        (isCutSystem N).isOpen_piece Subset.rfl hU⟩
    obtain ⟨x, hx⟩ := (isConnected_of_isCutComponent hU).nonempty
    obtain ⟨z, hz, e⟩ := (isConnected_of_isCutComponent hφ.2.2.1).isPreconnected.subset_isClopen hcl
      ⟨x, image_mono inter_subset_left hx, hx⟩ (mem_image_of_mem φ (hb.subset hpb))
    exact ((mem_ball.1 (hφ.2.1 hz.1 (hb.subset hpb) e ▸ hz.2)).ne hpb).elim

/-- The marking before an F-move has one round cut more. -/
theorem isDrawnCut_of_isDrawnBelow (h : Marking.AgreeOutside (φ '' openHoledDisc R a) N M)
    (hN : IsDrawnBelow N R a {sphere (b : ℂ) r}
      {s | -R * Complex.I ∈ s ∨ b - r * Complex.I ∈ s ∧ s ⊆ closedBall (b : ℂ) r} φ)
    (hM : IsDrawnBelow M R a ∅ D φ) : IsDrawnCut R a φ b r N M :=
  hN.isDrawnCut h hM hN.apply_lowest_mem_points

/-- **A drawn cut may be left out.** -/
theorem IsDrawnBelow.exists_without (hN : IsDrawnBelow N R a {sphere (b : ℂ) r} D φ) :
    ∃ M : Marking X, Marking.AgreeOutside (φ '' openHoledDisc R a) N M ∧
      IsDrawnBelow M R a ∅ {s | -R * Complex.I ∈ s} φ := by
  have := X.t2Space
  have hP := hN.points_sdiff_image
  have hcN := hN.curves_eq
  obtain ⟨⟨G, D', hG⟩, hφ, hK, -, -⟩ := hN
  rw [sUnion_singleton] at hK
  set O := φ '' openHoledDisc R a with hO
  set C := {c ∈ N.curves | ¬ c ⊆ O} with hCdef
  have hOp : IsOpen O := (isCutSystem N).isOpen_piece (sep_subset _ _) hφ.2.2.1
  have hC : N.curves \ {φ '' sphere (b : ℂ) r} = C := by
    rw [hcN, insert_sdiff_of_mem _ (mem_singleton _),
      sdiff_singleton_eq_self fun h => h.2 (image_mono hK)]
  have hCS : IsCutSystem I C (N.points \ O) := by
    have := (isCutSystem N).sdiff_singleton (hcN.superset (mem_insert (φ '' sphere (b : ℂ) r) C))
    rwa [hC, hP] at this
  have hR : 0 < R := by
    obtain ⟨-, -, v, hv, -⟩ := hG
    exact (norm_nonneg v).trans_lt hv
  have hφ' : IsPieceChart X C (N.points \ O ∪ X.markedPoints) R a φ :=
    ⟨hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2.1, hφ.2.2.2.2.1, fun v hv => (hφ.2.2.2.2.2 hv).imp_left
      fun h => ⟨h, fun h' => notMem_region_of_mem_vertices hφ hR.le hv
        (subset_region hφ.2.2.1 h')⟩⟩
  have hs : ∀ V, IsCutComponent I C V → V ≠ O → IsPieceStar X C (N.points \ O) V
      (seamsIn N.edges V) (seamsIn N.distinguished V) := fun V hV hVO => by
    have hd := (eq_or_disjoint hφ.2.2.1 hV).resolve_left hVO
    exact (isPieceStar N ((isCutComponent_iff_of_disjoint hφ.2.2.1 rfl hd).2 hV)).of_disjoint hOp hd
      hV (fun c hc => or_iff_not_imp_right.2 fun h => ⟨hc, h⟩)
      (fun p hp => or_iff_not_imp_right.2 fun h => ⟨hp, h⟩)
  classical
  obtain ⟨M, hMc, hMp, hMs⟩ := exists_marking_of_pieceStars hCS
    (fun V => if V = O then (fun s => φ '' s) '' G else seamsIn N.edges V)
    (fun V => if V = O then (fun s => φ '' s) '' D' else seamsIn N.distinguished V)
    fun V hV => by
      by_cases hVO : V = O
      · simp only [hVO, if_true]
        exact .inl ⟨R, a, G, D', φ, hG, hφ', rfl, rfl, rfl⟩
      · simp only [hVO, if_false]
        exact hs V hV hVO
  have hMO := hMs O hφ.2.2.1
  simp only [if_true] at hMO
  refine ⟨M, agreeOutside_of_stars hφ.2.2.1 rfl ?_ ?_ fun V hV hVO => ?_,
    isDrawnBelow_of_star hG (hMc ▸ hMp ▸ hφ') hMO.1 hMO.2⟩
  · rw [hMc]
    exact sep_eq_self_iff_mem_true.2 fun c hc => hc.2
  · rw [hMp, sdiff_sdiff, union_self]
  · have := hMs V hV
    simp only [hVO, if_false] at this
    exact ⟨this.1.symm, this.2.symm⟩

end FurtherTheorems.MaximalMarkings
