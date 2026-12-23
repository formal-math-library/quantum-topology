/-
A connected part of the diagram of a frame without crossings lies on one strand.
-/
import Canon.Knot.Movie
import Canon.Lemmas.Diagram.PresentsErase

/-!
# Connected parts of a diagram

The diagram of a frame whose code has no free loops is the union of its strands, which are compact
arcs that meet only in the crossings.  So a connected part without crossings lies on one strand.

## Main results

* `FurtherProofs.DiscPair.eq_of_mem_strand`: two strands meet only in crossings.
* `FurtherProofs.DiscPair.exists_subset_strand`: a connected part without crossings.
-/

noncomputable section

open Set Diagram

namespace FurtherProofs.DiscPair

variable {X : Σ P : PD, P.Orientation} (F : Knot.Frame X)

/-- The strand along a dart by which the curve leaves is an arc that ends at the dart at the other
end of its edge. -/
theorem exists_strand_eq {d : X.1.Dart} (hd : X.2.out d = true) : ∃ δ > 0,
    F.strand d = (fun θ => F.diagram (F.comp d) (F.par d + θ)) '' Icc 0 δ ∧
      F.diagram (F.comp d) (F.par d + δ) = F.dartPoint (X.1.edge d) ∧
      ∀ θ ∈ Ioo 0 δ, F.diagram (F.comp d) (F.par d + θ) ∉ F.diagram.crossings := by
  obtain ⟨δ, hδ, hs, hfree⟩ := F.isMarking.2.2.2.2.2.1 d hd
  have hend : F.diagram (F.comp d) (F.par d + δ) = F.dartPoint (X.1.edge d) :=
    (F.diagram.apply_eq_of_sameParam hs).symm
  refine ⟨δ, hδ, ?_, hend, hfree⟩
  ext z
  simp only [Knot.Frame.strand, hd, if_true, mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨θ, hθ, rfl, h⟩
    refine ⟨θ, ⟨hθ, le_of_not_gt fun hlt => h δ ⟨hδ, hlt⟩ ?_⟩, rfl⟩
    rw [hend]
    exact F.isMarking.mem_crossings _
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨θ, hθ.1, rfl, fun θ' h' => hfree θ' ⟨h'.1, h'.2.trans_le hθ.2⟩⟩

/-- The strand along a dart by which the curve leaves lies on the strand along the dart at the other
end of its edge. -/
theorem strand_subset_strand_edge {d : X.1.Dart} (hd : X.2.out d = true) :
    F.strand d ⊆ F.strand (X.1.edge d) := by
  obtain ⟨δ, hδ, ⟨hc, k, hk⟩, hfree⟩ := F.isMarking.2.2.2.2.2.1 d hd
  have he : X.2.out (X.1.edge d) = false := by rw [X.2.out_edge, hd]; rfl
  have happ : ∀ θ, F.diagram (F.comp (X.1.edge d)) (F.par (X.1.edge d) + -θ) =
      F.diagram (F.comp d) (F.par d + (δ - θ)) := fun θ =>
    F.diagram.apply_eq_of_sameParam ⟨hc, k, by linarith⟩
  rintro _ ⟨θ, hθ, rfl, h⟩
  simp only [hd, if_true] at h ⊢
  have hle : θ ≤ δ := le_of_not_gt fun hlt => by
    have h0 := happ 0
    rw [neg_zero, add_zero, sub_zero] at h0
    exact h δ ⟨hδ, hlt⟩ (h0 ▸ F.isMarking.mem_crossings (X.1.edge d))
  refine ⟨δ - θ, sub_nonneg.2 hle, ?_, fun θ' hθ' => ?_⟩
  · rw [he, if_neg (by simp), happ, sub_sub_cancel]
  · rw [he, if_neg (by simp), happ]
    exact hfree _ ⟨by linarith [hθ'.2], by linarith [hθ'.1]⟩

/-- A strand is closed. -/
theorem isClosed_strand {d : X.1.Dart} (hd : X.2.out d = true) : IsClosed (F.strand d) := by
  obtain ⟨δ, -, h, -⟩ := exists_strand_eq F hd
  rw [h]
  exact (isCompact_Icc.image ((F.diagram.contDiff _).continuous.comp (by fun_prop))).isClosed

/-- The crossings on a strand are its ends. -/
theorem eq_dartPoint_of_mem_strand {d : X.1.Dart} (hd : X.2.out d = true)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ F.strand d) (hc : z ∈ F.diagram.crossings) :
    z = F.dartPoint d ∨ z = F.dartPoint (X.1.edge d) := by
  obtain ⟨δ, -, h, hend, hfree⟩ := exists_strand_eq F hd
  obtain ⟨θ, hθ, rfl⟩ := h.subset hz
  rcases hθ.1.eq_or_lt with h0 | h0
  · subst h0
    exact .inl (by simp [Knot.Frame.dartPoint])
  rcases hθ.2.eq_or_lt with h1 | h1
  · subst h1
    exact .inr hend
  · exact absurd hc (hfree θ ⟨h0, h1⟩)

/-- Two strands meet only in crossings. -/
theorem eq_of_mem_strand {d d' : X.1.Dart} (hd : X.2.out d = true) (hd' : X.2.out d' = true)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ F.strand d) (hz' : z ∈ F.strand d')
    (hc : z ∉ F.diagram.crossings) : d = d' := by
  obtain ⟨δ, -, h, -, hfree⟩ := exists_strand_eq F hd
  obtain ⟨δ', -, h', -, hfree'⟩ := exists_strand_eq F hd'
  obtain ⟨θ, hθ, he⟩ := h.subset hz
  obtain ⟨θ', hθ', he'⟩ := h'.subset hz'
  wlog hle : θ ≤ θ' generalizing d d' δ δ' θ θ'
  · exact (this hd' hd hz' hz δ' h' hfree' δ h hfree θ' hθ' he' θ hθ he (le_of_not_ge hle)).symm
  have hs : SameParam (F.comp d) (F.comp d') (F.par d + θ) (F.par d' + θ') := by
    by_contra hne
    exact hc ⟨_, _, _, _, he, he', hne⟩
  obtain ⟨hcomp, k, hk⟩ := hs
  have hsame : SameParam (F.comp d) (F.comp d') (F.par d) (F.par d' + (θ' - θ)) :=
    ⟨hcomp, k, by linarith⟩
  have hcr : F.diagram (F.comp d') (F.par d' + (θ' - θ)) ∈ F.diagram.crossings :=
    F.diagram.apply_eq_of_sameParam hsame ▸ F.isMarking.mem_crossings d
  have hpos : 0 < θ := hθ.1.lt_of_ne fun e => hc (by
    rw [← he, ← e]
    simpa using F.isMarking.mem_crossings d)
  have h0 : θ' - θ = 0 := by
    by_contra hne
    exact hfree' _ ⟨lt_of_le_of_ne (sub_nonneg.2 hle) (Ne.symm hne), by linarith [hθ'.2]⟩ hcr
  rw [h0, add_zero] at hsame
  refine ((F.isMarking.eq_or_eq_opp hsame).resolve_right ?_).symm
  rintro rfl
  rw [X.2.out_opp, hd] at hd'
  simp at hd'

/-- Without free loops every point of the diagram lies on a strand. -/
theorem exists_mem_strand (hX : X.1.loops = 0) (i : Fin F.n) (t : ℝ) :
    ∃ d, X.2.out d = true ∧ F.diagram i t ∈ F.strand d := by
  have hi : ∃ u, F.diagram i u ∈ F.diagram.crossings := by
    by_contra! h
    exact (hX ▸ F.loop.symm ⟨i, h⟩).elim0
  have hclosed : IsClosed F.diagram.crossings := by
    have : F.diagram.crossings = (fun c => F.diagram (F.comp (c, 0)) (F.par (c, 0))) '' univ :=
      F.isMarking.2.2.2.2.1.image_eq.symm
    rw [this]
    exact (finite_univ.image _).isClosed
  have hcont := (F.diagram.contDiff i).continuous
  obtain ⟨u, hu⟩ := hi
  obtain ⟨v, hv, hvu⟩ := (F.diagram.periodic i).exists_mem_Ioc Real.two_pi_pos u (t - 2 * Real.pi)
  rw [sub_add_cancel] at hv
  have hK : IsCompact (Icc (t - 2 * Real.pi) t ∩ F.diagram i ⁻¹' F.diagram.crossings) :=
    isCompact_Icc.inter_right (hclosed.preimage hcont)
  obtain ⟨s, ⟨hs, hsc⟩, hmax⟩ := hK.exists_isGreatest ⟨v, ⟨hv.1.le, hv.2⟩, by
    rw [mem_preimage, ← hvu]
    exact hu⟩
  obtain ⟨d, hds, hd⟩ := F.isMarking.exists_dart hsc true
  have happ : ∀ θ, F.diagram (F.comp d) (F.par d + θ) = F.diagram i (s + θ) := fun θ => by
    obtain ⟨hc, k, hk⟩ := hds
    exact F.diagram.apply_eq_of_sameParam ⟨hc, k, by linarith⟩
  refine ⟨d, hd, t - s, sub_nonneg.2 hs.2, ?_, fun θ hθ hcr => ?_⟩
  · rw [if_pos hd, happ, add_sub_cancel]
  · rw [if_pos hd, happ] at hcr
    linarith [hmax ⟨⟨by linarith [hs.1, hθ.1], by linarith [hθ.2]⟩, hcr⟩, hθ.1]

/-- **A connected part of the diagram without crossings lies on one strand**, if the code has no
free loops. -/
theorem exists_subset_strand (hX : X.1.loops = 0) {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsPreconnected K) (hne : K.Nonempty) (hsub : ∀ z ∈ K, ∃ i t, F.diagram i t = z)
    (hcr : Disjoint K F.diagram.crossings) : ∃ d, X.2.out d = true ∧ K ⊆ F.strand d := by
  have hmem : ∀ z ∈ K, ∃ d, X.2.out d = true ∧ z ∈ F.strand d := fun z hz => by
    obtain ⟨i, t, rfl⟩ := hsub z hz
    exact exists_mem_strand F hX i t
  obtain ⟨z, hz⟩ := hne
  obtain ⟨d, hd, hzd⟩ := hmem z hz
  refine ⟨d, hd, ?_⟩
  set B := ⋃ d' ∈ {d' | X.2.out d' = true ∧ d' ≠ d}, F.strand d'
  have hB : IsClosed B := (toFinite _).isClosed_biUnion fun d' h => isClosed_strand F h.1
  have hdisj : ∀ y ∈ K, y ∈ F.strand d → y ∉ B := fun y hy hyd hyB => by
    obtain ⟨d', h, hyd'⟩ := mem_iUnion₂.1 hyB
    exact h.2 (eq_of_mem_strand F h.1 hd hyd' hyd (disjoint_left.1 hcr hy))
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hK _ B (isClosed_strand F hd) hB
    (fun y hy => ?_) ?_).resolve_right fun h => hdisj z hz hzd (h hz)
  · obtain ⟨d', hd', hyd'⟩ := hmem y hy
    by_cases h : d' = d
    · exact .inl (h ▸ hyd')
    · exact .inr (mem_iUnion₂.2 ⟨d', ⟨hd', h⟩, hyd'⟩)
  · exact eq_empty_of_forall_notMem fun y hy => hdisj y hy.1 hy.2.1 hy.2.2

end FurtherProofs.DiscPair

end
