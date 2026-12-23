/-
An arc placed free stabilisation gives an arc placed diagram without the pair.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcMerge
import Canon.Lemmas.Knot.Circle

/-!
# Descent from a free stabilisation

When a free stabilisation is arc placed for a knot, the disc is shrunk, the knot is moved to one
with a finger chart along the small lower arc, and the finger push merges the two arcs at the
pair.  So the diagram without the pair is arc placed for the knot.

## Main results

* `FloerAnalysis.BP.IsPlacedPair.ends_of_chart`: the arc of a finger chart is the small arc.
* `FloerAnalysis.BP.IsFreeDisc.exists_isArcPlaced_of_stabilised`: the descent.
-/

noncomputable section

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BP

open _root_.FloerAnalysis _root_.FloerAnalysis.BP
open FurtherProofs.RationalSurgery
open Canon MOV

variable {M : ClosedOrientedManifold 3} {E : PointedDiagram} {y : Set E.Surface} {q : E.Surface}
  {χ : ℂ → E.Surface} {O : Set ℂ} {hf : IsFreeDisc E y q χ O}

/-- The arc of a finger chart of a placed pair runs in the side from `χ (-1)` to the centre. -/
theorem IsPlacedPair.ends_of_chart {K : Circle → M.carrier} {U : Set M.carrier}
    {e : E.Surface → M.carrier} (hp : IsPlacedPair hf K U e) (hK : Injective K) {θ θ' r : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 3) → M.carrier} (hlt : θ < θ')
    (hc : IsFingerChart K U e χ θ θ' r ψ) :
    K (Circle.exp θ) = e (χ (-1)) ∧ K (Circle.exp θ') = e (χ 0) ∧
      ∀ s ∈ Ioo θ θ', K (Circle.exp s) ∈ U := by
  have hcl : ∀ s ∈ Icc θ θ', K (Circle.exp s) ∈ closure U := fun s hs => by
    obtain ⟨p, hps, hp2⟩ := hc.arc s hs
    exact hps ▸ (hc.mem_closure_iff p).2 hp2
  -- a neighbour outside the closed side on one side of each crossing
  have hin : ∀ s ∈ Ioo θ θ', K (Circle.exp s) ∈ U := fun s hs => by
    by_contra hsU
    have hfr : K (Circle.exp s) ∈ range K ∩ frontier U :=
      ⟨mem_range_self _, by
        rw [frontier, (isOpen_of_isSide hp.placed.isSide).interior_eq]
        exact ⟨hcl s (Ioo_subset_Icc_self hs), hsU⟩⟩
    rw [hp.placed.inter_eq] at hfr
    obtain ⟨x, hx, hxs⟩ := hfr
    have hnear : ∀ᶠ u in 𝓝[>] (0 : ℝ), K (Circle.exp (s + u)) ∈ closure U ∧
        K (Circle.exp (s - u)) ∈ closure U := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.2 hs.1) (sub_pos.2 hs.2))] with u hu
      have := min_le_left (s - θ) (θ' - s)
      have := min_le_right (s - θ) (θ' - s)
      exact ⟨hcl _ ⟨by linarith [hs.1, hu.1], by linarith [hu.2]⟩,
        hcl _ ⟨by linarith [hu.2], by linarith [hs.2, hu.1]⟩⟩
    rcases hx with ⟨i, rfl⟩ | hx
    · obtain ⟨c, hcs, hev⟩ := hp.placed.crossesOut i
      obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 (hK (hcs.trans hxs))
      obtain ⟨u, ⟨hu, -⟩, hu', -⟩ := (hev.and hnear).exists
      exact hu (by rwa [add_right_comm, IsArcIn.apply_add_turn K])
    · obtain ⟨c, hcs, hev⟩ := hp.placed.crossesIn x hx
      obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 (hK (hcs.trans hxs))
      obtain ⟨u, ⟨-, hu⟩, -, hu'⟩ := (hev.and hnear).exists
      exact hu (by rwa [add_sub_right_comm, IsArcIn.apply_add_turn K])
  -- the two marks on the segment
  have hmark : ∀ a : ℝ, |a| ≤ 1 → e (χ ⟨(a - 1) / 2, 0⟩) ∈ range K →
      K (Circle.exp θ) = e (χ ⟨(a - 1) / 2, 0⟩) ∨ K (Circle.exp θ') = e (χ ⟨(a - 1) / 2, 0⟩) := by
    intro a ha hmem
    have hψ : ψ (spacePoint a 0 0) = e (χ ⟨(a - 1) / 2, 0⟩) := by
      rw [hc.eq_surface a 0 (by linarith [hc.r_pos]) (by simpa using hc.r_pos), zero_div]
    obtain ⟨-, -, -, s, hs, hse⟩ :=
      hc.only_arc (spacePoint a 0 0) (by rw [spacePoint_two]) (hψ ▸ hmem)
    rw [hψ] at hse
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
    · exact Or.inl hse
    · exact Or.inr hse
    · exact absurd (hse ▸ hin s hs') (hp.placed.mem_closure_diff _).2
  obtain ⟨h0K, -, h1K⟩ := hp.knot_marks
  have hl : χ (⟨((-1 : ℝ) - 1) / 2, 0⟩ : ℂ) = χ (-1) := congrArg χ
    (by apply Complex.ext <;> norm_num)
  have hr : χ (⟨((1 : ℝ) - 1) / 2, 0⟩ : ℂ) = χ 0 := congrArg χ (by apply Complex.ext <;> norm_num)
  have hleft : K (Circle.exp θ) = e (χ (-1)) := by
    rcases hl ▸ hmark (-1) (by norm_num) (hl.symm ▸ h1K) with h | h
    · exact h
    · obtain ⟨c, hcs, hev⟩ := hp.placed.crossesIn (χ (-1)) (Or.inl (Or.inr rfl))
      obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 (hK (hcs.trans h.symm))
      obtain ⟨u, ⟨-, hu⟩, hu'⟩ := (hev.and (Ioo_mem_nhdsGT (sub_pos.2 hlt))).exists
      rw [add_sub_right_comm, IsArcIn.apply_add_turn K] at hu
      exact absurd (hcl _ ⟨by linarith [hu'.2], by linarith [hu'.1]⟩) hu
  refine ⟨hleft, ?_, hin⟩
  rcases hr ▸ hmark 1 (by norm_num) (hr.symm ▸ h0K) with h | h
  · have := hp.injOn (by simp) (by simp) (hp.placed.isEmbedding.injective (hleft.symm.trans h))
    norm_num at this
  · exact h

/-- **Descent.**  When a free stabilisation is arc placed for a knot, so is the diagram without
the pair. -/
theorem IsFreeDisc.exists_isArcPlaced_of_stabilised [ConnectedSpace M.carrier]
    (hchart : ∀ {D : PointedDiagram} {z : Set D.Surface} {U : Set M.carrier}
      {e : D.Surface → M.carrier} {L : Knot.Link (𝓡 3) M.carrier 1},
      IsArcPlaced D z (L.toCircle 0) U e → z.Finite → ∀ {χ : ℂ → D.Surface} {O : Set ℂ},
      IsDisc χ O → closedBall (0 : ℂ) 5 ⊆ O → ∀ {t t' : ℝ}, t < t' →
      L.toCircle 0 (Circle.exp t) = e (χ (-1)) → L.toCircle 0 (Circle.exp t') = e (χ 0) →
      (∀ s ∈ Ioo t t', L.toCircle 0 (Circle.exp s) ∈ U) →
      IsAvoidingHomotopic (closure U) (range (L.toCircle 0)) (fun s => e (χ (-1 + s)))
        (fun s => L.toCircle 0 (Circle.exp ((1 - s) * t + s * t'))) →
      ∃ (L' : Knot.Link (𝓡 3) M.carrier 1) (r : ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → M.carrier),
        IsArcPlaced D z (L'.toCircle 0) U e ∧ IsFingerChart (L'.toCircle 0) U e χ t t' r ψ ∧
        ∀ (D' : PointedDiagram) (z' : Set D'.Surface) U' e',
          IsArcPlaced D' z' (L'.toCircle 0) U' e' →
            ∃ U'' e'', IsArcPlaced D' z' (L.toCircle 0) U'' e'')
    (hf : IsFreeDisc E y q χ O) (hq : q ∈ y) {L : Knot.Link (𝓡 3) M.carrier 1}
    {U : Set M.carrier} {e : E.Surface → M.carrier}
    (h : IsArcPlaced hf.stabilised (newPoints χ y q) (L.toCircle 0) U e) :
    ∃ V e', IsArcPlaced E y (L.toCircle 0) V e' := by
  have h0 : (0 : ℝ) < 2 / 5 := by norm_num
  set hs := hf.shrink h0 (by norm_num) with hs_def
  have hsub : ∀ z ∈ closedBall (0 : ℂ) 5, (2 / 5 : ℝ) • z ∈ closedBall (0 : ℂ) 2 := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_of_nonneg h0.le]
    linarith
  have h5 : closedBall (0 : ℂ) 5 ⊆ (fun z : ℂ => (2 / 5 : ℝ) • z) ⁻¹' O :=
    fun z hz => hf.subset (hsub z hz)
  have hclear : Disjoint ((fun z : ℂ => χ ((2 / 5 : ℝ) • z)) '' closedBall 0 5) (obstacles E y q) :=
    hf.avoids.mono_left (by rintro _ ⟨z, hz, rfl⟩; exact mem_image_of_mem χ (hsub z hz))
  obtain ⟨e₁, h₁⟩ := h.of_areDiffeomorphic
    (hf.areDiffeomorphic_of_carries hs (hf.carries_shrink h0 (by norm_num)))
  have hp : IsPlacedPair hs (L.toCircle 0) U e₁ := ⟨h5, hclear, h₁⟩
  obtain ⟨θ, θ', hlt, hl, hr, hin, hG⟩ := hp.exists_lower_arc
  obtain ⟨L', r, ψ, h₂, hc, hback⟩ :=
    hchart h₁ (((finite_singleton _).insert _).union hf.finite.sdiff) hs.isDisc h5 hlt hl hr hin hG
  have hp' : IsPlacedPair hs (L'.toCircle 0) U e₁ := ⟨h5, hclear, h₂⟩
  have hK := (L'.isSmoothEmbedding_toCircle 0).isEmbedding
  obtain ⟨hl', hr', hin'⟩ := hp'.ends_of_chart hK.injective hlt hc
  obtain ⟨g, hg⟩ := exists_isColumnPush hc.contMDiff hc.isOpen_range hc.exists_leftInverse
    (div_pos hc.r_pos (by norm_num : (0 : ℝ) < 4))
  obtain ⟨e', he'⟩ := (IsFingerPair.mk (hp := hp') hK hlt hl' hr' hin' hc hg).exists_isArcPlaced hq
  exact hback E y _ _ he'

end FurtherProofs.RationalSurgery.FloerAnalysis.BP

end
