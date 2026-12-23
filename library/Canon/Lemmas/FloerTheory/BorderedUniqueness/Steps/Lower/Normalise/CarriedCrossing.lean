/-
The carried curves of a slide cross the cleared circles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.NeckBands
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.BandSum
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.CrossesLocally
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.PlaneCurves

/-!
# Crossings of the carried curves

Off the rectangle of a band path two band sums along it have the same points.  So curves of the
piece whose glued circles are a band sum cross β-circles off the rectangle when some band sum of
the same width and height does.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.crosses_carried`: the crossing.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)
open FloerTheory.BorderedUniqueness.Cap
open FloerTheory.BorderedUniqueness.Glue (fixedSide)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

/-- **The carried curves cross** what the band sum of the same size crosses. -/
theorem crosses_carried {Q : Set (GluedSurface L H)}
    {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H} (hG : IsNeckBands L H Q G)
    (hβ : ∀ j, Disjoint (range (H.beta j)) (closure H.endChart.source))
    {s₀ : Fin H.alphaCount ⊕ Fin (2 * 1)} {s j : Fin (L.genus + H.genus)}
    (hs : lowerIndex L H s = curveIndex s₀) {ψ : ℝ × ℝ → GluedSurface L H} {u₀ w₀ δ ε η : ℝ}
    (hψ : IsBandPath G (circleSet (gluedBased L H).upper) s j ψ u₀ w₀ δ) (hεδ : ε ≤ δ)
    (hη : 0 ≤ η) {χ : ℂ → H.Surface} {O T : Set ℂ}
    (hcl : Disjoint (χ '' O) (closure H.endChart.source)) {A' A₀ : AlphaCurves H 1}
    (hA' : ∀ i, range (Sum.elim A'.alpha A'.arc i) =
      if i = s₀ then (range (Sum.elim H.alpha H.arc s₀) \ χ '' O) ∪ χ '' (O ∩ T)
      else range (Sum.elim H.alpha H.arc i))
    {g : ℝ → ℝ} (hg : ∀ y ∈ Icc 0 (1 - η), |g y| ≤ ε)
    (hsum : (range (fun u => G s (u, 0)) \ (right L H ∘ χ) '' O) ∪
        (right L H ∘ χ) '' (O ∩ T) =
      (fun u => G s (u, 0)) '' Icc (u₀ + ε) (u₀ + 2 * π - ε) ∪
        (fun u => G j (u, η)) '' Icc (w₀ + ε) (w₀ + 2 * π - ε) ∪
        ((fun y => ψ (g y, y)) '' Icc 0 (1 - η) ∪ (fun y => ψ (-g y, y)) '' Icc 0 (1 - η)))
    (hx₀ : A₀.Crosses (BetaCurves.self H))
    (h₀ : IsBandSum G s j ψ u₀ w₀ ε η (slidLower A₀ hx₀)) :
    A'.Crosses (BetaCurves.self H) := by
  set M := (fun u => G s (u, 0)) '' Icc (u₀ + ε) (u₀ + 2 * π - ε) ∪
    (fun u => G j (u, η)) '' Icc (w₀ + ε) (w₀ + 2 * π - ε)
  have hrect : IsClosed (pathRect ψ δ 1) := by
    obtain ⟨U, -, hsub, hc, -, -⟩ := hψ.chart
    exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (hc.continuousOn.mono hsub)).isClosed
  -- off the rectangle a band sum consists of its main part
  have hstrand : ∀ {g : ℝ → ℝ}, (∀ y ∈ Icc 0 (1 - η), |g y| ≤ ε) → ∀ {p}, p ∉ pathRect ψ δ 1 →
      (p ∈ M ∪ ((fun y => ψ (g y, y)) '' Icc 0 (1 - η) ∪
        (fun y => ψ (-g y, y)) '' Icc 0 (1 - η)) ↔ p ∈ M) := by
    intro g hg p hp
    refine ⟨fun h => h.elim id fun h' => absurd ?_ hp, Or.inl⟩
    rcases h' with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact mem_image_of_mem ψ ⟨abs_le.1 ((hg y hy).trans hεδ), hy.1, by linarith [hy.2]⟩
    · exact mem_image_of_mem ψ
        ⟨abs_le.1 ((abs_neg (g y)).trans_le ((hg y hy).trans hεδ)), hy.1, by linarith [hy.2]⟩
  set N := ((right L H).source ∩ right L H ⁻¹' (pathRect ψ δ 1)ᶜ) \ closure H.endChart.source
  have hN : IsOpen N :=
    ((right L H).continuousOn.isOpen_inter_preimage (right L H).open_source
      hrect.isOpen_compl).sdiff isClosed_closure
  refine crosses_of_inter_eq one_pos hx₀ hN (fun b => ?_) ?_
  · rintro _ ⟨t, rfl⟩
    have hcl := disjoint_left.1 (hβ b) (mem_range_self t)
    refine ⟨⟨Glue.mem_source_of_notMem_closure L H hcl, fun hr => ?_⟩, hcl⟩
    refine disjoint_left.1 hψ.disjoint hr
      (mem_iUnion.2 ⟨(upperIndex L H).symm (.inr b), t, ?_⟩)
    show upperCircle L H (upperIndex L H ((upperIndex L H).symm (.inr b))) t = _
    rw [Equiv.apply_symm_apply]
    rfl
  -- the points off the rectangle and the chart
  set K := ⋃ k, ⋃ _ : k ≠ s, range fun u => G k (u, 0)
  suffices key : ∀ y ∈ N, (y ∈ A'.points ↔ right L H y ∈ K ∪ M) ∧
      (y ∈ A₀.points ↔ right L H y ∈ K ∪ M) from
    Set.ext fun y => ⟨fun h => ⟨(key y h.2).2.2 ((key y h.2).1.1 h.1), h.2⟩,
      fun h => ⟨(key y h.2).1.2 ((key y h.2).2.1 h.1), h.2⟩⟩
  rintro y ⟨⟨hys, hyr⟩, hyc⟩
  refine ⟨?_, ?_⟩
  · have hpunct : y ≠ H.puncture := fun h => hyc (h ▸ subset_closure H.endChart_spec.1)
    have himg : ∀ {X : Set ℂ}, X ⊆ O →
        (right L H y ∈ (right L H ∘ χ) '' X ↔ y ∈ χ '' X) := fun {X} hX => by
      rw [image_comp]
      refine (right L H).injOn.mem_image_iff ?_ hys
      exact fun z hz => Glue.mem_source_of_notMem_closure L H
        (disjoint_left.1 hcl (image_mono hX hz))
    have hslid : (y ∈ range (Sum.elim A'.alpha A'.arc s₀)) ↔ right L H y ∈ M := by
      have hcore := right_mem_lowerCircle_iff (L := L) hyc s₀
      rw [← hs, ← hG.core s] at hcore
      rw [hA', if_pos rfl, ← hstrand hg hyr, ← hsum, mem_union, mem_sdiff, mem_union, mem_sdiff,
        himg subset_rfl, himg inter_subset_left, hcore]
    constructor
    · intro hy
      obtain ⟨i, u, hu⟩ := exists_curve_of_mem_points A' hy hpunct
      by_cases hi : i = s₀
      · exact Or.inr (hslid.1 (hi ▸ ⟨u, hu⟩))
      · refine Or.inl (mem_iUnion.2 ⟨(lowerIndex L H).symm (curveIndex i),
          mem_iUnion.2 ⟨fun h => hi ?_, ?_⟩⟩)
        · have := congrArg (lowerIndex L H) h
          rw [Equiv.apply_symm_apply, hs] at this
          exact Sum.map_injective.2 ⟨Sum.inr_injective, injective_id⟩ this
        · rw [hG.core, Equiv.apply_symm_apply]
          refine (right_mem_lowerCircle_iff hyc i).2 ?_
          exact ((hA' i).trans (if_neg hi)).le ⟨u, hu⟩
    · rintro (h | h)
      · simp only [K, mem_iUnion] at h
        obtain ⟨k, hk, h⟩ := h
        rw [hG.core] at h
        obtain ⟨i, hi⟩ : ∃ i, lowerIndex L H k = curveIndex i := by
          rcases hp : lowerIndex L H k with (a | a) | l
          · rw [hp] at h
            obtain ⟨t, ht⟩ := h
            have hl : lowerCircle L H (.inl (.inl a)) t ∈ fixedSide L H :=
              Glue.left_mem_fixedSide L H (alpha_notMem L a t)
            exact absurd (ht ▸ hl) (right_notMem_fixedSide hyc)
          · exact ⟨.inl a, rfl⟩
          · exact ⟨.inr l, rfl⟩
        have hne : i ≠ s₀ := fun he => hk ((lowerIndex L H).injective (by rw [hi, he, hs]))
        rw [hi] at h
        have hmem := (right_mem_lowerCircle_iff hyc i).1 h
        obtain ⟨u, hu⟩ := ((hA' i).trans (if_neg hne)).ge hmem
        exact hu ▸ curve_mem_points A' i u
      · obtain ⟨u, hu⟩ := hslid.2 h
        exact hu ▸ curve_mem_points A' s₀ u
  · refine (mem_lowerCircle_iff (L := L) (H := Glue.alphaDiagram A₀ hx₀) hyc).symm.trans ?_
    obtain ⟨g₀, -, -, -, hg₀, -, hrange⟩ := h₀.range_slid
    have hg₀' : ∀ y ∈ Icc 0 (1 - η), |g₀ y| ≤ ε := fun y hy => by
      rw [abs_of_pos (hg₀ y hy).1]
      exact (hg₀ y hy).2
    constructor
    · intro h
      obtain ⟨p, hp⟩ := mem_iUnion.1 h
      obtain ⟨k, rfl⟩ := (lowerIndex L H).surjective p
      rcases eq_or_ne k s with rfl | hk
      · exact Or.inr ((hstrand hg₀' hyr).1 (hrange ▸ hp))
      · exact Or.inl (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨hk, h₀.range_other k hk ▸ hp⟩⟩)
    · rintro (h | h)
      · simp only [K, mem_iUnion] at h
        obtain ⟨k, hk, h⟩ := h
        exact mem_iUnion.2 ⟨lowerIndex L H k, (h₀.range_other k hk).ge h⟩
      · exact mem_iUnion.2 ⟨lowerIndex L H s, hrange.ge ((hstrand hg₀' hyr).2 h)⟩

end FloerTheory.BorderedUniqueness.Lower

end
