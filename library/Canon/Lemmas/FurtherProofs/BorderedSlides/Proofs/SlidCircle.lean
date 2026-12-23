/-
The circle after a slide is isotopic to the outer circle of the pants.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.Proofs.BetaSystems
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.RadialShift
import Canon.Lemmas.FloerAnalysis.BP.CircleIsotopyExtension
import Canon.Lemmas.FloerAnalysis.BP.FingerEnd
import Canon.Lemmas.FurtherProofs.BorderedSlides.PlanarCircle
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlidePants
import Canon.Lemmas.FurtherProofs.BorderedSlides.RoundPants
import Canon.Lemmas.FurtherProofs.BorderedSlides.RoundedCircle

/-!
# The circle after a slide

The pants of a slide of a β-circle are carried by an isotopy of the surface.  A circle in the
carried pants that, with the other carried β-circles, does not separate the surface, and on one
side of which both holes lie, is isotopic to the carried outer circle of the pants.

## Main results

* `FurtherProofs.BorderedSlides.IsSlidePants.exists_isotopy`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric BorderedFloer FloerAnalysis FloerTheory.BorderedMoves
open FloerAnalysis.HS (PantsShape roundCircle roundForm roundCurve)
open FloerAnalysis.Isotopy (AmbientIsotopy)

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {i j : Fin H.genus} {p : PantsShape} {ψ : ℂ → H.Surface} {O : Set ℂ}

namespace IsSlidePants

variable (hp : IsSlidePants H i j p ψ O)
  (A : AmbientIsotopy 𝓘(ℝ, ℂ) (H.endChart.symm '' closedBall 0 (1 / 2)))
include hp

/-- The carried pants are a disc. -/
theorem isDisc_comp : BP.IsDisc (A.map 1 ∘ ψ) O :=
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  hp.isDisc.comp_diffeomorph (A.map 1) fun x =>
    FarFloer.Signs.isOrientationPreservingOn_of_diffeotopy A.map A.contMDiff_map A.map_zero 1 x
      (mem_univ x)

/-- The carried pants miss the disc of radius `1/2` at the puncture. -/
theorem disjoint_halfDisc :
    Disjoint ((A.map 1 ∘ ψ) '' p.pants) (H.endChart.symm '' closedBall 0 (1 / 2)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ hx
  have hx' : A.map 1 (ψ z) ∈ H.endChart.symm '' closedBall 0 (1 / 2) := hx
  have he : A.map 1 (A.map 1 (ψ z)) = A.map 1 (ψ z) := A.map_eq_self 1 _ hx'
  rw [(A.map 1).injective he] at hx'
  obtain ⟨w, hw, hwz⟩ := hx'
  refine disjoint_left.1 hp.disjoint_chart (mem_image_of_mem ψ hz) (subset_closure ?_)
  rw [← hwz]
  refine H.endChart.map_target ?_
  rw [H.endChart_spec.2.2.1]
  exact closedBall_subset_ball (by norm_num) hw

/-- A point of the carried pants on another carried circle is on the rim of the second hole. -/
theorem mem_kept {l : Fin H.genus} (hl : l ≠ i) {z : ℂ} (hz : z ∈ p.pants)
    (h : (A.map 1 ∘ ψ) z ∈ A.map 1 '' range (H.beta l)) :
    l = j ∧ z ∈ roundCircle p.keptLeft p.keptRight := by
  obtain ⟨y, hy, he⟩ := h
  have h' : ψ z ∈ range (H.beta l) := (A.map 1).injective he ▸ hy
  by_cases hlj : l = j
  · subst hlj
    rw [← hp.kept] at h'
    obtain ⟨w, hw, he'⟩ := h'
    exact ⟨rfl, hp.isDisc.injOn (hp.subset (mem_pants_of_mem_kept hw).1) (hp.subset hz) he' ▸ hw⟩
  · exact absurd h' (disjoint_left.1 (hp.disjoint l hl hlj) (mem_image_of_mem ψ hz))

/-- **The isotopy.**  A circle in the carried pants that does not separate the surface with the
other carried circles, and on one side of which both holes lie, is carried to the outer circle of
the pants by an isotopy that keeps the other circles. -/
theorem exists_isotopy {c : Fin H.genus → Circle → H.Surface}
    (hc : ∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c l))
    (hd : Pairwise fun l m => Disjoint (range (c l)) (range (c m)))
    (hout : ∀ l, Disjoint (range (c l)) (H.endChart.symm '' closedBall 0 (1 / 2)))
    (hconn : IsPreconnected (⋃ l, range (c l))ᶜ)
    (hl : ∀ l, l ≠ i → range (c l) = A.map 1 '' range (H.beta l))
    (hi : range (c i) ⊆ (A.map 1 ∘ ψ) '' (p.pants \ roundCircle p.outLeft p.outRight))
    {L : Set H.Surface} (hL : IsPreconnected L) (hLi : Disjoint L (range (c i)))
    (hLp : L ⊆ (A.map 1 ∘ ψ) '' {z ∈ O | roundForm p.outLeft p.outRight z < 0})
    (hL₁ : (L ∩ (A.map 1 ∘ ψ) '' {z ∈ O | roundForm p.oldLeft p.oldRight z < 0}).Nonempty)
    (hL₂ : (L ∩ (A.map 1 ∘ ψ) '' {z ∈ O | roundForm p.keptLeft p.keptRight z < 0}).Nonempty) :
    ∃ (B : AmbientIsotopy 𝓘(ℝ, ℂ) (H.endChart.symm '' closedBall 0 (1 / 2)))
      (σ : Fin H.genus ≃ Fin H.genus),
        ∀ l, B.map 1 '' range (c l) = A.map 1 '' pantsBeta H i p ψ (σ l) := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  have hf := hp.isDisc_comp A
  have hdisc := hp.disjoint_halfDisc A
  have hkept : ∀ {l z}, l ≠ i → z ∈ p.pants → (A.map 1 ∘ ψ) z ∈ range (c l) →
      l = j ∧ z ∈ roundCircle p.keptLeft p.keptRight := fun h hz hzl =>
    hp.mem_kept A h hz (hl _ h ▸ hzl)
  set f : ℂ → H.Surface := A.map 1 ∘ ψ with hfdef
  obtain ⟨γ, hγ, hγr, hγout, hγin⟩ := exists_planarCircle hf hp.subset (hc i) hi hL hLi hLp hL₁ hL₂
    hconn (disjoint_left.2 fun x hx hxi => hx (mem_iUnion.2 ⟨i, hxi⟩)) (by
      rintro _ ⟨⟨z, hz, rfl⟩, hzi⟩ hx
      obtain ⟨l, hxl⟩ := mem_iUnion.1 hx
      have hli : l ≠ i := fun h => hzi (h ▸ hxl)
      exact hz.2.2.2.ne' (hkept hli hz.1 hxl).2)
    (fun hsub => by
      have h0 : H.puncture ∈ H.endChart.symm '' closedBall 0 (1 / 2) :=
        image_mono ball_subset_closedBall (Gluing.puncture_mem H (by norm_num))
      refine disjoint_left.1 hdisc (hsub fun hx => ?_) h0
      obtain ⟨l, hl'⟩ := mem_iUnion.1 hx
      exact disjoint_left.1 (hout l) hl' h0)
  -- the round disc
  have hR : 0 < (p.outRight - p.outLeft) / 2 := by
    linarith [p.outLeft_lt, p.old_lt, p.oldRight_lt, p.kept_lt, p.keptRight_lt]
  have hball : ∀ z, z ∈ ball ((((p.outLeft + p.outRight) / 2 : ℝ) : ℂ))
      ((p.outRight - p.outLeft) / 2) ↔ roundForm p.outLeft p.outRight z < 0 := fun z => by
    rw [HS.roundForm_eq_norm, sub_neg, mem_ball_iff_norm, sq_lt_sq₀ (norm_nonneg _) hR.le]
  have hcball : ∀ z, z ∈ closedBall ((((p.outLeft + p.outRight) / 2 : ℝ) : ℂ))
      ((p.outRight - p.outLeft) / 2) ↔ roundForm p.outLeft p.outRight z ≤ 0 := fun z => by
    rw [HS.roundForm_eq_norm, sub_nonpos, mem_closedBall_iff_norm,
      sq_le_sq₀ (norm_nonneg _) hR.le]
  have hsphere : sphere ((((p.outLeft + p.outRight) / 2 : ℝ) : ℂ))
      ((p.outRight - p.outLeft) / 2) = roundCircle p.outLeft p.outRight :=
    Set.ext fun z => (HS.roundForm_eq_zero_iff (by linarith) z).symm
  have hin : closedBall ((((p.outLeft + p.outRight) / 2 : ℝ) : ℂ)) ((p.outRight - p.outLeft) / 2) \
      Jordan.inside (range γ) ⊆ p.pants := fun z hz => hγin ⟨(hcball z).1 hz.1, hz.2⟩
  -- the new family
  set κ : Fin H.genus → Circle → H.Surface := fun l =>
    if l = i then f ∘ roundCurve p.outLeft p.outRight else c l with hκdef
  have hκi : range (κ i) = f '' roundCircle p.outLeft p.outRight := by
    simp only [hκdef, if_pos]
    rw [range_comp, HS.range_roundCurve (by linarith)]
  have hκl : ∀ l, l ≠ i → κ l = c l := fun l h => if_neg h
  have hdis : ∀ l, l ≠ i → Disjoint (f '' (closedBall ((((p.outLeft + p.outRight) / 2 : ℝ) : ℂ))
      ((p.outRight - p.outLeft) / 2) \ Jordan.inside (range γ))) (range (c l)) := by
    intro l h
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hzl
    obtain ⟨rfl, hzk⟩ := hkept h (hin hz) hzl
    -- the second hole is inside the circle
    have hsub : {w | roundForm p.keptLeft p.keptRight w < 0} ⊆ Jordan.inside (range γ) :=
      fun w hw => by_contra fun hwi => not_lt.2 (hγin ⟨(roundForm_neg_of_inner
        (p.outLeft_lt.trans (p.old_lt.trans p.oldRight_lt)) p.kept_lt p.keptRight_lt
        (show roundForm _ _ w < 0 from hw).le).le, hwi⟩).2.2 hw
    have hcl : z ∈ closure (Jordan.inside (range γ)) :=
      closure_mono hsub (mem_closure_sides p.kept_lt hzk).1
    have hγc : IsClosed (range γ) := (isCompact_range hγ.isEmbedding.continuous).isClosed
    by_cases hzi : z ∈ range γ
    · exact disjoint_left.1 (hd h) hzl (hγr.subset (mem_image_of_mem f hzi))
    · refine hzi (Jordan.frontier_inside_subset hγc ⟨hcl, ?_⟩)
      rw [(Jordan.isOpen_inside hγc).interior_eq]
      exact hz.2
  have hiso : IsSmoothCircleIsotopy (H.endChart.symm '' closedBall 0 (1 / 2)) c κ :=
    isSmoothCircleIsotopy_rim hf.isOpen hf.contMDiffOn
      (fun z hz => (BP.bijective_of_det_ne_zero (hf.det_pos z hz).ne').injective) hf.injOn hγ
      (fun z hz => (hball z).2 (hγout hz)) (hin.trans hp.subset) (hdisc.mono_left (image_mono hin))
      (fun l _ => ⟨hc l, hout l⟩) hd hdis (fun l h => congrArg range (hκl l h)) hγr.symm
      (hκi.trans (congrArg (f '' ·) hsphere.symm))
  obtain ⟨D, hD, hD', hD0, hDfix, hDr⟩ := BP.exists_diffeotopy_of_isSmoothCircleIsotopy
    (FloerTheory.BorderedUniqueness.Nice.isClosed_disc H (by norm_num)) isCompact_univ
    (subset_univ _) hiso
  have hout' : ∀ l, l ≠ i → Disjoint (range (κ i)) (range (κ l)) := fun l h => by
    rw [hκi, hκl l h]
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hzl
    have hz' := mem_pants_of_mem_outer hz
    exact hz'.2.2.ne' (hkept h hz'.1 hzl).2
  obtain ⟨π, hπ⟩ := exists_equiv_of_range_eq (f := fun l => D 1 '' range (c l))
    (fun l m hlm => injective_range_of_pairwise_disjoint hd ((D 1).injective.image_injective hlm))
    (c := κ) (fun l m hlm => by
      by_cases h : l = i
      · subst h
        exact hout' m hlm.symm
      · by_cases hm : m = i
        · subst hm
          exact (hout' l h).symm
        · show Disjoint (range (κ l)) (range (κ m))
          rw [hκl l h, hκl m hm]
          exact hd hlm) hDr
  refine ⟨⟨D, hD, hD', hD0, hDfix⟩, π, fun l => (hπ l).trans ?_⟩
  by_cases h : π l = i
  · rw [h, hκi, pantsBeta_self, hfdef, image_comp]
  · rw [hκl _ h, pantsBeta_of_ne h, hl _ h]

end IsSlidePants

end FurtherProofs.BorderedSlides

end
