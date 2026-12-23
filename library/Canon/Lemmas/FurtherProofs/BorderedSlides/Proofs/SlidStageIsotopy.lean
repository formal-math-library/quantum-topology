/-
The stage after a slide and the diagram after the slide of a β-circle are isotopic.
-/
import Canon.Bridge.Proofs.Sutured.Nice.BandSum.Handleslide
import Canon.Lemmas.FurtherProofs.BorderedInvariance.Proofs.NiceIsotopy
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SiteInPants
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlidCircle

/-!
# The stage after a slide

A free circle of a stage is slid over another one at a site whose bridge runs in the carried pants
of a slide of a β-circle.  The β-circles of the stage after the slide are isotopic to those of the
diagram after the slide of the β-circle.

## Main results

* `FurtherProofs.BorderedSlides.isBetaIsotopy_of_carried`: isotopies before and after a match.
* `FurtherProofs.BorderedSlides.IsSlidePants.isBetaIsotopy_slid`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric BorderedFloer BorderedFloer.Gluing FloerAnalysis FloerTheory.BorderedMoves
open FloerAnalysis.HS (PantsShape roundCircle roundForm)
open FloerAnalysis.Isotopy (AmbientIsotopy)
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] cappedFrame

variable {k : ℕ} {Z : PointedMatchedCircle k} {T : AnalyticBorderedDiagram Z}

/-- β-circles that an isotopy, a match of the α-curves and another isotopy carry to those of a
diagram are isotopic to them. -/
theorem isBetaIsotopy_of_carried {N : AnalyticBorderedDiagram Z} (e : SurfaceMatch N T)
    (ha : e.MatchesAlpha) (hc : e.MatchesArcs) {V : Set N.Surface} (hV : V ∈ 𝓝 N.puncture)
    (B : AmbientIsotopy 𝓘(ℝ, ℂ) V) {W : Set T.Surface} (hW : W ∈ 𝓝 T.puncture)
    (A : AmbientIsotopy 𝓘(ℝ, ℂ) W) (σ : Fin N.genus ≃ Fin T.genus)
    (h : ∀ l, A.map 1 '' (e.map '' (B.map 1 '' range (N.beta l))) = range (T.beta (σ l))) :
    IsBetaIsotopy N T := by
  obtain ⟨D, hD⟩ := ((conjIsotopy e.map B).restrict (P := e.map '' V ∩ W)
    inter_subset_left).exists_trans inter_subset_right A
  refine ⟨e, ha, hc, e.map '' V ∩ W, Filter.inter_mem ?_ hW, D, σ, fun l => ?_⟩
  · exact e.map_puncture ▸ e.map.toHomeomorph.isOpenMap.image_mem_nhds hV
  · rw [← h l, ← conjIsotopy_image, image_image (A.map 1)]
    exact image_congr fun x _ => (hD x).1

variable {C : AnalyticBorderedDiagram Z.reverse} {H : AnalyticBorderedDiagram Z}
  {i j : Fin H.genus} {p : PantsShape} {ψ : ℂ → H.Surface} {O : Set ℂ}
  {γ : Fin C.genus → Circle → Capped C H} {n : ℕ} {w : Fin n → Capped C H} {ρ : ℝ}
  {b₀ b b' : Fin H.genus → Circle → Capped C H}

/-- **The stage after a slide** in the pants of a slide of a β-circle. -/
theorem IsSlidePants.isBetaIsotopy_slid (hp : IsSlidePants H i j p ψ O)
    (A : AmbientIsotopy 𝓘(ℝ, ℂ) (H.endChart.symm '' closedBall 0 (1 / 2)))
    (hA : ∀ l t, A.map 1 (H.beta l t) = pulled b l t) (hb : IsFreeSystem γ b₀ b)
    (hb' : IsFreeSystem γ b' b')
    {site : (stageSystem γ b (stageBase C H ρ w)).SlideSite (cappedFrame C H).orientation}
    (hsub : site.map '' bridgeDomain site.width ⊆ workSet C H ρ)
    (hsrc : upperIndex C H site.src = .inr i) (hover : upperIndex C H site.over = .inr j)
    (hbridge : ∀ x y, |x| < site.width → 0 < y → y < 3 →
      site.map (x, y) ∈ right C H '' ((A.map 1 ∘ ψ) '' p.pants))
    (hout : ∀ q ∈ bridgeDomain site.width, 2 ≤ q.2 →
      site.map q ∉ right C H '' ((A.map 1 ∘ ψ) '' roundCircle p.outLeft p.outRight))
    (hi : range (b' i) = site.slidCircle) (hl : ∀ l, l ≠ i → b' l = b l)
    {e : SurfaceMatch H T} (ha : e.MatchesAlpha) (hc : e.MatchesArcs) {W : Set T.Surface}
    (hW : W ∈ 𝓝 T.puncture) {D : AmbientIsotopy 𝓘(ℝ, ℂ) W} {σ : Fin H.genus ≃ Fin T.genus}
    (hT : ∀ l, D.map 1 '' (e.map '' pantsBeta H i p ψ l) = range (T.beta (σ l))) :
    IsBetaIsotopy hb'.bordered T := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  have hf := hp.isDisc_comp A
  have hdisc := hp.disjoint_halfDisc A
  -- the site in the diagram
  set m : ℝ × ℝ → H.Surface := fun q => (right C H).symm (site.map q) with hm
  have hmem : ∀ {q}, q ∈ bridgeDomain site.width → m q ∈ (right C H).source ∧
      right C H (m q) = site.map q := fun {q} hq => by
    obtain ⟨y, hy, he⟩ := (hsub (mem_image_of_mem _ hq)).1
    have hys := outside_subset_source C H hy
    have hmy : m q = y := by rw [hm, ← (right C H).left_inv hys, he]
    exact ⟨hmy ▸ hys, hmy ▸ he⟩
  have hsource : ∀ {x}, x ∈ (A.map 1 ∘ ψ) '' p.pants → (right C H).symm (right C H x) = x :=
    fun {x} hx => (right C H).left_inv (outside_subset_source C H (disjoint_left.1 hdisc hx))
  have hring : ∀ {a c l}, ψ '' roundCircle a c = range (H.beta l) →
      (A.map 1 ∘ ψ) '' roundCircle a c = range (pulled b l) := fun {a c l} h => by
    rw [image_comp, h, ← range_comp]
    exact congrArg range (funext fun t => hA l t)
  have hline : ∀ {l s x y}, upperIndex C H s = .inr l →
      site.map (x, y) ∈ (stageSystem γ b (stageBase C H ρ w)).beta s →
        m (x, y) ∈ range (pulled b l) := by
    intro l s x y hs h
    have h' : site.map (x, y) ∈ range (upperFamily γ b s) := h
    rw [upperFamily, hs] at h'
    obtain ⟨t, ht⟩ := h'
    exact ⟨t, congrArg (right C H).symm ht⟩
  have hrim : ∀ {q l}, q ∈ bridgeDomain site.width → m q ∈ range (pulled b l) →
      q.2 = 0 ∨ q.2 = 3 := by
    rintro q l hq ⟨t, ht⟩
    refine (site.beta_iff q hq).1 ((betaUnion_stageSystem _).symm.subset
      (.inr (mem_iUnion.2 ⟨l, t, ?_⟩)))
    rw [← (hb.pulled_spec l t).2.2, ht, (hmem hq).2]
  obtain ⟨hloop, L, hL, hLs, hLp, hL₁, hL₂⟩ := exists_bridge hf hp.subset (m := m) site.width_pos
    site.width_le
    ((right C H).continuousOn_symm.comp site.continuousOn_map fun q hq =>
      (hmem hq).2 ▸ (right C H).map_source (hmem hq).1)
    (fun V hV hVo => by
      rw [hm, show (fun q => (right C H).symm (site.map q)) = (right C H).symm ∘ site.map from rfl,
        image_comp]
      refine (right C H).symm.isOpen_image_of_subset_source (site.isOpen_image hVo hV) ?_
      rintro _ ⟨q, hq, rfl⟩
      exact (hmem (hV hq)).2 ▸ (right C H).map_source (hmem (hV hq)).1)
    (fun x y n => congrArg (right C H).symm (site.map_add_int x y n))
    (fun q hq q' hq' h => site.injective_mod q hq q' hq' (by
      rw [← (hmem hq).2, h, (hmem hq').2]))
    (fun x => (hring hp.old).symm ▸ hline hsrc site.map_mem_beta_src)
    (fun x => (hring hp.kept).symm ▸ hline hover site.map_mem_beta_over)
    (fun q hq h => by
      rw [hring hp.old, hring hp.kept] at h
      exact h.elim (hrim hq) (hrim hq))
    (fun x y hx h0 h3 => by
      obtain ⟨v, hv, he⟩ := hbridge x y hx h0 h3
      have : m (x, y) = v := (congrArg (right C H).symm he).symm.trans (hsource hv)
      exact this ▸ hv)
    (fun q hq h2 h => hout q hq h2 ⟨_, h, (hmem hq).2⟩)
  have hslid : ∀ x, x ∈ range (pulled b' i) → ∃ s, m (Slide.loop site.width s) = x := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨u, hu⟩ := hi.subset (mem_range_self t)
    exact ⟨_, congrArg (right C H).symm hu⟩
  have hcirc := hb'.pulled_circles
  have hconn : IsPreconnected (⋃ l, range (pulled b' l))ᶜ := by
    refine hb'.bordered.connected.2.isPreconnected.subset_closure (fun x hx h => hx (.inr h))
      fun x hx => ?_
    by_cases hxp : x = H.puncture
    · subst hxp
      refine mem_closure_iff_nhds.2 fun t ht => ?_
      obtain ⟨y, hy, hyp⟩ := mem_closure_iff_nhds.1
        (Isotopy.dense_compl_of_finite 𝓘(ℝ, ℂ) (finite_singleton H.puncture) H.puncture) _
        (Filter.inter_mem ht (halfDisc_mem_nhds H))
      refine ⟨y, hy.1, fun h => h.elim hyp fun h => ?_⟩
      obtain ⟨l, u, rfl⟩ := mem_iUnion.1 h
      exact (hb'.pulled_spec l u).1 hy.2
    · exact subset_closure fun h => h.elim hxp hx
  obtain ⟨B, τ, hB⟩ := hp.exists_isotopy A (c := pulled b') (fun l => (hcirc.1 l).1) hcirc.2
    (fun l => disjoint_left.2 fun x ⟨t, ht⟩ hx => (hb'.pulled_spec l t).1 (ht ▸ hx)) hconn
    (fun l h => by
      rw [← range_comp]
      exact congrArg range (funext fun t => by
        rw [comp_apply, hA l t, pulled, pulled, hl l h]))
    (fun x hx => by
      obtain ⟨s, rfl⟩ := hslid x hx
      exact hloop s)
    hL (disjoint_right.2 fun x hx => by
      obtain ⟨s, rfl⟩ := hslid x hx
      exact hLs s) hLp hL₁ hL₂
  -- the inverse of the carrying isotopy brings the circles to those of the slide
  obtain ⟨E, hE⟩ := B.exists_trans Subset.rfl A.inv
  have hEl : ∀ l : Fin H.genus, E.map 1 '' range (pulled b' l) = pantsBeta H i p ψ (τ l) := by
    intro l
    rw [image_congr fun x _ => (hE x).1, ← image_image, hB, image_image]
    simp [A.inv_map]
  exact isBetaIsotopy_of_carried (hb'.surfaceMatch.symm.trans e)
    (SurfaceMatch.MatchesAlpha.trans ⟨Equiv.refl _, fun _ => image_id _⟩ ha)
    (SurfaceMatch.MatchesArcs.trans (fun _ => image_id _) hc) (halfDisc_mem_nhds H) E hW D
    (τ.trans σ) fun l => (congrArg (fun X => D.map 1 '' (e.map '' X)) (hEl l)).trans (hT (τ l))

end FurtherProofs.BorderedSlides

end
