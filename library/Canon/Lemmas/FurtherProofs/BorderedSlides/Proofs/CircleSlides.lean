/-
Slides of the α-circles of a diagram and slides of stages.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.AlphaImage
import Canon.Lemmas.FloerAnalysis.ISO.AmbientTransfer
import Canon.Lemmas.FurtherProofs.BorderedSlides.PlanarCircle
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.CappedPants
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SiteInPants
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlidAlphaStage
import Canon.Lemmas.FurtherProofs.BorderedSlides.RimIsotopy

/-!
# Slides of the α-circles

An α-circle of a diagram slides over another one, along a pair of pants.  At a site in these pants
the lower circle over the first one is slid over that of the second one.  The α-curves after the
slide are moved, off the chart at the puncture, to curves whose lower circles are those after the
slide at the site.

## Main results

* `FurtherProofs.BorderedSlides.exists_alphaCurves_of_circleSlide`: the moved α-curves.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Metric HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.HS (PantsShape roundCircle roundForm)
open FloerAnalysis.Isotopy (AmbientIsotopy)
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)
open FloerTheory.BorderedUniqueness.Glue FloerTheory.BorderedUniqueness.Lower
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open Manifold3 (circleSet)
open FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] cappedFrame

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {ψ : ℂ → H.Surface} {O : Set ℂ} {p : PantsShape}

/-- The lower circles of a diagram in which one α-circle is replaced by another circle. -/
theorem range_lowerCircle_curvesDiagram {A : AlphaCurves H 1} {B : BetaCurves H 1}
    (hx : A.Crosses B) {i : Fin H.alphaCount} {s : Fin (curveCount C H)}
    (hs : lowerIndex C H s = .inl (.inr i)) {c : Fin (curveCount C H) → Set (Capped C H)}
    (hc : ∀ l, c l = range (lowerFamily C H l)) {J : Set (Capped C H)}
    (hi : right C H '' range (A.alpha i) = J)
    (hα : ∀ a, a ≠ i → range (A.alpha a) = range (H.alpha a))
    (ha : ∀ a, range (A.arc a) = range (H.arc a)) (l : Fin (curveCount C H)) :
    range (lowerFamily C (curvesDiagram A B hx) l) = update c s J l := by
  let F : (Fin C.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin (2 * k) → Set (Capped C H) := fun x =>
    range (lowerCircle C (curvesDiagram A B hx) x)
  have hF : ∀ x, x ≠ .inl (.inr i) → F x = range (lowerCircle C H x) := by
    rintro ((a | a) | a) hne
    · rfl
    · show range (right C H ∘ A.alpha a) = range (right C H ∘ H.alpha a)
      rw [range_comp, range_comp, hα a fun h => hne (h ▸ rfl)]
    · show range (gluedArcCircle C (curvesDiagram A B hx) a) = range (gluedArcCircle C H a)
      refine (range_gluedArcCircle C (curvesDiagram A B hx) a).trans (Eq.trans ?_
        (range_gluedArcCircle C H a).symm)
      exact congrArg (fun t => left C H '' (range (C.arc a) \ C.endChart.symm '' ball 0 (1 / 2)) ∪
        right C H '' (t \ H.endChart.symm '' ball 0 (1 / 2)) ∪
        {p | ∃ q, Z.reverse.matching q = a ∧ ∃ r ∈ Icc (1 / 8 : ℝ) (1 / 2), neckPoint C H q r = p})
        (ha a)
  show F (lowerIndex C H l) = _
  by_cases hl : l = s
  · rw [hl, update_self, hs, ← hi]
    exact range_comp (right C H) (A.alpha i)
  · rw [update_of_ne hl, hc]
    exact hF _ fun h => hl ((lowerIndex C H).injective (h.trans hs.symm))

/-- **The moved α-curves.** -/
theorem exists_alphaCurves_of_circleSlide (hψ : BP.IsDisc ψ O) (hpO : p.pants ⊆ O)
    {i j : Fin H.alphaCount} (hold : ψ '' roundCircle p.oldLeft p.oldRight = range (H.alpha i))
    (hkept : ψ '' roundCircle p.keptLeft p.keptRight = range (H.alpha j))
    (hdis : ∀ l, l ≠ i → l ≠ j → Disjoint (ψ '' p.pants) (range (H.alpha l)))
    (hav : Disjoint (ψ '' p.pants) (closure H.endChart.source ∪ ⋃ l, range (H.arc l)))
    {A : AlphaCurves H 1} (ha : ∀ l, range (A.arc l) = range (H.arc l))
    {σ : Equiv.Perm (Fin H.alphaCount)}
    (hα : ∀ l, l ≠ i → range (A.alpha (σ l)) = range (H.alpha l))
    (hA : ψ '' roundCircle p.outLeft p.outRight = range (A.alpha (σ i))) {n : ℕ}
    {X : CurveSystem (Capped C H) (curveCount C H) n}
    {o : Canon.ManifoldOrientation (𝓡 2) (Capped C H)} (site : X.SlideSite o)
    (hX : ∀ l, X.beta l = range (lowerFamily C H l))
    (hi : lowerIndex C H site.src = .inl (.inr i)) (hj : lowerIndex C H site.over = .inl (.inr j))
    (hout : ∀ q ∈ bridgeDomain site.width, 2 ≤ q.2 →
      site.map q ∉ right C H '' (ψ '' roundCircle p.outLeft p.outRight))
    (hbridge : ∀ x y, |x| < site.width → 0 < y → y < 3 →
      site.map (x, y) ∈ right C H '' (ψ '' p.pants))
    (hc : IsPreconnected (site.slidSystem.betaUnion)ᶜ) {q₀ : Capped C H}
    (hq : q₀ ∉ site.slidSystem.betaUnion) (hq' : q₀ ∉ right C H '' (ψ '' p.pants)) :
    ∃ (A' : AlphaCurves H 1) (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (closure H.endChart.source)),
      (∀ l, A'.alpha l = Φ.map 1 ∘ A.alpha (σ l)) ∧ (∀ l, A'.arc l = Φ.map 1 ∘ A.arc l) ∧
      ∀ (B : BetaCurves H 1) (hx : A'.Crosses B) l,
        range (lowerFamily C (curvesDiagram A' B hx) l) = site.slidSystem.beta l := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := SmoothEmbedding.isManifold_real H.Surface
  have : CompactSpace H.Surface := H.compactSpace
  obtain ⟨O', hf, hpO', -⟩ := exists_isDisc_right C hψ hpO (hav.mono_right subset_union_left)
  have hsrc : (right C H ∘ ψ) '' roundCircle p.oldLeft p.oldRight = X.beta site.src := by
    rw [image_comp, hold, hX, lowerFamily, hi, ← range_comp]
    rfl
  have hover : (right C H ∘ ψ) '' roundCircle p.keptLeft p.keptRight = X.beta site.over := by
    rw [image_comp, hkept, hX, lowerFamily, hj, ← range_comp]
    rfl
  have : IsManifold 𝓘(ℝ, ℂ) ∞ (Capped C H) := SmoothEmbedding.isManifold_real (Capped C H)
  obtain ⟨hloop, L, hL, hLg, hLf, hL₁, hL₂⟩ := exists_bridge hf hpO' site.width_pos site.width_le
    site.continuousOn_map (fun V hV hVo => site.isOpen_image hVo hV) site.map_add_int
    site.injective_mod (fun x => hsrc.symm.subset site.map_mem_beta_src)
    (fun x => hover.symm.subset site.map_mem_beta_over)
    (fun q hq h => (site.beta_iff q hq).1 (h.elim (fun h => mem_iUnion.2 ⟨_, hsrc.subset h⟩)
      fun h => mem_iUnion.2 ⟨_, hover.subset h⟩))
    (fun x y hx h₀ h₃ => by rw [image_comp]; exact hbridge x y hx h₀ h₃)
    fun q hq h₂ => by rw [image_comp]; exact hout q hq h₂
  -- the slid circle
  obtain ⟨(g : Circle → Capped C H), hg, hgγ⟩ := site.slidCurve.exists_isSmoothEmbedding_circle o
  have hgr : range g = site.slidCircle := by
    refine Subset.antisymm ?_ (range_subset_iff.2 fun u => ⟨_, hgγ u⟩)
    rintro _ ⟨z, rfl⟩
    obtain ⟨u, rfl⟩ := Circle.exp_surjective z
    refine ⟨u / (2 * π), (hgγ _).symm.trans ?_⟩
    rw [mul_div_cancel₀ u Real.two_pi_pos.ne']
  have hXd : Pairwise (Disjoint on X.beta) := fun l l' hll => by
    show Disjoint (X.beta l) (X.beta l')
    rw [hX, hX]
    exact (lowerCircle_spec C H).2 ((lowerIndex C H).injective.ne hll)
  have hslid : site.slidSystem.betaUnion ⊆ site.slidCircle ∪ circleSet (lowerCircle C H) := by
    refine iUnion_subset fun l => ?_
    show update X.beta site.src site.slidCircle l ⊆ _
    rcases eq_or_ne l site.src with rfl | hl
    · rw [update_self]
      exact subset_union_left
    · rw [update_of_ne hl, hX]
      exact (subset_iUnion (fun l => range (lowerCircle C H l)) _).trans subset_union_right
  obtain ⟨γ, hγ, hγr, hγin, hγp⟩ := exists_planarCircle hf hpO'
    (Sutured.Nice.isSmoothEmbedding_complex (F := cappedFrame C H) hg)
    (by rw [hgr]; rintro _ ⟨u, rfl⟩; exact hloop _) hL
    (by rw [hgr]; exact Set.disjoint_left.2 fun x hx ⟨u, hu⟩ => hLg _ (hu ▸ hx)) hLf hL₁ hL₂ hc
    (by
      rw [hgr]
      exact Set.disjoint_left.2 fun x hx hxs => hx (mem_iUnion.2 ⟨site.src, by
        show x ∈ update X.beta site.src site.slidCircle site.src
        rwa [update_self]⟩))
    (by
      rw [hgr]
      rintro _ ⟨⟨z, ⟨-, hz⟩, rfl⟩, hzs⟩ h
      rcases hslid h with h | h
      · exact hzs h
      exact Set.disjoint_left.1 (disjoint_cappedPants C hψ hpO hold hkept hav hdis) ⟨z, hz, rfl⟩ h)
    (fun h => hq' (by rw [← image_comp]; exact h hq))
  rw [hgr] at hγr
  -- the isotopy of the rim
  set avoid : Set H.Surface := closure H.endChart.source ∪ (⋃ l, range (H.arc l)) ∪
    ⋃ l : {l // l ≠ i}, range (H.alpha l) with havoid
  have hclosed : IsClosed avoid := (isClosed_closure.union (isClosed_iUnion_of_finite fun l =>
    (isCompact_range (H.arc_spec.1 l).1.continuous).isClosed)).union
      (isClosed_iUnion_of_finite fun l =>
        (isCompact_range (H.circle_spec.2.1 l).1.contMDiff.continuous).isClosed)
  have hmove : Disjoint (ψ '' ({z | roundForm p.outLeft p.outRight z ≤ 0} \
      Jordan.inside (range γ))) avoid := by
    refine disjoint_union_right.2 ⟨hav.mono_left (image_mono hγp), disjoint_iUnion_right.2 ?_⟩
    rintro ⟨l, hl⟩
    by_cases hlj : l = j
    · subst hlj
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨z, ⟨hz, hzi⟩, rfl⟩ hzl
      obtain ⟨w, hw, e⟩ := hkept.symm.subset hzl
      obtain rfl := hψ.injOn (hpO (mem_pants_of_mem_kept hw).1) (hpO (hγp ⟨hz, hzi⟩)) e
      have hJ : IsClosed (range γ) := (isCompact_range hγ.contMDiff.continuous).isClosed
      have hz' : w ∉ range γ := fun h => Set.disjoint_left.1
        (site.disjoint_slidCircle_beta hXd site.src_ne_over.symm) (hγr.subset ⟨w, h, rfl⟩)
        (hover.subset ⟨w, hw, rfl⟩)
      obtain ⟨v, hv, hv'⟩ := mem_closure_iff.1 (mem_closure_sides p.kept_lt hw).1 _
        (Jordan.isOpen_outside hJ) ((Jordan.mem_inside_or_mem_outside hz').resolve_left hzi)
      have hvo := roundForm_neg_of_inner (p.outLeft_lt.trans (p.old_lt.trans p.oldRight_lt))
        p.kept_lt p.keptRight_lt (le_of_lt hv')
      have hvi := fun h => Set.disjoint_left.1 (Jordan.disjoint_inside_outside (range γ)) h hv
      exact (hγp ⟨hvo.le, hvi⟩).2.2.not_gt hv'
    · exact (hdis l hl hlj).mono_left (image_mono hγp)
  obtain ⟨Φ₀, hΦ₀⟩ := exists_ambientIsotopy_rim hψ hpO hγ hγin hγp hclosed hmove
  set Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (closure H.endChart.source) :=
    Φ₀.inv.restrict fun x hx => .inl (.inl hx) with hΦ
  have hfix : ∀ x ∈ avoid, Φ.map 1 x = x := fun x hx => Φ₀.inv.map_eq_self 1 x hx
  obtain ⟨A', hA', hA''⟩ := exists_alphaCurves_image A (Φ.map 1)
    (fun x hx => Φ.map_eq_self 1 x hx) σ
  refine ⟨A', Φ, hA', hA'', fun B hx l => ?_⟩
  refine (range_lowerCircle_curvesDiagram hx hi hX ?_ (fun a hai => ?_) (fun a => ?_) l)
  · rw [hA', range_comp, ← hA, ← hΦ₀, ← hγr, image_comp]
    refine congrArg _ ((image_image _ _ _).trans ((image_congr fun x _ => ?_).trans (image_id _)))
    exact Φ₀.inv_map 1 x
  · rw [hA', range_comp, hα a hai]
    exact (image_congr fun x hx => hfix x (.inr (mem_iUnion.2 ⟨⟨a, hai⟩, hx⟩))).trans (image_id _)
  · rw [hA'', range_comp, ha]
    exact (image_congr fun x hx => hfix x (.inl (.inr (mem_iUnion.2 ⟨a, hx⟩)))).trans (image_id _)

end FurtherProofs.BorderedSlides

end
