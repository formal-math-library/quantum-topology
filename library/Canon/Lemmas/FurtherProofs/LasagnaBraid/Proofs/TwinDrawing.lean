/-
Twin drawings and one step between them.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Twin
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Switch.Draws
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Switch.Resolution

/-!
# Twin drawings and one step between them

A drawing with two crossings over the marks of twin links is a twin drawing.  An isotopy of the
plane along which the first link rests carries it to a twin drawing, and the switched diagrams have
a map of the same isotopy: the comparison of the two switched drawings follows the same free arcs,
so it is made of traces with the same ends.

## Main results

* `FurtherProofs.LasagnaBraid.isTwinDrawing_of_marks`: twin drawings.
* `FurtherProofs.LasagnaBraid.exists_switchedStep`: the step of the switched drawings.
-/

noncomputable section

open Set GlFoam FoamCat FoamCat.DrawingCode Knot CategoryTheory
open FloerLinks FloerLinks.Sweep FloerLinks.LocalMaps FloerLinks.TraceMatching
open scoped Manifold

namespace FurtherProofs.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N n : ℕ} {L K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- **Crossings over the marks make a twin drawing.** -/
theorem isTwinDrawing_of_marks {M : Fin 2 → Fin n × ℝ} (h : IsTwinAt L K M)
    (a : SameLink.Drawing L) {x y : Fin a.diagram.numCrossings}
    (hx : ∀ p, Placement.IsCrossPoint a.diagram x p → a.chart p = planeProj (L (M 0).1 (M 0).2))
    (hy : ∀ p, Placement.IsCrossPoint a.diagram y p →
      a.chart p = planeProj (L (M 1).1 (M 1).2)) :
    IsTwinDrawing a K M x y := by
  refine ⟨hx, hy, draws_switchAt a.draws h.shadow fun c p i s j t hp hi hj hlt => ?_⟩
  rw [h.reversed i s j t (hi.trans hj.symm) hlt, Finset.mem_insert, Finset.mem_singleton, hi]
  have back : ∀ z e, (∀ q, Placement.IsCrossPoint a.diagram z q →
      a.chart q = planeProj (L (M e).1 (M e).2)) →
      a.chart p = planeProj (L (M e).1 (M e).2) → c = z := fun z e hz he => by
    obtain ⟨q, hq, -⟩ := Placement.exists_crossPoint z
    exact Placement.crossPoint_injective hp (a.chart.injective (he.trans (hz q hq).symm) ▸ hq)
  constructor
  · rintro ⟨e, he⟩
    fin_cases e
    exacts [.inl (back x 0 hx he), .inr (back y 1 hy he)]
  · rintro (rfl | rfl)
    exacts [⟨0, hx p hp⟩, ⟨1, hy p hp⟩]

/-- **Twin links have twin drawings** over every drawing. -/
theorem exists_isTwinDrawing {M : Fin 2 → Fin n × ℝ} (h : IsTwinAt L K M)
    (a : SameLink.Drawing L) :
    ∃ x y : Fin a.diagram.numCrossings, IsTwinDrawing a K M x y := by
  have key : ∀ e, ∃ z : Fin a.diagram.numCrossings, ∀ p, Placement.IsCrossPoint a.diagram z p →
      a.chart p = planeProj (L (M e).1 (M e).2) := fun e => by
    obtain ⟨hx, y, hy, hne, hxy⟩ := h.double e
    obtain ⟨z, hz⟩ := Placement.exists_crossPoint_of_double a.draws hx hy hne.symm hxy.symm
    exact ⟨z, fun p hp => by rw [Placement.crossPoint_unique hp hz, Homeomorph.apply_symm_apply]⟩
  obtain ⟨x, hx⟩ := key 0
  obtain ⟨y, hy⟩ := key 1
  exact ⟨x, y, isTwinDrawing_of_marks h a hx hy⟩

/-- A drawing as one of the link read with period one. -/
abbrev periodOne (a : SameLink.Drawing L) : Drawn L.toPeriodOne :=
  ⟨a.diagram, a.uncoloured, a.apart, a.chart, draws_ofPeriodOne_iff.2 a.draws⟩

/-- Points joined over free points in a drawing are joined before it is placed. -/
theorem joinedIn_of_image {D : DrawnDiagram} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {x y : ℝ × ℝ}
    (hj : JoinedIn (h '' freeSupport D) (h x) (h y)) : JoinedIn (freeSupport D) x y := by
  obtain ⟨γ, hγ⟩ := hj
  refine ⟨(γ.map h.symm.continuous).cast (h.symm_apply_apply x).symm
    (h.symm_apply_apply y).symm, fun t => ?_⟩
  obtain ⟨z, hz, hzt⟩ := hγ t
  show h.symm (γ t) ∈ freeSupport D
  rwa [← hzt, Homeomorph.symm_apply_apply]

/-- The switched diagrams have a trace of the same isotopy on matched resolutions. -/
theorem exists_isTraceFoam_of_eq {ψ : PlaneIsotopy} {Γ Γ' Δ Δ' : PlaneWeb} (e : Γ' = Γ)
    (e' : Δ' = Δ) (h : ∃ W : FoamBetween Γ Δ, IsTraceFoam ψ W) :
    ∃ W : FoamBetween Γ' Δ', IsTraceFoam ψ W := by
  subst e e'
  exact h

/-- **One step between twin drawings.**  An isotopy of the plane along which `L` rests leads from a
twin drawing to one, carrying the marked crossings, and has a map between the switched drawings,
which is their comparison. -/
theorem exists_switchedStep (hK : ∀ i s, planeProj (K i s) = planeProj (L i s))
    {a b : SameLink.Drawing L} {ψ : PlaneIsotopy}
    {σ : Fin a.diagram.numCrossings ≃ Fin b.diagram.numCrossings}
    {F : GradedChainMap N a.diagram b.diagram 0} (hF : IsTracingMap ψ σ F)
    {H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hH : Continuous fun p : ℝ × (ℝ × ℝ) => H p.1 p.2)
    (hdraw : ∀ t ∈ Icc (0 : ℝ) 1, Draws a.diagram L (H t))
    (h₀ : EqOn (H 0) a.chart (diagramSupport a.diagram))
    (h₁ : EqOn (H 1) (fun x => b.chart (ψ.toFun 1 x)) (markedSupport a.diagram))
    {M : Fin 2 → Fin n × ℝ} {x y : Fin a.diagram.numCrossings} (ha : IsTwinDrawing a K M x y) :
    ∃ (hb : IsTwinDrawing b K M (σ x) (σ y))
      (G : GradedChainMap N (switchAt a.diagram {x, y}) (switchAt b.diagram {σ x, σ y}) 0),
      IsTracingMap (D := switchAt a.diagram {x, y}) (D' := switchAt b.diagram {σ x, σ y}) ψ σ G ∧
        IsComparison (periodOne (switchedDrawing a {x, y} ha.2.2))
          (periodOne (switchedDrawing b {σ x, σ y} hb.2.2)) (FoamKom.homMk G) := by
  classical
  -- plain points follow the free arcs of `L`
  have hψ : ∀ z ∈ plainSupport a.diagram,
      JoinedIn (a.chart '' freeSupport a.diagram) (a.chart z) (b.chart (ψ.toFun 1 z)) :=
    fun z hz => by
      refine JoinedIn.ofLine (f := fun t => H t z)
        (hH.comp (continuous_id.prodMk continuous_const)).continuousOn
        (h₀ (plainSupport_subset_freeSupport hz).1) (h₁ (.inr hz)) ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [image_freeSupport_eq a.draws (hdraw t ht)]
      exact ⟨z, plainSupport_subset_freeSupport hz, rfl⟩
  have hfree : b.chart '' freeSupport b.diagram = a.chart '' freeSupport a.diagram :=
    image_freeSupport_eq b.draws a.draws
  obtain ⟨-, -, hcar, hcomp⟩ := hF
  -- crossings over one double point are matched
  have hmatch : ∀ (c : Fin a.diagram.numCrossings) p q, Placement.IsCrossPoint a.diagram c p →
      Placement.IsCrossPoint b.diagram (σ c) q → b.chart q = a.chart p := by
    intro c p q hp hq
    obtain ⟨u, hu, v, hv, huv, eu, ev⟩ := Placement.isDouble_crossPoint a.draws hp
    obtain ⟨c', hc'⟩ := Placement.exists_crossPoint_of_double b.draws hu hv huv (eu.trans ev.symm)
    rw [eu] at hc'
    have h₂ := joinedIn_overTail a.draws b.draws a.apart b.apart hp hc'
      ((Homeomorph.apply_symm_apply _ _).symm)
    have h₃ := hψ _ (tail_head_mem_plainSupport a.apart (c := c) (.inl rfl)).1
    rw [(hcar.1 c).1] at h₃
    have h₄ := h₂.symm.trans h₃
    rw [← hfree] at h₄
    obtain rfl : c' = σ c := Sum.inl.inj (b.diagram.crossing_injective (a₁ := .inl c')
      (a₂ := .inl (σ c)) (eq_of_joinedIn_tail b.apart (not_isPlain (.inl rfl))
        (not_isPlain (.inl rfl)) (joinedIn_of_image h₄)))
    rw [Placement.crossPoint_unique hq hc', Homeomorph.apply_symm_apply]
  -- the switched second drawing and the comparison with it
  obtain ⟨P', hP'⟩ := exists_draws_switchAt b.draws hK
  set a' := switchedDrawing a {x, y} ha.2.2
  set b' := switchedDrawing b P' hP'
  obtain ⟨φ, hφ⟩ := (hasComparisons N).exists_comparison
    (MovieUnique.placed a'.toDrawnLink).drawing.generic (periodOne a') (periodOne b')
  obtain ⟨ω, τ, G, hG, hfol, rfl⟩ := exists_follower hφ
  -- both isotopies take a point of the diagram to points on one free arc
  have hboth : ∀ z ∈ plainSupport a.diagram, JoinedIn (b.chart '' freeSupport b.diagram)
      (b.chart (ψ.toFun 1 z)) (b.chart (ω.toFun 1 z)) := fun z hz => by
    have h := hfol z ((plainSupport_switchAt {x, y}).symm ▸ hz)
    rw [show freeSupport (periodOne a').diagram = freeSupport a.diagram from
      freeSupport_switchAt {x, y}] at h
    rw [hfree]
    exact (hψ z hz).symm.trans h
  -- one renumbering
  obtain rfl : σ = τ := by
    refine Equiv.ext fun c => ?_
    set f := (switchAt a.diagram {x, y}).overEdge c with hf
    have hfc : f = a.diagram.overEdge c ∨ f = a.diagram.underEdge c := by
      by_cases hc : c ∈ ({x, y} : Finset _)
      exacts [.inr (switchAt_of_mem hc).1, .inl (switchAt_of_notMem hc).1]
    obtain ⟨g, hg, hge⟩ : ∃ g, (g = b.diagram.overEdge (σ c) ∨ g = b.diagram.underEdge (σ c)) ∧
        ψ.toFun 1 (a.diagram.tail f) = b.diagram.tail g := by
      rcases hfc with hfc | hfc <;> rw [hfc]
      exacts [⟨_, .inl rfl, (hcar.1 c).1⟩, ⟨_, .inr rfl, (hcar.1 c).2.2.1⟩]
    set g' := (switchAt b.diagram P').overEdge (τ c) with hg'
    have hg'c : g' = b.diagram.overEdge (τ c) ∨ g' = b.diagram.underEdge (τ c) := by
      by_cases hc : τ c ∈ P'
      exacts [.inr (switchAt_of_mem hc).1, .inl (switchAt_of_notMem hc).1]
    have h := hboth _ (tail_head_mem_plainSupport a.apart (c := c) hfc).1
    have hω : ω.toFun 1 (a.diagram.tail f) = b.diagram.tail g' := (hG.corner c).1
    rw [hge, hω] at h
    have hgg := eq_of_joinedIn_tail b.apart (not_isPlain hg) (not_isPlain hg'c)
      (joinedIn_of_image h)
    have hsum : ∀ d e, (e = b.diagram.overEdge d ∨ e = b.diagram.underEdge d) →
        ∃ z, Sum.elim id id z = d ∧
          Sum.elim b.diagram.overEdge b.diagram.underEdge z = e := fun d e he =>
      he.elim (fun he => ⟨.inl d, rfl, he.symm⟩) fun he => ⟨.inr d, rfl, he.symm⟩
    obtain ⟨z, hz, hze⟩ := hsum _ _ hg
    obtain ⟨z', hz', hze'⟩ := hsum _ _ hg'c
    obtain rfl := b.diagram.crossing_injective (hze.trans (hgg.trans hze'.symm))
    exact hz.symm.trans hz'
  -- the crossings switched in the second drawing
  have hP : ∀ c, c ∈ ({x, y} : Finset _) ↔ σ c ∈ P' := fun c => by
    have h₁ := ((isPositive_switchAt P' (σ c)).symm.trans (hG.positive c)).trans
      (isPositive_switchAt {x, y} c)
    have h₂ := hcar.2.1 c
    by_cases hc : c ∈ ({x, y} : Finset _) <;> by_cases hc' : σ c ∈ P' <;>
      simp only [hc, hc', if_true, if_false, h₂] at h₁ ⊢ <;> tauto
  obtain rfl : P' = {σ x, σ y} := by
    ext c'
    obtain ⟨c, rfl⟩ := σ.surjective c'
    simp [← hP c, σ.injective.eq_iff]
  obtain ⟨qx, hqx, -⟩ := Placement.exists_crossPoint x
  obtain ⟨qy, hqy, -⟩ := Placement.exists_crossPoint y
  refine ⟨⟨fun q hq => (hmatch x qx q hqx hq).trans (ha.1 qx hqx),
    fun q hq => (hmatch y qy q hqy hq).trans (ha.2.1 qy hqy), hP'⟩, G, ?_, hφ⟩
  have hcar' := carriesDiagram_switchAt hcar hP
  refine ⟨isUncoloured_switchAt a.uncoloured _, isUncoloured_switchAt b.uncoloured _, hcar',
    fun r r' => ⟨hG.component_eq_zero r r', fun hr => ?_⟩⟩
  obtain ⟨V, hV, hGV⟩ := hG.component_eq r r' hr
  obtain ⟨W₀, hW₀, -⟩ := (hcomp ((switchState a.diagram {x, y}).symm r)
    ((switchState b.diagram {σ x, σ y}).symm r')).2 hr
  obtain ⟨W, hW⟩ := exists_isTraceFoam_of_eq
    ((congrArg _ ((switchState a.diagram {x, y}).apply_symm_apply r).symm).trans
      (resolution_switchAt {x, y} _))
    ((congrArg _ ((switchState b.diagram {σ x, σ y}).apply_symm_apply r').symm).trans
      (resolution_switchAt {σ x, σ y} _)) ⟨W₀, hW₀⟩
  refine ⟨W, hW, hGV.trans (congrArg (_ • ·) ?_)⟩
  have him : ∀ S : Set (ℝ × ℝ), ψ.toFun 1 '' S = ω.toFun 1 '' S →
      (ψ.toFun 1).trans (ω.toFun 1).symm '' S = S := fun S e => by
    show ((ω.toFun 1).symm ∘ ψ.toFun 1) '' S = S
    rw [image_comp, e, ← image_comp, Homeomorph.symm_comp_self, image_id]
  have hplain := him _ (hcar'.2.2.1.trans hG.plain.symm)
  refine (foamMap_eq hW hV (sameEnds_of_respects a'.apart a'.uncoloured hW hV
    ⟨him _ ((image_webSupport hW).trans (image_webSupport hV).symm), hplain,
      fun c z hz => ?_, fun z hz => ?_⟩)).symm
  · show (ω.toFun 1).symm (ψ.toFun 1 z) = z
    rw [Homeomorph.symm_apply_eq]
    obtain ⟨o₁, o₂, u₁, u₂⟩ := hcar'.1 c
    obtain ⟨o₁', o₂', u₁', u₂'⟩ := hG.corner c
    rcases hz with rfl | rfl | rfl | rfl
    exacts [o₁.trans o₁'.symm, o₂.trans o₂'.symm, u₁.trans u₁'.symm, u₂.trans u₂'.symm]
  · set z' := (ψ.toFun 1).trans (ω.toFun 1).symm z with hz'
    have hzp : z ∈ plainSupport a.diagram := plainSupport_switchAt {x, y} ▸ hz
    have hzp' : z' ∈ plainSupport a.diagram :=
      plainSupport_switchAt {x, y} ▸ hplain.subset ⟨z, hz, rfl⟩
    have h₂ := hboth z' hzp'
    rw [show ω.toFun 1 z' = ψ.toFun 1 z from (ω.toFun 1).apply_symm_apply _] at h₂
    rw [hfree] at h₂
    show JoinedIn (freeSupport (switchAt a.diagram {x, y})) z z'
    rw [freeSupport_switchAt]
    exact joinedIn_of_image ((hψ z hzp).trans (h₂.symm.trans (hψ z' hzp').symm))

end FurtherProofs.LasagnaBraid

end
