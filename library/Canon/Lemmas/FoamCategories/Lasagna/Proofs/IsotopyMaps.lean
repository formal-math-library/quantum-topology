/-
Every isotopy of the plane that carries one diagram onto another has a map.
-/
import Canon.Lemmas.FloerLinks.TraceMatching.Proofs.Existence
import Canon.Lemmas.FoamCategories.Lasagna.OwnTraces
import Canon.Lemmas.FoamCategories.Lasagna.Proofs.DrawnLink
import Canon.Lemmas.FoamCategories.Lasagna.Slides.Drawing
import Canon.Lemmas.FoamCategories.Lasagna.Slides.Plain

/-!
# The map of an isotopy exists

`FoamCat.IsIsotopyMap` describes the chain map of an isotopy of the plane between two diagrams by
foams, whose triangles are straight, while the isotopy moves and bends as it likes.  Such foams
exist.  The first diagram is that of a link, and the isotopy places the second one on this link, so
chains of piecewise linear isotopies lead from the one to the other.  They end with the points of
the plain segments further along their arcs, and a slide along these arcs takes them back.

## Main results

* `FoamCat.CarriesDiagram.existsUnique_isIsotopyMap`: every isotopy that carries the one diagram
  onto the other has exactly one map.
-/

open Set GlFoam FloerLinks FloerLinks.SameLink FloerLinks.TraceMatching
open scoped Manifold

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' : DrawnDiagram} {ψ : PlaneIsotopy}
  {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}

/-- Crossings stay apart. -/
theorem CarriesDiagram.crossingsApart (h : CarriesDiagram D D' ψ σ) (hA : CrossingsApart D) :
    CrossingsApart D' := by
  have key : ∀ e', ¬ D'.IsPlain e' → ∃ e, ¬ D.IsPlain e ∧ ψ.toFun 1 (D.tail e) = D'.tail e' ∧
      ψ.toFun 1 (D.head e) = D'.head e' := fun e' he' => by
    obtain ⟨c, hc⟩ := exists_crossing_of_not_isPlain he'
    obtain ⟨c, rfl⟩ := σ.surjective c
    rcases hc with rfl | rfl
    · exact ⟨_, not_isPlain (.inl rfl), (h.1 c).1, (h.1 c).2.1⟩
    · exact ⟨_, not_isPlain (.inr rfl), (h.1 c).2.2.1, (h.1 c).2.2.2⟩
  intro e₁ e₂ he
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨f₁, hf₁, -, h₁⟩ := key e₁ hcon.1
  obtain ⟨f₂, hf₂, h₂, -⟩ := key e₂ hcon.2
  exact (hA f₁ f₂ ((ψ.toFun 1).injective (h₂.trans (he.trans h₁.symm)))).elim hf₁ hf₂

/-- **Chains of steps are traced.**  Along a chain of planar isotopies on which a link rests the
maps compose to one of a single isotopy, and every plain point ends on its free arc. -/
theorem exists_isTraceMap_of_chain {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {a b : Drawing L}
    (hab : Relation.ReflTransGen (Drawing.Step N) a b) :
    ∃ (ω : PlaneIsotopy) (σ : Fin a.diagram.numCrossings ≃ Fin b.diagram.numCrossings)
      (F : GradedChainMap N a.diagram b.diagram 0), IsTraceMap ω σ F ∧
      ∀ x ∈ plainSupport a.diagram,
        JoinedIn (a.chart '' freeSupport a.diagram) (a.chart x) (b.chart (ω.toFun 1 x)) := by
  induction hab with
  | refl =>
    obtain ⟨F, hF, -⟩ := exists_isTracingMap_id (N := N) a.uncoloured
    exact ⟨_, _, F, isTraceMap_of_isTracingMap hF,
      fun x hx => JoinedIn.refl ⟨x, plainSupport_subset_freeSupport hx, rfl⟩⟩
  | @tail b c _ hs ih =>
    obtain ⟨ω, σ, F, hF, hω⟩ := ih
    obtain ⟨ψ, τ, G, H, hG, hH, hdraw, h₀, h₁⟩ := hs
    obtain ⟨χ, hχ, K, hK, -⟩ := hF.trans (isTraceMap_of_isTracingMap hG)
    refine ⟨χ, _, K, hK, fun x hx => ?_⟩
    rw [hχ]
    have hy : ω.toFun 1 x ∈ plainSupport b.diagram := hF.plain.subset ⟨x, hx, rfl⟩
    refine (hω x hx).trans (JoinedIn.ofLine (f := fun t => H t (ω.toFun 1 x))
      (hH.comp (continuous_id.prodMk continuous_const)).continuousOn ?_ (h₁ (.inr hy)) ?_)
    · exact h₀ (plainSupport_subset_freeSupport hy).1
    · rintro _ ⟨t, ht, rfl⟩
      rw [image_freeSupport_eq a.draws (hdraw t ht)]
      exact ⟨_, plainSupport_subset_freeSupport hy, rfl⟩

/-- The corners and all other ends of segments lie on plain segments. -/
theorem markedSupport_eq_plainSupport (hA : CrossingsApart D) :
    markedSupport D = plainSupport D := by
  refine union_eq_right.2 ?_
  rintro _ ⟨e, rfl⟩
  by_cases he : D.IsPlain e
  · exact mem_iUnion₂.2 ⟨e, he, left_mem_segment ℝ _ _⟩
  · obtain ⟨c, hc⟩ := exists_crossing_of_not_isPlain he
    exact (tail_head_mem_plainSupport hA hc).1

/-- An isotopy that carries the one diagram onto the other ends, at the marked points, like one
whose traces are foams. -/
theorem CarriesDiagram.exists_isTracingMap (N : ℕ) (h : CarriesDiagram D D' ψ σ)
    (hD : D.IsUncoloured) (hD' : D'.IsUncoloured) (hA : CrossingsApart D)
    (ho : ∀ c, ψ.toFun 1 '' segment ℝ (D.tail (D.overEdge c)) (D.head (D.overEdge c)) =
      segment ℝ (D'.tail (D'.overEdge (σ c))) (D'.head (D'.overEdge (σ c))))
    (hu : ∀ c, ψ.toFun 1 '' segment ℝ (D.tail (D.underEdge c)) (D.head (D.underEdge c)) =
      segment ℝ (D'.tail (D'.underEdge (σ c))) (D'.head (D'.underEdge (σ c)))) :
    ∃ (φ : PlaneIsotopy) (f : GradedChainMap N D D' 0),
      EqOn (φ.toFun 1) (ψ.toFun 1) (markedSupport D) ∧ IsTracingMap φ σ f := by
  -- both diagrams are drawn on one link
  obtain ⟨n, L, ⟨k, hk⟩, -⟩ := D.exists_draws
  obtain ⟨ω, τ, F, hF, hω⟩ := exists_isTraceMap_of_chain
    (isJoined N (L := L) ⟨D, k, hD, hA, hk⟩
      ⟨D', (ψ.toFun 1).symm.trans k, hD', h.crossingsApart hA, h.draws ho hu hk⟩).1
  -- the difference of the two ends moves the plain points along their free arcs
  have hωs := Checks.MarkedSurface.continuous_symm_of_locallyConnected ω.2.1
  let κ : PlaneIsotopy := ⟨fun t => (ψ.toFun t).trans (ω.toFun t).symm,
    hωs.comp (continuous_fst.prodMk ψ.2.1), fun x => by
      show (ω.toFun 0).symm (ψ.toFun 0 x) = x
      rw [Homeomorph.symm_apply_eq]
      exact (ψ.2.2 x).trans (ω.2.2 x).symm⟩
  have hκ : ∀ x, ω.toFun 1 (κ.toFun 1 x) = ψ.toFun 1 x := fun x =>
    (ω.toFun 1).apply_symm_apply _
  have hplain : κ.toFun 1 '' plainSupport D = plainSupport D := by
    refine (ω.toFun 1).injective.image_injective ?_
    rw [image_image, image_congr fun x _ => hκ x, h.2.2.1]
    exact hF.plain.symm
  have hfree : ∀ x ∈ plainSupport D, JoinedIn (freeSupport D) x (κ.toFun 1 x) := fun x hx => by
    obtain ⟨p, hp⟩ := hω _ (hplain.subset ⟨x, hx, rfl⟩)
    refine JoinedIn.symm ⟨(p.map k.symm.continuous).cast (k.symm_apply_apply _).symm ?_,
      fun t => ?_⟩
    · show x = k.symm (k ((ψ.toFun 1).symm (ω.toFun 1 (κ.toFun 1 x))))
      rw [hκ, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
    · obtain ⟨z, hz, hzt⟩ := hp t
      show k.symm (p t) ∈ freeSupport D
      rwa [← hzt, Homeomorph.symm_apply_apply]
  -- so the crossings are renumbered alike
  obtain rfl : σ = τ := by
    refine Equiv.ext fun c => ?_
    set c' := τ.symm (σ c) with hc'
    have e : κ.toFun 1 (D.tail (D.overEdge c)) = D.tail (D.overEdge c') :=
      (ω.toFun 1).injective (by
        rw [hκ, (h.1 c).1]
        exact ((hF.corner c').1.trans (by rw [hc', Equiv.apply_symm_apply])).symm)
    have hcc := eq_of_joinedIn_tail hA (not_isPlain (.inl rfl)) (not_isPlain (.inl rfl))
      (e ▸ hfree _ (tail_head_mem_plainSupport hA (.inl rfl)).1)
    have hcc' : c = c' := Sum.inl.inj (D.crossing_injective (a₁ := .inl c) (a₂ := .inl c') hcc)
    exact (Equiv.symm_apply_eq _).1 (hc'.symm.trans hcc'.symm)
  have hcorner : ∀ c, ∀ z ∈ TraceMatching.corners D c, κ.toFun 1 z = z := by
    intro c z hz
    refine (ω.toFun 1).injective ((hκ z).trans ?_)
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h.1 c
    obtain ⟨h₁', h₂', h₃', h₄'⟩ := hF.corner c
    rcases hz with rfl | rfl | rfl | rfl
    exacts [h₁.trans h₁'.symm, h₂.trans h₂'.symm, h₃.trans h₃'.symm, h₄.trans h₄'.symm]
  -- slide the plain points first
  obtain ⟨P, hPhull, hPplain, hP1⟩ := exists_slide_plain hA hplain hcorner hfree
  let φ : PlaneIsotopy := ⟨fun t => (P.toFun t).trans (ω.toFun t),
    ω.2.1.comp (continuous_fst.prodMk P.2.1), fun x => by
      show ω.toFun 0 (P.toFun 0 x) = x
      rw [show P.toFun 0 x = x from P.2.2 x]
      exact ω.2.2 x⟩
  have hφ : EqOn (φ.toFun 1) (ψ.toFun 1) (markedSupport D) := fun x hx => by
    rw [markedSupport_eq_plainSupport hA] at hx
    show ω.toFun 1 (P.toFun 1 x) = ψ.toFun 1 x
    rw [hP1 hx, hκ]
  have hweb : ∀ t (r : D.State), φ.toFun t '' webSupport (D.resolution r) =
      ω.toFun t '' webSupport (D.resolution r) := fun t r => by
    have hset : webSupport (D.resolution r) = plainSupport D ∪ ⋃ c, ladder D r c := by
      ext z
      rw [mem_webSupport_resolution_iff, mem_union, mem_iUnion]
    have hfix : P.toFun t '' (⋃ c, ladder D r c) = ⋃ c, ladder D r c := by
      rw [image_congr (g := id) fun z hz => ?_, image_id]
      obtain ⟨c, hc⟩ := mem_iUnion.1 hz
      exact hPhull t c z (ladder_subset_hull hc)
    show (fun x => ω.toFun t (P.toFun t x)) '' _ = _
    rw [← image_image (ω.toFun t), hset, image_union (P.toFun t), hPplain, hfix]
  refine ⟨φ, F, hφ, hD, hD', h.congr hφ.symm, fun r r' => ⟨hF.component_eq_zero r r', fun hr => ?_⟩⟩
  obtain ⟨W, hW, e⟩ := hF.component_eq r r' hr
  exact ⟨W, ⟨hW.1, by simp only [hweb]; exact hW.2⟩, e⟩

/-- Isotopies that end alike at the marked points have one map. -/
theorem IsIsotopyMap.eq_of_eqOn {φ φ' : PlaneIsotopy} {f f' : GradedChainMap N D D' 0}
    (hf : IsIsotopyMap φ σ f) (hf' : IsIsotopyMap φ' σ f')
    (h : EqOn (φ.toFun 1) (φ'.toFun 1) (markedSupport D)) : f = f' := by
  obtain ⟨χ, hχ, hχf⟩ := Supplements.IsIsotopyMap.exists_isTracingMap hf
  obtain ⟨χ', hχ', hχf'⟩ := Supplements.IsIsotopyMap.exists_isTracingMap hf'
  have hcomp : ∀ r r', f.component r r' = f'.component r r' := fun r r' => by
    by_cases hr : ∀ c, (r c : ℕ) = r' (σ c)
    · obtain ⟨W, hW, e⟩ := (hχf.2.2.2 r r').2 hr
      obtain ⟨W', hW', e'⟩ := (hχf'.2.2.2 r r').2 hr
      rw [e, e', foamMap_eq_of_eqOn N hχf.1 (fun x hx => ?_) hW hW']
      have hx' := Supplements.markedSupport_subset_webSupport hχf.1 r hx
      exact (hχ r hx').trans ((h hx).trans (hχ' r hx').symm)
    · push Not at hr
      rw [(hχf.2.2.2 r r').1 hr, (hχf'.2.2.2 r r').1 hr]
  have hfun : f.toFun = f'.toFun := funext fun i => Sweep.component_ext hcomp i
  cases f
  cases f'
  congr

/-- **Every isotopy of diagrams has exactly one map.**  Let the end of an isotopy of the plane carry
the uncoloured diagram `D` onto `D'`, the segments of crossings onto those of crossings.  Then there
is exactly one chain map of isotopies that end like it on the plain segments and at the corners;
inside the crossings these isotopies carry the resolutions, too. -/
theorem CarriesDiagram.existsUnique_isIsotopyMap (N : ℕ) (h : CarriesDiagram D D' ψ σ)
    (hD : D.IsUncoloured) (hD' : D'.IsUncoloured) (hA : CrossingsApart D)
    (ho : ∀ c, ψ.toFun 1 '' segment ℝ (D.tail (D.overEdge c)) (D.head (D.overEdge c)) =
      segment ℝ (D'.tail (D'.overEdge (σ c))) (D'.head (D'.overEdge (σ c))))
    (hu : ∀ c, ψ.toFun 1 '' segment ℝ (D.tail (D.underEdge c)) (D.head (D.underEdge c)) =
      segment ℝ (D'.tail (D'.underEdge (σ c))) (D'.head (D'.underEdge (σ c)))) :
    ∃! f : GradedChainMap N D D' 0, ∃ φ : PlaneIsotopy,
      EqOn (φ.toFun 1) (ψ.toFun 1) (markedSupport D) ∧ IsIsotopyMap φ σ f := by
  obtain ⟨φ, f, hφ, hf⟩ := h.exists_isTracingMap N hD hD' hA ho hu
  exact ⟨f, ⟨φ, hφ, hf.isIsotopyMap⟩, fun f' ⟨φ', hφ', hf'⟩ =>
    hf'.eq_of_eqOn hf.isIsotopyMap fun x hx => (hφ' hx).trans (hφ hx).symm⟩

end FoamCat
