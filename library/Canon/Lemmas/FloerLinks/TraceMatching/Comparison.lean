/-
Traces with one matching have one map of state spaces.
-/
import Canon.Lemmas.FloerLinks.RootValue.Coordinates
import Canon.Lemmas.FloerLinks.TraceMatching.Arcs
import Canon.Lemmas.FloerLinks.TraceMatching.Ends
import Canon.Lemmas.FloerLinks.TraceMatching.Surfaces
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamComposite

/-!
# Comparison of traces

Two isotopies may end differently inside the segments of a web.  If their ends agree on the
vertices and carry segments of one colour to each segment of the top, the two traces have the
same colourings with the same ends, surfaces of one Euler characteristic and arcs that pair the
vertices alike, hence one colour matrix.  On resolutions of diagrams the colour matrix decides
the map.

## Main results

* `FloerLinks.TraceMatching.sameEnds_of_colour_eq`: when two traces have the same ends.
* `FloerLinks.TraceMatching.colourMatrix_eq`: one colour matrix.
* `FloerLinks.TraceMatching.foamMap_eq`: **one map of state spaces**.
-/

open GlFoam GlFoam.Triangulation FloerLinks.Trace Set

namespace FloerLinks.TraceMatching

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {Γ Γ' : PlaneWeb} {ψ ψ' : FoamCat.PlaneIsotopy} {W W' : FoamBetween Γ Γ'}

/-- The ends of the two isotopies agree on the vertices, and over every segment of the top web
they have segments of one colour in every colouring. -/
structure SameEnds (N : ℕ) (Γ Γ' : PlaneWeb) (ψ ψ' : FoamCat.PlaneIsotopy) : Prop where
  /-- The vertices go to the same places. -/
  vertex : ∀ p, Γ.IsVertex p → ψ.toFun 1 p = ψ'.toFun 1 p
  /-- Segments of one colour go onto each segment. -/
  segment : ∀ γ : Fin Γ.numEdges → Finset (Fin N), Γ.IsColouring γ → ∀ e' : Fin Γ'.numEdges,
    ∃ (p p' : ℝ × ℝ) (e f : Fin Γ.numEdges), ¬ Γ.IsVertex p ∧ ¬ Γ.IsVertex p' ∧
      p ∈ _root_.segment ℝ (Γ.tail e) (Γ.head e) ∧ p' ∈ _root_.segment ℝ (Γ.tail f) (Γ.head f) ∧
      ψ.toFun 1 p ∈ _root_.segment ℝ (Γ'.tail e') (Γ'.head e') ∧
      ψ'.toFun 1 p' ∈ _root_.segment ℝ (Γ'.tail e') (Γ'.head e') ∧ γ e = γ f

/-- Traces have the same ends if the isotopies agree on the vertices and points with one end lie
on segments of one colour. -/
theorem sameEnds_of_colour_eq (hW : FoamCat.IsTraceFoam ψ W) (hW' : FoamCat.IsTraceFoam ψ' W')
    (hvertex : ∀ p, Γ.IsVertex p → ψ.toFun 1 p = ψ'.toFun 1 p)
    (hcolour : ∀ γ : Fin Γ.numEdges → Finset (Fin N), Γ.IsColouring γ → ∀ p p' e f,
      ¬ Γ.IsVertex p → ψ.toFun 1 p = ψ'.toFun 1 p' →
      p ∈ segment ℝ (Γ.tail e) (Γ.head e) → p' ∈ segment ℝ (Γ.tail f) (Γ.head f) → γ e = γ f) :
    SameEnds N Γ Γ' ψ ψ' := by
  classical
  refine ⟨hvertex, fun γ hγ e' => ?_⟩
  -- a point of the top segment over which no vertex lies
  obtain ⟨q, hq, hqn⟩ : ∃ q ∈ segment ℝ (Γ'.tail e') (Γ'.head e'),
      q ∉ ψ.toFun 1 '' {p | Γ.IsVertex p} ∪ ψ'.toFun 1 '' {p | Γ.IsVertex p} := by
    have hfin : {p | Γ.IsVertex p}.Finite := by
      refine Γ.points.finite_toSet.subset fun p hp => ?_
      obtain ⟨e, he⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_eq (Nat.succ_pos 2) (hp : _ = 3).symm)
      simp only [PlaneWeb.points, Finset.coe_union, Finset.coe_image, Finset.coe_univ, image_univ]
      exact (Finset.mem_filter.1 he).2.imp (fun he' => ⟨e, he'⟩) fun he' => ⟨e, he'⟩
    refine Set.Infinite.exists_notMem_finite ?_ ((hfin.image _).union (hfin.image _))
    rw [segment_eq_image_lineMap]
    exact (Icc_infinite (zero_lt_one (α := ℝ))).image
      (AffineMap.lineMap_injective ℝ (Γ'.tail_ne_head e')).injOn
  have hqT : q ∈ FoamCat.webSupport Γ' := mem_iUnion.2 ⟨e', hq⟩
  obtain ⟨p, hp, rfl⟩ := (image_webSupport hW).symm.subset hqT
  obtain ⟨p', hp', hpp⟩ := (image_webSupport hW').symm.subset hqT
  obtain ⟨e, he⟩ := mem_iUnion.1 hp
  obtain ⟨f, hf⟩ := mem_iUnion.1 hp'
  have hv : ¬ Γ.IsVertex p := fun hv => hqn (.inl ⟨p, hv, rfl⟩)
  exact ⟨p, p', e, f, hv, fun hv' => hqn (.inr ⟨p', hv', hpp⟩), he, hf, hq, hpp.symm ▸ hq,
    hcolour γ hγ p p' e f hv hpp.symm he hf⟩

/-- **Two traces with the same ends have one colour matrix.** -/
theorem colourMatrix_eq (hW : FoamCat.IsTraceFoam ψ W) (hW' : FoamCat.IsTraceFoam ψ' W')
    (h : SameEnds N Γ Γ' ψ ψ') :
    SlabFoam.colourMatrix N W.toSlab = SlabFoam.colourMatrix N W'.toSlab := by
  classical
  have P := polyhedron_of_isTraceFoam ψ hW
  have P' := polyhedron_of_isTraceFoam ψ' hW'
  let σ : Colouring N W.toFoam ≃ Colouring N W'.toFoam :=
    { toFun := fun y => spreadColouring P' (W.isColouring_bottomPigments y)
      invFun := fun y => spreadColouring P (W'.isColouring_bottomPigments y)
      left_inv := fun y => eq_of_bottomPigments_eq P (by
        rw [bottomPigments_spreadColouring P, bottomPigments_spreadColouring P'])
      right_inv := fun y => eq_of_bottomPigments_eq P' (by
        rw [bottomPigments_spreadColouring P', bottomPigments_spreadColouring P]) }
  have hb : ∀ y, W'.bottomPigments (σ y) = W.bottomPigments y := fun y =>
    bottomPigments_spreadColouring P' _
  refine SlabFoam.colourMatrix_eq_of_pairing (S := W.toSlab) (S' := W'.toSlab) σ hb
    (fun y => funext fun e' => ?_) (fun y => ?_) (fun y i => ?_) (fun y i j => ?_)
    (fun y i j => columnArc y i j) (fun y i j => columnArc (σ y) i j)
    (fun y i j => hasArcs_columnArc P) (fun y i j => hasArcs_columnArc P') fun y i j =>
      isArcPairing_columnArc P P' (hb y) h.vertex
  · obtain ⟨p, p', e, f, hv, hv', hp, hp', hq, hq', hef⟩ :=
      h.segment _ (W.isColouring_bottomPigments y) e'
    show W'.topPigments (σ y) e' = W.topPigments y e'
    rw [topPigments_eq P' (σ y) hq' hv' hp', topPigments_eq P y hq hv hp, hb y, hef]
  · show W'.numerator (σ y) = W.numerator y
    simp [DecoratedFoam.numerator, hW.1 _, hW'.1 _]
  · convert eulerChar_surface_eq P P' (hb y) fun S => i ∈ S using 2 <;>
      ext t <;> simp [Colouring.monochrome]
  · convert eulerChar_surface_eq P P' (hb y) fun S => ¬ (i ∈ S ↔ j ∈ S) using 2 <;>
      ext t <;> simp [Colouring.bichrome]

variable {D E : DrawnDiagram} {r : D.State} {r' : E.State}
  {W₁ W₂ : FoamBetween (D.resolution r) (E.resolution r')}

/-- **Two traces with the same ends have one map of state spaces.** -/
theorem foamMap_eq (hW : FoamCat.IsTraceFoam ψ W₁) (hW' : FoamCat.IsTraceFoam ψ' W₂)
    (h : SameEnds N (D.resolution r) (E.resolution r') ψ ψ') :
    StateSpace.foamMap N ℤ W₁ = StateSpace.foamMap N ℤ W₂ := by
  have fill : ∀ (X : DrawnDiagram) (s : X.State) (γ : Fin (X.resolution s).numEdges →
      Finset (Fin N)), (X.resolution s).IsColouring γ → FoamBetween.IsFillable γ :=
    fun X s γ hγ => (X.hasIntegralSplitting_resolution N s).isFillable hγ
  have key := colourMatrix_eq hW hW' h
  rw [SlabFoam.colourMatrix_toSlab W₁ (fill D r) (fill E r'),
    SlabFoam.colourMatrix_toSlab W₂ (fill D r) (fill E r')] at key
  refine LinearMap.ext fun v => RootValue.stateVector_injective ?_
  rw [RootValue.stateVector_foamMap, RootValue.stateVector_foamMap, key]

end FloerLinks.TraceMatching
