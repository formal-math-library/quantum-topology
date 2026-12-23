/-
The pieces that feed the ends of a crossing.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Places
import Canon.Lemmas.FloerLinks.Sweep.Proofs.ComparisonStep

/-!
# The ends of a crossing

A piece placed at a point of a component with all crossings marked has the pigment of the end of
the next crossing on that component, if the component runs from the point to the crossing without
double points, and likewise backwards.  The segment of that end is the over one exactly if the
component is the higher one there.

## Main results

* `KhovanovStudies.LasagnaBraid.pigments_eq_of_eqvGen`: **no change without a passage.**
* `KhovanovStudies.LasagnaBraid.exists_crossing_end`: **the end reached along free points.**
-/

noncomputable section

open GlFoam GlFoam.DrawnDiagram FoamCat FoamCat.DrawingCode Knot Set
open FloerLinks FloerLinks.Sweep FloerLinks.TraceMatching
open scoped Manifold

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {D : DrawnDiagram}

/-- Pieces that follow each other at a point have one pigment. -/
theorem pigments_eq_of_meet (w : Coloured N D) {p q : D.Piece} {e : Fin D.numEdges}
    (hp : IsThinPiece D p) (hq : IsThinPiece D q) (hpe : D.pieceHead p = D.head e)
    (hqe : D.pieceTail q = D.head e) : pigments w p = pigments w q :=
  (isPieceColouring_pigments w).eq_of_meet (D.isThinning_pieceThickness w.1)
    (by rw [hp w.1]; omega) (by rw [hq w.1]; omega) hpe hqe

/-- **No change without a passage**: where every crossing is marked, joined pieces have one
pigment. -/
theorem pigments_eq_of_eqvGen {p q : D.Piece} (h : Relation.EqvGen (IsPassage id) p q)
    (w : Coloured N D) : pigments w p = pigments w q := by
  induction h with
  | rel p q h =>
    cases h with
    | meet hp hq hpe hqe => exact pigments_eq_of_meet w hp hq hpe hqe
    | left hc => exact absurd rfl (hc _)
    | right hc => exact absurd rfl (hc _)
  | refl p => rfl
  | symm p q _ ih => exact ih.symm
  | trans p q r _ _ ih ih' => exact ih.trans ih'

/-- A place with all crossings marked is one with no mark. -/
theorem isPiecePlace_of_id {a : SameLink.Drawing L} {q : a.diagram.Piece} {x : ℝ × ℝ}
    (h : IsPiecePlace a id q x) :
    IsPiecePlace a (Fin.elim0 : Fin 0 → Fin a.diagram.numCrossings) q x := by
  obtain ⟨e, he, hq, hx⟩ := h
  refine ⟨e, he, hq.mono fun p q h => ?_, hx⟩
  cases h with
  | meet hp hq hpe hqe => exact .meet hp hq hpe hqe
  | left hc => exact .left fun a => a.elim0
  | right hc => exact .right fun a => a.elim0

/-- The piece by which a segment of a crossing comes to it or leaves it has thickness one. -/
theorem isThinPiece_end (hD : D.IsUncoloured) (x : Fin D.numCrossings × Bool) :
    IsThinPiece D (D.entryPiece x) ∧ IsThinPiece D (D.exitPiece x) := by
  obtain ⟨c, l⟩ := x
  cases l <;> exact ⟨fun r => hD _, fun r => hD _⟩

/-- **The end reached along free points.**  From a point the component `i` runs without double
points to the double point at `μ`, forwards if `forth` and backwards otherwise.  A piece placed at
that point with all crossings marked has the pigment of the end there, on the side that it comes
from; the segment is the over one exactly if no point lies higher there. -/
theorem exists_crossing_end {a : SameLink.Drawing L} {i : Fin n} {μ θ : ℝ} (forth : Bool)
    (hθ : bif forth then θ < μ else μ < θ) (hd : IsDouble L (L i μ))
    (hfree : ∀ v ∈ uIcc θ μ, v ≠ μ → ¬ IsDouble L (L i v)) {q : a.diagram.Piece}
    (hq : IsPiecePlace a id q (planeProj (L i θ))) :
    ∃ x : Fin a.diagram.numCrossings × Bool,
      (∀ p, Placement.IsCrossPoint a.diagram x.1 p → a.chart p = planeProj (L i μ)) ∧
      (a.diagram.strand x = a.diagram.overEdge x.1 ↔
        ∀ j ν, planeProj (L j ν) = planeProj (L i μ) → L j ν 2 ≤ L i μ 2) ∧
      ∀ w : Coloured N a.diagram, pigments w q =
        pigments w (bif forth then a.diagram.entryPiece x else a.diagram.exitPiece x) := by
  obtain ⟨comp, u, H⟩ := exists_isTracing a.draws
  obtain ⟨x, hx⟩ := H.exists_eq_strandPoint hd
  have hplace : ∀ p, Placement.IsCrossPoint a.diagram x.1 p → a.chart p = planeProj (L i μ) :=
    fun p hp => hx ▸ (H.planeProj_strandPoint x hp).symm
  refine ⟨x, hplace, ?_, ?_⟩
  · -- the higher of the two points is on the over segment
    obtain ⟨c, l⟩ := x
    have hother : a.diagram.strand (c, l) = a.diagram.overEdge c ∧
        a.diagram.strand (c, !l) = a.diagram.underEdge c ∨
        a.diagram.strand (c, l) = a.diagram.underEdge c ∧
          a.diagram.strand (c, !l) = a.diagram.overEdge c := by
      rcases a.diagram.strands c with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩ <;> cases l <;>
        simp [DrawnDiagram.strand, hl, hr]
    obtain ⟨p, hp, -⟩ := Placement.exists_crossPoint c
    obtain ⟨j', ν', hν'⟩ : ∃ j' ν', H.strandPoint (c, !l) = L j' ν' := ⟨_, _, rfl⟩
    have hproj : planeProj (L j' ν') = planeProj (L i μ) := by
      rw [← hν', H.planeProj_strandPoint (c, !l) hp]
      exact hplace p hp
    rcases hother with ⟨hl, hl'⟩ | ⟨hl, hl'⟩
    · refine iff_of_true hl fun j ν hjν => ?_
      have hlt := H.strandPoint_lt c hl hl'
      rw [hx, hν'] at hlt
      rcases eq_or_eq_of_double a.draws.2.1 (mem_iUnion.2 ⟨i, μ, rfl⟩)
        (mem_iUnion.2 ⟨j', ν', rfl⟩) (mem_iUnion.2 ⟨j, ν, rfl⟩)
        (fun e => hlt.ne (by rw [e])) hproj.symm hjν.symm with e | e
      · rw [e]
      · rw [e]
        exact hlt.le
    · refine iff_of_false (fun e => ?_) fun hall => ?_
      · exact Sum.inl_ne_inr (a.diagram.crossing_injective (a₁ := .inl c) (a₂ := .inr c)
          (e.symm.trans hl))
      · have hlt := H.strandPoint_lt c hl' hl
        rw [hx, hν'] at hlt
        exact (hall j' ν' hproj).not_gt hlt
  · intro w
    obtain ⟨e, he, hqe, z, hz, hzθ⟩ := hq
    rw [pigments_eq_of_eqvGen hqe w]
    set f := a.diagram.strand x
    set ρ := H.crossParam x
    have hρ := H.crossParam_mem x
    have hρI := Ioo_subset_Icc_self hρ
    have h0 : u f 0 < u f ρ := H.strictMonoOn f (left_mem_Icc.2 zero_le_one) hρI hρ.1
    have h1 : u f ρ < u f 1 := H.strictMonoOn f hρI (right_mem_Icc.2 zero_le_one) hρ.2
    obtain ⟨hi, k, hk⟩ := L.injective hx.symm
    -- a free parameter near `μ` on the same side, its point on the segment
    obtain ⟨v, hv, hvu⟩ : ∃ v, v ∈ uIcc θ μ ∧ v ≠ μ ∧ ∃ s ∈ Icc (0 : ℝ) 1,
        (bif forth then s < ρ else ρ < s) ∧ L i v = L (comp f) (u f s) := by
      have shift : ∀ v s, u f s = v - μ + u f ρ → L i v = L (comp f) (u f s) := by
        intro v s hs
        subst hi
        rw [hs, show v = v - μ + u f ρ + k * (2 * Real.pi) by linarith,
          show v - μ + u f ρ + k * (2 * Real.pi) - μ + u f ρ = v - μ + u f ρ by linarith]
        exact (L.periodic _).int_mul k _
      cases forth
      · set ε := min (θ - μ) (u f 1 - u f ρ)
        have hε : 0 < ε := lt_min (sub_pos.2 hθ) (sub_pos.2 h1)
        obtain ⟨s, hs, hsv⟩ := H.exists_param f hρI (right_mem_Icc.2 zero_le_one) hρ.2.le
          (r := ε + u f ρ) ⟨by linarith, by linarith [min_le_right (θ - μ) (u f 1 - u f ρ)]⟩
        refine ⟨μ + ε, ?_, by linarith, s, ⟨hρ.1.le.trans hs.1, hs.2⟩,
          lt_of_le_of_ne hs.1 fun e => ?_, shift _ _ (by rw [hsv]; ring)⟩
        · rw [uIcc_of_ge (le_of_lt hθ)]
          exact ⟨by linarith, by linarith [min_le_left (θ - μ) (u f 1 - u f ρ)]⟩
        · rw [← e] at hsv
          linarith
      · set ε := min (μ - θ) (u f ρ - u f 0)
        have hε : 0 < ε := lt_min (sub_pos.2 hθ) (sub_pos.2 h0)
        obtain ⟨s, hs, hsv⟩ := H.exists_param f (left_mem_Icc.2 zero_le_one) hρI hρ.1.le
          (r := -ε + u f ρ) ⟨by linarith [min_le_right (μ - θ) (u f ρ - u f 0)], by linarith⟩
        refine ⟨μ - ε, ?_, by linarith, s, ⟨hs.1, hs.2.trans hρ.2.le⟩,
          lt_of_le_of_ne hs.2 fun e => ?_, shift _ _ (by rw [hsv]; ring)⟩
        · rw [uIcc_of_le (le_of_lt hθ)]
          exact ⟨by linarith [min_le_left (μ - θ) (u f ρ - u f 0)], by linarith⟩
        · rw [e] at hsv
          linarith
    obtain ⟨hne, s, hs, hside, hLv⟩ := hvu
    have hedge : f = a.diagram.overEdge x.1 ∨ f = a.diagram.underEdge x.1 := by
      obtain ⟨c, l⟩ := x
      rcases a.diagram.strands c with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩ <;> cases l <;>
        simp [f, DrawnDiagram.strand, hl, hr]
    have hcross : Placement.IsCrossPoint a.diagram x.1
        (AffineMap.lineMap (a.diagram.tail f) (a.diagram.head f) ρ) :=
      (H.exists_strandPoint x).choose_spec.2.1
    -- the free path from the place to the end of the segment
    have hpc : Continuous fun v => planeProj (L i v) := by
      have := (L.contMDiff i).continuous
      simp only [planeProj]
      fun_prop
    have hpath : JoinedIn (a.chart '' freeSupport a.diagram) (planeProj (L i θ))
        (planeProj (L i v)) := by
      refine JoinedIn.ofLine (f := fun z => planeProj (L i (AffineMap.lineMap θ v z)))
        (hpc.comp AffineMap.lineMap_continuous).continuousOn (by simp) (by simp) ?_
      rintro _ ⟨r, hr, rfl⟩
      have hmem : AffineMap.lineMap θ v r ∈ uIcc θ v := by
        rw [← segment_eq_uIcc, segment_eq_image_lineMap]
        exact ⟨r, hr, rfl⟩
      refine (planeProj_mem_image_freeSupport a).2
        (hfree _ (uIcc_subset_uIcc_left hv hmem) fun e => hne ?_)
      rcases le_total θ μ with hle | hle
      · rw [uIcc_of_le hle] at hv
        rw [uIcc_of_le hv.1, e] at hmem
        exact le_antisymm hv.2 hmem.2
      · rw [uIcc_of_ge hle] at hv
        rw [uIcc_of_ge hv.2, e] at hmem
        exact le_antisymm hmem.1 hv.1
    have hzv := hzθ.trans hpath
    rw [hLv, H.proj f s hs] at hzv
    obtain ⟨γ, hγ⟩ := hzv
    have hfree' : JoinedIn (freeSupport a.diagram) z
        (AffineMap.lineMap (a.diagram.tail f) (a.diagram.head f) s) :=
      ⟨(γ.map a.chart.symm.continuous).cast (a.chart.symm_apply_apply _).symm
        (a.chart.symm_apply_apply _).symm, fun r => by
          obtain ⟨y, hy, hyr⟩ := hγ r
          show a.chart.symm (γ r) ∈ freeSupport a.diagram
          rwa [← hyr, Homeomorph.symm_apply_apply]⟩
    have hthin := isThinPiece_end a.uncoloured x
    cases forth
    · obtain ⟨g, hg, -⟩ := a.diagram.existsUnique_next f
      have hgp := (a.apart f g hg).resolve_left (a.diagram.not_isPlain_strand x)
      have hend := hfree'.trans ((joinedIn_end a.apart hedge hs hcross).2 hside).symm
      rw [pigments_eq_of_joinedIn a.uncoloured a.apart w he hgp hz
        (hg ▸ left_mem_segment ℝ _ _) hend]
      refine (pigments_eq_of_meet w hthin.2 (isThinPiece_of_isPlain a.uncoloured hgp) (e := f) ?_
        hg).symm
      obtain ⟨c, l⟩ := x
      cases l <;> rfl
    · obtain ⟨g, hg, -⟩ := a.diagram.existsUnique_prev f
      have hgp := (a.apart g f hg.symm).resolve_right (a.diagram.not_isPlain_strand x)
      have hend := hfree'.trans ((joinedIn_end a.apart hedge hs hcross).1 hside).symm
      rw [pigments_eq_of_joinedIn a.uncoloured a.apart w he hgp hz
        (hg ▸ right_mem_segment ℝ _ _) hend]
      refine pigments_eq_of_meet w (isThinPiece_of_isPlain a.uncoloured hgp) hthin.1 (e := g) rfl ?_
      obtain ⟨c, l⟩ := x
      cases l <;> exact hg.symm

end KhovanovStudies.LasagnaBraid

end
