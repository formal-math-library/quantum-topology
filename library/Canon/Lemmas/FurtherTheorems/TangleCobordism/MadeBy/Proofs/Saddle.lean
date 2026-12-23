/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.ExchangedArcs
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.Proofs.Rest
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.SquareArcs

/-!
# Matchings made by saddles

If the marks of two frames off the square of a saddle are matched, and there are no other marks, the
saddle exchanges the ends of two arcs, and it makes the matching of the marked diagrams.

## Main results

* `FurtherTheorems.TangleCobordism.IsSaddleStepIn.exists_arcs`: the exchanged arcs.
* `FurtherTheorems.TangleCobordism.IsSaddleStepIn.isMadeBy`
-/

open Set Function Diagram KhovanovRozansky

namespace FurtherTheorems.TangleCobordism

variable {X Y : Σ P : PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y} {ι ι' : Type*}
  [Finite ι] [Finite ι'] {M : PlacedMarks (framePlacement F) ι}
  {M' : PlacedMarks (framePlacement G) ι'} {τ : M.linkMarking.MarkVar ≃. M'.linkMarking.MarkVar}
  {e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)} {γ γ' : ℝ → ℝ}

namespace MarksAgreeOff

variable (h : MarksAgreeOff M M' τ (e '' Knot.unitSquare) (interior (e '' Knot.unitSquare)))
  (hF : IsCurveOver F e γ)
include h hF

/-- Where the curve of the first link meets the boundary of the square, there are two matched
marks. -/
theorem exists_mem_of_sq_eq {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ Knot.unitSquare)
    (hz1 : |z 1| = 1) (hzγ : z 0 ^ 2 = γ (z 1)) : ∃ x, ∃ x' ∈ τ x,
      planePoint F (M.mark (M.linkIndex x)) = e z ∧
        planePoint G (M'.mark (M'.linkIndex x')) = e z := by
  obtain ⟨w, hw⟩ := hF.exists_eq z hz hzγ
  obtain ⟨i, θ, rfl⟩ := exists_circlePoint_eq w
  have hV : e z ∉ interior (e '' Knot.unitSquare) := fun hV =>
    ((mem_interior_image_unitSquare e).1 hV).2.ne hz1
  obtain ⟨k, hk⟩ := h.exists_mark i θ (by
    rw [← planePoint_circlePoint, hw]
    exact ⟨⟨z, hz, rfl⟩, hV⟩)
  obtain ⟨x, rfl⟩ := M.linkIndex.surjective k
  rw [← hk] at hw
  obtain ⟨x', hx'⟩ := h.exists_mem x (by rwa [hw])
  exact ⟨x, x', hx', hw, by rw [← ((h.mem_iff x x').1 hx').1, hw]⟩

/-- The curves of the two links meet the boundary of the square in the same points. -/
theorem curve_eq (hG : IsCurveOver G e γ') {q : ℝ} (hq : |q| = 1) (h0 : 0 ≤ γ q) : γ q = γ' q := by
  have hq' : q ∈ Icc (-1 : ℝ) 1 := abs_le.1 hq.le
  have hz : !₂[√(γ q), q] ∈ Knot.unitSquare := ⟨by
    simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using (hF.lt_one q hq').le, by simpa using hq.le⟩
  obtain ⟨x, x', -, -, hx'⟩ := h.exists_mem_of_sq_eq hF hz (by simpa using hq)
    (by simpa using Real.sq_sqrt h0)
  simpa [Real.sq_sqrt h0] using hG.sq_eq _ _ hz hx'

/-- The two marked links agree off the square, and they have no marks or crossings over it. -/
theorem markedLinksAgreeOff (hG : IsCurveOver G e γ')
    (hL : LinksAgreeOff F G (e '' Knot.unitSquare)) (h0 : ∀ q, |q| = 1 → 0 ≤ γ q) :
    MarkedLinksAgreeOff M M' τ (e '' Knot.unitSquare) (interior (e '' Knot.unitSquare)) ∧
      M.stops ⊆ planePoint F ⁻¹' (interior (e '' Knot.unitSquare))ᶜ ∧
        M'.stops ⊆ planePoint G ⁻¹' (interior (e '' Knot.unitSquare))ᶜ := by
  have hU := isClosed_image_unitSquare e
  have hM : ∀ x, planePoint F x ∈ e '' Knot.unitSquare \ interior (e '' Knot.unitSquare) →
      x ∈ range M.mark := fun x hx => by
    obtain ⟨i, θ, rfl⟩ := exists_circlePoint_eq x
    exact h.exists_mark i θ (planePoint_circlePoint F i θ ▸ hx)
  have hM' : ∀ x, planePoint G x ∈ e '' Knot.unitSquare \ interior (e '' Knot.unitSquare) →
      x ∈ range M'.mark := by
    rintro x ⟨⟨z, hz, hx⟩, hV⟩
    have h1 := hG.sq_eq x z hz hx.symm
    have h2 : |z 1| = 1 := by
      refine hz.2.antisymm (not_lt.1 fun h2 => hV ?_)
      rw [← hx, mem_interior_image_unitSquare, ← sq_lt_one_iff_abs_lt_one, h1]
      exact ⟨hG.lt_one _ (abs_le.1 hz.2), h2⟩
    obtain ⟨y, y', -, -, hy⟩ := h.exists_mem_of_sq_eq hF hz h2
      (h1.trans (h.curve_eq hF hG h2 (h0 _ h2)).symm)
    exact ⟨_, (hG.eq_of_eq x _ ⟨z, hz, hx⟩ (hx.symm.trans hy.symm)).symm⟩
  exact ⟨⟨h.toMarksMatchedOff, hL, hU, isOpen_interior, interior_subset, hM, hM'⟩,
    stops_subset_of_notMem hU isOpen_interior interior_subset hM hF.dartPoint_notMem h.notMem,
    stops_subset_of_notMem hU isOpen_interior interior_subset hM' hG.dartPoint_notMem h.notMem'⟩

end MarksAgreeOff

variable {E : Knot.LinkCobordism F.link G.link} {s : Knot.MovieStep X Y}

/-- The marked links before and after a saddle agree off its square, where two arcs are
exchanged. -/
theorem IsSaddleStepIn.exists_isArcPair (hE : IsSaddleStepIn F G E s e)
    (h : MarksAgreeOff M M' τ (e '' Knot.unitSquare) (interior (e '' Knot.unitSquare))) :
    (MarkedLinksAgreeOff M M' τ (e '' Knot.unitSquare) (interior (e '' Knot.unitSquare)) ∧
      M.stops ⊆ planePoint F ⁻¹' (interior (e '' Knot.unitSquare))ᶜ ∧
        M'.stops ⊆ planePoint G ⁻¹' (interior (e '' Knot.unitSquare))ᶜ) ∧
      ∃ (x : Fin 4 → M.linkMarking.MarkVar) (x' : Fin 4 → M'.linkMarking.MarkVar),
        (∀ i, x' i ∈ τ (x i)) ∧ Injective x ∧
          IsArcPair M (interior (e '' Knot.unitSquare)) (x 3) (x 0) (x 1) (x 2) ∧
            IsArcPair M' (interior (e '' Knot.unitSquare)) (x' 1) (x' 0) (x' 3) (x' 2) := by
  obtain ⟨a, t₀, γ, h0, h1, hout, hin, hγ, hp, -⟩ := hE
  have t0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have t1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hF : IsCurveOver F e fun q => γ q 0 := isCurveOver_of_mem_carrier (hγ 0 t0) fun x hx => by
    rw [← F.link.image_toPeriodOne, Knot.mem_image_zero_iff E]
    exact hin 0 t0 x hx
  have hG : IsCurveOver G e fun q => γ q 1 := isCurveOver_of_mem_carrier (hγ 1 t1) fun x hx => by
    rw [← G.link.image_toPeriodOne, Knot.mem_image_one_iff E]
    exact hin 1 t1 x hx
  have hp : (Knot.IsThroughProfile fun q => γ q 0) ∧ (Knot.IsCutProfile fun q => γ q 1) ∨
      (Knot.IsCutProfile fun q => γ q 0) ∧ Knot.IsThroughProfile fun q => γ q 1 :=
    hp.imp (fun hp => ⟨(hp 0 t0).1 h0, (hp 1 t1).2 h1⟩) fun hp => ⟨(hp 0 t0).1 h0, (hp 1 t1).2 h1⟩
  have hpos : ∀ q : ℝ, |q| = 1 → 0 < γ q 0 := fun q hq =>
    hp.elim (fun hp => hp.1 q (abs_le.1 hq.le)) fun hp => pos_of_isCutProfile hp.1 hq
  have hm := h.markedLinksAgreeOff hF hG (linksAgreeOff_of_rest (isClosed_image_unitSquare e) hout)
    fun q hq => (hpos q hq).le
  refine ⟨hm, ?_⟩
  obtain ⟨hm, hs, hs'⟩ := hm
  have hc := corner_mem (γ := fun q => γ q 0) fun q hq =>
    ⟨(hpos q hq).le, (hγ 0 t0 q (abs_le.1 hq.le)).le⟩
  choose y y' hy hyF hyG using fun i => h.exists_mem_of_sq_eq hF (hc i).1 (abs_corner i) (hc i).2
  have hi : Injective y := fun i j hij => corner_injective (hpos 1 abs_one) (hpos (-1) (by simp))
    (e.injective ((hyF i).symm.trans (hij ▸ hyF j)))
  have hγγ : ∀ q : ℝ, |q| = 1 → γ q 0 = γ q 1 := fun q hq => h.curve_eq hF hG hq (hpos q hq).le
  have hcc : corner (fun q => γ q 0) = corner fun q => γ q 1 := by
    simp only [corner, hγγ 1 abs_one, hγγ (-1) (by simp)]
  rw [hcc] at hyG
  rcases hp with ⟨hp, hp'⟩ | ⟨hp, hp'⟩
  · obtain ⟨W, W', h2, h3, hW⟩ := hG.hasArcs_of_cut hp' hyG
    exact hm.exists_isArcPair hs hs' (fun i => hy (i + 1)) (hi.comp (add_left_injective 1))
      (hF.hasArcs_of_through hp hyF) ⟨W', W, h3, h2, by rwa [union_comm]⟩
  · exact hm.exists_isArcPair hs hs' hy hi (hF.hasArcs_of_cut hp hyF)
      (hG.hasArcs_of_through hp' hyG)

/-- A saddle exchanges the ends of two arcs between consecutive marks. -/
theorem IsSaddleStepIn.exists_arcs (hE : IsSaddleStepIn F G E s e)
    (h : MarksAgreeOff M M' τ (e '' Knot.unitSquare) (interior (e '' Knot.unitSquare))) :
    ∃ (x : Fin 4 → M.linkMarking.MarkVar) (x' : Fin 4 → M'.linkMarking.MarkVar),
      (∀ i, x' i ∈ τ (x i)) ∧ (x 3, x 0) ∈ M.linkMarking.linkArcs ∧
        (x 1, x 2) ∈ M.linkMarking.linkArcs ∧ (x' 1, x' 0) ∈ M'.linkMarking.linkArcs ∧
          (x' 3, x' 2) ∈ M'.linkMarking.linkArcs ∧ x 3 ≠ x 1 ∧ x 0 ≠ x 2 := by
  obtain ⟨⟨-, hs, hs'⟩, x, x', hx, hi, h1, h2⟩ := hE.exists_isArcPair h
  obtain ⟨h3, h4⟩ := h1.mem_linkArcs hs
  obtain ⟨h5, h6⟩ := h2.mem_linkArcs hs'
  exact ⟨x, x', hx, h3, h4, h5, h6, hi.ne (by decide), hi.ne (by decide)⟩

/-- A matching of marked frames by the marks off the square of a saddle, where there are no other
marks, is made by the saddle. -/
theorem IsSaddleStepIn.isMadeBy (hE : IsSaddleStepIn F G E s e) (hs : s.kind = .saddle)
    (hl : ∀ l, 0 < M.linkMarking.loopMarks l) (hl' : ∀ l, 0 < M'.linkMarking.loopMarks l)
    (h : MarksAgreeOff M M' τ (e '' Knot.unitSquare) (interior (e '' Knot.unitSquare))) :
    (ofMarks τ).IsMadeBy s := by
  obtain ⟨⟨hm, hF, hG⟩, x, x', hx, hi, h1, h2⟩ := hE.exists_isArcPair h
  obtain ⟨-, -, -, -, -, -, -, -, -, hT⟩ := hE
  have h3 := hm.hasInside_two hF hG hx hi h1 h2
  have h4 := hm.symm.hasInside_two hG hF (x := fun i => x' (-i)) (x' := fun i => x (-i))
    (fun i => τ.mem_iff_mem.2 (hx _))
    (fun i j (hij : x' (-i) = x' (-j)) => neg_injective (hi (τ.inj (hx _) (hij ▸ hx _)))) h2 h1
  rw [← symm_ofMarks] at h4
  refine hm.isMadeBy_of_tracksStatic hT hl hl' (fun d hd => hF (Or.inl ⟨.inl d, rfl⟩) ?_)
    (fun _ _ _ => Or.inl hs) h3.2 h4.2 (hs ▸ ⟨h3.1, h4.1⟩)
  exact (planePoint_dartPoint F d).symm ▸ hd

end FurtherTheorems.TangleCobordism
