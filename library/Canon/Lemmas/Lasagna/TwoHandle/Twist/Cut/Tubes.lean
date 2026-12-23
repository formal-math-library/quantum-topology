/-
The diagrams of the born band and of the finger with the tube put in.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Angle
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Pieces

/-!
# The diagrams with the tube

At the two edges the field of the cut is the parallel one, so the born band with the tube is a
diagram to the cable with one more pair and the finger with the tube one from the cable to
itself.

## Main results

* `Lasagna.TwistModel.exists_bornDiagram`, `Lasagna.TwistModel.exists_bornTube`,
  `Lasagna.TwistModel.exists_fingerTube`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {k k' : (Fin m → ℕ) × (Fin m → ℕ)} {a : Strand k} {Φ : ℂ → ℂ}

/-- Sheets which agree about an edge have the same lanes there. -/
theorem IsEdge.congr {J : Type*} {P Q : J → Piece m} {r : ℝ} {lane : Strand k → J × ℝ}
    (h : IsEdge P r lane) (hidx : ∀ j, (Q j).idx = (P j).idx) (hdir : ∀ j, (Q j).dir = (P j).dir)
    (hcoord : ∀ j, (Q j).coord = (P j).coord)
    (hfn : ∀ j, ∀ q : Slice, ‖q.1‖ = r → (Q j).fn =ᶠ[𝓝 q] (P j).fn)
    (hfield : ∀ j, ∀ q : Slice, ‖q.1‖ = r → (P j).fn q = 0 → (Q j).field q = (P j).field q) :
    IsEdge Q r lane where
  mem_iff j q hq := by rw [(hfn j q hq).self_of_nhds]; exact h.mem_iff j q hq
  idx_eq e := by rw [hidx]; exact h.idx_eq e
  coord_eq e := by rw [hcoord]; exact h.coord_eq e
  fderiv_eq_zero e w hw v := by
    rw [(hfn _ (w, (lane e).2) hw).fderiv_eq]; exact h.fderiv_eq_zero e w hw v
  fderiv_pos e w hw := by
    rw [(hfn _ (w, (lane e).2) hw).fderiv_eq, hdir]; exact h.fderiv_pos e w hw
  field_eq e w hw := by
    rw [hfield _ (w, (lane e).2) hw ((h.mem_iff _ (w, (lane e).2) hw).2 ⟨e, rfl⟩), hcoord]
    exact h.field_eq e w hw

variable {ε : ℝ} {θ : Bool → ℝ}

/-- A sheet which near both edges is the born band, with the vectors of the lanes there, and
straight strands elsewhere form a diagram to the cable with one more pair. -/
theorem exists_bornDiagram {F : Slice → ℝ} {V : Slice → ℂ × ℂ} (hΦ : IsPairChart a Φ)
    (hF : IsSheet F) (hV : ContDiff ℝ ∞ V) (hVt : IsTransverse F V)
    (hFe : ∀ q, windowFun q = 0 → F =ᶠ[𝓝 q] bornFn)
    (hVe : ∀ q, windowFun q = 0 → q.2 = -1 ∨ q.2 = 0 ∨ q.2 = 1 →
      V q = ((0 : ℂ), laneVec Φ q.2)) :
    ∃ D : Diagram (fun _ : Unit => cable T k) (cable T (addPair k a.1)),
      IsPieces T (cutPieces a Φ F V) D := by
  have hH := isTriple_tubeForm
  have hN : ∀ y : Slice, tripleFn tubeForm y = 0 → windowFun y = 0 →
      tripleField Φ tubeForm 0 0 0 0 y = ((0 : ℂ), laneField Φ y.2) :=
    fun y _ hy => tripleField_edge 0 0 0 0 hy
  have hw : ∀ r : ℝ, r = 1 ∨ r = 3 / 2 → ∀ q : Slice, ‖q.1‖ = r → windowFun q = 0 :=
    fun r hr q hq => by rcases hr with rfl | rfl <;> norm_num [windowFun, hq]
  have hfn : ∀ q : Slice, windowFun q = 0 → F =ᶠ[𝓝 q] tripleFn tubeForm := fun q hq => by
    refine (hFe q hq).trans ?_
    rcases norm_sq_eq_of_windowFun_eq_zero hq with e | e
    · exact (bornFn_eventuallyEq_low (by rw [e]; norm_num)).trans
        (hH.tripleFn_eventuallyEq_low (by rw [e]; norm_num)).symm
    · exact (bornFn_eventuallyEq_high (by rw [e]; norm_num)).trans
        (hH.tripleFn_eventuallyEq_high (by rw [e]; norm_num)).symm
  have hfield : ∀ q : Slice, windowFun q = 0 → tripleFn tubeForm q = 0 →
      V q = tripleField Φ tubeForm 0 0 0 0 q := fun q hq h0 => by
    have hx : q.2 = -1 ∨ q.2 = 0 ∨ q.2 = 1 := by
      rcases norm_sq_eq_of_windowFun_eq_zero hq with e | e
      · exact (hH.low_zero (by rw [e]; norm_num)).1.1 h0
      · exact Or.inl ((hH.high_zero (by rw [e]; norm_num)).1.1 h0)
    rw [hN q h0 hq, hVe q hq hx, laneField_apply Φ hx]
  have hedge : ∀ {k' : (Fin m → ℕ) × (Fin m → ℕ)} {r : ℝ}
      {lane : Strand k' → Option {c : Strand k // c ≠ a} × ℝ}, r = 1 ∨ r = 3 / 2 →
      IsEdge (triplePieces a Φ tubeForm (tripleField Φ tubeForm 0 0 0 0) 0) r lane →
      IsEdge (cutPieces a Φ F V) r lane := fun {k' r lane} hr h => by
    refine h.congr (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j q hq => ?_)
      fun j q hq h0 => ?_
    all_goals cases j with
      | none => first
        | rfl
        | exact hfn q (hw r hr q hq)
        | exact hfield q (hw r hr q hq) h0
      | some c => rfl
  exact exists_isPieces (isValid_sheetPieces hΦ hF hV hVt) (disjoint_cutPieces hΦ)
    (hedge (Or.inr rfl) (isEdge_inner hΦ hH 0 hN)) (hedge (Or.inl rfl) (isEdge_outer hΦ hH 0 hN))

/-- **The born band with the tube is a diagram.** -/
theorem exists_bornTube (hΦ : IsPairChart a Φ) (hε : ε = 1 ∨ ε = -1)
    (hv : HasSideAngles θ (cutVec Φ ε)) (p n : ℤ) :
    ∃ D : Diagram (fun _ : Unit => cable T k) (cable T (addPair k a.1)),
      IsPieces T (cutPieces a Φ bornTube (cutField Φ ε θ p n)) D :=
  exists_bornDiagram hΦ isSheet_bornTube (contDiff_cutField hΦ ε θ p n)
    (isTransverse_cutField isCutBase_bornFn isSheet_bornTube hΦ hε hv)
    (fun _ hq => sheetOver_eventuallyEq
      (bump_eq_zero_of_edge (norm_sq_eq_of_windowFun_eq_zero hq)) bornFn tubeProfile 1)
    fun _ hq hx => cutField_eq_laneVec hΦ hq hx

/-- **The finger with the tube is a diagram.** -/
theorem exists_fingerTube (hΦ : IsPairChart a Φ) (hε : ε = 1 ∨ ε = -1)
    (hv : HasSideAngles θ (cutVec Φ ε)) (p n : ℤ) :
    ∃ G : Diagram (fun _ : Unit => cable T k) (cable T k),
      IsPieces T (cutPieces a Φ fingerTube (cutField Φ ε θ p n)) G := by
  have hfn : ∀ q : Slice, windowFun q = 0 → fingerTube =ᶠ[𝓝 q] fun y => y.2 ^ 3 + 1 := by
    intro q hq
    have hb := bump_eq_zero_of_edge (norm_sq_eq_of_windowFun_eq_zero hq)
    refine (sheetOver_eventuallyEq hb fingerFn tubeProfile 1).trans ?_
    exact (fingerFn_eventuallyEq_edge (by rw [hb]; norm_num)).trans
      (Eventually.of_forall fun y => by ring)
  refine exists_cutDiagram hΦ isSheet_fingerTube (contDiff_cutField hΦ ε θ p n)
    (isTransverse_cutField isCutBase_fingerFn isSheet_fingerTube hΦ hε hv) hfn
    fun q hq h0 => ?_
  have hx : q.2 = -1 := by
    rw [(hfn q hq).self_of_nhds] at h0
    have h' : (q.2 + 1) * (q.2 ^ 2 - q.2 + 1) = 0 := by linear_combination h0
    exact eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.1 h').resolve_right (by nlinarith [sq_nonneg (q.2 - 1 / 2)]))
  rw [cutField_eq_laneVec hΦ hq (Or.inl hx), hx]

end Lasagna.TwistModel

end
