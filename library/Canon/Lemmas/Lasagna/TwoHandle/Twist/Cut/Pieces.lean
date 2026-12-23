/-
Diagrams from a cable to itself made of one sheet among straight strands.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Ends

/-!
# A sheet with one lane at both edges

For coordinates `Φ` about the strand `a` and a sheet that near both edges is `x³ + 1`, with the
vector of the lane `-1` there, the sheet and straight strands elsewhere form a diagram from the
cable to itself.

## Main results

* `Lasagna.TwistModel.isValid_sheetPieces`, `Lasagna.TwistModel.disjoint_cutPieces`.
* `Lasagna.TwistModel.exists_cutDiagram`: the diagram.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)} {a : Strand k} {Φ : ℂ → ℂ}
  {F : Slice → ℝ} {V : Slice → ℂ × ℂ}

theorem isValid_sheetPieces (hΦ : IsPairChart a Φ) (hF : IsSheet F) (hV : ContDiff ℝ ∞ V)
    (hVt : IsTransverse F V) : ∀ j, (cutPieces a Φ F V j).IsValid
  | none => ⟨a.direction_eq, hΦ.contDiff, hΦ.injective, hΦ.det_ne, hF, hV, hVt⟩
  | some c => isValid_strandPiece c.1 _

theorem disjoint_cutPieces (hΦ : IsPairChart a Φ) :
    Pairwise fun i j => Disjoint ((cutPieces a Φ F V i).points T)
      ((cutPieces a Φ F V j).points T) := by
  have h0 : ∀ c : {c : Strand k // c ≠ a}, Disjoint ((cutPieces a Φ F V none).points T)
      ((strandPiece c.1 0).points T) := fun c => by
    refine (disjoint_strandPiece (T := T) hΦ c.2 _).mono_left ?_
    rintro _ ⟨-, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, lift_mem_radialDomain hq, rfl⟩
  intro i j hij
  match i, j with
  | none, none => exact absurd rfl hij
  | none, some c => exact h0 c
  | some c, none => exact (h0 c).symm
  | some c, some c' =>
    exact disjoint_triplePieces (H := F) (N := V) hΦ 0 (i := some c) (j := some c') hij

/-- The two edges of such a sheet are the lane `-1`. -/
theorem isEdge_cutPieces (hΦ : IsPairChart a Φ)
    (hFe : ∀ q, windowFun q = 0 → F =ᶠ[𝓝 q] fun y => y.2 ^ 3 + 1)
    (hVe : ∀ q, windowFun q = 0 → F q = 0 → V q = ((0 : ℂ), laneVec Φ (-1))) {r : ℝ}
    (hr : r = 1 ∨ r = 3 / 2) : IsEdge (cutPieces a Φ F V) r (innerLane a) := by
  have hw0 : ∀ (w : ℂ) (x : ℝ), ‖w‖ = r → windowFun (w, x) = 0 := fun w x h => by
    rcases hr with rfl | rfl <;> norm_num [windowFun, h]
  have hzero : ∀ q : Slice, windowFun q = 0 →
      (F q = 0 ↔ q.2 = -1) ∧ ∀ v, fderiv ℝ F q v = 3 * q.2 ^ 2 * v.2 := fun q hq => by
    refine ⟨?_, fun v => fderiv_of_eventuallyEq_snd (f := fun x => x ^ 3 + 1) (hFe q hq)
      ((hasDerivAt_pow 3 q.2).add_const 1 |>.congr_deriv (by norm_num)) v⟩
    rw [(hFe q hq).self_of_nhds]
    constructor
    · intro h
      have h' : (q.2 + 1) * (q.2 ^ 2 - q.2 + 1) = 0 := by linear_combination h
      exact eq_neg_of_add_eq_zero_left
        ((mul_eq_zero.1 h').resolve_right (by nlinarith [sq_nonneg (q.2 - 1 / 2)]))
    · intro h
      simp only [h]
      norm_num
  have hlane : ∀ b, (b = a ∧ innerLane a b = (none, -1)) ∨
      ∃ h : b ≠ a, innerLane a b = (some ⟨b, h⟩, 0) := fun b => by
    by_cases h : b = a
    · exact Or.inl ⟨h, by simp [innerLane, laneIndex, h]⟩
    · exact Or.inr ⟨h, by simp [innerLane, laneIndex, h]⟩
  refine ⟨fun j q hq => ?_, fun e => ?_, fun e => ?_, fun e w hw v => ?_, fun e w hw => ?_,
    fun e w hw => ?_⟩
  · match j with
    | none =>
      show F q = 0 ↔ _
      rw [(hzero q (hw0 q.1 q.2 hq)).1]
      constructor
      · exact fun h => ⟨a, by simp [innerLane, laneIndex, h]⟩
      · rintro ⟨e, he⟩
        rcases hlane e with ⟨-, h⟩ | ⟨h', h⟩ <;> rw [h] at he <;> simp at he
        exact he.symm
    | some c =>
      show q.2 = 0 ↔ _
      constructor
      · exact fun h => ⟨c.1, by simp [innerLane, laneIndex, c.2, h]⟩
      · rintro ⟨e, he⟩
        rcases hlane e with ⟨-, h⟩ | ⟨h', h⟩ <;> rw [h] at he <;> simp at he
        exact he.2.symm
  · rcases hlane e with ⟨rfl, h⟩ | ⟨h', h⟩ <;> rw [h] <;> rfl
  · rcases hlane e with ⟨rfl, h⟩ | ⟨h', h⟩ <;> rw [h]
    · show Φ ((-1 : ℝ) : ℂ) = _
      rw [Complex.ofReal_neg, Complex.ofReal_one, hΦ.apply_neg_one]
    · simp [cutPieces, strandPiece]
  · rcases hlane e with ⟨rfl, h⟩ | ⟨h', h⟩ <;> rw [h]
    · show fderiv ℝ F _ _ = 0
      rw [(hzero _ (hw0 w (-1) hw)).2]
      simp
    · simp [cutPieces, strandPiece, fderiv_snd]
  · rcases hlane e with ⟨rfl, h⟩ | ⟨h', h⟩ <;> rw [h]
    · show 0 < e.direction * e.direction * fderiv ℝ F _ _
      rw [(hzero _ (hw0 w (-1) hw)).2]
      rcases e.direction_eq with hd | hd <;> simp [hd]
    · rcases e.direction_eq with hd | hd <;> simp [cutPieces, strandPiece, fderiv_snd, hd]
  · rcases hlane e with ⟨rfl, h⟩ | ⟨h', h⟩ <;> rw [h]
    · exact ⟨laneVec Φ (-1), hVe _ (hw0 w _ hw) ((hzero _ (hw0 w (-1) hw)).1.2 rfl),
        fderiv_laneVec hΦ.det_ne _⟩
    · refine ⟨Complex.I, by simp [cutPieces, strandPiece, turnVec_of_edge _ (hw0 w 0 hw)], ?_⟩
      simp [cutPieces, strandPiece, fderiv_strand_coord]

/-- **The diagram of such a sheet.** -/
theorem exists_cutDiagram (hΦ : IsPairChart a Φ) (hF : IsSheet F) (hV : ContDiff ℝ ∞ V)
    (hVt : IsTransverse F V) (hFe : ∀ q, windowFun q = 0 → F =ᶠ[𝓝 q] fun y => y.2 ^ 3 + 1)
    (hVe : ∀ q, windowFun q = 0 → F q = 0 → V q = ((0 : ℂ), laneVec Φ (-1))) :
    ∃ D : Diagram (fun _ : Unit => cable T k) (cable T k),
      IsPieces T (cutPieces a Φ F V) D :=
  exists_isPieces (isValid_sheetPieces hΦ hF hV hVt) (disjoint_cutPieces hΦ)
    (isEdge_cutPieces hΦ hFe hVe (Or.inr rfl)) (isEdge_cutPieces hΦ hFe hVe (Or.inl rfl))

end Lasagna.TwistModel

end
