/-
The feet of the handles of a surface under an isotopy of its square.
-/
import Canon.Lemmas.FurtherTheory.CobordismBraiding.CubeMove
import Canon.FurtherTheory.HandleSlide
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.EndDiscs
import Canon.Lemmas.FiniteTypeFoundations.Topology.HandleTube

/-!
# Feet of handles under an isotopy

An isotopy of the square which translates the feet of the handles from their places in `F_f` to the
places in `F_f'` with the numbers `e` carries the end discs of the bottom components of a bottom-top
tangle to each other, and the handles as well.
-/

open Set Topology FiniteTypeFoundations
open scoped unitInterval

noncomputable section

namespace FurtherTheory.FootSlide

variable {g f f' : ℕ}

/-- The isotopy `Φ` of the square **slides the feet** of the handles of `F_f` along the paths `d` to
those of the handles of `F_f'` with the numbers `e`. -/
structure SlidesFeet (Φ : C(I × (ℝ × ℝ), ℝ × ℝ)) (d : Fin f → I → ℝ × ℝ) (e : Fin f ≃ Fin f') :
    Prop extends IsSquareIsotopy Φ where
  translates : ∀ τ i, ∀ p ∈ footRegion f i,
    Φ (τ, p) = p + (2 / ((f : ℝ) + 1) * (d i τ).1, (d i τ).2)
  last : ∀ i, d i 1 = (((e i : ℕ) : ℝ) - ((i : ℕ) : ℝ), 0)

/-- The components of a tangle with those at the bottom renamed. -/
abbrev renameBottom (g : ℕ) (e : Fin f ≃ Fin f') : ArcIndex g f ≃ ArcIndex g f' :=
  Equiv.sumCongr (Equiv.refl _) e

/-- The end discs of a bottom component lie in its foot region. -/
theorem flatEnd_mem_footRegion (i : Fin f) (b : Bool) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    (flatEnd (Sum.inr i : ArcIndex g f) b w 0, flatEnd (Sum.inr i : ArcIndex g f) b w 1) ∈
      footRegion f i := by
  have hf : (f : ℝ) + 1 ≠ 0 := by positivity
  have hi := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  have hr := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  constructor
  · have e : ∀ c : Bool, handleCoord f i !₂[pairPoint f i c + 1 / (6 * ((f : ℝ) + 1)) *
        (if c then w.im else -w.im), flatEnd (Sum.inr i : ArcIndex g f) b w 1, 0] =
          (if c then 1 else -1) * (1 / 4 + w.im / 12) := by
      intro c
      show ((f : ℝ) + 1) / 2 * (pairPoint f i c + 1 / (6 * ((f : ℝ) + 1)) *
        (if c then w.im else -w.im) + 1) - ((i : ℕ) + 1) = _
      rw [pairPoint]
      cases c <;> simp <;> field_simp <;> ring
    refine (congrArg abs (e (!b))).trans_le ?_
    rw [abs_mul]
    have : |if (!b) then (1 : ℝ) else -1| = 1 := by cases b <;> simp
    rw [this, one_mul, abs_le]
    constructor <;> linarith
  · show |-(w.re / 12)| ≤ 1 / 6
    rw [abs_le]
    constructor <;> linarith

/-- The places of a renamed pair are translated. -/
theorem pairPoint_rename (e : Fin f ≃ Fin f') (i : Fin f) (b : Bool) :
    pairPoint f' (e i) b =
      pairPoint f i b + 2 / ((f : ℝ) + 1) * (((e i : ℕ) : ℝ) - ((i : ℕ) : ℝ)) := by
  obtain rfl : f = f' := Fin.equiv_iff_eq.1 ⟨e⟩
  rw [pairPoint, pairPoint]
  ring

/-- The end discs of a renamed bottom component are translated. -/
theorem flatEnd_renameBottom (e : Fin f ≃ Fin f') (i : Fin f) (b : Bool) (w : ℂ) :
    flatEnd (Sum.inr (e i) : ArcIndex g f') b w =
      !₂[flatEnd (Sum.inr i : ArcIndex g f) b w 0 +
        2 / ((f : ℝ) + 1) * (((e i : ℕ) : ℝ) - ((i : ℕ) : ℝ)),
        flatEnd (Sum.inr i : ArcIndex g f) b w 1, flatEnd (Sum.inr i : ArcIndex g f) b w 2] := by
  have hp := pairPoint_rename e i (!b)
  obtain rfl : f = f' := Fin.equiv_iff_eq.1 ⟨e⟩
  refine space_ext ?_ rfl rfl
  show pairPoint f (e i) (!b) + 1 / (6 * ((f : ℝ) + 1)) * (if !b then w.im else -w.im) =
    pairPoint f i (!b) + 1 / (6 * ((f : ℝ) + 1)) * (if !b then w.im else -w.im) + _
  rw [hp]
  ring

/-- A handle stands on its foot region. -/
theorem handleTubePoint_mem_footRegion (i : Fin f) (t θ : ℝ) :
    (handleTubePoint i t θ 0, handleTubePoint i t θ 1) ∈ footRegion f i := by
  have hc := Real.abs_cos_le_one (Real.pi * t)
  have hs := abs_le.1 (Real.abs_sin_le_one θ)
  have hs' := abs_le.1 (Real.abs_cos_le_one θ)
  constructor
  · refine (congrArg abs (handleCoord_handleTubePoint i t θ)).trans_le ?_
    have h : |1 / 4 + Real.sin θ / 12| ≤ 5 / 12 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hc).trans h
  · show |-(Real.cos θ / 12)| ≤ 1 / 6
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The points of a renamed handle are translated. -/
theorem handleTubePoint_rename (e : Fin f ≃ Fin f') (i : Fin f) (t θ : ℝ) :
    handleTubePoint (e i) t θ =
      !₂[handleTubePoint i t θ 0 + 2 / ((f : ℝ) + 1) * (((e i : ℕ) : ℝ) - ((i : ℕ) : ℝ)),
        handleTubePoint i t θ 1, handleTubePoint i t θ 2] := by
  obtain rfl : f = f' := Fin.equiv_iff_eq.1 ⟨e⟩
  refine space_ext ?_ rfl rfl
  show 2 * (((e i : ℕ) : ℝ) + 1 + (1 / 4 + Real.sin θ / 12) * Real.cos (Real.pi * t)) /
      ((f : ℝ) + 1) - 1 = 2 * (((i : ℕ) : ℝ) + 1 + (1 / 4 + Real.sin θ / 12) *
        Real.cos (Real.pi * t)) / ((f : ℝ) + 1) - 1 + _
  ring

variable {Φ : C(I × (ℝ × ℝ), ℝ × ℝ)} {d : Fin f → I → ℝ × ℝ} {e : Fin f ≃ Fin f'}

/-- The paths of the feet begin at rest. -/
theorem SlidesFeet.first (h : SlidesFeet Φ d e) (i : Fin f) : d i 0 = 0 := by
  have h1 := h.translates 0 i _ (handleTubePoint_mem_footRegion i 0 0)
  rw [h.zero, left_eq_add, Prod.mk_eq_zero] at h1
  have h2 : (2 : ℝ) / ((f : ℝ) + 1) ≠ 0 := by positivity
  exact Prod.ext ((mul_eq_zero.1 h1.1).resolve_left h2) h1.2

/-- **Straightening a foot**: a point of a foot region moved along the path of the foot goes to the
end of the path. -/
theorem SlidesFeet.straighten_eq (h : SlidesFeet Φ d e) (μ : C(ℝ, I)) {i : Fin f} {p : ℝ × ℝ}
    (hp : p ∈ footRegion f i) {q : standardCube}
    (h0 : (q : Space) 0 = p.1 + 2 / ((f : ℝ) + 1) * (d i (μ ((q : Space) 2))).1)
    (h1 : (q : Space) 1 = p.2 + (d i (μ ((q : Space) 2))).2) :
    (h.straighten μ q : Space) =
      !₂[p.1 + 2 / ((f : ℝ) + 1) * (((e i : ℕ) : ℝ) - ((i : ℕ) : ℝ)), p.2, (q : Space) 2] := by
  rw [h.toIsSquareIsotopy.straighten_eq μ (x := p), h.translates _ i p hp, h.last]
  · exact space_ext rfl (add_zero _) rfl
  · rw [h.translates _ i p hp]
    exact h0
  · rw [h.translates _ i p hp]
    exact h1

/-- **The boundary straightened** carries the end discs of the components to each other. -/
theorem SlidesFeet.straightenBoundary_endPoint (h : SlidesFeet Φ d e) {μ : C(ℝ, I)}
    (h0 : μ (-1) = 0) (h1 : μ 1 = 1) (a : ArcIndex g f) (b : Bool) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    h.straightenBoundary μ (endPoint a b w) = endPoint (renameBottom g e a) b w := by
  have hw' : ‖w‖ ≤ 3 := hw.trans (by norm_num)
  have hc : (endPoint a b w : Space) ∈ standardCube :=
    (mem_modelSurface_zero.1 (endPoint a b w).2).1
  refine Subtype.ext ((h.coe_straightenBoundary μ (q := ⟨_, hc⟩) rfl).trans ?_)
  rcases a with a | i
  · have e2 : (endPoint (Sum.inl a : ArcIndex g f) b w : Space) 2 = 1 := by
      rw [← flatEnd_eq _ _ hw']
      rfl
    rw [h.straighten_of_eq_one μ (by rw [e2, h1])]
    show (endPoint (Sum.inl a : ArcIndex g f) b w : Space) =
      (endPoint (Sum.inl a : ArcIndex g f') b w : Space)
    rw [← flatEnd_eq _ _ hw', ← flatEnd_eq _ _ hw']
    rfl
  · have e2 : (endPoint (Sum.inr i : ArcIndex g f) b w : Space) 2 = -1 := by
      rw [← flatEnd_eq _ _ hw']
      rfl
    rw [h.straighten_of_eq_zero μ (by rw [e2, h0])]
    show !₂[(Φ (1, ((endPoint (Sum.inr i : ArcIndex g f) b w : Space) 0,
      (endPoint (Sum.inr i : ArcIndex g f) b w : Space) 1))).1, _, _] =
      (endPoint (Sum.inr (e i) : ArcIndex g f') b w : Space)
    rw [← flatEnd_eq _ _ hw', ← flatEnd_eq _ _ hw',
      h.translates 1 i _ (flatEnd_mem_footRegion i b hw), h.last, flatEnd_renameBottom]
    exact space_ext rfl (add_zero _) rfl

end FurtherTheory.FootSlide

end
