/-
A marking of a bundle that turns the fibre by a half turn along a singular line.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldSigns
import Canon.Lemmas.InstantonFloer.Webs.FlatModel
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# A marking over a folded line

Take a bifold atlas of space with one chart, in which two points lie over one regular point when
they are equal or differ by the half turn about the axis `0`, and a bundle whose change of frames
between two such points lies under `i`.  Half the argument in the plane normal to the axis gives
unit quaternions on two half-spaces' worth of charts, and their quotients are a lift to `SU(2)` of
the bundle over the whole regular part.  So the bundle has a marking by `(univ, ∅)`, whose singular
set meets the marked region.

## Main results

* `GaugeAnalysis.WebsExamples.exists_spinLift_fold`.
* `GaugeAnalysis.WebsExamples.exists_markedConnection_fold`.
-/

noncomputable section

namespace GaugeAnalysis.WebsExamples

open scoped Manifold ContDiff Quaternion
open Set Complex
open InstantonWeb InstantonWeb.FlatModel

/-- A unit complex number whose square is `1` or `-1`, as a quaternion, lies over the identity or
over the rotation under `i`. -/
private theorem lifts_coeComplex {c : ℂ} {h : End3}
    (hc : (c * c = 1 ∧ h = 1) ∨ (c * c = -1 ∧ LiftsRotation unitI h)) :
    LiftsRotation (c : ℍ[ℝ]) h := by
  have hI : ((I : ℂ) : ℍ[ℝ]) = unitI := by ext <;> simp [unitI]
  have hneg : ∀ z : ℂ, ((-z : ℂ) : ℍ[ℝ]) = -(z : ℍ[ℝ]) := fun z => by ext <;> simp
  rcases hc with ⟨h1, rfl⟩ | ⟨h1, hh⟩
  · rcases mul_self_eq_mul_self_iff.1 (h1.trans (one_mul 1).symm) with rfl | rfl
    · simpa using liftsRotation_one
    · simpa [hneg] using liftsRotation_neg_one
  · rcases mul_self_eq_mul_self_iff.1 (h1.trans I_mul_I.symm) with rfl | rfl
    · rwa [hI]
    · exact ⟨by rw [hneg, hI, norm_neg, hh.1], fun v => by rw [hneg, hI, hh.2 v]; simp⟩

/-- The half of the argument squares to the unit vector. -/
private theorem exp_arg_half {z : ℂ} (hz : z ≠ 0) :
    exp ((arg z / 2 : ℝ) * I) * exp ((arg z / 2 : ℝ) * I) = z / ‖z‖ := by
  rw [← Complex.exp_add, eq_div_iff (by exact_mod_cast norm_ne_zero_iff.2 hz)]
  conv_rhs => rw [← norm_mul_exp_arg_mul_I z]
  rw [mul_comm]
  congr 2
  push_cast
  ring

variable {S : Set (Coord 3)} {A : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) S}

/-- A bundle that is turned under `i` between the two sheets over a line has a lift to `SU(2)`
over the whole regular part, and this lift is a marking by the region `univ` and the empty set. -/
theorem exists_spinLift_fold (P : BifoldBundle A) (i : A.Index) (hone : ∀ j, j = i)
    (hoff : ∀ x, A.IsRegularPoint i x → ¬ (x 1 = 0 ∧ x 2 = 0))
    (hfib : ∀ x y, A.IsRegularPoint i x → A.IsRegularPoint i y → A.chart i x = A.chart i y →
      y ≠ x → y 1 = -x 1 ∧ y 2 = -x 2)
    (hturn : ∀ x y, A.IsRegularPoint i x → A.IsRegularPoint i y → A.chart i x = A.chart i y →
      y ≠ x → LiftsRotation unitI (P.transition i i x y)) :
    ∃ L : SpinLift P (univ \ (S ∪ ∅)), L.IsMarking univ ∅ := by
  classical
  -- the plane normal to the axis
  let z : Coord 3 → ℂ := fun x => (x 1 : ℂ) + (x 2 : ℂ) * I
  have hzc : Continuous z := by fun_prop
  have hzre : ∀ x, (z x).re = x 1 := fun x => by simp [z]
  have hzim : ∀ x, (z x).im = x 2 := fun x => by simp [z]
  -- the regular points, with a slit on either side
  let reg : Set (Coord 3) := {x | A.IsRegularPoint i x}
  have hreg : IsOpen reg :=
    (A.isOpen_domain i).inter (GaugeAnalysis.isOpen_setOf_isFree (A.axes i))
  let angleP : Coord 3 → ℝ := fun x => arg (z x) / 2
  let angleN : Coord 3 → ℝ := fun x => arg (-z x) / 2 + Real.pi / 2
  let sheetP : Set (Coord 3) := reg ∩ z ⁻¹' slitPlane
  let sheetN : Set (Coord 3) := reg ∩ (fun x => -z x) ⁻¹' slitPlane
  let a : Set (Coord 3) → Coord 3 → ℝ := fun p => if p = sheetP then angleP else angleN
  let pieces : Set (A.Index × Set (Coord 3)) := {(i, sheetP), (i, sheetN)}
  have hsub : ∀ p ∈ pieces, p.1 = i ∧ p.2 ⊆ reg ∧ IsOpen p.2 ∧ ContinuousOn (a p.2) p.2 := by
    intro p hp
    have contP : ContinuousOn angleP sheetP := fun x hx =>
      (((continuousAt_arg hx.2).comp hzc.continuousAt).div_const 2).continuousWithinAt
    have contN : ContinuousOn angleN sheetN := fun x hx =>
      ((((continuousAt_arg hx.2).comp (f := fun x => -z x) hzc.neg.continuousAt).div_const 2).add
        continuousAt_const).continuousWithinAt
    rcases hp with rfl | rfl
    · exact ⟨rfl, inter_subset_left, hreg.inter (isOpen_slitPlane.preimage hzc),
        by simpa [a] using contP⟩
    · refine ⟨rfl, inter_subset_left, hreg.inter (isOpen_slitPlane.preimage hzc.neg), ?_⟩
      dsimp only [a]
      split_ifs with e
      · exact contP.mono e.subset
      · exact contN
  -- the square of the half angle is the direction in the plane
  have hsq : ∀ p ∈ pieces, ∀ x ∈ p.2,
      exp (a p.2 x * I) * exp (a p.2 x * I) = z x / ‖z x‖ := by
    intro p hp x hx
    have hne : z x ≠ 0 := fun e => hoff x ((hsub p hp).2.1 hx)
      ⟨by rw [← hzre x, e, Complex.zero_re], by rw [← hzim x, e, Complex.zero_im]⟩
    dsimp only [a]
    split_ifs with e
    · exact exp_arg_half hne
    · have h := exp_arg_half (neg_ne_zero.2 hne)
      have hI : exp ((Real.pi / 2 : ℝ) * I) = I := by
        push_cast
        exact Complex.exp_pi_div_two_mul_I
      have : exp ((angleN x : ℂ) * I) =
          exp ((arg (-z x) / 2 : ℝ) * I) * exp ((Real.pi / 2 : ℝ) * I) := by
        rw [← Complex.exp_add]
        simp only [angleN]
        push_cast
        ring_nf
      rw [this, hI, mul_mul_mul_comm, h, I_mul_I, norm_neg]
      ring
  have hnorm : ∀ c : ℂ, ‖(c : ℍ[ℝ])‖ = ‖c‖ := fun c => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, ← Quaternion.normSq_eq_norm_mul_self,
      ← Complex.normSq_eq_norm_sq, Quaternion.normSq_def', Complex.normSq_apply]
    simp
    ring
  let lift : A.Index × Set (Coord 3) → A.Index × Set (Coord 3) → Coord 3 → Coord 3 → ℍ[ℝ] :=
    fun p q x y => ((exp ((a q.2 y - a p.2 x : ℝ) * I) : ℂ) : ℍ[ℝ])
  let L : SpinLift P (univ \ (S ∪ ∅)) :=
    { pieces := pieces
      isOpen_piece := fun p hp => ⟨(hsub p hp).2.2.1, fun x hx => by
        have h := (hsub p hp).2.1 hx
        rw [(hsub p hp).1]
        exact ⟨h, mem_univ _, fun hS => hS.elim (fun hS => (A.chart_mem_iff i x h.1).1 hS h.2)
          (Set.notMem_empty _)⟩⟩
      exists_piece := fun m hm => by
        obtain ⟨j, x, hx, rfl⟩ := A.exists_chart m
        obtain rfl := hone j
        have hx' : A.IsRegularPoint j x :=
          ⟨hx, by_contra fun hf => hm.2 (Or.inl ((A.chart_mem_iff j x hx).2 hf))⟩
        by_cases hs : z x ∈ slitPlane
        · exact ⟨(j, sheetP), Or.inl rfl, x, ⟨hx', hs⟩, rfl⟩
        · refine ⟨(j, sheetN), Or.inr rfl, x, ⟨hx', ?_⟩, rfl⟩
          simp only [slitPlane, mem_ofPred_eq, not_or, not_lt, not_not, hzre, hzim] at hs
          refine Or.inl ?_
          have := hoff x hx'
          simp only [Complex.neg_re, hzre]
          rcases lt_or_eq_of_le hs.1 with h | h
          · linarith
          · exact absurd ⟨h, hs.2⟩ this
      lift := lift
      liftsRotation := fun p hp q hq x hx y hy hxy => by
        have rx := (hsub p hp).2.1 hx
        have ry := (hsub q hq).2.1 hy
        rw [(hsub p hp).1, (hsub q hq).1] at hxy ⊢
        have key : exp ((a q.2 y - a p.2 x : ℝ) * I) * exp ((a q.2 y - a p.2 x : ℝ) * I) *
            (z x / ‖z x‖) = z y / ‖z y‖ := by
          rw [← hsq p hp x hx, ← hsq q hq y hy, ← Complex.exp_add, ← Complex.exp_add,
            ← Complex.exp_add, ← Complex.exp_add]
          congr 1
          push_cast
          ring
        have hne : z x ≠ 0 := fun e => hoff x rx
          ⟨by rw [← hzre x, e, Complex.zero_re], by rw [← hzim x, e, Complex.zero_im]⟩
        have hne' : z x / (‖z x‖ : ℂ) ≠ 0 :=
          div_ne_zero hne (by exact_mod_cast norm_ne_zero_iff.2 hne)
        refine lifts_coeComplex ?_
        rcases eq_or_ne y x with rfl | hyx
        · exact Or.inl ⟨mul_right_cancel₀ hne' (by rw [key, one_mul]),
            P.transition_self i y ry⟩
        · obtain ⟨e1, e2⟩ := hfib x y rx ry hxy hyx
          have hz : z y = -z x := by simp [z, e1, e2]; ring
          exact Or.inr ⟨mul_right_cancel₀ hne' (by rw [key, hz, norm_neg, neg_div, neg_one_mul]),
            hturn x y rx ry hxy hyx⟩
      lift_comp := fun p _ q _ o _ x _ y _ w _ _ _ => by
        simp only [lift]
        rw [← Quaternion.coeComplex_mul, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      continuousOn_lift := fun p hp q hq U ψ hl => by
        have h₁ : ContinuousOn (fun r => a q.2 (ψ r)) {r ∈ U ∩ p.2 | ψ r ∈ q.2} :=
          (hsub q hq).2.2.2.comp (hl.2.2.2.1.continuousOn.mono fun r hr => hr.1.1) fun r hr => hr.2
        have h₂ : ContinuousOn (fun r => a p.2 r) {r ∈ U ∩ p.2 | ψ r ∈ q.2} :=
          (hsub p hp).2.2.2.mono fun r hr => hr.1.2
        exact Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional.comp_continuousOn
          ((Complex.continuous_ofReal.comp_continuousOn (h₁.sub h₂)).mul continuousOn_const).cexp }
  exact ⟨L, rfl, fun m hm => hm.1.1.elim⟩

/-- Every connection of such a bundle is the connection of a marked connection whose marked region
contains the singular set. -/
theorem exists_markedConnection_fold {P : BifoldBundle A} {B : FrameOneForm A}
    (hB : P.IsConnection B) (i : A.Index) (hone : ∀ j, j = i)
    (hoff : ∀ x, A.IsRegularPoint i x → ¬ (x 1 = 0 ∧ x 2 = 0))
    (hfib : ∀ x y, A.IsRegularPoint i x → A.IsRegularPoint i y → A.chart i x = A.chart i y →
      y ≠ x → y 1 = -x 1 ∧ y 2 = -x 2)
    (hturn : ∀ x y, A.IsRegularPoint i x → A.IsRegularPoint i y → A.chart i x = A.chart i y →
      y ≠ x → LiftsRotation unitI (P.transition i i x y)) :
    ∃ c : MarkedConnection A univ ∅, c.bundle = P ∧ c.form = B := by
  obtain ⟨L, hL⟩ := exists_spinLift_fold P i hone hoff hfib hturn
  exact ⟨⟨P, B, hB, L, hL⟩, rfl, rfl⟩

end GaugeAnalysis.WebsExamples
