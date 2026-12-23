/-
The finger is retracted into its strand by three isotopies.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.FingerStages
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Pieces
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Sheets

/-!
# The retraction of the finger

The three regular families are families of sheets which near both edges are the straight strand.
With a field whose angle does not depend on the time they give isotopic diagrams, so the finger
with the tube has the value of the sheet `x³ + 1` with a field of the same angle.

## Main definitions and results

* `Lasagna.TwistModel.fingerAngle`, `Lasagna.TwistModel.fingerField`: the angle and the field.
* `Lasagna.TwistModel.isIsotopicRel_bumpSheet`: one family.
* `Lasagna.TwistModel.cabledValue_fingerTube_eq_straight`: all three.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {A : Theory.{v} R N}
  {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)} {a : Strand k} {Φ : ℂ → ℂ}

/-- The angle of the strand with `p` turns inside and `q` outside. -/
def fingerAngle (Φ : ℂ → ℂ) (p q : ℤ) (y : Slice) : ℝ :=
  laneAngle 3 (laneVec Φ (-1)) + 2 * Real.pi *
    (fall (3 / 2) (1 / 4) (‖y.1‖ ^ 2) * q + (1 - fall (3 / 2) (1 / 4) (‖y.1‖ ^ 2)) * p)

theorem contDiff_fingerAngle (Φ : ℂ → ℂ) (p q : ℤ) : ContDiff ℝ ∞ (fingerAngle Φ p q) := by
  have h : ContDiff ℝ ∞ fun y : Slice => fall (3 / 2) (1 / 4) (‖y.1‖ ^ 2) :=
    contDiff_fall.comp ((contDiff_norm_sq ℝ).comp contDiff_fst)
  exact contDiff_const.add (contDiff_const.mul ((h.mul contDiff_const).add
    ((contDiff_const.sub h).mul contDiff_const)))

/-- The field with this angle, the lane vector on the edges. -/
def fingerField (Φ : ℂ → ℂ) (G : Slice → ℝ) (p q : ℤ) : Slice → ℂ × ℂ :=
  sheetField (fun _ => laneVec Φ (-1)) G (fingerAngle Φ p q)

/-- A member of a family as a sheet. -/
def bumpSheet (j : Fin 3) (s : ℝ) (y : Slice) : ℝ := fingerStage j s (bump y.1) y.2

theorem contDiff_bumpSheet (j : Fin 3) :
    ContDiff ℝ ∞ fun y : ℝ × Slice => bumpSheet j y.1 y.2 :=
  (contDiff_fingerStage j).comp (contDiff_fst.prodMk
    ((contDiff_bump.comp (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd)))

theorem bumpSheet_of_far (j : Fin 3) (s : ℝ) {y : Slice}
    (h : ‖y.1‖ ^ 2 ≤ 111 / 100 ∨ 77 / 50 ≤ ‖y.1‖ ^ 2) : bumpSheet j s y = y.2 ^ 3 + 1 := by
  rw [bumpSheet, bump_eq_zero h, fingerStage_zero]

theorem bumpSheet_eventuallyEq (j : Fin 3) (s : ℝ) {y : Slice}
    (h : ‖y.1‖ ^ 2 < 111 / 100 ∨ 77 / 50 < ‖y.1‖ ^ 2) :
    bumpSheet j s =ᶠ[𝓝 y] fun z => z.2 ^ 3 + 1 := by
  have hc : Continuous fun z : Slice => ‖z.1‖ ^ 2 := continuous_fst.norm.pow 2
  rcases h with h | h
  · filter_upwards [hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds h)] with z hz
    exact bumpSheet_of_far j s (Or.inl (le_of_lt hz))
  · filter_upwards [hc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h)] with z hz
    exact bumpSheet_of_far j s (Or.inr (le_of_lt hz))

theorem bumpSheet_eventuallyEq_edge (j : Fin 3) (s : ℝ) {y : Slice} (h : windowFun y = 0) :
    bumpSheet j s =ᶠ[𝓝 y] fun z => z.2 ^ 3 + 1 :=
  bumpSheet_eventuallyEq j s ((norm_sq_eq_of_windowFun_eq_zero h).imp
    (fun e => by rw [e]; norm_num) fun e => by rw [e]; norm_num)

theorem isSheet_bumpSheet (j : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsSheet (bumpSheet j s) := by
  have hc : ContDiff ℝ ∞ (bumpSheet j s) :=
    (contDiff_bumpSheet j).comp (f := fun y => (s, y)) (contDiff_const.prodMk contDiff_id)
  have hreg : ∀ y, bumpSheet j s y = 0 → fderiv ℝ (bumpSheet j s) y ≠ 0 := fun y h => by
    have hg : ContDiff ℝ ∞ (uncurry (fingerStage j s)) :=
      (contDiff_fingerStage j).comp (f := fun z => (s, z)) (contDiff_const.prodMk contDiff_id)
    exact fderiv_bumpSheet_ne_zero hg (fingerStage_regular j hs (bump_mem_Icc _) h)
  exact isSheet_of_ends hc (fun y _ => hreg y)
    (fun y h => (abs_le_of_fingerStage_eq_zero j hs (bump_mem_Icc _) h).trans (by norm_num))
    (fun y _ => hreg y)
    (fun y h => ⟨fun x => x ^ 3 + 1, by fun_prop,
      bumpSheet_eventuallyEq j s (Or.inl (by rw [h]; norm_num))⟩)
    fun y h => ⟨fun x => x ^ 3 + 1, by fun_prop,
      bumpSheet_eventuallyEq j s (Or.inr (by rw [h]; norm_num))⟩

/-- The field has its angle on sheets which are straight where it is the lane vector. -/
theorem hasAngle_fingerField (hΦ : IsPairChart a Φ) {G : Slice → ℝ} (hG : IsSheet G)
    (hfar : ∀ y : Slice, ‖y.1‖ ^ 2 < 111 / 100 ∨ 77 / 50 < ‖y.1‖ ^ 2 →
      G =ᶠ[𝓝 y] fun z => z.2 ^ 3 + 1) (p q : ℤ) :
    HasAngle G (fingerField Φ G p q) (fingerAngle Φ p q) := by
  refine hasAngle_sheetField hG (contDiff_fingerAngle Φ p q).continuous.continuousOn
    fun y hy hw => ?_
  have hu : ‖y.1‖ ^ 2 < 101 / 100 ∨ 224 / 100 < ‖y.1‖ ^ 2 := by
    by_contra h
    exact hw (edgeWeight_eq_zero (le_of_not_gt fun h' => h (Or.inl h'))
      (le_of_not_gt fun h' => h (Or.inr h')))
  have he := hfar y (hu.imp (fun h => by linarith) fun h => by linarith)
  have hd := fderiv_of_eventuallyEq_snd he ((hasDerivAt_pow 3 y.2).add_const 1)
  have hx : y.2 = -1 := by
    have h0 : y.2 ^ 3 + 1 = 0 := he.self_of_nhds.symm.trans hy.1
    have h' : (y.2 + 1) * (y.2 ^ 2 - y.2 + 1) = 0 := by linear_combination h0
    exact eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.1 h').resolve_right (by nlinarith [sq_nonneg (y.2 - 1 / 2)]))
  have hv : laneVec Φ (-1) ≠ 0 := fun e => by
    have h := fderiv_laneVec hΦ.det_ne (-1)
    rw [e, map_zero] at h
    exact Complex.I_ne_zero h.symm
  rw [show code G y ((0 : ℂ), laneVec Φ (-1)) =
    ⟨fderiv ℝ G y ((0 : ℂ), (laneVec Φ (-1)).re), (laneVec Φ (-1)).im⟩ from code_apply _ _ _, hd,
    hx]
  norm_num
  rcases hu with hu | hu
  · rw [fingerAngle, fall_eq_one (by norm_num) (by linarith), one_mul, sub_self, zero_mul,
      add_zero]
    exact exists_eq_smul_angleDir three_ne_zero hv q
  · rw [fingerAngle, fall_eq_zero (by norm_num) (by linarith), zero_mul, sub_zero, one_mul,
      zero_add]
    exact exists_eq_smul_angleDir three_ne_zero hv p

theorem hasAngle_fingerField_bumpSheet (hΦ : IsPairChart a Φ) (j : Fin 3) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (p q : ℤ) :
    HasAngle (bumpSheet j s) (fingerField Φ (bumpSheet j s) p q) (fingerAngle Φ p q) :=
  hasAngle_fingerField hΦ (isSheet_bumpSheet j hs) (fun _ h => bumpSheet_eventuallyEq j s h) p q

theorem contDiff_fingerField_bumpSheet (j : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (p q : ℤ) :
    ContDiff ℝ ∞ (fingerField Φ (bumpSheet j s) p q) :=
  contDiff_sheetField contDiff_const (isSheet_bumpSheet j hs).contDiff
    (contDiff_fingerAngle Φ p q)

/-- The diagram of a member of a family exists. -/
theorem exists_bumpDiagram (hΦ : IsPairChart a Φ) (j : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (p q : ℤ) : ∃ D : Diagram (fun _ : Unit => cable T k) (cable T k),
      IsPieces T (cutPieces a Φ (bumpSheet j s) (fingerField Φ (bumpSheet j s) p q)) D :=
  exists_cutDiagram hΦ (isSheet_bumpSheet j hs) (contDiff_fingerField_bumpSheet j hs p q)
    (hasAngle_fingerField_bumpSheet hΦ j hs p q).isTransverse
    (fun _ h => bumpSheet_eventuallyEq_edge j s h) fun _ h _ => sheetField_edge h

/-- **One family.** -/
theorem isIsotopicRel_bumpSheet (hΦ : IsPairChart a Φ) (j : Fin 3) (p q : ℤ)
    {D D' : Diagram (fun _ : Unit => cable T k) (cable T k)}
    (hD : IsPieces T (cutPieces a Φ (bumpSheet j 0) (fingerField Φ (bumpSheet j 0) p q)) D)
    (hD' : IsPieces T (cutPieces a Φ (bumpSheet j 1) (fingerField Φ (bumpSheet j 1) p q)) D') :
    D.IsIsotopicRel D' := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine isIsotopicRel_of_levelFamily (G := fun y => bumpSheet j y.1 y.2)
    (none : Option {c : Strand k // c ≠ a})
    (P := cutPieces a Φ (bumpSheet j 0) (fingerField Φ (bumpSheet j 0) p q))
    (P' := cutPieces a Φ (bumpSheet j 1) (fingerField Φ (bumpSheet j 1) p q))
    (isValid_sheetPieces hΦ (isSheet_bumpSheet j h0) (contDiff_fingerField_bumpSheet j h0 p q)
      (hasAngle_fingerField_bumpSheet hΦ j h0 p q).isTransverse)
    ⟨rfl, rfl, rfl⟩ (fun c hc => ?_) (disjoint_cutPieces hΦ) (fun c hc => ?_) hD hD'
    (contDiff_bumpSheet j) rfl rfl (K := closedBall 0 (3 / 2) ×ˢ Icc (-1) 1)
    ((isCompact_closedBall _ _).prod isCompact_Icc) (fun s hs y hy => ?_)
    (fun s hs y hy => (isSheet_bumpSheet j hs).regular y hy.1) (fun s hs y hy => ?_)
    (N := fun s => fingerField Φ (bumpSheet j s) p q)
    (continuous_sheetField_family (contDiff_bumpSheet j) continuous_const
      (contDiff_fingerAngle Φ p q).continuous).continuousOn
    (fun s hs => (hasAngle_fingerField_bumpSheet hΦ j hs p q).isTransverse)
    (fun _ _ => rfl) (fun _ _ => rfl)
    fun s _ y _ h => ?_
  · cases c with
    | none => exact absurd rfl hc
    | some c => rfl
  · cases c with
    | none => exact absurd rfl hc
    | some c => exact disjoint_strandPiece hΦ c.2 _
  · exact ⟨mem_closedBall_zero_iff.2 (windowFun_nonneg_iff.1 hy.2).2,
      abs_le.1 (abs_le_of_fingerStage_eq_zero j hs (bump_mem_Icc _) hy.1)⟩
  · rcases hy.2.lt_or_eq with h | h
    · exact Or.inl h
    refine Or.inr ?_
    have hu : ‖y.1‖ ^ 2 < 111 / 100 ∨ 77 / 50 < ‖y.1‖ ^ 2 :=
      (norm_sq_eq_of_windowFun_eq_zero h.symm).imp (fun e => by rw [e]; norm_num)
        fun e => by rw [e]; norm_num
    have hc : Continuous fun z : ℝ × Slice => ‖z.2.1‖ ^ 2 :=
      (continuous_fst.comp continuous_snd).norm.pow 2
    have hz : ∀ᶠ z : ℝ × Slice in 𝓝 (s, y), ∀ u, bumpSheet j u z.2 = z.2.2 ^ 3 + 1 := by
      rcases hu with hu | hu
      · filter_upwards [hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds hu)] with z hz u
        exact bumpSheet_of_far j u (Or.inl (le_of_lt hz))
      · filter_upwards [hc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hu)] with z hz u
        exact bumpSheet_of_far j u (Or.inr (le_of_lt hz))
    filter_upwards [hz] with z hz
    have hd : HasDerivAt (fun u => bumpSheet j u z.2)
        (fderiv ℝ (fun y : ℝ × Slice => bumpSheet j y.1 y.2) z (1, 0)) z.1 :=
      (((contDiff_bumpSheet j).differentiable (by simp) z).hasFDerivAt).comp_hasDerivAt_of_eq z.1
        ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)) rfl
    rw [show (fun u => bumpSheet j u z.2) = fun _ => z.2.2 ^ 3 + 1 from funext hz] at hd
    exact hd.unique (hasDerivAt_const _ _)
  · simp only [fingerField, sheetField_edge h]

/-- **The retraction.** -/
theorem cabledValue_fingerTube_eq_straight (hΦ : IsPairChart a Φ) (p q : ℤ)
    {D E : Diagram (fun _ : Unit => cable T k) (cable T k)}
    (hD : IsPieces T (cutPieces a Φ fingerTube (fingerField Φ fingerTube p q)) D)
    (hE : IsPieces T (cutPieces a Φ (fun y => y.2 ^ 3 + 1)
      (fingerField Φ (fun y => y.2 ^ 3 + 1) p q)) E) (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    cabledValue A D (fun _ => d) (fun _ => v) = cabledValue A E (fun _ => d) (fun _ => v) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have e0 : fingerTube = bumpSheet 0 0 := fingerTube_eq
  have e01 : bumpSheet 0 1 = bumpSheet 1 0 := funext fun y => (fingerStage_join _ _).1
  have e12 : bumpSheet 1 1 = bumpSheet 2 0 := funext fun y => (fingerStage_join _ _).2.1
  have e2 : bumpSheet 2 1 = fun y => y.2 ^ 3 + 1 := funext fun y => (fingerStage_join _ _).2.2
  rw [e0] at hD
  rw [← e2] at hE
  obtain ⟨D₁, hD₁⟩ := exists_bumpDiagram (T := T) hΦ 1 h0 p q
  obtain ⟨D₂, hD₂⟩ := exists_bumpDiagram (T := T) hΦ 2 h0 p q
  have hD₁' := hD₁
  have hD₂' := hD₂
  rw [← e01] at hD₁'
  rw [← e12] at hD₂'
  have key := fun {X Y : Diagram (fun _ : Unit => cable T k) (cable T k)} (h : X.IsIsotopicRel Y) =>
    (cabledValue_eq_of_isIsotopicRel (A := A) h (fun _ => d) fun _ => v).symm
  exact ((key (isIsotopicRel_bumpSheet hΦ 0 p q hD hD₁')).trans
    (key (isIsotopicRel_bumpSheet hΦ 1 p q hD₁ hD₂'))).trans
      (key (isIsotopicRel_bumpSheet hΦ 2 p q hD₂ hE))

end Lasagna.TwistModel

end
