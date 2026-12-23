/-
Spread tubes: normal coordinates with a radius, and the tubes that they span.
-/
import Canon.HigherFusion.Ribbon.OrientedTangle

/-!
# Spread tubes

A spread tube in a cell is a pair of normal coordinates on an open set together with a radius,
given by its logarithm, such that the points within the radius are closed in the box and that
there the coordinates stay submersive when they are rescaled by any power of the radius.  Rescaled
by the radius it spans a tube into the cell of one point, of constant height; a tube into the cell
of one point gives back a spread tube, with the radius one half.

Unlike a tube, a spread tube may have a larger set than the points within its radius, so it
extends from the faces of a simplex of parameters: bad points are removed from the set instead of
being controlled.

## Main definitions

* `HigherFusion.IsSpreadTube J W φ δ`: the spread tubes.
* `HigherFusion.IsSpreadTube.toTubeMap`: the tube within the radius.

## Main results

* `HigherFusion.mem_tubeSpace_pointCell`: the strand region of the cell of one point.
* `HigherFusion.isSpreadTube_of_tubeMap`: a tube, with the radius one half.
-/

open scoped ContDiff Matrix
open Set Filter Topology HigherBord

noncomputable section

namespace HigherFusion

/-- The strand region of the cell of one point is the square times the interval. -/
theorem mem_tubeSpace_pointCell {y : SpacePoint pointCell.dim} :
    y ∈ pointCell.tubeSpace ↔
      |y.1 0| < 1 ∧ |y.1 1| < 1 ∧ -3 < y.1 2 ∧ y.1 2 < -1 := by
  have hI : ∀ (i : Fin 3) (j : Fin (pointCell.len i + 1)),
      (pointCell.I i).a j y.2 = 4 * ((j : ℕ) : ℝ) - 3 ∧
        (pointCell.I i).b j y.2 = 4 * ((j : ℕ) : ℝ) - 1 := fun _ _ => ⟨rfl, rfl⟩
  have hbox : y ∈ boxFamily pointCell.I ↔
      (-3 < y.1 0 ∧ y.1 0 < 3) ∧ (-3 < y.1 1 ∧ y.1 1 < 3) ∧ -3 < y.1 2 ∧ y.1 2 < -1 := by
    simp only [boxFamily, Set.mem_ofPred_eq, (hI _ _).1, (hI _ _).2, Fin.forall_fin_succ,
      IsEmpty.forall_iff, and_true, Fin.val_zero, Fin.val_last]
    have h0 : pointCell.len 0 = 1 := rfl
    have h1 : pointCell.len (Fin.succ 0) = 1 := rfl
    have h2 : pointCell.len (Fin.succ (Fin.succ 0)) = 0 := rfl
    rw [h0, h1, h2]
    norm_num
  have hslab : ∀ i : Fin 3, i ≠ 2 → (pointCell.InSlab i y ↔
      (-3 ≤ y.1 i ∧ y.1 i ≤ -1) ∨ (1 ≤ y.1 i ∧ y.1 i ≤ 3)) := by
    intro i hi
    have hlen : pointCell.len i = 1 := by
      fin_cases i <;> first | rfl | exact absurd rfl hi
    constructor
    · rintro ⟨j, hj⟩
      rw [(hI _ j).1, (hI _ j).2] at hj
      have : (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by
        have := j.2
        omega
      rcases this with h | h <;> rw [h] at hj <;> norm_num at hj
      · exact Or.inl hj
      · exact Or.inr hj
    · rintro (h | h)
      · exact ⟨0, by rw [(hI _ _).1, (hI _ _).2]; simpa using h⟩
      · refine ⟨Fin.last _, ?_⟩
        rw [(hI _ _).1, (hI _ _).2, Fin.val_last, hlen]
        norm_num
        exact h
  rw [Cell.tubeSpace, Set.mem_ofPred_eq, hbox, hslab 0 (by decide), hslab 1 (by decide)]
  simp only [abs_lt, not_or, not_and, not_le]
  constructor
  · rintro ⟨⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, h2⟩, ⟨a, b⟩, c, d⟩
    exact ⟨⟨a h0.le, lt_of_not_ge fun h => absurd (b h) (not_lt.2 h0'.le)⟩,
      ⟨c h1.le, lt_of_not_ge fun h => absurd (d h) (not_lt.2 h1'.le)⟩, h2⟩
  · rintro ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, h2⟩
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h2⟩,
      ⟨fun _ => h0, fun h => absurd h (not_le.2 h0')⟩, fun _ => h1,
      fun h => absurd h (not_le.2 h1')⟩

/-- The derivative of the slice of a map at a point. -/
def sliceDeriv {l : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : SpacePoint l → F) (x : SpacePoint l) : (Fin 3 → ℝ) →L[ℝ] F :=
  fderiv ℝ (fun y => φ (y, x.2)) x.1

/-- A point of space over the simplex of parameters is in the preimage of each set containing
it under the retraction of the ambient space. -/
theorem coord_mem_preimage {l : ℕ} {O : Set (SpacePoint l)} {x : SpacePoint l} (hx : x ∈ O) :
    (x.1, x.2.1) ∈ spaceRetract ⁻¹' O := by
  simpa [spaceRetract, retractToSimplex_val] using hx

/-- A map that is smooth on an open set is continuous there. -/
theorem continuousOn_of_contDiffOn {l : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set (SpacePoint l)} {φ : SpacePoint l → F}
    (hφ : ContDiffOn ℝ ∞ (fun v => φ (spaceRetract v)) (spaceRetract ⁻¹' O)) :
    ContinuousOn φ O := by
  refine (hφ.continuousOn.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp' continuous_snd)).continuousOn (s := O)
      fun x hx => coord_mem_preimage hx).congr fun x _ => ?_
  simp [spaceRetract, retractToSimplex_val]

/-- The slices of a map that is smooth on an open set have there as derivatives the restrictions
of the derivative in the ambient space. -/
theorem hasFDerivAt_slice_of_contDiffOn {l : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {O : Set (SpacePoint l)} {φ : SpacePoint l → F} (hO : IsOpen O)
    (hφ : ContDiffOn ℝ ∞ (fun v => φ (spaceRetract v)) (spaceRetract ⁻¹' O))
    {x : SpacePoint l} (hx : x ∈ O) :
    HasFDerivAt (fun y => φ (y, x.2)) ((fderiv ℝ (fun v => φ (spaceRetract v)) (x.1, x.2.1)).comp
      (ContinuousLinearMap.inl ℝ (Fin 3 → ℝ) (Fin (l + 1) → ℝ))) x.1 := by
  have h' := (((hφ.contDiffAt ((hO.preimage (continuous_spaceRetract _)).mem_nhds
    (coord_mem_preimage hx))).differentiableAt (by simp)).hasFDerivAt).comp x.1
      ((hasFDerivAt_id (𝕜 := ℝ) x.1).prodMk (hasFDerivAt_const x.2.1 x.1))
  simpa [Function.comp_def, spaceRetract, retractToSimplex_val, ContinuousLinearMap.inl] using h'

/-- The conditions on a spread tube in the cell `J`: the set `W` is open in the strand region, the
normal coordinates `φ` vanish off it and are smooth on it, the logarithm `δ` of the radius is
smooth on the box, the derivative of `φ` in the slices is onto, also from the horizontal vectors
over the intervals of the last direction, the points of `W` within the radius are closed in the
box, and at these points the derivative of `φ` less any part in `[0, 1]` of `δ` times `φ` is onto,
also from the
horizontal vectors over the intervals of the last direction. -/
structure IsSpreadTube (J : Cell) (W : Set (SpacePoint J.dim))
    (φ : SpacePoint J.dim → Fin 2 → ℝ) (δ : SpacePoint J.dim → ℝ) : Prop where
  isOpen : IsOpen W
  subset : W ⊆ J.tubeSpace
  eq_zero : ∀ x ∉ W, φ x = 0
  smooth : ContDiffOn ℝ ∞ (fun v => φ (spaceRetract v)) (spaceRetract ⁻¹' W)
  smooth_log : ContDiffOn ℝ ∞ (fun v => δ (spaceRetract v)) (spaceRetract ⁻¹' boxFamily J.I)
  submersion : ∀ x ∈ W, ∀ w : Fin 2 → ℝ,
    ∃ v, sliceDeriv φ x v = w ∧ (J.InSlab 2 x → v 2 = 0)
  closed : ∀ x ∈ boxFamily J.I, x ∈ closure {y ∈ W | ‖φ y‖ ≤ Real.exp (δ y)} →
    x ∈ W ∧ ‖φ x‖ ≤ Real.exp (δ x)
  onto : ∀ x ∈ W, ‖φ x‖ ≤ Real.exp (δ x) → ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : Fin 2 → ℝ,
    ∃ v, sliceDeriv φ x v - (t * sliceDeriv δ x v) • φ x = w
  onto_horizontal : ∀ x ∈ W, ‖φ x‖ ≤ Real.exp (δ x) → J.InSlab 2 x → ∀ t ∈ Icc (0 : ℝ) 1,
    ∀ w : Fin 2 → ℝ, ∃ v, v 2 = 0 ∧ sliceDeriv φ x v - (t * sliceDeriv δ x v) • φ x = w

namespace IsSpreadTube

variable {J : Cell} {W : Set (SpacePoint J.dim)} {φ : SpacePoint J.dim → Fin 2 → ℝ}
  {δ : SpacePoint J.dim → ℝ} (h : IsSpreadTube J W φ δ)
include h

/-- The normal coordinates are continuous on the set. -/
theorem continuousOn : ContinuousOn φ W :=
  continuousOn_of_contDiffOn h.smooth

/-- The logarithm of the radius is continuous on the box. -/
theorem continuousOn_log : ContinuousOn δ (boxFamily J.I) :=
  continuousOn_of_contDiffOn h.smooth_log

/-- The slices of the normal coordinates have derivatives on the set. -/
theorem hasFDerivAt_slice {x : SpacePoint J.dim} (hx : x ∈ W) :
    HasFDerivAt (fun y => φ (y, x.2)) (sliceDeriv φ x) x.1 :=
  (hasFDerivAt_slice_of_contDiffOn h.isOpen h.smooth hx).differentiableAt.hasFDerivAt

/-- The slices of the logarithm of the radius have derivatives. -/
theorem hasFDerivAt_log {x : SpacePoint J.dim} (hx : x ∈ boxFamily J.I) :
    HasFDerivAt (fun y => δ (y, x.2)) (sliceDeriv δ x) x.1 :=
  (hasFDerivAt_slice_of_contDiffOn J.isOpen_box h.smooth_log hx).differentiableAt.hasFDerivAt

/-- The points within the radius over a compact part of the box form a compact set. -/
theorem isCompact_inter {L : Set (SpacePoint J.dim)} (hL : L ⊆ boxFamily J.I) (hLc : IsCompact L) :
    IsCompact ({y ∈ W | ‖φ y‖ ≤ Real.exp (δ y)} ∩ L) := by
  refine hLc.of_isClosed_subset ?_ inter_subset_right
  refine isClosed_of_closure_subset fun x hx => ?_
  have hxL : x ∈ L := closure_minimal inter_subset_right hLc.isClosed hx
  exact ⟨h.closed x (hL hxL) (closure_mono inter_subset_left hx), hxL⟩

/-- The points strictly within the radius form an open set. -/
theorem isOpen_inside : IsOpen {x ∈ W | ‖φ x‖ < Real.exp (δ x)} := by
  have hc : ContinuousOn (fun x => ‖φ x‖ - Real.exp (δ x)) W :=
    h.continuousOn.norm.sub (Real.continuous_exp.comp_continuousOn
      (h.continuousOn_log.mono fun x hx => (h.subset hx).1))
  convert hc.isOpen_inter_preimage h.isOpen (isOpen_Iio (a := (0 : ℝ))) using 1
  ext x
  simp

end IsSpreadTube

/-- The map of the rescaled coordinates at constant height. -/
def rescaledMap {l : ℕ} (φ : SpacePoint l → Fin 2 → ℝ) (δ : SpacePoint l → ℝ)
    (x : SpacePoint l) : Fin 3 → ℝ :=
  ![Real.exp (-δ x) * φ x 0, Real.exp (-δ x) * φ x 1, -2]

namespace IsSpreadTube

variable {J : Cell} {W : Set (SpacePoint J.dim)} {φ : SpacePoint J.dim → Fin 2 → ℝ}
  {δ : SpacePoint J.dim → ℝ} (h : IsSpreadTube J W φ δ)
include h

/-- The derivative of the map of the rescaled coordinates. -/
theorem spaceJacobian_rescaledMap {x : SpacePoint J.dim} (hx : x ∈ W)
    (hlt : ‖φ x‖ < Real.exp (δ x)) (v : Fin 3 → ℝ) :
    spaceJacobian ({y ∈ W | ‖φ y‖ < Real.exp (δ y)}.indicator (rescaledMap φ δ)) x *ᵥ v =
      ![Real.exp (-δ x) * ((sliceDeriv φ x v - sliceDeriv δ x v • φ x) 0),
        Real.exp (-δ x) * ((sliceDeriv φ x v - sliceDeriv δ x v • φ x) 1), 0] := by
  have he : (fun y => {y ∈ W | ‖φ y‖ < Real.exp (δ y)}.indicator (rescaledMap φ δ) (y, x.2))
      =ᶠ[𝓝 x.1] fun y => rescaledMap φ δ (y, x.2) :=
    Filter.eventually_of_mem ((h.isOpen_inside.preimage
      (continuous_id.prodMk continuous_const)).mem_nhds (show (x.1, x.2) ∈
        {y ∈ W | ‖φ y‖ < Real.exp (δ y)} from ⟨hx, hlt⟩))
      fun y hy => indicator_of_mem (s := {y ∈ W | ‖φ y‖ < Real.exp (δ y)}) hy _
  have hd : ∀ i : Fin 2, HasFDerivAt (fun y => Real.exp (-δ (y, x.2)) * φ (y, x.2) i)
      (Real.exp (-δ x) • (ContinuousLinearMap.proj i).comp (sliceDeriv φ x) +
        φ x i • (Real.exp (-δ x) • -sliceDeriv δ x)) x.1 := fun i =>
    (h.hasFDerivAt_log (h.subset hx).1).neg.exp.mul (hasFDerivAt_pi'.1 (h.hasFDerivAt_slice hx) i)
  let D : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ := ContinuousLinearMap.pi
    ![Real.exp (-δ x) • (ContinuousLinearMap.proj (0 : Fin 2)).comp (sliceDeriv φ x) +
        φ x 0 • (Real.exp (-δ x) • -sliceDeriv δ x),
      Real.exp (-δ x) • (ContinuousLinearMap.proj (1 : Fin 2)).comp (sliceDeriv φ x) +
        φ x 1 • (Real.exp (-δ x) • -sliceDeriv δ x), 0]
  have hD : HasFDerivAt (fun y => rescaledMap φ δ (y, x.2)) D x.1 := by
    refine hasFDerivAt_pi'.2 fun i => ?_
    fin_cases i
    · exact hd 0
    · exact hd 1
    · exact hasFDerivAt_const (-2 : ℝ) x.1
  rw [spaceJacobian, (hD.congr_of_eventuallyEq he).fderiv, LinearMap.toMatrix'_mulVec]
  funext i
  fin_cases i <;> simp [D] <;> ring

/-- **The tube within the radius**, of constant height, into the cell of one point. -/
def toTubeMap : TubeMap J pointCell :=
  ⟨(OrderHom.const _ 0, {x ∈ W | ‖φ x‖ < Real.exp (δ x)},
      {x ∈ W | ‖φ x‖ < Real.exp (δ x)}.indicator (rescaledMap φ δ)), by
    have hmem : ∀ x ∈ W, ‖φ x‖ ≤ Real.exp (δ x) →
        ∀ i : Fin 2, |Real.exp (-δ x) * φ x i| ≤ 1 := fun x _ hle i => by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _),
        mul_one]
      exact ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (φ x) i)).trans hle
    have hlt : ∀ x, ‖φ x‖ < Real.exp (δ x) ↔ ∀ i : Fin 2, |Real.exp (-δ x) * φ x i| < 1 :=
      fun x => by
        rw [pi_norm_lt_iff (Real.exp_pos _)]
        refine forall_congr' fun i => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg,
          inv_mul_lt_iff₀ (Real.exp_pos _), mul_one]
    have hslab : ∀ x : SpacePoint J.dim, x ∈ W → ‖φ x‖ < Real.exp (δ x) →
        pointCell.InSlab 2 ({x ∈ W | ‖φ x‖ < Real.exp (δ x)}.indicator (rescaledMap φ δ) x,
          ExtSimplex.map (OrderHom.const _ (0 : Fin (pointCell.dim + 1))) x.2) :=
      fun x hx hx' => by
        rw [indicator_of_mem (s := {x ∈ W | ‖φ x‖ < Real.exp (δ x)}) ⟨hx, hx'⟩]
        refine ⟨0, ?_, ?_⟩
        · change 4 * ((0 : ℕ) : ℝ) - 3 ≤ (-2 : ℝ)
          norm_num
        · change (-2 : ℝ) ≤ 4 * ((0 : ℕ) : ℝ) - 1
          norm_num
    dsimp only [IsTubeMap]
    refine ⟨?isOpen, ?subset, ?eqZero, ?mapsTo, ?smooth, ?submersion, ?detNonneg, ?singular,
      ?cut, ?bounded, ?proper⟩
    case isOpen => exact h.isOpen_inside
    case subset => exact fun x hx => h.subset hx.1
    case eqZero => exact fun x hx => indicator_of_notMem hx _
    case mapsTo =>
      intro x hx
      rw [indicator_of_mem hx]
      refine mem_tubeSpace_pointCell.2 ⟨?_, ?_, ?_, ?_⟩
      · simpa [rescaledMap] using (hlt x).1 hx.2 0
      · simpa [rescaledMap] using (hlt x).1 hx.2 1
      · change (-3 : ℝ) < -2
        norm_num
      · change (-2 : ℝ) < -1
        norm_num
    case smooth =>
      have hs : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun v => φ (spaceRetract v) i)
          (spaceRetract ⁻¹' W) := fun i => contDiffOn_pi.1 h.smooth i
      have : ContDiffOn ℝ ∞ (fun v => rescaledMap φ δ (spaceRetract v))
          (spaceRetract ⁻¹' W) := by
        have hδ := h.smooth_log.mono fun v (hv : v ∈ spaceRetract ⁻¹' W) => (h.subset hv).1
        refine contDiffOn_pi.2 fun i => ?_
        fin_cases i
        · exact (hδ.neg.exp.mul (hs 0) :)
        · exact (hδ.neg.exp.mul (hs 1) :)
        · exact contDiffOn_const
      exact (this.mono fun v hv => hv.1).congr fun v hv =>
        indicator_of_mem (s := {x ∈ W | ‖φ x‖ < Real.exp (δ x)}) hv _
    case submersion =>
      intro x hx w
      obtain ⟨v, hv⟩ := h.onto x hx.1 hx.2.le 1 ⟨zero_le_one, le_rfl⟩
        ![Real.exp (δ x) * w 0, Real.exp (δ x) * w 1]
      rw [one_mul] at hv
      refine ⟨v, ?_, ?_⟩ <;>
      · rw [h.spaceJacobian_rescaledMap hx.1 hx.2, hv]
        simp [← mul_assoc, ← Real.exp_add]
    case detNonneg =>
      intro x hx
      refine ge_of_eq ?_
      refine Matrix.det_eq_zero_of_row_eq_zero (2 : Fin 3) fun j => ?_
      have := congrFun (h.spaceJacobian_rescaledMap hx.1 hx.2 (Pi.single j 1)) 2
      simpa using this
    case singular =>
      intro x hx _
      refine ⟨hslab x hx.1 hx.2, fun v => ?_⟩
      rw [h.spaceJacobian_rescaledMap hx.1 hx.2]
      rfl
    case cut =>
      intro x hx hJ
      refine ⟨hslab x hx.1 hx.2, fun v _ => by rw [h.spaceJacobian_rescaledMap hx.1 hx.2]; rfl,
        fun w => ?_⟩
      obtain ⟨v, hv2, hv⟩ := h.onto_horizontal x hx.1 hx.2.le hJ 1 ⟨zero_le_one, le_rfl⟩
        ![Real.exp (δ x) * w 0, Real.exp (δ x) * w 1]
      rw [one_mul] at hv
      refine ⟨v, hv2, ?_, ?_⟩ <;>
      · rw [h.spaceJacobian_rescaledMap hx.1 hx.2, hv]
        simp [← mul_assoc, ← Real.exp_add]
    case bounded =>
      intro L _ _
      refine ⟨(fun y : Fin 2 → ℝ => (![y 0, y 1, -2], ExtSimplex.vertex 0)) ''
        Metric.closedBall 0 1, ?_, (isCompact_closedBall _ _).image ?_, fun x hx _ => ?_⟩
      · rintro _ ⟨y, hy, rfl⟩ i
        have hy' : ∀ i : Fin 2, |y i| ≤ 1 := fun i => (Real.norm_eq_abs _).symm.trans_le
          ((norm_le_pi_norm y i).trans (mem_closedBall_zero_iff.1 hy))
        have h0 := abs_le.1 (hy' 0)
        have h1 := abs_le.1 (hy' 1)
        fin_cases i
        · change 4 * ((0 : ℕ) : ℝ) - 3 < y 0 ∧ y 0 < 4 * ((1 : ℕ) : ℝ) - 1
          norm_num
          constructor <;> linarith
        · change 4 * ((0 : ℕ) : ℝ) - 3 < y 1 ∧ y 1 < 4 * ((1 : ℕ) : ℝ) - 1
          norm_num
          constructor <;> linarith
        · change 4 * ((0 : ℕ) : ℝ) - 3 < (-2 : ℝ) ∧ (-2 : ℝ) < 4 * ((0 : ℕ) : ℝ) - 1
          norm_num
      · refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_const
        fin_cases i <;> simp <;> fun_prop
      · rw [indicator_of_mem hx]
        refine ⟨fun i => Real.exp (-δ x) * φ x i, mem_closedBall_zero_iff.2
          ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
            (Real.norm_eq_abs _).trans_le (hmem x hx.1 hx.2.le i)), Prod.ext rfl ?_⟩
        exact Subsingleton.elim (α := ExtSimplex 0) _ _
    case proper =>
      intro L hL hLc V hV hVc
      set S := {y ∈ W | ‖φ y‖ ≤ Real.exp (δ y)} ∩ L
      let g : SpacePoint J.dim → SpacePoint pointCell.dim := fun x =>
        (rescaledMap φ δ x, ExtSimplex.map (OrderHom.const _ 0) x.2)
      have hg : ContinuousOn g S := by
        refine ContinuousOn.prodMk (continuousOn_pi.2 fun i => ?_)
          ((ExtSimplex.continuous_map _).comp' continuous_snd).continuousOn
        have he : ContinuousOn (fun x => Real.exp (-δ x)) S :=
          Real.continuous_exp.comp_continuousOn
            (h.continuousOn_log.mono fun x hx => (h.subset hx.1.1).1).neg
        have hφ : ∀ i : Fin 2, ContinuousOn (fun x => φ x i) S := fun i =>
          ((continuous_apply i).comp_continuousOn h.continuousOn).mono fun x hx => hx.1.1
        fin_cases i
        · exact he.mul (hφ 0)
        · exact he.mul (hφ 1)
        · exact continuousOn_const
      have hS : IsCompact (S ∩ g ⁻¹' V) :=
        (h.isCompact_inter hL hLc).of_isClosed_subset
          (hg.preimage_isClosed_of_isClosed (h.isCompact_inter hL hLc).isClosed hVc.isClosed)
          inter_subset_left
      convert hS using 1
      ext x
      constructor
      · rintro ⟨hx, hxL, hxV⟩
        rw [indicator_of_mem hx] at hxV
        exact ⟨⟨⟨hx.1, hx.2.le⟩, hxL⟩, hxV⟩
      · rintro ⟨⟨⟨hxW, hle⟩, hxL⟩, hxV⟩
        obtain ⟨h0, h1, -, -⟩ := mem_tubeSpace_pointCell.1 (hV hxV)
        have hx : x ∈ {x ∈ W | ‖φ x‖ < Real.exp (δ x)} := ⟨hxW, (hlt x).2 fun i => by
          fin_cases i
          · simpa [g, rescaledMap] using h0
          · simpa [g, rescaledMap] using h1⟩
        refine ⟨hx, hxL, ?_⟩
        rw [indicator_of_mem hx]
        exact hxV⟩

end IsSpreadTube

/-- The two normal coordinates of a tube. -/
def normalPart {J K : Cell} (f : TubeMap J K) (x : SpacePoint J.dim) : Fin 2 → ℝ :=
  fun i => f.ψ x i.castSucc

/-- **A tube into the cell of one point is a spread tube with the radius one half.** -/
theorem isSpreadTube_of_tubeMap {J : Cell} (f : TubeMap J pointCell) :
    IsSpreadTube J f.U (normalPart f) fun _ => -Real.log 2 := by
  have hexp : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  have hsl : ∀ x ∈ f.U, ∀ v, sliceDeriv (normalPart f) x v =
      fun i => (spaceJacobian f.ψ x *ᵥ v) i.castSucc := fun x hx v => by
    have hd : HasFDerivAt (fun y => normalPart f (y, x.2))
        (ContinuousLinearMap.pi fun i : Fin 2 => (ContinuousLinearMap.proj i.castSucc).comp
          (fderiv ℝ (fun y => f.ψ (y, x.2)) x.1)) x.1 :=
      hasFDerivAt_pi.2 fun i =>
        hasFDerivAt_pi'.1 (f.differentiableAt_slice hx).hasFDerivAt i.castSucc
    rw [sliceDeriv, hd.fderiv]
    funext i
    simp [spaceJacobian]
  have hδ : ∀ (x : SpacePoint J.dim) v, sliceDeriv (fun _ => -Real.log 2) x v = 0 := fun x v => by
    simp [sliceDeriv]
  refine ⟨f.isOpen, f.subset, fun x hx => funext fun i => by simp [normalPart, f.eq_zero x hx],
    contDiffOn_pi.2 fun i => contDiffOn_pi.1 f.smooth i.castSucc, contDiffOn_const,
    fun x hx w => ?_, ?_, fun x hx _ t _ w => ?_, fun x hx _ hJ t _ w => ?_⟩
  · by_cases hJ : J.InSlab 2 x
    · obtain ⟨v, hv, h0, h1⟩ := (f.cut x hx hJ).2.2 ![w 0, w 1, 0]
      refine ⟨v, ?_, fun _ => hv⟩
      rw [hsl x hx]
      funext i
      fin_cases i
      · exact h0
      · exact h1
    · obtain ⟨v, h0, h1⟩ := f.submersion x hx ![w 0, w 1, 0]
      refine ⟨v, ?_, fun h => absurd h hJ⟩
      rw [hsl x hx]
      funext i
      fin_cases i
      · exact h0
      · exact h1
  · intro x hx hcl
    have : LocallyCompactSpace (ExtSimplex J.dim) :=
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
        continuous_const).locallyCompactSpace
    obtain ⟨L, hLc, hxL, hLJ⟩ := exists_compact_subset J.isOpen_box hx
    obtain ⟨L', hL', hLc', hf'⟩ := f.bounded L hLJ hLc
    let V : Set (SpacePoint pointCell.dim) := {y ∈ L' | |y.1 0| ≤ 1 / 2 ∧ |y.1 1| ≤ 1 / 2}
    have hVc : IsCompact V := hLc'.inter_right
      ((isClosed_le ((continuous_apply 0).comp continuous_fst).abs continuous_const).inter
        (isClosed_le ((continuous_apply 1).comp continuous_fst).abs continuous_const))
    have hV : V ⊆ pointCell.tubeSpace := fun y hy => mem_tubeSpace_pointCell.2
      ⟨hy.2.1.trans_lt (by norm_num), hy.2.2.trans_lt (by norm_num), by
        have h' : 4 * ((0 : ℕ) : ℝ) - 3 < y.1 2 := (hL' hy.1 2).1
        norm_num at h'
        linarith, by
        have h' : y.1 2 < 4 * ((0 : ℕ) : ℝ) - 1 := (hL' hy.1 2).2
        norm_num at h'
        linarith⟩
    have hP := f.proper L hLJ hLc V hV hVc
    have hsub : {y ∈ f.U | ‖normalPart f y‖ ≤ Real.exp (-Real.log 2)} ∩ interior L ⊆
        {y ∈ f.U | y ∈ L ∧ (f.ψ y, ExtSimplex.map f.param y.2) ∈ V} := fun y ⟨⟨hy, hle⟩, hyL⟩ => by
      rw [hexp] at hle
      have hle' := (pi_norm_le_iff_of_nonneg (by norm_num)).1 hle
      exact ⟨hy, interior_subset hyL, hf' y hy (interior_subset hyL),
        (Real.norm_eq_abs _).symm.trans_le (hle' 0), (Real.norm_eq_abs _).symm.trans_le (hle' 1)⟩
    obtain ⟨hxU, -, -, h0, h1⟩ := closure_minimal hsub hP.isClosed
      (mem_closure_iff.2 fun o ho hxo => by
        obtain ⟨y, ⟨hyo, hyi⟩, hy⟩ := mem_closure_iff.1 hcl _ (ho.inter isOpen_interior) ⟨hxo, hxL⟩
        exact ⟨y, hyo, hy, hyi⟩)
    refine ⟨hxU, ?_⟩
    rw [hexp, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i
    · exact (Real.norm_eq_abs _).trans_le h0
    · exact (Real.norm_eq_abs _).trans_le h1
  · obtain ⟨v, h0, h1⟩ := f.submersion x hx ![w 0, w 1, 0]
    refine ⟨v, ?_⟩
    rw [hsl x hx, hδ, mul_zero, zero_smul, sub_zero]
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · obtain ⟨v, hv, h0, h1⟩ := (f.cut x hx hJ).2.2 ![w 0, w 1, 0]
    refine ⟨v, hv, ?_⟩
    rw [hsl x hx, hδ, mul_zero, zero_smul, sub_zero]
    funext i
    fin_cases i
    · exact h0
    · exact h1

end HigherFusion
