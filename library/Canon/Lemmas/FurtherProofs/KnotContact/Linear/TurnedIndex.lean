/-
The ends and the index of discs turned about.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugeChange
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.TurnedDiscs

/-!
# The index of discs turned about

When the half plane is turned about such that the first puncture of a disc goes to infinity, the
frames at the ends stay invariant, and the index of the linearised equation does not change.

## Main results

* `KnotContact.FramedTarget.HasInvariantEnds.turn`: the frames at the ends.
* `KnotContact.IsDisc.hasIndex_turn`: the index.
-/

open Set
open scoped ContDiff
open Complex (I)

noncomputable section

namespace KnotContact

/-- Cylinders turned about. -/
theorem IsCylinderMap.flip {U : ℂ → Phase} {κ : ℝ} (hU : IsCylinderMap U κ) :
    IsCylinderMap (fun w => U (Real.pi * I - w)) (-κ) := by
  refine ⟨hU.1.comp (contDiff_const.sub contDiff_id), fun w => hU.2.1 _, fun w t => ?_⟩
  have h := hU.2.2 (Real.pi * I - w) (-t)
  simpa [sub_sub, ← sub_eq_add_neg] using h

/-- What holds far out at an end holds there in other coordinates. -/
theorem IsEndMap.exists_forall {k l : ℕ} {x : Fin k → ℝ} {y : Fin l → ℝ} {h : ℂ → ℂ}
    {e : Option (Fin k)} {b : Bool} {e' : Option (Fin l)} (H : IsEndMap x y h e b e') {p : ℂ → Prop}
    {R : ℝ} (hp : ∀ w ∈ endStrip, R ≤ endSign e' * w.re → p (endPoint y e' w)) :
    ∃ R', ∀ w ∈ endStrip, R' ≤ endSign e * w.re → p (h (endPoint x e w)) := by
  obtain ⟨hs, φ, hφ, R₁, hR₁⟩ := H
  obtain ⟨B, R₂, hB⟩ := hφ.exists_bound (endSign_eq e)
  refine ⟨max (max R₁ R₂ + 1) (R + B), fun w hw hwR => ?_⟩
  have h1 : max R₁ R₂ < endSign e * w.re := (lt_add_one _).trans_le ((le_max_left _ _).trans hwR)
  obtain ⟨h2, h3⟩ := hB w ⟨hw, (le_max_right _ _).trans_lt h1⟩
  rw [hR₁ w ⟨hw, (le_max_left _ _).trans_lt h1⟩]
  refine hp _ h2 ?_
  rw [← hs]
  linarith [(abs_le.1 h3).1, (le_max_right _ _).trans hwR]

open LinkCoordinates (turnedPoint sub_inv_ne)

variable {k : ℕ} {x : Fin (k + 1) → ℝ} {T : FramedTarget} {u top : ℂ → Phase} {L : Set Phase}
  {ends : Fin (k + 1) → ℂ → Phase} {r r' : Vec} {κ : Option (Fin (k + 1)) → ℝ}

/-- **Invariant frames at the ends** of a disc turned about. -/
theorem FramedTarget.HasInvariantEnds.turn (h : T.HasInvariantEnds x u top ends r κ)
    (hu : IsDisc L T.acs x u top ends) {F : Phase → Vec →L[ℝ] Phase} {R : ℝ}
    (hF : IsInvariantFrame F) (hFR : ∀ w ∈ endStrip, R ≤ -1 * w.re →
      T.frame (u (x 0 + Complex.exp w)) = F (u (x 0 + Complex.exp w)))
    (hr : ∀ θ ∈ Icc 0 Real.pi, (F (ends 0 (θ * I))).inverse (0, (ends 0 (θ * I)).2) = r') :
    T.HasInvariantEnds (turnedPoint x) (fun z => u (x 0 - z⁻¹)) (fun w => ends 0 (Real.pi * I - w))
      (Fin.snoc (α := fun _ => ℂ → Phase) (fun i => ends i.succ) fun w => top (Real.pi * I - w)) r'
      fun e => e.elim (-κ (some 0))
        (Fin.snoc (α := fun _ => ℝ) (fun i => κ (some i.succ)) (-κ none)) := by
  have hx : ∀ i : Fin k, x i.succ ≠ x 0 := fun i => (hu.strictMono i.succ_pos).ne'
  have hs {s : ℝ} (hs : ∀ i, s ≠ turnedPoint x i) : (s : ℂ) ∈ puncturedHalf (turnedPoint x) :=
    ⟨by simp, fun i h => hs i (Complex.ofReal_injective h)⟩
  have H := isHalfPlaneMap_turn x
  have hs' {s : ℝ} (h : ∀ i, s ≠ turnedPoint x i) (i) : ((x 0 : ℂ) - (s : ℂ)⁻¹).re ≠ x i :=
    fun hi => H.ne _ (hs h) i (by rw [← H.ofReal_re s, hi])
  refine ⟨?_, fun i => ?_, (h.isCylinderMap 0).flip, fun i => ?_, ?_, fun s h0 => ?_,
    fun s h0 => ?_⟩
  · rintro (_ | i)
    · exact neg_ne_zero.2 (h.ne_zero _)
    · induction i using Fin.lastCases with
      | last => simpa using h.ne_zero none
      | cast i => simpa using h.ne_zero (some i.succ)
  · induction i using Fin.lastCases with
    | last => simpa using h.isCylinderMap_top.flip
    | cast i => simpa using h.isCylinderMap i.succ
  · induction i using Fin.lastCases with
    | last =>
      obtain ⟨F', R', hF', hFR', -⟩ := h.exists_frame_top
      obtain ⟨R'', h1⟩ := (isEndMap_turn_last (x := x)).exists_forall (R := R')
        (p := fun z => T.frame (u z) = F' (u z)) (by simpa [endSign, endPoint_none] using hFR')
      exact ⟨F', R'', hF', h1⟩
    | cast i =>
      obtain ⟨F', R', hF', hFR'⟩ := h.exists_frame i.succ
      obtain ⟨R'', h1⟩ := (isEndMap_turn_castSucc hx i).exists_forall (R := R')
        (p := fun z => T.frame (u z) = F' (u z)) hFR'
      exact ⟨F', R'', hF', h1⟩
  · obtain ⟨R'', h1⟩ := (isEndMap_turn_none (x := x)).exists_forall (R := R)
      (p := fun z => T.frame (u z) = F (u z)) hFR
    refine ⟨F, R'', hF, by simpa [endSign, endPoint_none] using h1, fun θ hθ => ?_⟩
    have h2 := hr (Real.pi - θ) ⟨sub_nonneg.2 hθ.2, sub_le_self _ hθ.1⟩
    rwa [Complex.ofReal_sub, sub_mul] at h2
  · have h1 := h.deriv_mem _ (hs' h0)
    rw [H.ofReal_re s] at h1
    have h2 : deriv (fun z : ℂ => (x 0 : ℂ) - z⁻¹) s * 1 = (s ^ 2)⁻¹ • (1 : ℂ) := by
      rw [deriv_turn, Complex.real_smul]
      push_cast
      rfl
    rw [H.fderivWithin_comp hu.contDiffOn (hs h0), ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', h2, map_smul]
    exact (T.boundary _).range.smul_mem _ h1
  · have h1 := h.radial_mem _ (hs' h0)
    rwa [H.ofReal_re s] at h1

/-- **The index** does not change when a disc is turned about. -/
theorem IsDisc.hasIndex_turn (hu : IsDisc L T.acs x u top ends) (hT : T.IsComplex) {m : ℤ}
    (h : (T.problem x u r).HasIndex m)
    (hr : (T.problem (turnedPoint x) (fun z => u (x 0 - z⁻¹)) r').HasRadial)
    (hi : ∀ j, (T.problem (turnedPoint x) (fun z => u (x 0 - z⁻¹)) r').image j ∈
      discTargets (turnedPoint x)) :
    (T.problem (turnedPoint x) (fun z => u (x 0 - z⁻¹)) r').HasIndex m := by
  obtain ⟨-, -, Φ, A, n, hΦ, hA, hm⟩ := h
  have hx : ∀ i : Fin k, x i.succ ≠ x 0 := fun i => (hu.strictMono i.succ_pos).ne'
  let b (e : Option (Fin (k + 1))) : Bool :=
    e.elim true (Fin.snoc (α := fun _ => Bool) (fun _ => false) true)
  let e' (e : Option (Fin (k + 1))) : Option (Fin (k + 1)) :=
    e.elim (some 0) (Fin.snoc (α := fun _ => Option (Fin (k + 1))) (fun i => some i.succ) none)
  refine ⟨hr, hi, fun z => Φ (x 0 - z⁻¹), fun e => flipTerm (b e) (A (e' e)),
    fun e => bif b e then 4 - n (e' e) else n (e' e), hu.isGaugedBy_comp hT (isHalfPlaneMap_turn x)
      (fun _ _ => rfl) (strictMono_turnedPoint hu.strictMono).injective hΦ fun e => ?_,
    fun e => (hA _).flip _, ?_⟩
  · cases e with
    | none => exact isEndMap_turn_none
    | some i =>
      induction i using Fin.lastCases with
      | last => simpa [b, e'] using isEndMap_turn_last
      | cast i => simpa [b, e'] using isEndMap_turn_castSucc hx i
  · let n' : Option (Fin (k + 1)) → ℤ := n
    rw [← hm]
    change 4 - n' (some 0) - ∑ i : Fin (k + 1), (bif b (some i) then 4 - n' (e' (some i)) else
        n' (e' (some i))) + (((k + 1) * 2 : ℕ) : ℤ) =
      n' none - ∑ i : Fin (k + 1), n' (some i) + (((k + 1) * 2 : ℕ) : ℤ)
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun i => n' (some i))]
    simp [b, e']
    ring

end KnotContact

end
