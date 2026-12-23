/-
A disc turned about is a disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.HalfPlaneMap
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Invariant

/-!
# Discs turned about

The half plane is turned about by `z ↦ x 0 - z⁻¹`, which carries infinity to the first puncture of a
disc.  The composition is a disc: the cylinders at these two ends are turned about, the others stay.

## Main results

* `KnotContact.IsAsymptoticToCylinder.comp_endMap`: cylinders at ends in other coordinates.
* `KnotContact.IsDisc.turn`: discs turned about.
-/

open Set
open scoped ContDiff
open Complex (I)

noncomputable section

namespace KnotContact

variable {k l : ℕ} {x : Fin k → ℝ} {y : Fin l → ℝ} {h : ℂ → ℂ} {u U : ℂ → Phase} {κ σ : ℝ}

/-- **Cylinders at ends** in other coordinates. -/
theorem IsAsymptoticToCylinder.comp_endMap {e : Option (Fin k)} {b : Bool} {e' : Option (Fin l)}
    (ha : IsAsymptoticToCylinder u (e'.elim 0 y) (endSign e') U) (hU : IsCylinderMap U κ)
    (hu : ContDiffOn ℝ ∞ u (puncturedHalf y)) (hh : IsEndMap x y h e b e') :
    IsAsymptoticToCylinder (fun z => u (h z)) (e.elim 0 x) (endSign e)
      fun w => U (flipStrip b w) := by
  obtain ⟨hs, φ, hφ, R₁, hR₁⟩ := hh
  obtain ⟨R₂, hR₂⟩ := exists_mapsTo_endPoint y e'
  have hep : ContDiff ℝ ∞ (endPoint y e') := contDiff_const.add Complex.contDiff_exp
  obtain ⟨a, ha, g, hg, hgs, hv, -⟩ := ha.exists_near hU (R := R₂ + 1)
    (hu.comp hep.contDiffOn fun w hw => hR₂ ⟨hw.1, (lt_add_one R₂).trans_le hw.2⟩)
  have hσ := endSign_eq e
  have hgs' : ContDiffOn ℝ ∞ g (stripTail (endSign e') (R₂ + 1)) :=
    hgs.mono fun w hw => ⟨hw.1, le_of_lt hw.2⟩
  rw [← hs] at hg hgs'
  have hg₁ := hφ.isExpDecaying_comp hσ hg hgs'
  obtain ⟨R₃, hR₃⟩ := (hφ.isEndBounded_comp hσ
    (hg.isEndBounded (flipSign_eq b hσ) hgs')).exists_contDiffOn
  obtain ⟨γ, hγ⟩ := hφ.limit
  obtain ⟨R₄, hR₄⟩ := (hφ.isEndBounded_sub hσ).exists_contDiffOn
  set R := max R₃ R₄
  have hf₁ := hR₃.mono fun w (hw : w ∈ {w ∈ endStrip | R ≤ endSign e * w.re}) =>
    show w ∈ {w ∈ endStrip | R₃ ≤ endSign e * w.re} from ⟨hw.1, (le_max_left _ _).trans hw.2⟩
  have hf₂ := (hR₄.mono fun w (hw : w ∈ {w ∈ endStrip | R ≤ endSign e * w.re}) =>
    show w ∈ {w ∈ endStrip | R₄ ≤ endSign e * w.re} from
      ⟨hw.1, (le_max_right _ _).trans hw.2⟩).sub (contDiffOn_const (c := (γ : ℂ)))
  let θ := flipAngle b
  have hθ : ContDiff ℝ ∞ θ := contDiff_flipAngle b
  have hUθ : ContDiff ℝ ∞ fun q : ℝ × ℂ × Phase => U (θ q.1 * I) :=
    hU.1.comp ((Complex.ofRealCLM.contDiff.comp (hθ.comp contDiff_fst)).mul contDiff_const)
  have hP : ContDiff ℝ ∞ fun q : ℝ × ℂ × Phase => nearPoint U a (θ q.1 + q.2.1.im, q.2.2) :=
    (contDiff_nearPoint hU a).comp (((hθ.comp contDiff_fst).add
      (Complex.imCLM.contDiff.comp contDiff_snd.fst)).prodMk contDiff_snd.snd)
  let G : ℝ × ℂ × Phase → Phase := fun q =>
    ((nearPoint U a (θ q.1 + q.2.1.im, q.2.2)).1 - (U (θ q.1 * I)).1,
      ‖(U (θ q.1 * I)).2‖⁻¹ • (a * Real.exp (κ * γ)) •
        (Real.exp (κ * q.2.1.re) • (nearPoint U a (θ q.1 + q.2.1.im, q.2.2)).2 -
          (U (θ q.1 * I)).2))
  have hE : ContDiff ℝ ∞ fun q : ℝ × ℂ × Phase => Real.exp (κ * q.2.1.re) :=
    (contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_snd.fst)).exp
  have hG : ContDiff ℝ ∞ G := (hP.fst.sub hUθ.fst).prodMk
    (((hUθ.snd.norm ℝ fun _ => hU.2.1 _).inv fun _ => norm_ne_zero_iff.2 (hU.2.1 _)).smul
      (((hE.smul hP.snd).sub hUθ.snd).const_smul _))
  have hG0 : ∀ t, G (t, 0) = 0 := fun t => by simp [G, nearPoint_zero]
  refine ⟨a * Real.exp (κ * γ), mul_pos ha (Real.exp_pos _), ((hγ.prodMk hg₁ hf₂ hf₁).comp_sub hσ
    (hf₂.prodMk hf₁) isOpen_univ hG.contDiffOn fun _ _ => mem_univ _).congr (R := R₁)
      fun w hw hw₁ => ?_⟩
  rw [hG0, sub_zero]
  have h1 : h (e.elim 0 x + Complex.exp w) = e'.elim 0 y + Complex.exp (φ w) := hR₁ w ⟨hw, hw₁⟩
  have h2 := hv (φ w)
  have h3 := hU.eq_scaleFibre (flipStrip b w)
  set η := φ w - flipStrip b w - γ with hη
  have h4 : (φ w).re = (flipStrip b w).re + γ + η.re := by simp [hη]
  have h5 : (φ w).im = θ w.im + η.im := by simp [θ, hη, flipAngle_im]
  rw [← h1, h4, h5] at h2
  rw [← flipAngle_im] at h3
  have h6 : ‖(U (flipAngle b w.im * I)).2‖ ≠ 0 := norm_ne_zero_iff.2 (hU.2.1 _)
  change ((u (h _)).1 - (U (flipStrip b w)).1, ‖(U (flipStrip b w)).2‖⁻¹ •
    ((u (h _)).2 - (a * Real.exp (κ * γ)) • (U (flipStrip b w)).2)) = _
  rw [h2, h3]
  refine Prod.ext rfl ?_
  simp only [scaleFibre, norm_smul, Real.norm_eq_abs, Real.abs_exp, mul_add, Real.exp_add, G, θ]
  match_scalars <;> field_simp

/-- Holomorphic changes of the domain keep the equation of a holomorphic map. -/
theorem apply_mul_add {J : Phase →L[ℝ] Phase} (hJ : ∀ v, J (J v) = -v) {A : ℂ →L[ℝ] Phase}
    (hA : A 1 + J (A I) = 0) (a : ℂ) : A (a * 1) + J (A (a * I)) = 0 := by
  have h : ∀ c : ℂ, A c = c.re • A 1 + c.im • A I := fun c => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    exact Complex.ext (by simp) (by simp)
  rw [h, h (a * I), eq_neg_of_add_eq_zero_left hA]
  simp [hJ]

open LinkCoordinates (turnedPoint sub_inv_ne)

theorem strictMono_turnedPoint {x : Fin (k + 1) → ℝ} (hx : StrictMono x) :
    StrictMono (turnedPoint x) := by
  have h0 : ∀ i : Fin k, x 0 - x i.succ < 0 := fun i => sub_neg.2 (hx i.succ_pos)
  intro i j hij
  induction i using Fin.lastCases with
  | last => exact absurd hij j.le_last.not_gt
  | cast i =>
    induction j using Fin.lastCases with
    | last => simpa [turnedPoint] using h0 i
    | cast j =>
      simp only [turnedPoint, Fin.snoc_castSucc]
      refine (inv_lt_inv_of_neg (h0 i) (h0 j)).2 (sub_lt_sub_left (hx ?_) _)
      simpa using hij

variable {L : Set Phase} {J : Phase → Phase →L[ℝ] Phase} {x : Fin (k + 1) → ℝ} {top : ℂ → Phase}
  {ends : Fin (k + 1) → ℂ → Phase}

private theorem asymptotic_turn (hu : IsDisc L J x u top ends) (htop : IsCylinderMap top κ)
    (hends : ∀ i, ∃ κ, IsCylinderMap (ends i) κ) (i : Fin (k + 1)) :
    IsAsymptoticToCylinder (fun z => u (x 0 - z⁻¹)) (turnedPoint x i) (-1) (Fin.snoc
      (α := fun _ => ℂ → Phase) (fun i => ends i.succ) (fun w => top (Real.pi * I - w)) i) := by
  induction i using Fin.lastCases with
  | last =>
    simpa [endSign, flipStrip] using IsAsymptoticToCylinder.comp_endMap (x := turnedPoint x)
      (y := x) (e' := none) hu.asymptotic_top htop hu.contDiffOn isEndMap_turn_last
  | cast i =>
    obtain ⟨κ, hκ⟩ := hends i.succ
    simpa [endSign, flipStrip] using IsAsymptoticToCylinder.comp_endMap (x := turnedPoint x)
      (y := x) (e' := some i.succ) (hu.asymptotic i.succ) hκ hu.contDiffOn
        (isEndMap_turn_castSucc (fun j => (hu.strictMono j.succ_pos).ne') i)

/-- **Discs turned about.**  The first puncture of a disc becomes infinity, and infinity the last
puncture; there the cylinders are turned about. -/
theorem IsDisc.turn (hu : IsDisc L J x u top ends)
    (hJ : ∀ y : Phase, y.2 ≠ 0 → ∀ v, J y (J y v) = -v) (htop : IsCylinderMap top κ)
    (hends : ∀ i, ∃ κ, IsCylinderMap (ends i) κ) :
    IsDisc L J (turnedPoint x) (fun z => u (x 0 - z⁻¹)) (fun w => ends 0 (Real.pi * I - w))
      (Fin.snoc (α := fun _ => ℂ → Phase) (fun i => ends i.succ) fun w =>
        top (Real.pi * I - w)) where
  strictMono := strictMono_turnedPoint hu.strictMono
  contDiffOn := (isHalfPlaneMap_turn x).contDiffOn_comp hu.contDiffOn
  fibre_ne_zero z hz := hu.fibre_ne_zero _ ((isHalfPlaneMap_turn x).mapsTo hz)
  holomorphic z hz := by
    have hz' := (isHalfPlaneMap_turn x).mapsTo hz
    rw [(isHalfPlaneMap_turn x).fderivWithin_comp hu.contDiffOn hz]
    exact apply_mul_add (hJ _ (hu.fibre_ne_zero _ hz')) (hu.holomorphic _ hz') _
  boundary s hs := by
    have h1 := (sub_inv_ne (x := x) (z := s) fun i hi => hs i (Complex.ofReal_injective hi)).2
    rw [← (isHalfPlaneMap_turn x).ofReal_re s] at h1 ⊢
    exact hu.boundary _ fun i hi => h1 i (congrArg _ hi)
  asymptotic_top := by
    obtain ⟨κ, hκ⟩ := hends 0
    simpa [endSign, flipStrip] using IsAsymptoticToCylinder.comp_endMap (x := turnedPoint x)
      (y := x) (e' := some 0) (hu.asymptotic 0) hκ hu.contDiffOn isEndMap_turn_none
  asymptotic := asymptotic_turn hu htop hends

end KnotContact

end
