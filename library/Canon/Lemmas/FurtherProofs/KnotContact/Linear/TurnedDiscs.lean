/-
A disc turned about is regular if the disc is.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.DiscTurn
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.EndSpeeds
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.FreeRegular

/-!
# Regularity of discs turned about

The half plane is turned about such that the first puncture of a disc goes to infinity.  Regularity
does not change, since the linearised equation on sections that move all ends does not depend on the
coordinate of the domain.

## Main results

* `KnotContact.IsDisc.isFreelyRegular_turn_iff`
* `KnotContact.IsDisc.isRegular_turn_iff`: the discs on the cone over a link.
-/

open Set
open scoped ContDiff
open Complex (I)

noncomputable section

namespace KnotContact

open LinkCoordinates (turnedPoint sub_inv_ne)

variable {k : ℕ} {x : Fin (k + 1) → ℝ} {T : FramedTarget} {u : ℂ → Phase} {L : Set Phase}

theorem isEndMap_turn (hx : ∀ i : Fin k, x i.succ ≠ x 0) (e : Option (Fin (k + 1))) :
    ∃ b e', IsEndMap (turnedPoint x) x (fun z => x 0 - z⁻¹) e b e' := by
  cases e with
  | none => exact ⟨_, _, isEndMap_turn_none⟩
  | some i =>
    induction i using Fin.lastCases with
    | last => exact ⟨_, _, isEndMap_turn_last⟩
    | cast i => exact ⟨_, _, isEndMap_turn_castSucc hx i⟩

theorem isEndMap_turnInv (hx : ∀ i : Fin k, x i.succ ≠ x 0) (e : Option (Fin (k + 1))) :
    ∃ b e', IsEndMap x (turnedPoint x) (fun z => (x 0 - z)⁻¹) e b e' := by
  cases e with
  | none => exact ⟨_, _, isEndMap_turnInv_none⟩
  | some i =>
    induction i using Fin.cases with
    | zero => exact ⟨_, _, isEndMap_turnInv_zero⟩
    | succ i => exact ⟨_, _, isEndMap_turnInv_succ hx i⟩

theorem deriv_turn (a : ℝ) (z : ℂ) : deriv (fun z : ℂ => a - z⁻¹) z = (z ^ 2)⁻¹ := by
  simp

theorem deriv_turnInv {a : ℝ} {z : ℂ} (hz : z ≠ a) :
    deriv (fun z : ℂ => (a - z)⁻¹) z = ((a - z) ^ 2)⁻¹ := by
  have h1 : HasDerivAt (fun z : ℂ => (a : ℂ) - z) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (a : ℂ)
  exact (h1.fun_inv (sub_ne_zero.2 hz.symm)).deriv.trans (by simp [div_eq_mul_inv])

/-- **Free regularity** does not change when a disc is turned about. -/
theorem IsDisc.isFreelyRegular_turn_iff {top top' : ℂ → Phase}
    {ends ends' : Fin (k + 1) → ℂ → Phase} (hT : T.IsComplex) (hu : IsDisc L T.acs x u top ends)
    (hv : IsDisc L T.acs (turnedPoint x) (fun z => u (x 0 - z⁻¹)) top' ends') :
    T.IsFreelyRegular (turnedPoint x) (fun z => u (x 0 - z⁻¹)) ↔ T.IsFreelyRegular x u := by
  have hx : ∀ i : Fin k, x i.succ ≠ x 0 := fun i => (hu.strictMono i.succ_pos).ne'
  have h0 : ∀ z ∈ puncturedHalf x, (x 0 : ℂ) - z ≠ 0 := fun z hz => sub_ne_zero.2 (hz.2 0).symm
  constructor <;> intro hreg
  · refine hreg.of_isHalfPlaneMap hT hv (isHalfPlaneMap_turnInv x) (isHalfPlaneMap_turn x)
      (fun z _ => by simp) (fun z _ => by simp) (fun z hz => ?_) (isEndMap_turnInv hx)
      (isEndMap_turn hx) fun a b c => ?_
    · rw [deriv_turn, deriv_turnInv (hz.2 0)]
      have := h0 z hz
      field_simp
    · refine ⟨a * x 0 ^ 2 + b * x 0 + c, -(2 * a * x 0 + b), a, fun z hz => ?_⟩
      rw [deriv_turnInv (hz.2 0)]
      have := h0 z hz
      simp only [automorphismField]
      push_cast
      field_simp
      ring
  · refine hreg.of_isHalfPlaneMap hT hu (isHalfPlaneMap_turn x) (isHalfPlaneMap_turnInv x)
      (fun z _ => rfl) (fun z _ => by simp) (fun z hz => ?_) (isEndMap_turn hx)
      (isEndMap_turnInv hx) fun a b c => ?_
    · have h1 := (sub_inv_ne hz.2)
      rw [deriv_turn, deriv_turnInv (h1.2 0)]
      have := h1.1
      field_simp
      ring
    · refine ⟨c, -(b + 2 * c * x 0), a + b * x 0 + c * x 0 ^ 2, fun z hz => ?_⟩
      rw [deriv_turn]
      have := (sub_inv_ne hz.2).1
      simp only [automorphismField]
      push_cast
      field_simp
      ring

section Link

variable {K : SpaceKnot} {p : Space} {top : LinkChord K p} {c : Fin (k + 1) → LinkChord K p}
  {b₀ : Bool} {b : Fin (k + 1) → Bool}

theorem LinkChord.cylinder_sub (c : LinkChord K p) (b : Bool) (w : ℂ) :
    c.cylinder b (Real.pi * I - w) = c.cylinder (!b) w := by
  cases b <;> simp [LinkChord.cylinder]

/-- **Discs with chords at the ends**, turned about. -/
theorem IsDisc.turn_cylinder {J : Phase → Phase →L[ℝ] Phase}
    (hu : IsDisc L J x u (top.cylinder b₀) fun i => (c i).cylinder (b i))
    (hJ : ∀ y : Phase, y.2 ≠ 0 → ∀ v, J y (J y v) = -v) :
    IsDisc L J (turnedPoint x) (fun z => u (x 0 - z⁻¹)) ((c 0).cylinder (!b 0)) fun i =>
      (Fin.snoc (α := fun _ => LinkChord K p) (fun i => c i.succ) top i).cylinder
        (Fin.snoc (α := fun _ => Bool) (fun i => b i.succ) (!b₀) i) := by
  have h := hu.turn hJ (top.isCylinderMap b₀) fun i => ⟨_, (c i).isCylinderMap (b i)⟩
  simp only [LinkChord.cylinder_sub] at h
  convert h using 2 with i
  induction i using Fin.lastCases <;> simp

/-- **Turned discs.**  Regularity does not change when the first puncture is carried to
infinity. -/
theorem IsDisc.isRegular_turn_iff (hT : T.frame = complexFrame T.acs) (hJ : IsCylindrical T.acs)
    (hL : L ⊆ conormalCone K ∪ fibreCone p) (hb : ∀ y ∈ L, T.boundary y = linkFrame K p y)
    (hp : ∀ s, K 0 s ≠ p)
    (hu : IsDisc L T.acs x u (top.cylinder b₀) fun i => (c i).cylinder (b i)) :
    (T.problem (turnedPoint x) (fun z => u (x 0 - z⁻¹)) ((c 0).radial T.acs)).IsRegular ↔
      (T.problem x u (top.radial T.acs)).IsRegular := by
  have hTc : T.IsComplex := (isComplex_linkTarget (K := K) (p := p) hJ).congr rfl hT
  have hv := hu.turn_cylinder hJ.apply_apply
  rw [(hu.hasEndSpeeds hTc (hu.hasInvariantEnds hT hJ hL hb hp)).isRegular_iff hu hTc,
    (hv.hasEndSpeeds hTc (hv.hasInvariantEnds hT hJ hL hb hp)).isRegular_iff hv hTc,
    hu.isFreelyRegular_turn_iff hTc hv]

end Link

end KnotContact

end
