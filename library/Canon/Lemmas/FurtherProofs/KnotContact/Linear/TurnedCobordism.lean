/-
Discs of a cobordism turned about.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.CobordismIndex
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.InnerMotions
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.TameDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.TurnedIndex
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TameTargets

/-!
# Discs of a cobordism turned about

The half plane is turned about such that the first puncture of a disc of a cobordism, a negative
one, goes to infinity.  There the disc now tends to the cylinder over a chord of the lower data.
Its linearised equation has the same index, and it is regular if that of the disc is.

## Main definition

* `KnotContact.Cobordism.turnedCylinder`: the cylinders at the ends.

## Main results

* `KnotContact.Cobordism.isRegular_turn_iff`, `KnotContact.Cobordism.hasIndex_turn`
-/

open Set
open scoped ContDiff
open Complex (I)

noncomputable section

namespace KnotContact.Cobordism

open LinkCoordinates (turnedPoint)

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {k : ℕ} {x : Fin (k + 1) → ℝ} {u : ℂ → Phase}
  {a : LinkChord K₁ p₁} {e : Fin (k + 1) → LinkChord K₀ p₀ ⊕ LinkChord K₁ p₁}
  {b : LinkChord K₀ p₀} (hC : C.IsShort) (hJ₀ : IsCylindrical J₀) (hJ₁ : IsCylindrical J₁)
  (hu : IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs x u (C.upperCylinder a false)
    fun i => C.endCylinder (e i)) (hb : e 0 = .inl b)

/-- The cylinders at the ends of a disc of a cobordism turned about; `none` is infinity. -/
def turnedCylinder (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (a : LinkChord K₁ p₁)
    (e : Fin (k + 1) → LinkChord K₀ p₀ ⊕ LinkChord K₁ p₁) : Option (Fin (k + 1)) → ℂ → Phase
  | none => fun w => C.endCylinder (e 0) (Real.pi * I - w)
  | some i => Fin.snoc (α := fun _ => ℂ → Phase) (fun i => C.endCylinder (e i.succ))
      (fun w => C.upperCylinder a false (Real.pi * I - w)) i

include hC hJ₀ hJ₁ hu hb

/-- The frames at the ends stay invariant. -/
theorem hasInvariantEnds_turn (hp : ∀ s, K₀ 0 s ≠ p₀) : C.target.HasInvariantEnds
    (turnedPoint x) (fun z => u (x 0 - z⁻¹)) (C.turnedCylinder a e none)
      (fun i => C.turnedCylinder a e (some i)) (b.radial J₀) (turnedSpeeds fun e' =>
        e'.elim (a.growth false) fun i =>
          (e i).elim (LinkChord.growth · false) (LinkChord.growth · true)) := by
  let D : C.Disc := ⟨k + 1, x, u, a, e, hu⟩
  have hF : IsInvariantFrame (complexFrame J₀) :=
    (isComplex_linkTarget (K := K₀) (p := p₀) hJ₀).isInvariantFrame (isInvariant_linkTarget hJ₀)
  have h1 : IsAsymptoticToCylinder u (x 0) (-1) (b.cylinder false) := by
    have h := hu.asymptotic 0
    rwa [hb] at h
  obtain ⟨R, hR⟩ := h1.exists_norm_lt one_pos
  obtain ⟨R', hR', -⟩ := hu.exists_contDiffOn_exp (x 0) (σ := -1) (by simp)
  refine (D.hasInvariantEnds hC hJ₀ hJ₁ hp).turn (T := C.target) (R := max R R') hu hF
    (fun w hw hr => (C.complexFrame_of_norm_le (hu.fibre_ne_zero _ (hR' w hw
      ((le_max_right _ _).trans hr))) (hR w hw ((le_max_left _ _).trans hr)).le).symm)
      fun θ _ => ?_
  change (complexFrame J₀ (C.endCylinder (e 0) _)).inverse (0, (C.endCylinder (e 0) _).2) = _
  rw [hb]
  exact b.inverse_complexFrame_cylinder hJ₀ false θ

omit hC hJ₀ hJ₁ hb in
/-- Discs of a cobordism turned about. -/
theorem isDisc_turn : IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.target.acs (turnedPoint x)
    (fun z => u (x 0 - z⁻¹)) (C.turnedCylinder a e none) fun i => C.turnedCylinder a e (some i) :=
  hu.turn C.apply_apply ((a.isCylinderMap false).lift C.map.symm) fun i => by
    generalize e i = c
    cases c
    exacts [⟨_, LinkChord.isCylinderMap _ false⟩,
      ⟨_, (LinkChord.isCylinderMap _ true).lift C.map.symm⟩]

/-- **Regularity** does not change when a disc of a cobordism is turned about. -/
theorem isRegular_turn_iff (hp : ∀ s, K₀ 0 s ≠ p₀) :
    (C.target.problem (turnedPoint x) (fun z => u (x 0 - z⁻¹)) (b.radial J₀)).IsRegular ↔
      (C.target.problem x u (a.radial J₁)).IsRegular := by
  have hT := C.isComplex_target hC
  have hv := isDisc_turn hu
  let D : C.Disc := ⟨k + 1, x, u, a, e, hu⟩
  have h := hasInvariantEnds_turn hC hJ₀ hJ₁ hu hb hp
  rw [(hv.hasEndSpeeds (T := C.target) hT h).isRegular_iff hv hT,
    hu.isFreelyRegular_turn_iff (T := C.target) hT hv]
  exact ((D.hasEndSpeeds hC hJ₀ hJ₁ hp).isRegular_iff D.isDisc hT).symm

/-- **The index** does not change when a disc of a cobordism is turned about. -/
theorem hasIndex_turn (h₀ : HasMorseLinkChords K₀ p₀)
    (h₁ : HasMorseLinkChords K₁ p₁) :
    (C.target.problem (turnedPoint x) (fun z => u (x 0 - z⁻¹)) (b.radial J₀)).HasIndex
      (a.degree + 2 + ∑ i, (e i).elim (fun b => -(b.degree : ℤ)) fun a => a.degree) := by
  let D : C.Disc := ⟨k + 1, x, u, a, e, hu⟩
  have hT := C.isTame_target hC hJ₀ hJ₁ h₀.notMem
  have hv := isDisc_turn hu
  have h := hasInvariantEnds_turn hC hJ₀ hJ₁ hu hb h₀.notMem
  generalize turnedSpeeds _ = κ at h
  have hU : ∀ e', IsCylinderMap (C.turnedCylinder a e e') (κ e') := fun e' => by
    cases e'
    exacts [h.isCylinderMap_top, h.isCylinderMap _]
  exact IsDisc.hasIndex_turn (T := C.target) hu hT.toIsComplex (D.hasIndex hC hJ₀ hJ₁ h₀ h₁)
    (hv.hasRadial_of_isTame hU h.ne_zero hT h (b.radial_ne_zero hJ₀))
    fun j => hv.image_mem_discTargets_of_isTame hU h.ne_zero hT j

end KnotContact.Cobordism

end
