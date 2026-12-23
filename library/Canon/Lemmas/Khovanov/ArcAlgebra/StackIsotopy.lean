/-
Stacked codes present stacked tangles up to isotopy.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.StackPresents
import Canon.Lemmas.Tangle.CodeChain
import Canon.Lemmas.Tangle.FramedStraighten
import Canon.Lemmas.Tangle.PlaneMove
import Canon.Lemmas.Tangle.PresentsReparam
import Canon.Lemmas.Tangle.PresentsStable
import Canon.Lemmas.Tangle.ProductCongruence
import Canon.Lemmas.Tangle.VerticalEndsGeneric

/-!
# Stacking of presentations up to isotopy

If two codes present tangles isotopic to the factors of a stacking, their directions agree in the
middle and the stacked code presents a tangle isotopic to the stacking.

## Main statement

* `TangleB.PD.exists_presents_stack_isotopicB`.
-/

open Set

namespace TangleB

variable {k l : ℕ}

/-- Fixed-end isotopic tangles have arcs starting (ending) at the same points. -/
theorem FixedEndIsotopic.exists_arc_eq_iff {T T' : TangleB k l} (h : T.FixedEndIsotopic T')
    (s : Bool) (p : ℝ × ℝ × ℝ) :
    (∃ i, T'.arc i (if s then 1 else 0) = p) ↔ ∃ i, T.arc i (if s then 1 else 0) = p := by
  obtain ⟨σ, hσ⟩ := h.exists_perm_endPoint
  constructor
  · rintro ⟨i, rfl⟩
    have e := hσ (σ.symm i, s)
    rw [Equiv.apply_symm_apply] at e
    exact ⟨σ.symm i, e.symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨σ i, hσ (i, s)⟩

/-- At the end points of a tangle with vertical ends the velocity is vertical. -/
theorem HasVerticalEnds.deriv_ends {T : TangleB k l} (hv : T.HasVerticalEnds) (i : Fin k) :
    ((deriv (T.arc i) 0).1 = 0 ∧ (deriv (T.arc i) 0).2.1 = 0) ∧
      (deriv (T.arc i) 1).1 = 0 ∧ (deriv (T.arc i) 1).2.1 = 0 := by
  obtain ⟨ε, hε, hc⟩ := hv i
  exact ⟨hc 0 (Or.inl ⟨le_rfl, hε.le⟩), hc 1 (Or.inr ⟨by linarith, le_rfl⟩)⟩

/-- A code of a tangle is a code of every isotopic representative in a given box, with straight
vertical ends, up to fixed-end isotopy. -/
theorem PD.Presents.exists_hasStraightEnds {a b : ℕ} {D : PD a b} {o : D.Orientation}
    {T T' : TangleB k l} (hD : D.Presents o T') (h : T.IsotopicB T') :
    ∃ S : TangleB k l, D.Presents o S ∧ T.FixedEndIsotopic S ∧ S.HasStraightEnds ∧
      S.HasVerticalEnds := by
  obtain ⟨R, hR, hfix⟩ := h.symm.exists_rescaling
  have hR' : D.toRaw.Presents o.toRaw R := ((PD.presents_toRaw D o T').2 hD).of_isRescaling hR
  obtain ⟨V, hV, hvert⟩ := hR'.1.exists_genericJoined_hasVerticalEnds
  obtain ⟨S, hS, hstraight, hvert', -⟩ := hvert.exists_isReparam_hasStraightEnds
  exact ⟨S, (PD.presents_toRaw D o S).1 ((hR'.of_genericJoined hV).of_isReparam hS),
    hfix.symm.trans (hV.fixedEndIsotopic.trans hS.fixedEndIsotopic), hstraight, hvert'⟩

/-- **Stacked codes present stackings.**  Let `T` be `T₂` stacked on `T₁`, and let the oriented
codes `D₂` and `D₁` present tangles isotopic to `T₂` and `T₁`.  Then the orientations agree in
the middle, and the stacked code presents a tangle isotopic to `T`. -/
theorem PD.exists_presents_stack_isotopicB {a b c k₁ l₁ k₂ l₂ : ℕ}
    {T₂ T₂' : TangleB k₂ l₂} {T₁ T₁' : TangleB k₁ l₁} {T : TangleB k l}
    (h : IsProduct T₂ T₁ T) (i₂ : T₂.IsotopicB T₂') (i₁ : T₁.IsotopicB T₁')
    {D₂ : PD b c} {D₁ : PD a b} {o₂ : D₂.Orientation} {o₁ : D₁.Orientation}
    (h₂ : D₂.Presents o₂ T₂') (h₁ : D₁.Presents o₁ T₁') :
    ∃ (hmid : ∀ j, o₂.out (Sum.inr (Sum.inl j)) = !o₁.out (Sum.inr (Sum.inr j)))
      (S : TangleB k l), (D₂.stack D₁).Presents (o₂.stack o₁ hmid) S ∧ T.IsotopicB S := by
  obtain ⟨S₂, hS₂, j₂, hs₂, hv₂⟩ := h₂.exists_hasStraightEnds i₂
  obtain ⟨S₁, hS₁, j₁, hs₁, hv₁⟩ := h₁.exists_hasStraightEnds i₁
  have hh : S₁.height = T₁.height := j₁.height_eq.symm
  have hmatch : ∀ x (s : Bool),
      (∃ i, S₂.arc i (if s then 1 else 0) = (x, 0, 0)) ↔
        ∃ i, S₁.arc i (if !s then 1 else 0) = (x, 0, S₁.height) := by
    intro x s
    rw [j₂.exists_arc_eq_iff, j₁.exists_arc_eq_iff, hh]
    cases s
    · exact (h.exists_arc_one_iff x).symm
    · exact (h.exists_arc_zero_iff x).symm
  have hends := ends_iff_of_hasStraightEnds hs₂ hs₁ hv₂.deriv_ends hv₁.deriv_ends
    (fun x => hmatch x false) fun x => hmatch x true
  obtain ⟨m, n, P, -, hP⟩ := exists_isProduct_of_hasStraightEnds
    (j₂.width_eq.symm.trans (h.width_eq.trans j₁.width_eq)) hends hs₂ hs₁
  -- a product of the new factors with the components of `T`
  obtain ⟨Q₂, Q₁, Q, q₂, q₁, q, hQ, hw₂, hw₁⟩ := h.exists_hasVerticalEnds
  obtain ⟨S, hiso, hoc⟩ := hQ.exists_fixedEndIsotopic hP hw₂ hv₂ hw₁ hv₁ (q₂.symm.trans j₂)
    (q₁.symm.trans j₁)
  have hTS : T.FixedEndIsotopic S := q.trans hiso
  have hwS : S.width = P.width := by
    rw [← hTS.width_eq, h.width_right, hP.width_right]
    exact j₁.width_eq
  have hhS : S.height = P.height := by
    rw [← hTS.height_eq, h.height_eq, hP.height_eq, j₁.height_eq, j₂.height_eq]
  obtain ⟨hmid, hpres⟩ := PD.presents_stack ((isProduct_iff_of_eq rfl rfl rfl rfl rfl rfl hwS hhS
    hoc).2 hP) hS₂ hS₁
  exact ⟨hmid, S, hpres, hTS.isotopic⟩

end TangleB
