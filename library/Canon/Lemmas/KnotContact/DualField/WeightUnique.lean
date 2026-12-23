/-
The weight of a punctured disc is unique and depends on the class of the disc only.
-/
import Canon.Lemmas.ContactCurves.ConormalDGA.Weight
import Canon.Lemmas.KnotContact.DualField.Parts
import Canon.Lemmas.KnotContact.DualField.SameDisc

/-!
# Weights of classes of discs

* `KnotContact.ConeDisc.hasWeight_eq`: a disc has at most one weight.
* `KnotContact.ConeDisc.hasWeight_of_isSame`: equal discs have the same weights.
-/

noncomputable section

namespace KnotContact.ConeDisc

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {N : ℝ → Space} {hN : IsSeifertNormal K N}
  {path : ∀ c, CappingCoord K N c} {w : Space → Space} {hw : IsDualField K w} {m m' : Fin 3 → ℤ}

/-- A disc has at most one weight. -/
theorem hasWeight_eq (D : ConeDisc K J) (h : D.HasWeight hN path hw m)
    (h' : D.HasWeight hN path hw m') : m = m' := by
  obtain ⟨⟨A, hA, hm⟩, -, h2⟩ := h
  obtain ⟨⟨A', hA', hm'⟩, -, h2'⟩ := h'
  have h (l : Fin 2) : m l.castSucc = m' l.castSucc := by rw [hm, hm', hasArcClasses_eq D hA hA']
  refine funext (Fin.lastCases ?_ h)
  have h0 := h 0
  have h1 := h 1
  have h3 := h2.symm.trans h2'
  simp only [Fin.castSucc_zero, Fin.castSucc_one] at h0 h1
  rw [h0, h1] at h3
  exact add_right_cancel (add_right_cancel h3)

/-- Equal discs have the same weights. -/
theorem hasWeight_of_isSame {D D' : ConeDisc K J} (h : D.IsSame D')
    (hm : D.HasWeight hN path hw m) : D'.HasWeight hN path hw m := by
  obtain ⟨⟨A, hA, hmA⟩, h1, h2⟩ := hm
  obtain ⟨A', hA', -, hsum⟩ := ContactCurves.ConormalDGA.exists_hasArcClasses_of_isSame h hA
  exact ⟨⟨A', hA', fun l => (hmA l).trans (hsum l).symm⟩, h.transverse_rays hw.contDiff h1,
    (h.intersectionNumber_rays hw.contDiff _ _ _).trans h2⟩

end KnotContact.ConeDisc

end
