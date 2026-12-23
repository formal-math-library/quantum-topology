/-
Stated tangles given by framed curves and by bands have the same isotopy classes.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.ToBands
import Canon.Other.Proofs.Skein.Stated.TangleMonoid

/-!
# Isotopy classes of stated tangles

On an oriented surface with boundary, the isotopy classes of stated tangles given by framed curves
in `F × (0, 1)` are the isotopy classes of stated tangles given by bands in `F × ℝ`.

## Main results

* `Published2.Links.StatedTangle.Represents.isIsotopic_iff`: tangles of framed curves are isotopic
  exactly when the bands that they represent are.
* `Published2.Links.StatedTangle.classEquiv`: the bijection of the isotopy classes.
-/

noncomputable section

open Set Canon Canon.Skein Skein
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {α β : Canon.Skein.StatedTangle F}
  {T T' : StatedSurfaceTangle (𝓡∂ 2) F}

/-- A representation may be moved by isotopies on either side. -/
theorem Represents.of_isotopic (h : Represents α T) (hα : β.IsIsotopic α)
    (hT : StatedTangle.IsotopicB T T') : Represents β T' := by
  obtain ⟨γ, U, h₁, h₂, h₃⟩ := h
  exact ⟨γ, U, hα.trans _ _ _ h₁, h₂, h₃.trans hT⟩

omit [T2Space F] in
/-- Bands along a stated tangle represent it. -/
theorem IsBandsOf.represents (h : IsBandsOf α T) : Represents α T :=
  ⟨α, T, .refl _, h, .refl _⟩

variable (o : ManifoldOrientation (𝓡∂ 2) F)

include o in
/-- **Stated tangles are isotopic exactly when the bands along them are.** -/
theorem Represents.isIsotopic_iff (h : Represents α T) (h' : Represents β T') :
    α.IsIsotopic β ↔ StatedTangle.IsotopicB T T' := by
  obtain ⟨γ, U, h₁, h₂, h₃⟩ := h
  obtain ⟨γ', U', h₁', h₂', h₃'⟩ := h'
  constructor <;> intro i
  · exact h₃.symm.trans
      ((h₂.isotopicB o h₂' ((h₁.symm _ _).trans _ _ _ (i.trans _ _ _ h₁'))).trans h₃')
  · exact h₁.trans _ _ _
      ((h₂.isIsotopic o h₂' (h₃.trans (i.trans h₃'.symm))).trans _ _ _ (h₁'.symm _ _))

/-- **The isotopy classes of stated tangles** given by framed curves are those given by bands. -/
def classEquiv : TangleClass F ≃ StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ :=
  Equiv.ofBijective
    (Quotient.lift (fun α => Quot.mk _ (exists_isBandsOf o α).choose) fun α β h => Quot.sound
      ((exists_isBandsOf o α).choose_spec.isotopicB o (exists_isBandsOf o β).choose_spec h))
    ⟨by
      rintro ⟨α⟩ ⟨β⟩ h
      exact Quotient.sound (((exists_isBandsOf o α).choose_spec.represents.isIsotopic_iff o
        (exists_isBandsOf o β).choose_spec.represents).2
          (KRel.isotopicB_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact h))), by
      rintro ⟨T⟩
      obtain ⟨α, hα⟩ := exists_represents_left T
      exact ⟨.mk α, Quot.sound (((exists_isBandsOf o α).choose_spec.represents.isIsotopic_iff o
        hα).1 (.refl _))⟩⟩

/-- The class of a stated tangle corresponds to the class of the bands along it. -/
theorem classEquiv_mk_eq_iff : classEquiv o (.mk α) = Quot.mk _ T ↔ Represents α T := by
  have h := (exists_isBandsOf o α).choose_spec.represents
  constructor <;> intro i
  · exact h.of_isotopic (.refl _) (KRel.isotopicB_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact i))
  · exact Quot.sound ((h.isIsotopic_iff o i).1 (.refl _))

end Published2.Links.StatedTangle
