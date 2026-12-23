/-
Composites and degree cylinders of decorated cobordisms: the proofs' notions and the official ones.
-/
import Canon.Bridge.Proofs.CGP.State.Translation
import Canon.CGP.CobordismComposition
import Canon.CGP.DegreeCylinder
import Canon.Lemmas.CGP.DegreeCylinderValue

/-!
# Composites and degree cylinders of decorated cobordisms

A decorated cobordism `M` has a copy `M.toOther` in the library of the proofs, and every cobordism
there between the copies of two surfaces is diffeomorphic to such a copy.  Up to diffeomorphism the
composites of the proofs are the copies of the official compositions, and their degree cylinders
are the copies of the official ones.  The class of a cobordism changes its sign with the copy, and
so does the class of a degree cylinder.

## Main results

* `isComposite_iff_isComposition`
* `isDegreeCylinder_iff_mem_degreeCylinder`
-/

open CGP

namespace Published3.Links.CGPCobordism

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {S S' S'' : DecoratedSurface r}

/-- Every cobordism between copies of surfaces is diffeomorphic to the copy of a cobordism. -/
theorem exists_isDiffeomorphic_toOther (W : Canon.DecoratedCobordism S.toOther S'.toOther) :
    ∃ M : DecoratedCobordism S S', W.IsDiffeomorphic M.toOther := by
  obtain ⟨W', M, J, h, hR⟩ := exists_isReading W
  exact ⟨M, h.trans (hR.isDiffeomorphic M.isReading_toOther)⟩

/-- `W` is a composite of `W₁` and `W₂` in the sense of the proofs exactly when the three are
diffeomorphic to the copies of decorated cobordisms `M₁`, `M₂` and a composition `M₂ ∘ M₁`. -/
theorem isComposite_iff_isComposition (W₁ : Canon.DecoratedCobordism S.toOther S'.toOther)
    (W₂ : Canon.DecoratedCobordism S'.toOther S''.toOther)
    (W : Canon.DecoratedCobordism S.toOther S''.toOther) :
    W₁.IsComposite W₂ W ↔
      ∃ (M₁ : DecoratedCobordism S S') (M₂ : DecoratedCobordism S' S'')
        (M : DecoratedCobordism S S''), M₁.IsComposition M₂ M ∧ W₁.IsDiffeomorphic M₁.toOther ∧
          W₂.IsDiffeomorphic M₂.toOther ∧ W.IsDiffeomorphic M.toOther := by
  constructor
  · intro h
    obtain ⟨M₁, h₁⟩ := exists_isDiffeomorphic_toOther W₁
    obtain ⟨M₂, h₂⟩ := exists_isDiffeomorphic_toOther W₂
    obtain ⟨M, hM⟩ := M₁.exists_isGluing M₂
    exact ⟨M₁, M₂, M, hM, h₁, h₂, (h.of_isDiffeomorphic h₁ h₂
      (Canon.DecoratedCobordism.isDiffeomorphic_refl W)).isDiffeomorphic hM.isComposite_toOther⟩
  · rintro ⟨M₁, M₂, M, h, h₁, h₂, h₃⟩
    exact (DecoratedCobordism.IsGluing.isComposite_toOther h).of_isDiffeomorphic h₁.symm h₂.symm
      h₃.symm

/-- `W` is diffeomorphic to a degree cylinder of `φ` in the sense of the proofs exactly when it is
diffeomorphic to the copy of a degree cylinder of `-φ`. -/
theorem isDegreeCylinder_iff_mem_degreeCylinder
    (W : Canon.DecoratedCobordism S.toOther S.toOther)
    (φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    (∃ C : Canon.DecoratedCobordism S.toOther S.toOther, C.IsDegreeCylinder φ ∧
      W.IsDiffeomorphic C) ↔ ∃ M ∈ S.degreeCylinder (-φ), W.IsDiffeomorphic M.toOther := by
  have h : ∀ M ∈ S.degreeCylinder (-φ), M.toOther.IsDiffeomorphic (S.toOther.degreeCylinder φ) :=
    fun M hM => by simpa using isDiffeomorphic_toOther_degreeCylinder S (-φ) M hM
  constructor
  · rintro ⟨C, hC, hW⟩
    obtain ⟨M, hM⟩ := DecoratedCobordism.exists_isDegreeCylinder S (-φ)
    exact ⟨M, hM, hW.trans (hC.isDiffeomorphic_degreeCylinder.trans (h M hM).symm)⟩
  · rintro ⟨M, hM, hW⟩
    exact ⟨_, S.toOther.isDegreeCylinder_degreeCylinder φ, hW.trans (h M hM)⟩

end Published3.Links.CGPCobordism
