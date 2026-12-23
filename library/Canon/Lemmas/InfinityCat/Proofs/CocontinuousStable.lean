import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.InfinityCat.CylinderFamilyGluing
import Canon.Lemmas.InfinityCat.FunctorSmallColimits
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness
import Canon.Lemmas.InfinityCat.Stable.ClosureStable
import Canon.Lemmas.InfinityCat.Stable.CofiberFunctor
import Canon.Lemmas.InfinityCat.Stable.FunctorStable

/-!
# Colimit-preserving functors into a stable infinity-category

The functors into a stable infinity-category `D` with small colimits that preserve small colimits
are closed under colimits and under desuspension, which is composition with the desuspension of
`D`; so they form a stable infinity-category.

See more: Lurie, *Higher algebra*, Proposition 1.1.3.1 and Lemma 1.1.3.3.

## Main result

* `InfinityCat.isStableCategory_cocontinuousMaps`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open CobordismGeneral.Localisation

namespace InfinityCat

variable {B D : SSet.{u}}

/-- A value of a flipped family. -/
theorem homOfVertex_flipHom_app {A Y : SSet.{u}} (h : A ⟶ (ihom B).obj Y) (b : B _⦋0⦌) :
    homOfVertex ((flipHom h).app _ b) = h ≫ SSet.evalAt Y b := by
  rw [← flipHom_comp_evalAt, flipHom_flipHom]

/-- **Colimit-preserving functors into a stable category form a stable category.** -/
theorem isStableCategory_cocontinuousMaps [Quasicategory B] (hD : IsStableCategory D)
    (hDcol : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K D) :
    IsStableCategory (fullSubcomplex _ (cocontinuousMaps.{w} B D) : SSet.{u}) := by
  have := hD.quasicategory
  refine isStableCategory_of_desuspension (isStableCategory_ihom B hD)
    (fun K hK p c hp hc => cocontinuousMaps_closed hDcol K hK _ _ (isColimitCocone_of_sset hc)
      fun k => by rw [ι₀_coconeCylinder]; exact hp k)
    fun x hx => ?_
  have hS₀ := isEquivalence_suspensionFirstCorner_of_stable hD
  obtain ⟨hX, -, L, h₁, h₂⟩ := id (isEquivalence_suspensionLastCorner hD)
  have hL : IsEquivalence L := ⟨inferInstance, hX, _, h₂.symm, h₁.symm⟩
  -- the square of the desuspensions of the values
  let h : B ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj D :=
    homOfVertex x ≫ L ≫ (suspensionDiagrams D).ι
  let z := flipHom h
  have hcorner : ∀ v, homOfVertex (z.app _ v) =
      homOfVertex x ≫ L ≫ (suspensionDiagrams D).ι ≫ SSet.evalAt D v := fun v => by
    rw [homOfVertex_flipHom_app]
    simp only [h, Category.assoc]
  have hmem : ∀ b, h.app _ b ∈ (suspensionDiagrams D).obj (op ⦋0⦌) := fun b =>
    ((homOfVertex x ≫ L).app _ b).2
  have hval : ∀ b v, (SSet.evalAt D b).app _ (z.app _ v) = (homOfVertex (h.app _ b)).app _ v :=
    fun b v => congrArg (fun φ => φ.app (op ⦋0⦌) v) (flipHom_comp_evalAt h b)
  have hzero : ∀ v, (∀ b, IsZeroVertex D ((homOfVertex (h.app _ b)).app _ v)) →
      IsZeroVertex ((ihom B).obj D) (z.app _ v) := fun v hv =>
    isZeroVertex_of_evalAt fun b => by rw [hval]; exact hv b
  have hb := fun b => (mem_suspensionDiagrams_iff _).1 (hmem b)
  refine ⟨z, (mem_suspensionDiagrams_iff _).2 ?_, ?_, ?_⟩
  · rw [homOfVertex_diagramVertex_eq]
    refine ⟨⟨hzero _ fun b => (hb b).1.1, (isPushoutSquare_iff_evalAt hD z fun b => ?_).2
      fun b => ?_⟩, hzero _ fun b => (hb b).2⟩
    · rw [hval]
      exact (hb b).1.1
    · rw [flipHom_comp_evalAt h b]
      exact (hb b).1.2
  · change SSet.PreservesSmallColimits.{w} _
    rw [hcorner]
    exact PresentableObj.preservesSmallColimits_comp hx (hL.comp hS₀).preservesSmallColimits
  · have e := (h₂.comp_left (homOfVertex x))
    rw [Category.comp_id, ← hcorner] at e
    have hv := (natEquiv_iff_vertexIso _ _).1 (natEquiv_of_areNaturallyEquivalent e)
    rw [SSet.diagramVertex_homOfVertex_eq, SSet.diagramVertex_homOfVertex_eq] at hv
    exact hv

end InfinityCat
