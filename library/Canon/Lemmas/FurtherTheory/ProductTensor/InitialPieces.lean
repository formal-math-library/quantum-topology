import Canon.Lemmas.FurtherTheory.ProductTensor.DiscreteFamily
import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.InfinityCat.DiscreteCoproductCriterion
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.InfinityCat.PrRLimits.TestTransformation
import Canon.Lemmas.InfinityCat.Stable.ZeroSuspension

/-!
# Initial objects as pieces

An object is the coproduct of itself and of initial objects.  Any two functors with initial values
are naturally equivalent, and they preserve colimits.

## Main results

* `FurtherTheory.areNaturallyEquivalent_of_isHomInitial`,
  `FurtherTheory.preservesSmallColimits_of_isHomInitial`: functors with initial values.
* `FurtherTheory.DiscreteDiagram.isColimitCocone_mapFamily_of_isHomInitial`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat InfinityCat.DiscreteDiagram
open SSet.Truncated.HomotopyCategory (homMk)

namespace FurtherTheory

variable {J : Type u} {X E : SSet.{u}} [Quasicategory E]

/-- Functors with initial values are naturally equivalent. -/
theorem areNaturallyEquivalent_of_isHomInitial {F G : X ⟶ E}
    (hF : ∀ x, IsHomInitial E (F.app _ x)) (hG : ∀ x, IsHomInitial E (G.app _ x)) :
    AreNaturallyEquivalent F G := by
  obtain ⟨H, h₀, h₁⟩ := exists_transformation_of_isHomInitial F G hF
  exact ⟨H, h₀, h₁, fun x => isInvertibleEdge_of_edge_eq (f := MapEdge.component H h₀ h₁ x) rfl
    ((isStronglyInitial_of_isHomInitial (hF x)).isInvertibleEdge
      (isStronglyInitial_of_isHomInitial (hG x)) _)⟩

/-- A functor with initial values preserves colimits. -/
theorem preservesSmallColimits_of_isHomInitial {F : X ⟶ E}
    (hF : ∀ x, IsHomInitial E (F.app _ x)) : SSet.PreservesSmallColimits.{w} F := by
  intro K hK p c
  have h : AreNaturallyEquivalent (SSet.const (F.app _ (coconeApex c))) F :=
    areNaturallyEquivalent_of_isHomInitial (fun y => by
      rw [SSet.const_app_vertex]
      exact hF _) hF
  exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent h).1
    (preservesSmallColimits_const_of_isHomInitial (hF _)) K hK p c

namespace DiscreteDiagram

/-- **An object is the coproduct of itself and of initial objects.** -/
theorem isColimitCocone_mapFamily_of_isHomInitial (hE : HasColimitsOfShape (sset J) E)
    {h : J → (Δ[1] ⟶ E)} {x : E _⦋0⦌} (h₁ : ι₁ ≫ mapFamily h = SSet.const x) {i : J}
    (hi : h i = SSet.const x)
    (h₀ : ∀ j ≠ i, IsHomInitial E ((ι₀ ≫ mapFamily h).app _ j)) :
    IsColimitCocone (mapFamily h) x := by
  classical
  obtain ⟨c, y, hc, hy⟩ := hE (ι₀ ≫ mapFamily h)
  refine isColimitCocone_of_isColimit_cofan hy hc.symm h₁ ?_
  let ε : ∀ j : (sset J) _⦋0⦌, Edge ((ι₀ ≫ c).app _ j) x := fun j => edgeAt (mapFamily h) j
    (by rw [hc]) (by rw [h₁, SSet.const_app_vertex])
  have : IsIso (homMk (ε i).toTruncated) := isIso_homMk_of_degenerate _ (d := x)
    ((congrArg SSet.yonedaEquiv hi).trans
      (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => E.map φ.op x) (Subsingleton.elim _ _)))
  refine Cofan.IsColimit.mk _ (fun t => inv (homMk (ε i).toTruncated) ≫ t.inj i) (fun t j => ?_)
    fun t m hm => ?_
  · change homMk (ε j).toTruncated ≫ _ = _
    by_cases hj : j = i
    · subst hj
      rw [IsIso.hom_inv_id_assoc]
    · obtain ⟨z, hz⟩ : ∃ z, hoObj z = t.pt := ⟨t.pt.as.as, rfl⟩
      have h' := h₀ j hj
      rw [← hc] at h'
      have := subsingleton_hom_of_isHomInitial h' z
      rw [hz] at this
      exact this.elim _ _
  · rw [← hm i]
    exact (IsIso.inv_hom_id_assoc (homMk (ε i).toTruncated) m).symm

end DiscreteDiagram

end FurtherTheory
