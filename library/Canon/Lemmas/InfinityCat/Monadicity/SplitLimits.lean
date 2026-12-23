import Canon.Lemmas.InfinityCat.Descent.RightLimit
import Canon.Lemmas.InfinityCat.Limits.FinalConeUnique
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.Monadicity.OppositeLimits
import Canon.Lemmas.InfinityCat.Monadicity.OppositeSplit
import Canon.Lemmas.InfinityCat.Monadicity.SplitAbsolute
import Canon.Lemmas.InfinityCat.Monadicity.SplitInvariance

/-!
# Limits of split cosimplicial objects are absolute

A split cosimplicial object of a quasicategory is a split simplicial object of the opposite, so it
has a limit cone, and every map of quasicategories carries that cone to a limit cone.  Splitness
is kept by natural equivalences.

See more: Lurie, *Higher algebra*, Remark 4.7.2.4, dualised.

## Main results

* `InfinityCat.IsSplitCosimplicialObject.of_areNaturallyEquivalent`: invariance.
* `InfinityCat.IsSplitCosimplicialObject.exists_isFinalCone`: the absolute limit.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- The image of a split cosimplicial object is split. -/
theorem IsSplitCosimplicialObject.map {d : CosimplicialObjectIn X}
    (hd : IsSplitCosimplicialObject d) (G : X ⟶ Y) : IsSplitCosimplicialObject (d ≫ G) := by
  obtain ⟨W, rfl⟩ := hd
  exact ⟨W ≫ G, (Category.assoc _ _ _).symm⟩

variable [Quasicategory X]

/-- A cosimplicial object naturally equivalent to a split one is split. -/
theorem IsSplitCosimplicialObject.of_areNaturallyEquivalent {d d' : CosimplicialObjectIn X}
    (hd : IsSplitCosimplicialObject d) (e : AreNaturallyEquivalent d d') :
    IsSplitCosimplicialObject d' := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  have hd' := (isGSplit_opSimplicialObject_iff (𝟙 X) d).2 (by rwa [IsFSplit, Category.comp_id])
  rw [IsGSplit, CategoryTheory.Functor.map_id, Category.comp_id] at hd'
  have h' : IsSplitSimplicialObject (opSimplicialObject d') :=
    hd'.of_areNaturallyEquivalent (e.op.comp_left deltaNerveOppositeIso.hom)
  have := (isGSplit_opSimplicialObject_iff (𝟙 X) d').1
    (by rwa [IsGSplit, CategoryTheory.Functor.map_id, Category.comp_id])
  rwa [IsFSplit, Category.comp_id] at this

/-- **A split cosimplicial object has a limit cone which every map of quasicategories carries to
a limit cone.** -/
theorem IsSplitCosimplicialObject.exists_isFinalCone {d : CosimplicialObjectIn X}
    (hd : IsSplitCosimplicialObject d) :
    ∃ (h : nerve (DeltaN.{u} 1) ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌),
      ι₁ ≫ h = d ∧ ι₀ ≫ h = SSet.const x ∧ IsFinalCone h x ∧
        ∀ (Y : SSet.{u}) [Quasicategory Y] (G : X ⟶ Y), IsFinalCone (h ≫ G) (G.app _ x) := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  have hd' := (isGSplit_opSimplicialObject_iff (𝟙 X) d).2 (by rwa [IsFSplit, Category.comp_id])
  rw [IsGSplit, CategoryTheory.Functor.map_id, Category.comp_id] at hd'
  obtain ⟨W, hW⟩ := hd'
  obtain ⟨g, hg₀, hg, hgG⟩ := exists_isColimitCocone_of_split _ W hW
  have key : ∀ (Y : SSet.{u}) [Quasicategory Y] (G : X ⟶ Y),
      ∃ (h : nerve (DeltaN.{u} 1) ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌),
        ι₀ ≫ h = SSet.const x ∧ ι₁ ≫ h = d ∧ IsFinalCone h x ∧
          IsFinalCone (h ≫ G) (G.app _ x) := fun Y _ G => by
    have : Quasicategory Y.op := SSet.JoyalHorn.quasicategory_op
    refine exists_isFinalCone_of_hasPreservedTotalization (Iso.refl _) d ?_
    rw [Iso.refl_hom, Category.id_comp]
    exact (hasPreservedTotalization_iff_opposite G d).2 ⟨g, _, hg₀, hg, hgG _ _⟩
  obtain ⟨h, x, hx, hh₁, hh, -⟩ := key X (𝟙 X)
  refine ⟨h, x, hh₁, hx, hh, fun Y _ G => ?_⟩
  obtain ⟨h', x', hx', hh₁', hh', hG⟩ := key Y G
  exact hh.comp_of_comp G (hh₁.trans hh₁'.symm) hx hx' hh' hG

end InfinityCat
