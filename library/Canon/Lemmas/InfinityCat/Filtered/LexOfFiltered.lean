import Canon.Lemmas.InfinityCat.Filtered.ConeClosure
import Canon.Lemmas.InfinityCat.Filtered.FilteredConeLifting
import Canon.Lemmas.InfinityCat.CommaCylinder
import Canon.Lemmas.InfinityCat.Representability.PreservesLimits
import Canon.Lemmas.Quasicategory.LeftExactCone

/-!
# Functors with cofiltered elements are left exact

If every finite diagram in the objects under `o` along `F : D ⟶ S` has a cone, the lifts to them
of a finite limit cone of `D` extend from simplicial subsets; so, when every object of `S` is the
colimit of a constant diagram at `o`, the functor `F` preserves finite limits
(Lurie, Higher Topos Theory, 5.3.5.4).

## Main results

* `InfinityCat.isLeftExact_of_finite_cones`: functors with cones on finite diagrams of elements.
* `InfinityCat.exists_comma_to_underObjects`: diagrams in the objects under a vertex lift to the
  comma object.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet

namespace InfinityCat

variable {D S : SSet.{u}}

/-- If every finite diagram in the objects under `o` along `F` has a cone and every object of `S`
is the colimit of a constant diagram at `o`, then `F` preserves finite limits. -/
theorem isLeftExact_of_finite_cones [Quasicategory D] [Quasicategory S] {F : D ⟶ S}
    {o : S _⦋0⦌}
    (hE : ∀ (N : SSet.{u}) [N.Finite] (v : N ⟶ underObjects F o),
      ∃ (y : (underObjects F o) _⦋0⦌) (H : N ⊗ Δ[1] ⟶ underObjects F o),
        ι₀ ≫ H = SSet.const y ∧ ι₁ ≫ H = v)
    (hgen : ∀ x : S _⦋0⦌, ∃ (L : SSet.{u}) (h : L ⊗ Δ[1] ⟶ S),
      ι₀ ≫ h = SSet.const o ∧ InfinityCat.IsColimitCocone h x) :
    IsLeftExact F := by
  rw [isLeftExact_iff_forall_mapsToLimit]
  intro K _ p c hc
  have := quasicategory_coneSpace p
  rw [mapsToLimit_iff_isLimitCone_coneSpaceMap]
  exact isLimitCone_coneSpaceMap_of_liftsCone hgen fun A =>
    liftsCone_of_forall_boundary (fun n => exists_lift_cone_of_finite_cones
      (underObjects.leftFibrations_base F o) hE ((isStronglyFinal_iff_isHomTerminal c).2 hc) _) A

/-- Every map to the objects under a vertex factors through the comma object by a fixed map. -/
theorem exists_comma_to_underObjects (F : D ⟶ S) (o : S _⦋0⦌) :
    ∃ Φ : comma (SSet.const (X := (Δ[0] : SSet.{u})) o) F ⟶ underObjects F o,
      ∀ {N : SSet.{u}} (v : N ⟶ underObjects F o), ∃ v', v' ≫ Φ = v := by
  let f := 𝟙 (comma (SSet.const (X := (Δ[0] : SSet.{u})) o) F)
  let Φ : comma (SSet.const (X := (Δ[0] : SSet.{u})) o) F ⟶ underObjects F o :=
    underObjects.mk (comma.toProd _ F ≫ snd _ _) (commaCylinder f)
      (by rw [ι₀_commaCylinder]; simp only [comp_const])
      (by rw [ι₁_commaCylinder, Category.id_comp, Category.assoc])
  refine ⟨Φ, fun {N} v => ?_⟩
  obtain ⟨v', hv', hv'e⟩ := exists_commaCylinder_eq (p := SSet.const (X := (Δ[0] : SSet.{u})) o)
    (q := F) (CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from N)
      (v ≫ underObjects.base F o)) (underObjects.homotopy v)
    (by rw [(underObjects.homotopy_ends v).1]; simp only [comp_const])
    (by rw [(underObjects.homotopy_ends v).2, lift_snd_assoc])
  refine ⟨v', underObjects.hom_ext ?_ ?_⟩
  · rw [Category.assoc, underObjects.mk_base, reassoc_of% hv'e, lift_snd]
  · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, ← commaCylinder_comp,
      Category.comp_id, hv']

end InfinityCat
