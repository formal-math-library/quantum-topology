import Canon.Lemmas.HigherCat.ConnectedFibreComponents
import Canon.Lemmas.InfinityCat.FibreRetraction
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedLoops.ConstantClasses
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedLoops.Transfer

/-!
# Points over a cylinder from families over it

A left fibration is a retract of the families valued in it: constants, then evaluation.  So when
the families over a cylinder that end at the constant family of a section form a connected space,
a point over the cylinder that ends in the component of the value of the section is in the
component of the values of the section.

## Main results

* `HigherCat.π₀_mk_eq_of_subsingleton_fibre`
* `InfinityCat.mappingFibration.π₀_mk_eq_sectionCylinderPoint_of_end`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet hiding IsWeakEquivalence
open SSet.modelCategoryQuillen HomotopicalAlgebra HigherCat InfinityCat.mapOver

noncomputable section

namespace HigherCat

/-- Points of a fibration over one component are in one component when the fibre over a point of
it is connected. -/
theorem π₀_mk_eq_of_subsingleton_fibre {E B : SSet.{u}} [SSet.KanComplex E] [SSet.KanComplex B]
    (p : E ⟶ B) [Fibration p] {b : B _⦋0⦌}
    [Subsingleton (π₀ (pullback p (SSet.const (X := Δ[0]) b)))] {x y : E _⦋0⦌}
    (hx : π₀.mk (p.app _ x) = π₀.mk b) (hy : π₀.mk (p.app _ y) = π₀.mk b) :
    π₀.mk x = π₀.mk y := by
  have point : ∀ x : E _⦋0⦌, π₀.mk (p.app _ x) = π₀.mk b →
      ∃ z, π₀.mk x = SSet.mapπ₀ (pullback.fst p (SSet.const (X := Δ[0]) b)) (π₀.mk z) := by
    intro x hx
    obtain ⟨d⟩ := nonempty_edge_of_π₀_mk_eq _ hx
    obtain ⟨w, hw, ⟨d'⟩⟩ := SSet.exists_edge_over_of_fibration p x d
    refine ⟨SSet.yonedaEquiv (pullback.lift (SSet.const w) (𝟙 _)
      (by rw [SSet.const_comp, hw, Category.id_comp])), ?_⟩
    rw [SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
    exact π₀.sound d'
  obtain ⟨z, hz⟩ := point x hx
  obtain ⟨z', hz'⟩ := point y hy
  rw [hz, hz', Subsingleton.elim (π₀.mk z) (π₀.mk z')]

end HigherCat

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}} [Quasicategory S] {N W : Over S}

/-- **Points over a cylinder that end at a value of a section are values of it**, when families
over the cylinder that end at the constant one form a connected space. -/
theorem π₀_mk_eq_sectionCylinderPoint_of_end (hW : leftFibrations W.hom)
    (σ₀ : Over.mk (𝟙 S) ⟶ N) (g : Over.mk (𝟙 S) ⟶ W) {t : S _⦋0⦌}
    {K : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ S} (h₁ : ι₁ ≫ K = SSet.const t)
    [Subsingleton (π₀ (pullback (mapOver.precomp ι₁ h₁ (mappingFibration N W).hom)
      (SSet.const (X := Δ[0])
        (sectionCylinderPoint (constantsSection N g) (SSet.const (X := Δ[0]) t)))))]
    (x : (mapOver K W.hom) _⦋0⦌)
    (hx : π₀.mk ((mapOver.precomp ι₁ h₁ W.hom).app _ x) =
      π₀.mk (sectionCylinderPoint g (SSet.const (X := Δ[0]) t))) :
    π₀.mk x = π₀.mk (sectionCylinderPoint g K) := by
  obtain ⟨σ', hσ⟩ := exists_uncurry_eq_fst N W hW
  have hM := leftFibrations_hom (N := N) hW
  have := hM.kanComplex_mapOver K
  have := hM.kanComplex_mapOver (SSet.const t : Δ[0] ⟶ S)
  have : Mono (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ _ ⊗ Δ[1]) := mono_of_mono_fac (SSet.ι₁_fst _)
  have := hM.fibration_precomp (ι₁ : (Δ[0] : SSet.{u}) ⟶ _ ⊗ Δ[1]) h₁
  have hid : σ' ≫ evalSection σ₀ W = 𝟙 W := by
    refine Over.OverMorphism.ext ((comp_evalSection_left σ₀ σ').trans ?_)
    rw [hσ]
    exact pullback.lift_fst _ _ _
  let P := mapOver.precomp ι₁ h₁ (mappingFibration N W).hom
  let A {L : SSet.{u}} (q : L ⟶ S) := mapOver.postcomp q σ'.left (Over.w σ')
  let E := mapOver.postcomp K (evalSection σ₀ W).left (Over.w (evalSection σ₀ W))
  let cM := constantsSection N g
  let c := sectionCylinderPoint cM (SSet.const (X := Δ[0]) t)
  have hend : π₀.mk ((A _).app _ (sectionCylinderPoint g (SSet.const (X := Δ[0]) t))) =
      π₀.mk c := by
    refine (HigherCat.isWeakEquivalence_of_isIso (pointIso _ t).hom).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, postcomp_sectionCylinderPoint,
      pointIso_hom_sectionCylinderPoint, pointIso_hom_sectionCylinderPoint,
      sectionFibrePoint_constantsSection, ← sectionFibrePoint_comp]
    rw [SSet.yonedaEquiv_comp]
    exact π₀_mk_constantFamilyPoint_eq hW hσ g t
  have hy : π₀.mk ((A K).app _ x) = π₀.mk (sectionCylinderPoint cM K) := by
    refine π₀_mk_eq_of_subsingleton_fibre P (b := c) ?_
      (congrArg π₀.mk (precomp_sectionCylinderPoint cM ι₁ h₁))
    refine Eq.trans ?_ ((congrArg (SSet.mapπ₀ (A _)) hx).trans ((SSet.mapπ₀_mk _ _).trans hend))
    exact (congrArg π₀.mk (congrArg (fun m => m.app (op ⦋0⦌) x)
      (mapOver.postcomp_precomp ι₁ h₁ σ'.left (Over.w σ')))).trans (SSet.mapπ₀_mk _ _).symm
  have h := congrArg (SSet.mapπ₀ E) hy
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, postcomp_sectionCylinderPoint,
    constantsSection_evalSection] at h
  refine Eq.trans ?_ h
  refine congrArg π₀.mk (Subtype.ext ?_)
  change x.1 = (x.1 ≫ σ'.left) ≫ (evalSection σ₀ W).left
  rw [Category.assoc, ← Over.comp_left, hid]
  exact (Category.comp_id _).symm

end InfinityCat.mappingFibration

end
