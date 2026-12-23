import Canon.Lemmas.InfinityCat.PathFibreProduct.RigidifiedLoops
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedLoops.Transport

/-!
# Connected loops of rigidified families at a constant one

Let `π : T → W` have a contractible fibre over the start of an edge, `τ` a section of `T` and `G`
the loops of `W` at its image.  The families in `W` rigidified at a section have connected loops at
the constant family when the families in `G` over the edge that end at the constant one form a
connected space, evaluation of those over the end has trivial kernel and `G` has connected loops.

## Main results

* `InfinityCat.mappingFibration.constantsRigidSection`: constant families with their rigidification.
* `InfinityCat.mappingFibration.subsingleton_π₀_loops_rigidified`
* `InfinityCat.mappingFibration.constantFamilyPoint_precomp`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet hiding IsWeakEquivalence
open SSet.modelCategoryQuillen HomotopicalAlgebra HigherCat InfinityCat.mapOver

noncomputable section

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}} {N N' W T : Over S}

/-- Postcomposition commutes with restriction. -/
theorem postcomp_comm_precomp {W' : Over S} (j : N' ⟶ N) (g : W' ⟶ W) :
    postcomp N g ≫ precomp j W = precomp j W' ≫ postcomp N' g :=
  Over.OverMorphism.ext (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    congrArg (MappingSimplex.mk _) (Category.assoc _ _ _).symm))

/-- Constant families restrict to constant families. -/
theorem constantFamilyPoint_precomp (g : Over.mk (𝟙 S) ⟶ W) (j : N' ⟶ N) (s : S _⦋0⦌) :
    constantFamilyPoint (N := N) g s ≫ pullbackFibreMap (precomp j W).left (Over.w _) _ =
      constantFamilyPoint (N := N') g s := by
  rw [constantFamilyPoint, Category.assoc,
    pathFibreProduct.fibreMap_comm (postcomp_comm_precomp j g) s, constantFamilyPoint,
    ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  rw [← cancel_mono (stdSimplex.isTerminalObj₀.from
    (pullback (mappingFibration N' (Over.mk (𝟙 S))).hom (SSet.const (X := Δ[0]) s)))]
  exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Constant families as sections restrict to constant families. -/
theorem constantsSection_precomp (g : Over.mk (𝟙 S) ⟶ W) (j : N' ⟶ N) :
    constantsSection N g ≫ precomp j W = constantsSection N' g := by
  rw [constantsSection, ← ofAdjunct_precomp]
  refine congrArg ofAdjunct (Over.OverMorphism.ext ?_)
  rw [Over.comp_left, arrowsOutMap_left]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ g.left) (ArrowRetraction.endMap_hom (Over.mk (𝟙 S)).hom j.left (Over.w j)))

/-- The constant families of the image of a section, rigidified by it and the constant path. -/
def constantsRigidSection (π : T ⟶ W) (τ : Over.mk (𝟙 S) ⟶ T) (σ : Over.mk (𝟙 S) ⟶ N) :
    Over.mk (𝟙 S) ⟶ pathFibreProduct (evalSection σ W) π :=
  pathFibreProduct.ofPath (constantsSection N (τ ≫ π)) τ (fst _ _ ≫ (τ ≫ π).left)
    (by rw [Category.assoc, Over.w (τ ≫ π)])
    (by rw [ι₀_fst_assoc]; exact (congrArg (fun m => m.left)
      (constantsSection_evalSection (τ ≫ π) σ)).symm)
    (by rw [ι₁_fst_assoc]; rfl)

/-- The family of a rigidified constant family is the constant one. -/
theorem sectionFibrePoint_constantsRigidSection_fst (π : T ⟶ W) (τ : Over.mk (𝟙 S) ⟶ T)
    (σ : Over.mk (𝟙 S) ⟶ N) (s : S _⦋0⦌) :
    sectionFibrePoint (constantsRigidSection π τ σ) s ≫
        pullbackFibreMap (pathFibreProduct.fst _ _).left (Over.w _) _ =
      constantFamilyPoint (τ ≫ π) s := by
  rw [sectionFibrePoint_comp, constantsRigidSection, pathFibreProduct.ofPath_fst,
    sectionFibrePoint_constantsSection]

/-- **Connected loops of rigidified families at a constant one.** -/
theorem subsingleton_π₀_loops_rigidified [Quasicategory S] (hW : leftFibrations W.hom)
    (hT : leftFibrations T.hom) (π : T ⟶ W) (τ : Over.mk (𝟙 S) ⟶ T) (σ : Over.mk (𝟙 S) ⟶ N)
    (cM : Over.mk (𝟙 S) ⟶ mappingFibration N (pathFibreProduct (τ ≫ π) (τ ≫ π)))
    {s t : S _⦋0⦌} (hT₀ : HigherCat.IsWeakEquivalence
      (toUnit (pullback T.hom (SSet.const (X := Δ[0]) s))))
    {K : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ S} (h₀ : ι₀ ≫ K = SSet.const s)
    (h₁ : ι₁ ≫ K = SSet.const t)
    (hC : Subsingleton (π₀ (hoPullback (sectionFibrePoint (reflLoopsSection (τ ≫ π)) s)
      (sectionFibrePoint (reflLoopsSection (τ ≫ π)) s))))
    (ht : ∀ v : (pullback (mappingFibration N (pathFibreProduct (τ ≫ π) (τ ≫ π))).hom
        (SSet.const (X := Δ[0]) t)) _⦋0⦌,
      SSet.mapπ₀ (pullbackFibreMap (evalSection σ (pathFibreProduct (τ ≫ π) (τ ≫ π))).left
          (Over.w _) _) (π₀.mk v) =
        π₀.mk (SSet.yonedaEquiv (sectionFibrePoint (reflLoopsSection (τ ≫ π)) t)) →
      π₀.mk v = π₀.mk (SSet.yonedaEquiv (sectionFibrePoint cM t)))
    [Subsingleton (π₀ (pullback
      (mapOver.precomp ι₁ h₁ (mappingFibration N (pathFibreProduct (τ ≫ π) (τ ≫ π))).hom)
      (SSet.const (X := Δ[0]) (sectionCylinderPoint cM (SSet.const (X := Δ[0]) t)))))] :
    Subsingleton (π₀ (hoPullback (sectionFibrePoint (constantsRigidSection π τ σ) s)
      (sectionFibrePoint (constantsRigidSection π τ σ) s))) := by
  let g := τ ≫ π
  have hS : leftFibrations (Over.mk (𝟙 S)).hom :=
    MorphismProperty.id_mem SSet.leftHornInclusions.rlp _
  have hG := pathFibreProduct.leftFibrations_hom g g hS hS hW
  have hMG := mappingFibration.leftFibrations_hom (N := N) hG
  have hM := mappingFibration.leftFibrations_hom (N := N) hW
  obtain ⟨Φ, Ψ, hΦ, hΨ, hsq, href⟩ := exists_loops_constantFamilyPoint g σ s
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW s
  have := InfinityCat.kanComplex_fibre_of_leftFibration hM s
  have := InfinityCat.kanComplex_fibre_of_leftFibration hG s
  have := InfinityCat.kanComplex_fibre_of_leftFibration hMG s
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_hoPullback (sectionFibrePoint g s) (sectionFibrePoint g s)
  have := kanComplex_hoPullback (constantFamilyPoint (N := N) g s)
    (constantFamilyPoint (N := N) g s)
  have := fibration_pullbackFibreMap_evalSection (N := N) (W := W) s σ hW
  let r := sectionFibrePoint (reflLoopsSection g) s
  refine pathFibreProduct.subsingleton_π₀_loops_of_point hM hW hT (evalSection σ W) π s hT₀
    (constantFamilyPoint g s) (sectionFibrePoint τ s) (constantFamilyPoint_evalSection g σ s) ?_
    (r ≫ Ψ) ((Category.assoc _ _ _).trans href) ?_ ?_ _
    (sectionFibrePoint_constantsRigidSection_fst π τ σ s) ?_
    (sectionFibrePoint_ofPath_path s _ _ g _ _ _)
  · refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullbackFibreMap_fst, sectionFibrePoint, sectionFibrePoint,
      pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc]
    rfl
  · exact (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (f := r) (g := r)
      (isWeakEquivalence_id _) (isWeakEquivalence_id _) (HigherCat.isWeakEquivalence_of_isIso Ψ)
      (Category.id_comp _).symm (Category.id_comp _).symm).bijective_mapπ₀.2.subsingleton
  · intro v v' hv hv'
    obtain ⟨a, ha⟩ := (HigherCat.isWeakEquivalence_of_isIso Φ).bijective_mapπ₀.2 (π₀.mk v)
    obtain ⟨a, rfl⟩ := π₀.mk_surjective a
    obtain ⟨a', ha'⟩ := (HigherCat.isWeakEquivalence_of_isIso Φ).bijective_mapπ₀.2 (π₀.mk v')
    obtain ⟨a', rfl⟩ := π₀.mk_surjective a'
    have hev : ∀ b, SSet.mapπ₀ (hoPullback.map (𝟙 Δ[0]) (𝟙 Δ[0]) _
          ((constantFamilyPoint_evalSection g σ s).trans (Category.id_comp _).symm)
          ((constantFamilyPoint_evalSection g σ s).trans (Category.id_comp _).symm))
          (SSet.mapπ₀ Φ (π₀.mk b)) = π₀.mk (SSet.yonedaEquiv (r ≫ Ψ)) →
        SSet.mapπ₀ (pullbackFibreMap (evalSection σ (pathFibreProduct g g)).left (Over.w _) _)
          (π₀.mk b) = π₀.mk (SSet.yonedaEquiv r) := fun b hb => by
      refine (HigherCat.isWeakEquivalence_of_isIso Ψ).bijective_mapπ₀.1 ?_
      rw [← SSet.mapπ₀_comp_apply, ← hsq, SSet.mapπ₀_comp_apply, hb, SSet.mapπ₀_mk,
        ← SSet.yonedaEquiv_comp]
    rw [← ha, ← ha']
    rw [← ha] at hv
    rw [← ha'] at hv'
    exact congrArg _ (π₀_mk_eq_of_transport (evalSection σ _) cM (reflLoopsSection g) hMG hG h₀ h₁
      ht a a' (hev a hv) (hev a' hv'))
  · rw [sectionFibrePoint_comp, constantsRigidSection, pathFibreProduct.ofPath_snd]

end InfinityCat.mappingFibration

end
