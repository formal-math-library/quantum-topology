import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedLoops.Transfer

/-!
# Two loops of rigidified families at a constant one

Let `G` be the loops of `W` at a section and `u` a map from `G` to `W'` that is a weak equivalence
on the fibres.  Two families in `W'` over a vertex with the value of the section at the rigidifying
point and not in one component give two loops of rigidified families at the constant one that are
not in one component.

## Main results

* `InfinityCat.mappingFibration.not_subsingleton_π₀_loops_rigidified`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet hiding IsWeakEquivalence
open SSet.modelCategoryQuillen HomotopicalAlgebra HigherCat InfinityCat.mapOver

noncomputable section

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}} [Quasicategory S] {N W W' T : Over S}

/-- **Two loops of rigidified families at a constant one.** -/
theorem not_subsingleton_π₀_loops_rigidified (hW : leftFibrations W.hom)
    (hT : leftFibrations T.hom) (hW' : leftFibrations W'.hom) (π : T ⟶ W)
    (τ : Over.mk (𝟙 S) ⟶ T) (σ : Over.mk (𝟙 S) ⟶ N)
    (u : pathFibreProduct (τ ≫ π) (τ ≫ π) ⟶ W')
    (hu : ∀ a : S _⦋0⦌, HigherCat.IsWeakEquivalence
      (pullbackFibreMap u.left (Over.w u) (SSet.const (X := Δ[0]) a)))
    {s : S _⦋0⦌} (hT₀ : HigherCat.IsWeakEquivalence
      (toUnit (pullback T.hom (SSet.const (X := Δ[0]) s))))
    {v v' : (pullback (mappingFibration N W').hom (SSet.const (X := Δ[0]) s)) _⦋0⦌}
    (hv : SSet.mapπ₀ (pullbackFibreMap (evalSection σ W').left (Over.w _) _) (π₀.mk v) =
      π₀.mk (SSet.yonedaEquiv (sectionFibrePoint (reflLoopsSection (τ ≫ π) ≫ u) s)))
    (hv' : SSet.mapπ₀ (pullbackFibreMap (evalSection σ W').left (Over.w _) _) (π₀.mk v') =
      π₀.mk (SSet.yonedaEquiv (sectionFibrePoint (reflLoopsSection (τ ≫ π) ≫ u) s)))
    (hne : π₀.mk v ≠ π₀.mk v') :
    ¬Subsingleton (π₀ (hoPullback (sectionFibrePoint (constantsRigidSection π τ σ) s)
      (sectionFibrePoint (constantsRigidSection π τ σ) s))) := by
  let g := τ ≫ π
  have hS : leftFibrations (Over.mk (𝟙 S)).hom :=
    MorphismProperty.id_mem SSet.leftHornInclusions.rlp _
  have hG := pathFibreProduct.leftFibrations_hom g g hS hS hW
  have hM := mappingFibration.leftFibrations_hom (N := N) hW
  have hMG := mappingFibration.leftFibrations_hom (N := N) hG
  have hMW := mappingFibration.leftFibrations_hom (N := N) hW'
  obtain ⟨Φ, Ψ, hΦ, hΨ, hsq, href⟩ := exists_loops_constantFamilyPoint g σ s
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW s
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW' s
  have := InfinityCat.kanComplex_fibre_of_leftFibration hM s
  have := InfinityCat.kanComplex_fibre_of_leftFibration hG s
  have := InfinityCat.kanComplex_fibre_of_leftFibration hMG s
  have := InfinityCat.kanComplex_fibre_of_leftFibration hMW s
  have := fibration_pullbackFibreMap_evalSection (N := N) (W := W) s σ hW
  let r := sectionFibrePoint (reflLoopsSection g) s
  have hus : HigherCat.IsWeakEquivalence (pullbackFibreMap (postcomp N u).left (Over.w _)
      (SSet.const (X := Δ[0]) s)) :=
    (mapOver.isWeakEquivalence_postcomp_const_iff s _ _).1
      (isWeakEquivalence_postcomp_postcomp hG hW' u hu (Over.mk (SSet.const (X := Δ[0]) s)))
  -- the families of loops as loops at the constant family
  have hloop : ∀ v, SSet.mapπ₀ (pullbackFibreMap (evalSection σ W').left (Over.w _) _)
        (π₀.mk v) = π₀.mk (SSet.yonedaEquiv (sectionFibrePoint (reflLoopsSection g ≫ u) s)) →
      ∃ a b, SSet.mapπ₀ (pullbackFibreMap (postcomp N u).left (Over.w _) _) (π₀.mk b) = π₀.mk v ∧
        SSet.mapπ₀ Φ (π₀.mk b) = π₀.mk a ∧
        SSet.mapπ₀ (hoPullback.map (𝟙 Δ[0]) (𝟙 Δ[0]) _
          ((constantFamilyPoint_evalSection g σ s).trans (Category.id_comp _).symm)
          ((constantFamilyPoint_evalSection g σ s).trans (Category.id_comp _).symm))
          (π₀.mk a) = π₀.mk (SSet.yonedaEquiv (r ≫ Ψ)) := by
    intro v hv
    obtain ⟨b, hb⟩ := hus.bijective_mapπ₀.2 (π₀.mk v)
    obtain ⟨b, rfl⟩ := π₀.mk_surjective b
    have hr : SSet.mapπ₀ (pullbackFibreMap (evalSection σ (pathFibreProduct g g)).left
        (Over.w _) _) (π₀.mk b) = π₀.mk (SSet.yonedaEquiv r) := by
      refine (hu s).bijective_mapπ₀.1 ?_
      rw [← SSet.mapπ₀_comp_apply,
        ← pathFibreProduct.fibreMap_comm (postcomp_comp_evalSection σ u) s,
        SSet.mapπ₀_comp_apply, hb, hv, SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp,
        sectionFibrePoint_comp]
    refine ⟨_, b, hb, SSet.mapπ₀_mk Φ b, ?_⟩
    rw [← SSet.mapπ₀_mk Φ b, ← SSet.mapπ₀_comp_apply, hsq, SSet.mapπ₀_comp_apply, hr,
      SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp]
  obtain ⟨a, b, hb, hab, ha⟩ := hloop v hv
  obtain ⟨a', b', hb', hab', ha'⟩ := hloop v' hv'
  refine pathFibreProduct.not_subsingleton_π₀_loops_of_point hM hW hT (evalSection σ W) π s hT₀
    (constantFamilyPoint g s) (sectionFibrePoint τ s) (constantFamilyPoint_evalSection g σ s) ?_
    (r ≫ Ψ) ((Category.assoc _ _ _).trans href) ha ha' (fun h => hne ?_) _
    (sectionFibrePoint_constantsRigidSection_fst π τ σ s) ?_
    (sectionFibrePoint_ofPath_path s _ _ g _ _ _)
  · refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullbackFibreMap_fst, sectionFibrePoint, sectionFibrePoint,
      pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc]
    rfl
  · have e : π₀.mk b = π₀.mk b' := (HigherCat.isWeakEquivalence_of_isIso Φ).bijective_mapπ₀.1
      (hab.trans (h.trans hab'.symm))
    rw [← hb, ← hb', e]
  · rw [sectionFibrePoint_comp, constantsRigidSection, pathFibreProduct.ofPath_snd]

end InfinityCat.mappingFibration

end
