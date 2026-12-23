/-
The cohomology ring of `BU(2)`.
-/
import Canon.Lemmas.BorelConstruction.ShortGysin
import Canon.Lemmas.Khovanov.Equivariant.Chern
import Canon.Lemmas.SingularCohomology.GysinPolynomial

/-!
# The cohomology ring of `BU(2)`

The complement of the zero section of the defining representation is the Borel construction of
the punctured plane.  When the cohomology of the latter is polynomial on the Euler class of the
determinant, the Gysin sequence gives `H^*(BU(2)) = ℤ[c₁, c₂]`.

## Main results

* `KhovanovB.bijective_evenEval_chern`.
-/

open AlgebraicTopology MulAction Topology BorelChart OpenCochains

namespace KhovanovB

attribute [local instance] pointAction

/-- The punctured plane in the plane bundle over a point. -/
noncomputable def puncturedInclusion : C(puncturedPlane, PUnit × (Fin 2 → ℂ)) :=
  ⟨fun v => (PUnit.unit, v.1), continuous_const.prodMk continuous_subtype_val⟩

/-- The inclusion is equivariant. -/
theorem puncturedInclusion_smul (g : Matrix.unitaryGroup (Fin 2) ℂ) (v : puncturedPlane) :
    puncturedInclusion (g • v) = g • puncturedInclusion v := rfl

/-- The inclusion is an open embedding. -/
theorem isOpenEmbedding_puncturedInclusion : IsOpenEmbedding puncturedInclusion :=
  (Homeomorph.punitProd (Fin 2 → ℂ)).symm.isOpenEmbedding.comp
    (isOpen_compl_singleton (x := (0 : Fin 2 → ℂ))).isOpenEmbedding_subtypeVal

/-- Its image is the complement of the zero section. -/
theorem range_puncturedInclusion :
    Set.range puncturedInclusion = {p : PUnit × (Fin 2 → ℂ) | p.2 ≠ planeCoord 0} := by
  have h0 : planeCoord 0 = (0 : Fin 2 → ℂ) := by rw [← planeCoordLinear_apply, map_zero]
  ext ⟨u, v⟩
  rw [h0]
  exact ⟨fun ⟨w, hw⟩ => hw ▸ w.2, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩

/-- The Gysin sequence of the defining representation over a point is short exact when every
pull-back to the punctured plane is onto. -/
theorem isShortGysin_planeEuler
    (hsurj : ∀ n, Function.Surjective (singularCohomologyB.map ℤ ℤ n
      (mapSpace (ContinuousMap.const puncturedPlane PUnit.unit)
        (const_unit_smul (X := puncturedPlane))))) :
    IsShortGysin (mapSpace (ContinuousMap.const puncturedPlane PUnit.unit)
      (const_unit_smul (X := puncturedPlane))) (planeEuler PUnit) := by
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (planeThom PUnit)
  have h : HasThomIso (planeProj (Matrix.unitaryGroup (Fin 2) ℂ) PUnit (Fin 2 → ℂ)) (k := 3) η :=
    hasThomIso_of_quadHom fun n =>
      (planeAtlas PUnit isLinearPlane_planeCoord).isExactAt_cone_quadHom η hη n
  refine h.isShortGysin (comp_planeZero isLinearPlane_planeCoord)
    (planeZero_comp_homotopic isLinearPlane_planeCoord)
    (imageHomeomorph isOpenEmbedding_puncturedInclusion puncturedInclusion_smul
      range_puncturedInclusion) (fun y => ?_) hsurj (eulerClass_planeZero η hη)
  obtain ⟨e, v, rfl⟩ := exists_mk y
  rfl

/-- **`H^*(BU(2)) = ℤ[c₁, c₂]`**, from the cohomology of the punctured plane. -/
theorem bijective_evenEval_chern
    (hS : Function.Bijective (Polynomial.aeval (R := ℤ) (DirectSum.of (fun n =>
      singularCohomologyB ℤ (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) puncturedPlane) ℤ n)
        2 (detEuler puncturedPlane)))) :
    Function.Bijective (evenEval ℤ ![2, 4] (even_pair even_two ⟨2, rfl⟩)
      (classPair ℤ chernOne chernTwo)) := by
  set f := mapSpace (ContinuousMap.const puncturedPlane PUnit.unit)
    (const_unit_smul (X := puncturedPlane))
  have hc : singularCohomologyB.map ℤ ℤ 2 f (detEuler PUnit) = detEuler puncturedPlane :=
    map_detEuler _ _
  have h2 : Function.Bijective (evenEval ℤ (σ := Unit) (fun _ => 2) (fun _ => even_two)
      fun _ => singularCohomologyB.map ℤ ℤ 2 f (detEuler PUnit)) := by
    rw [hc]
    exact (bijective_evenEval_unit ℤ even_two _).2 hS
  obtain ⟨hlow, hker, hinj⟩ := isShortGysin_planeEuler
    (surjective_map_of_surjective_evenEval ℤ (fun _ : Unit => 2) (fun _ => even_two) f h2.2)
  have hB := bijective_evenEval_pair ℤ (a := 2) (m := 4) even_two ⟨2, rfl⟩ (by omega)
    (c := detEuler PUnit) hlow hker hinj (by rw [hc]; exact hS)
  have hmap : ∀ P, singularCohomologyRingMap ℤ pointBorel
      (evenEval ℤ ![2, 4] (even_pair even_two ⟨2, rfl⟩)
        (classPair ℤ (detEuler PUnit) (planeEuler PUnit)) P) =
      evenEval ℤ ![2, 4] (even_pair even_two ⟨2, rfl⟩) (classPair ℤ chernOne chernTwo) P :=
    fun P => by
      rw [map_evenEval]
      congr 2
      funext i
      fin_cases i <;> rfl
  have hinv : ∀ P, singularCohomologyRingMap ℤ (borelProjection PUnit)
      (evenEval ℤ ![2, 4] (even_pair even_two ⟨2, rfl⟩) (classPair ℤ chernOne chernTwo) P) =
      evenEval ℤ ![2, 4] (even_pair even_two ⟨2, rfl⟩)
        (classPair ℤ (detEuler PUnit) (planeEuler PUnit)) P := fun P => by
    rw [map_evenEval]
    congr 2
    funext i
    fin_cases i
    exacts [map_borelProjection_map _, map_borelProjection_map _]
  refine ⟨fun P P' h => hB.1 ?_, fun a => ?_⟩
  · rw [← hinv, h, hinv]
  · obtain ⟨P, hP⟩ := hB.2 (singularCohomologyRingMap ℤ (borelProjection PUnit) a)
    refine ⟨P, ?_⟩
    rw [← hmap, hP]
    refine DFinsupp.ext fun n => ?_
    rw [singularCohomologyRingMap_apply, singularCohomologyRingMap_apply, map_pointBorel_map]

end KhovanovB
