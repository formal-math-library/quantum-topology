/-
The Chern classes of the defining representation of `U(2)`.
-/
import Canon.Khovanov.UniversalFrobenius.Equivariant
import Canon.Lemmas.BorelConstruction.UnitaryRepresentation
import Canon.Lemmas.Khovanov.Equivariant.Bundles

/-!
# The Chern classes of the defining representation

`EU(2) ×_{U(2)} pt` is `BU(2)`, so the Chern classes exist and are unique, and their pull-backs to
the Borel construction of every space are the Euler classes of the determinant and of the plane.

## Main definitions

* `KhovanovB.chernOne`, `KhovanovB.chernTwo`.

## Main results

* `KhovanovB.isUnitaryChernClasses_iff`, `KhovanovB.isQuotientChernClass_iff`.
* `KhovanovB.map_borelProjection_chernOne`, `KhovanovB.map_borelProjection_chernTwo`.
-/

open AlgebraicTopology MulAction Topology Bundle BorelChart
open scoped LinearAlgebra.Projectivization

namespace KhovanovB

attribute [local instance] pointAction

/-- `BU(2)` as the Borel construction of a point. -/
noncomputable def pointBorel :
    C(MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ),
      borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) PUnit) where
  toFun := Quotient.lift (fun e => BorelConstruction.mk e PUnit.unit) fun e e' h => by
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 h
    exact mk_smul_smul g e' PUnit.unit
  continuous_toFun :=
    (continuous_mk.comp (continuous_id.prodMk continuous_const)).quotient_lift _

/-- The projection inverts it. -/
theorem borelProjection_comp_pointBorel :
    (borelProjection PUnit).comp pointBorel = ContinuousMap.id _ := by
  ext b
  induction b using Quotient.inductionOn with
  | _ e => rfl

/-- It inverts the projection. -/
theorem pointBorel_comp_borelProjection :
    pointBorel.comp (borelProjection PUnit) = ContinuousMap.id _ := by
  ext y
  obtain ⟨e, x, rfl⟩ := exists_mk y
  rfl

/-- A class of `BU(2)` is fixed by its class on the Borel construction of a point. -/
theorem map_pointBorel_map {n : ℕ}
    (c : singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n) :
    singularCohomologyB.map ℤ ℤ n pointBorel
      (singularCohomologyB.map ℤ ℤ n (borelProjection PUnit) c) = c := by
  rw [singularCohomologyB.map_map, borelProjection_comp_pointBorel, singularCohomologyB.map_id]
  rfl

/-- A class on the Borel construction of a point is fixed by its class of `BU(2)`. -/
theorem map_borelProjection_map {n : ℕ}
    (c : singularCohomologyB ℤ (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) PUnit) ℤ n) :
    singularCohomologyB.map ℤ ℤ n (borelProjection PUnit)
      (singularCohomologyB.map ℤ ℤ n pointBorel c) = c := by
  rw [singularCohomologyB.map_map, pointBorel_comp_borelProjection, singularCohomologyB.map_id]
  rfl

/-- The first Chern class of the defining representation. -/
noncomputable def chernOne :
    singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ 2 :=
  singularCohomologyB.map ℤ ℤ 2 pointBorel (detEuler PUnit)

/-- The second Chern class of the defining representation. -/
noncomputable def chernTwo :
    singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ 4 :=
  singularCohomologyB.map ℤ ℤ 4 pointBorel (planeEuler PUnit)

/-- **The Chern classes exist and are unique.** -/
theorem isUnitaryChernClasses_iff
    (c₁ : singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ 2)
    (c₂ : singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ 4) :
    IsUnitaryChernClasses c₁ c₂ ↔ c₁ = chernOne ∧ c₂ = chernTwo := by
  refine Iff.trans (and_congr (isEulerClass_unitaryDetRep_iff PUnit _)
    (isEulerClass_unitaryRep_iff _)) ⟨fun h => ?_, ?_⟩
  · exact ⟨(map_pointBorel_map c₁).symm.trans (congrArg _ h.1),
      (map_pointBorel_map c₂).symm.trans (congrArg _ h.2)⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨map_borelProjection_map _, map_borelProjection_map _⟩

/-- The first Chern class of the quotient is its Euler class. -/
theorem isQuotientChernClass_iff (q : singularCohomologyB ℤ
    (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ 2) :
    IsQuotientChernClass q ↔ q = quotientEuler :=
  quotientCover.isEulerClass_iff q

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction (Matrix.unitaryGroup (Fin 2) ℂ) X] [MulAction (Matrix.unitaryGroup (Fin 2) ℂ) Y]
  [ContinuousSMul (Matrix.unitaryGroup (Fin 2) ℂ) X]
  [ContinuousSMul (Matrix.unitaryGroup (Fin 2) ℂ) Y]

/-- The Euler class of the determinant is natural in the space. -/
theorem map_detEuler (f : C(Y, X))
    (hf : ∀ (g : Matrix.unitaryGroup (Fin 2) ℂ) y, f (g • y) = g • f y) :
    singularCohomologyB.map ℤ ℤ 2 (mapSpace f hf) (detEuler X) = detEuler Y := by
  have hz : Continuous fun z : TotalSpace ℂ (detBundle Y).Fiber => (z.proj, z.snd) :=
    continuous_induced_dom (f := GVectorBundle.totalSpaceProd Y (Fin 1 → ℂ))
  let F : C(TotalSpace ℂ (detBundle Y).Fiber, TotalSpace ℂ (detBundle X).Fiber) :=
    ⟨fun z => ⟨f z.proj, z.snd⟩,
      (continuous_induced_rng (f := GVectorBundle.totalSpaceProd X (Fin 1 → ℂ))).2
        ((f.continuous.prodMap continuous_id).comp hz)⟩
  have hF : ∀ (g : Matrix.unitaryGroup (Fin 2) ℂ) z, F (g • z) = g • F z := fun g z =>
    congrArg (fun x => (⟨x, GVectorBundle.unitaryDetRep 2 g z.snd⟩ :
      TotalSpace ℂ (detBundle X).Fiber)) (hf g z.proj)
  exact BorelChart.map_euler (detBundle X).projMap_smul LineCover.smul_mem_iff
    (detCover X).isLinear_atlas (detBundle Y).projMap_smul LineCover.smul_mem_iff
    (detCover Y).isLinear_atlas
    (fun i x => ⟨i, ⟨f x.1, trivial⟩, 1, one_ne_zero, ContinuousMap.ext fun z => by
      simp only [ContinuousMap.comp_apply, OpenCochains.scalarMap]
      change _ = (detCover X).atlas.fibre i _ (1 * z)
      rw [one_mul]
      rfl⟩)
    hF (fun _ hz => hz) hf fun _ => rfl

omit [ContinuousSMul (Matrix.unitaryGroup (Fin 2) ℂ) X] in
/-- The map to a point is equivariant. -/
theorem const_unit_smul (g : Matrix.unitaryGroup (Fin 2) ℂ) (x : X) :
    ContinuousMap.const X PUnit.unit (g • x) = g • ContinuousMap.const X PUnit.unit x := rfl

/-- The projection through the Borel construction of a point. -/
theorem borelProjection_eq (X : Type) [TopologicalSpace X]
    [MulAction (Matrix.unitaryGroup (Fin 2) ℂ) X]
    [ContinuousSMul (Matrix.unitaryGroup (Fin 2) ℂ) X] :
    borelProjection X = (borelProjection PUnit).comp
      (mapSpace (ContinuousMap.const X PUnit.unit) (const_unit_smul (X := X))) := by
  ext y
  obtain ⟨e, x, rfl⟩ := exists_mk y
  rfl

variable (X)

/-- The pull-back of the first Chern class is the Euler class of the determinant. -/
theorem map_borelProjection_chernOne :
    singularCohomologyB.map ℤ ℤ 2 (borelProjection X) chernOne = detEuler X := by
  rw [borelProjection_eq, ← singularCohomologyB.map_map, chernOne, map_borelProjection_map,
    map_detEuler]

/-- The pull-back of the second Chern class is the Euler class of the plane. -/
theorem map_borelProjection_chernTwo :
    singularCohomologyB.map ℤ ℤ 4 (borelProjection X) chernTwo = planeEuler X := by
  rw [borelProjection_eq, ← singularCohomologyB.map_map, chernTwo, map_borelProjection_map,
    map_planeEuler]

end KhovanovB
