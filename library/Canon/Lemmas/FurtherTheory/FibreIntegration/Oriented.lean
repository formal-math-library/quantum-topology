/-
The actions on the projective line that have an integration along the fibre.
-/
import Canon.Lemmas.FurtherTheory.FibreIntegration.Integration
import Canon.Lemmas.FurtherTheory.FibreIntegration.Orientation
import Canon.Lemmas.MilnorJoin.Vertex

/-!
# Orientation preserving actions

An action on `ℂP^1` has an integration along the fibre exactly when every element fixes the class
of a point, in particular when the group is path connected, as `SO(3)` is.

## Main results

* `FurtherTheory.exists_globalAngular_iff`: angular cochains and orientation.
* `FurtherTheory.exists_isFibreIntegration_iff_preserves`: integrations and orientation.
* `FurtherTheory.existsUnique_isFibreIntegration_of_pathConnected`: path connected groups.
-/

open AlgebraicTopology KhovanovB MulAction Topology Set DirectSum
open scoped LinearAlgebra.Projectivization

noncomputable section

namespace FurtherTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MulAction G (ℙ ℂ (Fin 2 → ℂ))] [ContinuousSMul G (ℙ ℂ (Fin 2 → ℂ))]

/-- An element of the group as a map of the projective line. -/
def actionMap (g : G) : C(ℙ ℂ (Fin 2 → ℂ), ℙ ℂ (Fin 2 → ℂ)) :=
  ⟨fun x => g • x, continuous_const_smul g⟩

omit [IsTopologicalGroup G] in
/-- The inclusion of the fibre at a translate of a point. -/
theorem fibreInclusion_smul (g : G) (e : MilnorJoin.Point G) :
    (fibreInclusion (g • e) : C(ℙ ℂ (Fin 2 → ℂ), borelSpace G (ℙ ℂ (Fin 2 → ℂ)))) =
      (fibreInclusion e).comp (actionMap g⁻¹) :=
  ContinuousMap.ext fun x => by
    change BorelConstruction.mk (g • e) x = BorelConstruction.mk e (g⁻¹ • x)
    rw [← BorelChart.mk_smul_smul g e (g⁻¹ • x), smul_inv_smul]

/-- Every element fixes the class of a point. -/
def PreservesPointClass (G : Type) [Group G] [TopologicalSpace G]
    [MulAction G (ℙ ℂ (Fin 2 → ℂ))] [ContinuousSMul G (ℙ ℂ (Fin 2 → ℂ))] : Prop :=
  ∀ (g : G) w, IsPointClass w → IsPointClass (singularCohomologyB.map ℤ ℤ 2 (actionMap g) w)

/-- An action with a global angular cochain fixes the class of a point. -/
theorem preservesPointClass_of_isGlobalAngular
    {ψ : singularCochain (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ 2} (hψ : IsGlobalAngularCochain ψ) :
    PreservesPointClass G := fun g w hw => by
  obtain ⟨h, hp⟩ := hψ.2 (MilnorJoin.vertex 1)
  obtain ⟨h', hp'⟩ := hψ.2 (g⁻¹ • MilnorJoin.vertex 1)
  have e : singularCochainMap ℤ ℤ 2 (actionMap g)
      (singularCochainMap ℤ ℤ 2 (fibreInclusion (MilnorJoin.vertex 1)) ψ) =
        singularCochainMap ℤ ℤ 2 (fibreInclusion (g⁻¹ • MilnorJoin.vertex 1)) ψ := by
    rw [fibreInclusion_smul, inv_inv, cochainMap_map]
  rw [← existsUnique_isPointClass.unique hp hw, map_classOf _ h e h']
  exact hp'

/-- The class of a point is compatible with the atlas of an orientation preserving action. -/
theorem isCompatible_borelAtlas (hG : PreservesPointClass G)
    {w : singularCohomologyB ℤ (ℙ ℂ (Fin 2 → ℂ)) ℤ 2} (hw : IsPointClass w) :
    (borelAtlas G (ℙ ℂ (Fin 2 → ℂ))).IsCompatible w := fun i j x hi hj => by
  obtain ⟨g, hg⟩ := MilnorJoin.proj_eq_proj_iff.1
    ((BorelChart.normalRep_spec j ⟨x, hj⟩).2.2.trans
      (BorelChart.normalRep_spec i ⟨x, hi⟩).2.2.symm)
  refine ⟨actionMap g⁻¹, ?_, existsUnique_isPointClass.unique (hG _ w hw) hw⟩
  change fibreInclusion (BorelChart.normalRep j ⟨x, hj⟩) = _
  rw [← hg, fibreInclusion_smul]
  rfl

/-- **An action has a global angular cochain exactly when it fixes the class of a point.** -/
theorem exists_globalAngular_iff :
    (∃ ψ : singularCochain (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ 2, IsGlobalAngularCochain ψ) ↔
      PreservesPointClass G := by
  refine ⟨fun ⟨ψ, hψ⟩ => preservesPointClass_of_isGlobalAngular hψ, fun hG => ?_⟩
  obtain ⟨w, e₀, hw, hs⟩ := exists_pointClass_isSphereClass
  obtain ⟨ψ, ε, hA⟩ := (borelAtlas G (ℙ ℂ (Fin 2 → ℂ))).exists_isAngular_of_compatible w hs
    (isCompatible_borelAtlas hG hw)
  refine ⟨ψ, ⟨ε, hA.closed, hA.coboundary⟩, fun e => ?_⟩
  obtain ⟨i, hi⟩ := MilnorJoin.exists_weight_ne_zero e
  have hb : MilnorJoin.proj G e ∈ BorelChart.domain G i := BorelChart.proj_mem_domain_iff.2 hi
  obtain ⟨h, hc⟩ := hA.restrict i ⟨_, hb⟩
  set e' := BorelChart.normalRep i ⟨MilnorJoin.proj G e, hb⟩ with he'
  have hg : e = e.coord i • e' := by
    rw [he', BorelChart.normalRep_proj hi, smul_inv_smul]
  have eq : singularCochainMap ℤ ℤ 2 (actionMap (e.coord i)⁻¹)
      (singularCochainMap ℤ ℤ 2 (fibreInclusion e') ψ) =
        singularCochainMap ℤ ℤ 2 (fibreInclusion e) ψ := by
    rw [cochainMap_map, ← fibreInclusion_smul, ← hg]
  have hc' : singularCochainMap ℤ ℤ 2 (fibreInclusion e) ψ ∈
      singularCocyclesB ℤ (ℙ ℂ (Fin 2 → ℂ)) ℤ 2 := by
    rw [← eq]
    exact (singularCocycleMap ℤ ℤ 2 _ ⟨_, h⟩).2
  refine ⟨hc', ?_⟩
  rw [← map_classOf _ h eq hc', show (Submodule.Quotient.mk ⟨_, h⟩ :
    singularCohomologyB ℤ (ℙ ℂ (Fin 2 → ℂ)) ℤ 2) = w from hc]
  exact hG _ w hw

/-- **An action has an integration along the fibre exactly when it fixes the class of a point,
and then only one.** -/
theorem exists_isFibreIntegration_iff_preserves :
    (∃! f : (⨁ n, singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
      ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n, IsFibreIntegration f) ↔
      PreservesPointClass G := by
  refine ⟨fun h => exists_globalAngular_iff.1 (exists_isFibreIntegration_iff.1 h.exists),
    fun h => ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_globalAngular_iff.2 h
  exact existsUnique_of_isGlobalAngular hψ

omit [IsTopologicalGroup G] in
/-- A path connected group fixes the class of a point. -/
theorem preservesPointClass_of_pathConnected [PathConnectedSpace G] : PreservesPointClass G :=
  fun g w hw => by
  obtain ⟨γ⟩ := PathConnectedSpace.joined g 1
  have hh : (actionMap g).Homotopic (ContinuousMap.id (ℙ ℂ (Fin 2 → ℂ))) :=
    ⟨{ toFun := fun p => γ p.1 • p.2
       continuous_toFun := by fun_prop
       map_zero_left := fun x => by
         change γ 0 • x = g • x
         rw [γ.source]
       map_one_left := fun x => by
         change γ 1 • x = x
         rw [γ.target, one_smul] }⟩
  rw [singularCohomologyB.map_apply_eq_of_homotopic 2 hh, singularCohomologyB.map_id]
  exact hw

/-- **Every path connected group acting on `ℂP^1` has exactly one integration along the fibre.** -/
theorem existsUnique_isFibreIntegration_of_pathConnected [PathConnectedSpace G] :
    ∃! f : (⨁ n, singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
      ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n, IsFibreIntegration f :=
  exists_isFibreIntegration_iff_preserves.2 preservesPointClass_of_pathConnected

end FurtherTheory

end
