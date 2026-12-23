/-
Integration along the fibre when the class of a point extends to the total space.
-/
import Canon.Lemmas.FurtherTheory.FibreIntegration.Linear
import Canon.Lemmas.FurtherTheory.FibreIntegration.Orientation
import Canon.Lemmas.Khovanov.Equivariant.PointClass
import Canon.Lemmas.OpenCochains.SectionClass

/-!
# A class that restricts to the class of a point

A class of degree two that restricts to the class of a point on every fibre, such as the Chern
class of the quotient bundle for `U(2)`, has representatives that are global angular cochains, and
integration along the fibre takes it to `1`.  For any oriented action the value of an integration
on a class of degree two is the multiple of the class of a point that it is on each fibre.

## Main results

* `FurtherTheory.isGlobalAngularCochain_of_class`: its representatives are angular.
* `FurtherTheory.apply_pullback_add_mul_class`: integration takes the coefficient of the class.
* `FurtherTheory.existsUnique_isFibreIntegration`: the case of `U(2)`.
* `FurtherTheory.existsUnique_isFibreIntegration_of_subsingleton`: a group with one element.
* `FurtherTheory.map_const_apply_two`: the values in degree two.
-/

open AlgebraicTopology KhovanovB MulAction Topology Set DirectSum OpenCochains
open scoped LinearAlgebra.Projectivization

noncomputable section

namespace FurtherTheory

/-- A cochain of degree two pulled back along a constant map is a cocycle of the zero class. -/
theorem exists_classOf_const_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y₀ : Y) (b : singularCochain Y ℤ 2) :
    ∃ h : singularCochainMap ℤ ℤ 2 (ContinuousMap.const X y₀) b ∈ singularCocyclesB ℤ X ℤ 2,
      (Submodule.Quotient.mk ⟨_, h⟩ : singularCohomologyB ℤ X ℤ 2) = 0 := by
  have e : singularCochainMap ℤ ℤ 2 (ContinuousMap.const X PUnit.unit.{1})
      (singularCochainMap ℤ ℤ 2 (ContinuousMap.const PUnit.{1} y₀) b) =
        singularCochainMap ℤ ℤ 2 (ContinuousMap.const X y₀) b :=
    cochainMap_map _ _ _ _
  have hc : singularCochainMap ℤ ℤ 2 (ContinuousMap.const PUnit.{1} y₀) b ∈
      singularCocyclesB ℤ PUnit.{1} ℤ 2 :=
    mem_singularCocycles_iff.2 (singularCoboundary_two_point _)
  have h : singularCochainMap ℤ ℤ 2 (ContinuousMap.const X y₀) b ∈ singularCocyclesB ℤ X ℤ 2 := by
    rw [← e]
    exact (singularCocycleMap ℤ ℤ 2 _ ⟨_, hc⟩).2
  have := subsingleton_singularCohomology_of_subsingleton ℤ PUnit.{1} ℤ (n := 2) (by omega)
  exact ⟨h, (map_classOf _ hc e h).symm.trans
    ((congrArg _ (@Subsingleton.elim (singularCohomologyB ℤ PUnit.{1} ℤ 2) this _ 0)).trans
      (map_zero _))⟩

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MulAction G (ℙ ℂ (Fin 2 → ℂ))] [ContinuousSMul G (ℙ ℂ (Fin 2 → ℂ))]
  {q : singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ 2}
  {f : (⨁ n, singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
    ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n}

/-- A representative of a class that restricts to the class of a point on every fibre is a global
angular cochain. -/
theorem isGlobalAngularCochain_of_class
    (φ : singularCocyclesB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ 2)
    (hφ : ∀ e : MilnorJoin.Point G,
      IsPointClass (singularCohomologyB.map ℤ ℤ 2 (KhovanovB.fibreInclusion e)
      (Submodule.Quotient.mk φ))) : IsGlobalAngularCochain φ.1 := by
  refine ⟨⟨0, map_zero _, ?_⟩, fun e =>
    ⟨(singularCocycleMap ℤ ℤ 2 (KhovanovB.fibreInclusion e) φ).2, ?_⟩⟩
  · rw [mem_singularCocycles_iff.1 φ.2, map_zero]
  · exact (congrArg IsPointClass (map_classOf (KhovanovB.fibreInclusion e) φ.2 rfl
      (singularCocycleMap ℤ ℤ 2 (KhovanovB.fibreInclusion e) φ).2)).mp (hφ e)

/-- An integration along the fibre takes a class that restricts to the class of a point on every
fibre to `1`. -/
theorem apply_class_eq_one (hf : IsFibreIntegration f)
    (hq : ∀ e : MilnorJoin.Point G, IsPointClass (singularCohomologyB.map ℤ ℤ 2
      (KhovanovB.fibreInclusion e) q)) :
    f (DirectSum.of (fun k => singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ k) 2 q) =
      1 := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq q
  have e : combination φ.1 0 (constantCocycle ℤ (MilnorJoin.Base G) (1 : ℤ)).1 = φ.1 := by
    rw [combination, map_zero]
    refine (zero_add _).trans ?_
    exact funext fun s => (cochainCupAux_one_const 1 φ.1 s).trans (one_mul _)
  have h : combination φ.1 0 (constantCocycle ℤ (MilnorJoin.Base G) (1 : ℤ)).1 ∈
      singularCocyclesB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ (0 + 2) := by
    rw [e]
    exact φ.2
  refine Eq.trans (congrArg f (congrArg _ ?_))
    ((apply_of_isGlobalAngular hf (isGlobalAngularCochain_of_class φ hq) h).trans
      (DirectSum.of_zero_one _))
  exact (classOf_congr e).symm

/-- An integration along the fibre takes the coefficient of a class that restricts to the class
of a point on every fibre. -/
theorem apply_pullback_add_mul_class (hf : IsFibreIntegration f)
    (hq : ∀ e : MilnorJoin.Point G, IsPointClass (singularCohomologyB.map ℤ ℤ 2
      (KhovanovB.fibreInclusion e) q))
    (a b : ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n) :
    f (equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) a + equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) b *
      DirectSum.of (fun k => singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ k) 2 q) =
      b := by
  rw [map_add, apply_equivariantPullback hf, apply_equivariantPullback_mul hf,
    apply_class_eq_one hf hq, mul_one, zero_add]

/-- **Integration along the fibre for `U(2)` exists and is unique.** -/
theorem existsUnique_isFibreIntegration {q : singularCohomologyB ℤ
    (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ 2}
    (hq : IsQuotientChernClass q) :
    ∃! f : (⨁ n, singularCohomologyB ℤ
        (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
      ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n,
      IsFibreIntegration f := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq q
  exact existsUnique_of_isGlobalAngular
    (isGlobalAngularCochain_of_class φ (isPointClass_map_fibreInclusion hq))

/-- The second coordinate of a class, for a group with one element. -/
def secondCoordinate [Subsingleton G] :
    C(borelSpace G (ℙ ℂ (Fin 2 → ℂ)), ℙ ℂ (Fin 2 → ℂ)) where
  toFun := Quot.lift Prod.snd fun p q ⟨g, h⟩ => by
    subst h
    change p.2 = g • p.2
    rw [Subsingleton.elim g 1, one_smul]
  continuous_toFun := continuous_quot_lift _ continuous_snd

omit [IsTopologicalGroup G] [ContinuousSMul G (ℙ ℂ (Fin 2 → ℂ))] in
/-- The second coordinate carries the class of a point to one that is it on every fibre. -/
theorem isPointClass_map_secondCoordinate [Subsingleton G]
    {w : singularCohomologyB ℤ (ℙ ℂ (Fin 2 → ℂ)) ℤ 2} (hw : IsPointClass w)
    (e : MilnorJoin.Point G) :
    IsPointClass (singularCohomologyB.map ℤ ℤ 2 (KhovanovB.fibreInclusion e)
      (singularCohomologyB.map ℤ ℤ 2 (secondCoordinate (G := G)) w)) := by
  rw [singularCohomologyB.map_map, show (secondCoordinate (G := G)).comp
      (KhovanovB.fibreInclusion e) =
    ContinuousMap.id _ from rfl, singularCohomologyB.map_id]
  exact hw

/-- **For a group with one element integration along the fibre exists and is unique.** -/
theorem existsUnique_isFibreIntegration_of_subsingleton [Subsingleton G] :
    ∃! f : (⨁ n, singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
      ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n, IsFibreIntegration f := by
  obtain ⟨w, hw⟩ := existsUnique_isPointClass.exists
  obtain ⟨φ, hφ⟩ := singularCohomologyB.exists_mk_eq
    (singularCohomologyB.map ℤ ℤ 2 (secondCoordinate (G := G)) w)
  exact existsUnique_of_isGlobalAngular
    (isGlobalAngularCochain_of_class φ fun e => hφ ▸ isPointClass_map_secondCoordinate hw e)

/-- A class of degree two that is `k` times the class of a point on a fibre goes to a class with
value `k` at the point of the base. -/
theorem map_const_apply_two (hf : IsFibreIntegration f) (e : MilnorJoin.Point G)
    {x : singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ 2} {k : ℤ}
    {w : singularCohomologyB ℤ (ℙ ℂ (Fin 2 → ℂ)) ℤ 2} (hw : IsPointClass w)
    (hx : singularCohomologyB.map ℤ ℤ 2 (KhovanovB.fibreInclusion e) x = k • w) :
    singularCohomologyRingMap ℤ
        (ContinuousMap.const (MilnorJoin.Base G) (MilnorJoin.proj G e))
        (f (DirectSum.of
          (fun j => singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ j) 2 x)) =
      k • 1 := by
  obtain ⟨-, ψ, hψ, -⟩ := id hf
  obtain ⟨b, c, h, rfl⟩ := exists_combination hψ 0 x
  obtain ⟨hc, hp⟩ := hψ.2 e
  set v := c.1 (SingularSimplex.vertexAt (MilnorJoin.proj G e)) with hv
  have hfib : (borelProjection (G := G) (ℙ ℂ (Fin 2 → ℂ))).comp (KhovanovB.fibreInclusion e) =
      ContinuousMap.const _ (MilnorJoin.proj G e) := rfl
  have hconst : singularCochainMap ℤ ℤ 0 (KhovanovB.fibreInclusion e)
      (singularCochainMap ℤ ℤ 0 (borelProjection (G := G) (ℙ ℂ (Fin 2 → ℂ))) c.1) =
      fun _ => v := funext fun σ => by
    obtain ⟨s, rfl⟩ := SingularSimplex.exists_vertexAt σ
    rw [cochainMap_map, hfib]
    rfl
  obtain ⟨hbc, hb0⟩ := exists_classOf_const_eq_zero (X := ℙ ℂ (Fin 2 → ℂ))
    (MilnorJoin.proj G e) b
  have e1 : singularCochainMap ℤ ℤ (0 + 2) (KhovanovB.fibreInclusion e) (combination ψ b c.1) =
      singularCochainMap ℤ ℤ 2 (ContinuousMap.const (ℙ ℂ (Fin 2 → ℂ)) (MilnorJoin.proj G e)) b +
        v • singularCochainMap ℤ ℤ 2 (KhovanovB.fibreInclusion e) ψ := by
    rw [combination, map_add, cochainMap_map, hfib, singularCochainMap_cochainCup, hconst]
    refine congrArg (_ + ·) (funext fun s => ?_)
    exact cochainCupAux_one_const v _ s
  have h2 : v • w = k • w := by
    rw [← hx, map_classOf _ h e1 (Submodule.add_mem _ hbc (zsmul_mem hc v))]
    change v • w = (Submodule.Quotient.mk ⟨_, hbc⟩ : singularCohomologyB ℤ _ ℤ 2) +
      v • (Submodule.Quotient.mk ⟨_, hc⟩ : singularCohomologyB ℤ _ ℤ 2)
    rw [existsUnique_isPointClass.unique hp hw]
    rw [hb0]
    exact (zero_add (v • w)).symm
  have hvk : v = k := sub_eq_zero.1 (eq_zero_of_smul_isPointClass hw
    (by rw [sub_zsmul]; exact add_neg_eq_zero.2 h2))
  refine (congrArg _ (apply_of_isGlobalAngular hf hψ h)).trans ?_
  refine (singularCohomologyRingMap_of ℤ _ 0 _).trans ?_
  rw [← DirectSum.of_zero_one, ← map_zsmul]
  refine congrArg _ ?_
  rw [singularCohomologyB.map_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => ?_))
  obtain ⟨s, rfl⟩ := SingularSimplex.exists_vertexAt σ
  exact hvk.trans (mul_one k).symm

end FurtherTheory

end
