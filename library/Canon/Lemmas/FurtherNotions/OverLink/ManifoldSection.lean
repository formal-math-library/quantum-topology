/-
Maps from the singular complex of a framed manifold.
-/
import Canon.Lemmas.CobordismProgram.Realization.UnitEquivalence
import Canon.Lemmas.FurtherNotions.OverLink.CounitSection
import Canon.Lemmas.FurtherNotions.OverLink.Placement
import Canon.Lemmas.FurtherNotions.OverLink.Retraction

/-!
# Maps from the singular complex of a framed manifold

Let `X` be a space with a map `q` to the realisation of its singular complex whose composite with
the counit is homotopic to the identity, as it has if it has the homotopy type of a CW complex.
Then every map from the singular complex of `X` to that of a space is homotopic to that of a
continuous map.  A framed manifold is a retract of an open set of a space `ℝ^N`, so it has such a
map `q`.

## Main results

* `FurtherNotions.exists_mk_toSSet_map_eq`: spaces with such a map `q`.
* `FurtherNotions.exists_mk_toSSet_map_eq_of_framedManifold`: framed manifolds.
-/

universe u

open CategoryTheory Simplicial HigherCat CobordismProgram CobordismProgram.Realization
open FactorizationHomology HigherBord Topology

noncomputable section

namespace FurtherNotions

section Section

/-- The realisation of the singular complex of a retract of `Y` has such a map `q` if that of `Y`
has one. -/
theorem exists_section_of_retract {X Y : TopCat.{u}} (i : X ⟶ Y) (r : Y ⟶ X) (h : i ≫ r = 𝟙 X)
    {q : Y ⟶ SSet.toTop.obj (TopCat.toSSet.obj Y)}
    (hq : (q ≫ sSetTopAdj.counit.app Y).hom.Homotopic (ContinuousMap.id Y)) :
    ∃ q : X ⟶ SSet.toTop.obj (TopCat.toSSet.obj X),
      (q ≫ sSetTopAdj.counit.app X).hom.Homotopic (ContinuousMap.id X) := by
  refine ⟨i ≫ q ≫ SSet.toTop.map (TopCat.toSSet.map r), ?_⟩
  have h₁ : (i ≫ q ≫ SSet.toTop.map (TopCat.toSSet.map r)) ≫ sSetTopAdj.counit.app X =
      i ≫ (q ≫ sSetTopAdj.counit.app Y) ≫ r := by
    simp only [Category.assoc]
    exact congrArg (fun f => i ≫ q ≫ f) (sSetTopAdj.counit.naturality r)
  rw [h₁]
  have h₂ := ((ContinuousMap.Homotopic.refl r.hom).comp hq).comp
    (ContinuousMap.Homotopic.refl i.hom)
  have h₃ : (r.hom.comp (ContinuousMap.id Y)).comp i.hom = ContinuousMap.id X :=
    congrArg TopCat.Hom.hom h
  rwa [h₃] at h₂

variable {X T : TopCat.{u}} {q : X ⟶ SSet.toTop.obj (TopCat.toSSet.obj X)}
  (hq : (q ≫ sSetTopAdj.counit.app X).hom.Homotopic (ContinuousMap.id X))
include hq

/-- The section is homotopic to the unit. -/
theorem mk_toSSet_map_section :
    HomotopyClass.mk (TopCat.toSSet.map q) =
      HomotopyClass.mk (sSetTopAdj.unit.app (TopCat.toSSet.obj X)) := by
  obtain ⟨h, hc⟩ : ∃ h : TopCat.toSSet.obj X ⟶ TopCat.toSSet.obj X,
      HomotopyClass.mk (h ≫ sSetTopAdj.unit.app (TopCat.toSSet.obj X)) =
        HomotopyClass.mk (TopCat.toSSet.map q) := by
    obtain ⟨c, hc⟩ := (bijective_postcomp_unit (TopCat.toSSet.obj X) (TopCat.toSSet.obj X)).2
      (HomotopyClass.mk (TopCat.toSSet.map q))
    obtain ⟨h, rfl⟩ := HomotopyClass.mk_surjective c
    exact ⟨h, hc⟩
  have h₁ := HomotopyClass.mk_comp_congr_left hc (TopCat.toSSet.map (sSetTopAdj.counit.app X))
  rw [Category.assoc, Adjunction.right_triangle_components, ← Functor.map_comp] at h₁
  have h₂ : HomotopyClass.mk h = HomotopyClass.mk (𝟙 _) :=
    (congrArg HomotopyClass.mk (Category.comp_id h)).symm.trans
      ((h₁.trans (mk_toSSet_eq_of_homotopic hq)).trans
        (congrArg HomotopyClass.mk (TopCat.toSSet.map_id X)))
  exact hc.symm.trans ((HomotopyClass.mk_comp_congr_left h₂ _).trans
    (congrArg HomotopyClass.mk (Category.id_comp _)))

/-- Every map between singular complexes is homotopic to that of a continuous map. -/
theorem exists_mk_toSSet_map_eq (s : TopCat.toSSet.obj X ⟶ TopCat.toSSet.obj T) :
    ∃ g : X ⟶ T, HomotopyClass.mk (TopCat.toSSet.map g) = HomotopyClass.mk s := by
  refine ⟨q ≫ (sSetTopAdj.homEquiv _ _).symm s, ?_⟩
  rw [Functor.map_comp, HomotopyClass.mk_comp_congr_left (mk_toSSet_map_section hq),
    ← Adjunction.homEquiv_unit, Equiv.apply_symm_apply]

end Section

/-- The points of a framed manifold have a map to the realisation of their singular complex whose
composite with the counit is homotopic to the identity. -/
theorem exists_section_counit_of_framedManifold {n : ℕ} (M : FramedManifold n) :
    ∃ q : TopCat.of M.support ⟶ SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of M.support)),
      (q ≫ sSetTopAdj.counit.app (TopCat.of M.support)).hom.Homotopic
        (ContinuousMap.id M.support) := by
  obtain ⟨r, S, hS, hM⟩ := M.exists_support_eq_image
  obtain ⟨W, ρ, hW, hSW, hρ⟩ := exists_retraction_of_isSubmanifold hS
  obtain ⟨q, hq⟩ := exists_section_counit_of_isOpen hW
  have hcut : ∀ p : M.support, Placement.cut r n p ∈ S ∧ toInf r n (Placement.cut r n p) = p := by
    intro p
    obtain ⟨x, hx, h⟩ := hM.subset p.2
    rw [← h, Placement.cut_toInf_self]
    exact ⟨hx, rfl⟩
  let i : TopCat.of M.support ⟶ TopCat.of W := TopCat.ofHom
    ⟨fun p => ⟨Placement.cut r n p, hSW (hcut p).1⟩,
      ((Placement.continuous_cut r n).comp continuous_subtype_val).subtype_mk _⟩
  let ρ' : TopCat.of W ⟶ TopCat.of M.support := TopCat.ofHom
    ⟨fun w => ⟨toInf r n (ρ w), hM.superset ⟨_, (ρ w).2, rfl⟩⟩,
      ((continuous_toInf r n).comp (continuous_subtype_val.comp ρ.continuous)).subtype_mk _⟩
  exact exists_section_of_retract i ρ' (ConcreteCategory.hom_ext _ _ fun p =>
    Subtype.ext ((congrArg (toInf r n) (hρ _ (hcut p).1)).trans (hcut p).2)) hq

/-- Every map from the singular complex of a framed manifold to that of a space is homotopic to that
of a continuous map. -/
theorem exists_mk_toSSet_map_eq_of_framedManifold {n : ℕ} (M : FramedManifold n) {T : TopCat.{0}}
    (s : TopCat.toSSet.obj (TopCat.of M.support) ⟶ TopCat.toSSet.obj T) :
    ∃ g : TopCat.of M.support ⟶ T,
      HigherCat.HomotopyClass.mk (TopCat.toSSet.map g) = HigherCat.HomotopyClass.mk s :=
  exists_mk_toSSet_map_eq (exists_section_counit_of_framedManifold M).choose_spec s

end FurtherNotions
