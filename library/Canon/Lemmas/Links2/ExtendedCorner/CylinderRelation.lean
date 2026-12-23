/-
Subspaces carried through a cylinder, and gluings of connected bordisms with corners.
-/
import Canon.Bordism.TwoGluing
import Canon.Export.TQFT.BoundaryRelation
import Canon.Lemmas.Bordism.ComponentRestriction
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.SingularCohomology.SphereFactor
import Canon.LinearAlgebra.MaslovIndex
import Canon.Published2.Bordism.InteriorCupForm
import Canon.Published2.TwoBordism.InteriorRelation

/-!
# Cylinders and gluings of bordisms with corners

## Main statements

* `Published2.relationImage_cylinder`, `Published2.relationPreimage_cylinder`: a subspace of classes
  that vanish on the boundary is not changed by the cylinder.
* `Published2.preconnectedSpace_of_isVerticalGluing`: two connected bordisms with corners that are
  glued along a surface with a point are connected.
-/

open AlgebraicTopology BordismB

namespace Published2

open TwoBordism

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T U : BordismB M N}

/-- The cylinder only relates a class to itself. -/
theorem eq_of_mem_interiorRelation_cylinder {a b : singularCohomologyB ℝ S.carrier ℝ 1}
    (h : (a, b) ∈ interiorRelation (BordismB.TwoBordism.cylinder S)) : a = b := by
  obtain ⟨c, -, h⟩ := h
  refine (congrArg Prod.fst h).symm.trans (Eq.trans ?_ (congrArg Prod.snd h))
  refine singularCohomologyB.map_apply_eq_of_homotopic 1
    ⟨⟨ContinuousMap.id (unitInterval × S.carrier), fun x => ?_, fun x => ?_⟩⟩ c
  · exact Prod.ext (Subtype.ext ((cylinderInCollar_fst_eq_zero_iff _).2 (by simp)).symm) rfl
  · exact Prod.ext (Subtype.ext ((cylinderOutCollar_fst_eq_one_iff _).2 (by simp)).symm) rfl

/-- The cylinder relates every class that vanishes on the boundary to itself. -/
theorem mem_interiorRelation_cylinder {a : singularCohomologyB ℝ S.carrier ℝ 1}
    (ha : a ∈ Bordism.interiorCohomology S 1) :
    (a, a) ∈ interiorRelation (BordismB.TwoBordism.cylinder S) := by
  let q : C((cylinder M).carrier ⊕ (cylinder N).carrier, M.carrier ⊕ N.carrier) :=
    ⟨Sum.map (fun z => (cylinderDiffeomorph M z).2) fun z => (cylinderDiffeomorph N z).2,
      (continuous_snd.comp (cylinderDiffeomorph M).continuous).sumMap
        (continuous_snd.comp (cylinderDiffeomorph N).continuous)⟩
  let π : C((BordismB.TwoBordism.cylinder S).carrier, S.carrier) := ⟨Prod.snd, continuous_snd⟩
  have h : π.comp (verticalInclusion (BordismB.TwoBordism.cylinder S)) =
      (Bordism.boundaryInclusion S).comp q := ContinuousMap.ext (by rintro (x | x) <;> rfl)
  refine ⟨singularCohomologyB.map ℝ ℝ 1 π a, LinearMap.mem_ker.2 ?_, ?_⟩
  · rw [singularCohomologyB.map_map, h, ← singularCohomologyB.map_map, LinearMap.mem_ker.1 ha,
      map_zero]
  · have h1 := LinearMap.congr_fun (singularCohomologyB.map_id ℝ ℝ 1) a
    exact Prod.ext ((singularCohomologyB.map_map 1 _ _ a).trans h1)
      ((singularCohomologyB.map_map 1 _ _ a).trans h1)

/-- A subspace of classes that vanish on the boundary is not changed when it is carried forward
through the cylinder. -/
theorem relationImage_cylinder {L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
    (hL : L ≤ Bordism.interiorCohomology S 1) :
    Export.relationImage (interiorRelation (BordismB.TwoBordism.cylinder S)) L = L := by
  refine le_antisymm ?_ fun a ha =>
    ⟨(a, a), ⟨mem_interiorRelation_cylinder (hL ha), ha, trivial⟩, rfl⟩
  rintro _ ⟨⟨a, b⟩, ⟨hp, hp'⟩, rfl⟩
  exact eq_of_mem_interiorRelation_cylinder hp ▸ hp'.1

/-- A subspace of classes that vanish on the boundary is not changed when it is carried back through
the cylinder. -/
theorem relationPreimage_cylinder {L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
    (hL : L ≤ Bordism.interiorCohomology S 1) :
    Export.relationPreimage (interiorRelation (BordismB.TwoBordism.cylinder S)) L = L := by
  refine le_antisymm ?_ fun a ha =>
    ⟨(a, a), ⟨mem_interiorRelation_cylinder (hL ha), trivial, ha⟩, rfl⟩
  rintro _ ⟨⟨a, b⟩, ⟨hp, hp'⟩, rfl⟩
  exact eq_of_mem_interiorRelation_cylinder hp ▸ hp'.2

/-- The Maslov index of three subspaces of classes of a surface that vanish on the boundary, the
first carried forward and the third carried back through the cylinder. -/
theorem maslovIndexB_relation_cylinder {M N : ClosedOrientedManifold 1} (S : BordismB M N)
    {L₁ L₂ L₃ : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
    (h₁ : L₁ ≤ Bordism.interiorCohomology S 1) (h₂ : L₂ ≤ Bordism.interiorCohomology S 1)
    (h₃ : L₃ ≤ Bordism.interiorCohomology S 1) :
    let part (L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) :=
      (L ⊓ Bordism.supportedClasses S 1 Set.univ).submoduleOf (Bordism.interiorCohomology S 1)
    let R := interiorRelation (BordismB.TwoBordism.cylinder S)
    (Bordism.interiorCupForm S).maslovIndexB (part (Export.relationImage R L₁)) (part L₂)
        (part (Export.relationPreimage R L₃)) =
      (Bordism.interiorCupForm S).maslovIndexB (L₁.submoduleOf _) (L₂.submoduleOf _)
        (L₃.submoduleOf _) := by
  intro part R
  have h0 : Bordism.supportedClasses S 1 Set.univ = Bordism.interiorCohomology S 1 :=
    inf_eq_left.2
      (le_top.trans_eq (singularCohomologyB.ker_map_val_eq_top ℝ ℝ 1 Set.compl_univ).symm)
  have h {L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
      (hL : L ≤ Bordism.interiorCohomology S 1) : part L = L.submoduleOf _ := by
    simp only [part]
    rw [h0, inf_eq_left.2 hL]
  rw [relationImage_cylinder h₁, relationPreimage_cylinder h₃, h h₁, h h₂, h h₃]

/-- If two connected bordisms with corners are glued along a surface with a point, the result is
connected. -/
theorem preconnectedSpace_of_isVerticalGluing {W₁ : BordismB.TwoBordism S T}
    {W₂ : BordismB.TwoBordism T U} {X : BordismB.TwoBordism S U} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : W₁.IsVerticalGluing W₂ X j₁ j₂)
    [PreconnectedSpace W₁.carrier] [PreconnectedSpace W₂.carrier] (y : T.carrier) :
    PreconnectedSpace X.carrier := by
  obtain ⟨⟨⟨hc₁, hc₂⟩, -, ⟨hcov, hseam⟩, -⟩, -⟩ := h
  exact ⟨hcov ▸ IsPreconnected.union _ ⟨_, rfl⟩ ⟨_, ((hseam _ _).2 ⟨y, rfl, rfl⟩).symm⟩
    (isPreconnected_range hc₁) (isPreconnected_range hc₂)⟩

end Published2
