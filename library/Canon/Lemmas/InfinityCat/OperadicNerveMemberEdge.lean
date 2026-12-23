/-
The components of the transformation to the members are coCartesian edges over the edges
`ρ^i`.
-/
import Canon.Lemmas.InfinityCat.OperadicNerveKan
import Canon.Lemmas.InfinityCat.OperadicNerveMemberTransformation
import Canon.Lemmas.InfinityCat.CoherentCoCartesian
import Canon.Lemmas.InfinityCat.CylinderNerve

/-!
# The components of the transformation to the members are coCartesian

The component at a family of the transformation from the families with `m` members to their
members of index `i` is the edge of the morphism from the family to the one-member family of
its member, and this edge is coCartesian for the structure map of the operadic nerve.  The
transformation lies over the edge `ρ^i` of the nerve of pointed finite sets.

* `OperadicNerve.memberTransformation_component`: the component is the edge of the morphism
  to the member.
* `OperadicNerve.isCoCartesianEdge_memberTransformation_component`: the component is a
  coCartesian edge.
* `OperadicNerve.memberTransformation_comp_proj`: the transformation lies over `ρ^i`.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace InfinityCat

namespace OperadicNerve

open MonoidalCategory CartesianMonoidalCategory

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- On a simplicial functor from the simplicial thickening of `{0, 1}` over the pointed set
`⟨m⟩`, the conjugate by the retract data of an index `i` and the identity of `{0, 1}` is the
edge of a morphism: the morphism of the given edge followed by the morphism from its target to
the one-member family of the member of index `i`. -/
theorem cylData_functor_eq_ofOrderFunctor {m : ℕ}
    {σ : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) (Fam U hC)}
    (hσ : IsOver m σ) (i : Fin m) :
    (cylData hσ i ⟨ULift.down, fun _ _ h => h⟩).functor =
      CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁
        ((CoherentNerve.underlying σ).map
            (CoherentNerve.edgePath ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2))) ≫
          Fam.memberHom (σ.obj ⟨⟨1⟩⟩) (Fin.cast (hσ.card ⟨1⟩).symm i))) := by
  have key : (CoherentNerve.underlying (cylData hσ i ⟨ULift.down, fun _ _ h => h⟩).functor).map
      (CoherentNerve.edgePath ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2))) =
        (CoherentNerve.underlying σ).map
            (CoherentNerve.edgePath ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2))) ≫
          Fam.memberHom (σ.obj ⟨⟨1⟩⟩) (Fin.cast (hσ.card ⟨1⟩).symm i) := by
    rw [CoherentNerve.RetractData.underlying_functor_map]
    exact Category.id_comp _
  exact (CoherentNerve.eq_ofOrderFunctor_mk₁ _).trans
    (congrArg (fun f => CoherentNerve.ofOrderFunctor
      (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ f)) key)

/-- The retract data of an index `i` and the identity of `{0, 1}` on the degenerate edge at a
vertex `S` over the pointed set `⟨m⟩` give the edge of the morphism from the family of `S` to
the one-member family of its member of index `i`. -/
theorem cylData_functor_degenerate {m : ℕ}
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1))) (Fam U hC))
    (hS : IsOver m S) (i : Fin m) :
    (cylData (isOver_comap hS (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap) i
        ⟨ULift.down, fun _ _ h => h⟩).functor =
      CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁
        (Fam.memberHom (S.obj ⟨⟨0⟩⟩) (Fin.cast (hS.card ⟨0⟩).symm i))) := by
  have h2 : (CoherentNerve.underlying ((SimplicialThickening.functor
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap).comp SSet S)).map
        (CoherentNerve.edgePath ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2))) = 𝟙 (S.obj ⟨⟨0⟩⟩) := by
    rw [CoherentNerve.underlying_comp_map, CoherentNerve.underlying_functor_map_edgePath]
    exact (congrArg (CoherentNerve.underlying S).map (CoherentNerve.edgePath_self _ _)).trans
      ((CoherentNerve.underlying S).map_id _)
  have h3 : (CoherentNerve.underlying ((SimplicialThickening.functor
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap).comp SSet S)).map
        (CoherentNerve.edgePath ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2))) ≫
      Fam.memberHom (S.obj ⟨⟨0⟩⟩) (Fin.cast (hS.card ⟨0⟩).symm i) =
      Fam.memberHom (S.obj ⟨⟨0⟩⟩) (Fin.cast (hS.card ⟨0⟩).symm i) :=
    (congrArg (fun g => g ≫ Fam.memberHom (S.obj ⟨⟨0⟩⟩) (Fin.cast (hS.card ⟨0⟩).symm i))
      h2).trans (Category.id_comp _)
  exact (cylData_functor_eq_ofOrderFunctor _ i).trans
    (congrArg (fun f => CoherentNerve.ofOrderFunctor
      (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ f)) h3)

variable (U hC)

/-- The component of the transformation to the members of index `i` at a family is the edge of
the morphism from the family to the one-member family of its member of index `i`. -/
theorem memberTransformation_component (m : ℕ) (i : Fin m)
    (k : (fibre (proj U hC) (NFin.pt.{u + 1} m) : SSet.{u + 1}) _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ memberTransformation U hC m i) =
      (CoherentNerve.ofNerve (Fam U hC)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (Fam.memberHom (family k.1)
          (Fin.cast ((isOver_of_mem_ofSimplex k.2).card ⟨0⟩).symm i))) :=
  cylData_functor_degenerate k.1 (isOver_of_mem_ofSimplex k.2) i

/-- The components of the transformation to the members of index `i` are coCartesian edges. -/
theorem isCoCartesianEdge_memberTransformation_component (m : ℕ) (i : Fin m)
    (k : (fibre (proj U hC) (NFin.pt.{u + 1} m) : SSet.{u + 1}) _⦋0⦌) :
    IsCoCartesianEdge (proj U hC)
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ memberTransformation U hC m i)) := by
  rw [memberTransformation_component]
  exact CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ (Fam.indexFunctor U hC)
    (Fam.isConstantOnEdges_indexFunctor U hC) (proj U hC) (fun _ _ => rfl) _
    (Fam.isStrictlyCoCartesian_memberHom _ _)

variable {U hC} in
/-- The structure map of the operadic nerve sends the edge of the morphism from a family with
`m` members to the one-member family of its member of index `i` to the edge `ρ^i` of the nerve
of pointed finite sets. -/
theorem proj_app_memberHom (x : Fam U hC) {m : ℕ} (h : x.1 = m) (i : Fin m) :
    (proj U hC).app (op ⦋1⦌) ((CoherentNerve.ofNerve (Fam U hC)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (Fam.memberHom x (Fin.cast h.symm i)))) =
      (NFin.rho.{u + 1} m i).edge := by
  subst h
  refine (CoherentNerve.toNerveApp_ofOrderFunctor (Fam.isConstantOnEdges_indexFunctor U hC) 1
    (ComposableArrows.mk₁ (Fam.memberHom x (Fin.cast rfl i)))).trans ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  change (Fam.indexFunctor U hC).map (Fam.memberHom x (Fin.cast rfl i)) =
    𝟙 _ ≫ FinPtd.rho.{u + 1} x.1 i ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  funext k
  exact Fam.index_memberHom x i k

/-- The transformation to the members of index `i` lies over the edge `ρ^i` of the nerve of
pointed finite sets. -/
theorem memberTransformation_comp_proj (m : ℕ) (i : Fin m) :
    memberTransformation U hC m i ≫ proj U hC =
      snd _ _ ≫ SSet.yonedaEquiv.symm (NFin.rho.{u + 1} m i).edge := by
  have : (NFin.{u + 1}).IsStrictSegal :=
    inferInstanceAs (nerve FinPtd.{u + 1}).IsStrictSegal
  refine cylinder_hom_ext ?_ ?_ fun k => ?_
  · rw [← Category.assoc, ι₀_comp_memberTransformation, fibre_ι_comp, ι₀_snd_yonedaEquiv_symm,
      (NFin.rho m i).src_eq]
  · ext d x
    refine eq_of_mem_ofSimplex_vertex (NFin.pt 1) ?_ ?_
    · have h := ι₁_comp_memberTransformation_app U hC m i x
      change (proj U hC).app d ((SSet.ι₁ ≫ memberTransformation U hC m i).app d x) ∈ _
      rw [h]
      exact mem_ofSimplex_of_isOver (isOver_memberSimplex _ i)
    · rw [ι₁_snd_yonedaEquiv_symm, (NFin.rho m i).tgt_eq]
      exact (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, rfl⟩
  · rw [← component_eq_app_σ, ← component_eq_app_σ, component_comp,
      memberTransformation_component, component_snd_yonedaEquiv_symm]
    exact proj_app_memberHom _ ((isOver_of_mem_ofSimplex k.2).card ⟨0⟩) i

end OperadicNerve

end InfinityCat
