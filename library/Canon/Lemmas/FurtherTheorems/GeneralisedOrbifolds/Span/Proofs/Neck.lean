/-
Graphs in one connected filling span the space of a surface with several components.
-/
import Canon.DefectTQFT.Proofs.RT.AnyUniverse.Theory
import Canon.DefectTQFT.Proofs.RT.Recolour.PlainIso
import Canon.Homfly.GraphBasis.Proofs.Theory.Spans.FreeCube
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Spanning.Proofs.Join
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Spanning.ManifoldVectors

/-!
# One connected manifold spans, whatever the components of its boundary

In a theory of a modular category the space of a sphere without marks is at most a line, in
whatever universe the category lives.  So the components of a filling may be joined by tubes, and
the vectors of the graphs in one connected manifold span the space of its boundary, which may have
several components.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.finrank_obj_sphere_le_one`: the space of the sphere.
* `FurtherTheorems.GeneralisedOrbifolds.span_manifoldVectors_eq_top`: connected fillings span.
* `FurtherTheorems.GeneralisedOrbifolds.span_graphVectors_eq_top`: graphs in one manifold span.
-/

open CategoryTheory MonoidalCategory DGGPR DefectTQFT Set
open ShortProofs.SurgeryHQFT (pairSurface sphereSurface sphereExtended)
open scoped Manifold

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {r : k} (hθ : TensorCat.IsModular k θ) (hr : r ^ 2 = TensorCat.premodularDim k θ)
  (Z : RTTheory k θ r)

include hθ hr

/-- **The space of the sphere is at most a line**, in any universe. -/
theorem finrank_obj_sphere_le_one : Module.finrank k (Z.obj (sphereSurface C)) ≤ 1 := by
  obtain ⟨K, _, _, _, _, _, _, _, _, θK, F, _, _, _, _, hp, hK, -⟩ :=
    TensorCat.exists_spare_modular_model hθ
  have : TensorCat.IsFusion k C := hθ.1.1
  obtain ⟨l⟩ := this.toIsMultifusion.toIsMultitensor.rigid
  let _ : RigidCategory C :=
    { toRightRigidCategory := inferInstance, toLeftRigidCategory := l.toLeftRigidCategory }
  have hrK := hr.trans (TensorCat.premodularDim_map k F hp)
  obtain ⟨ZK, -⟩ := RT.exists_rtTheory hK hrK
  obtain ⟨Φ, -⟩ := RT.exists_plainIso_of_preservesTwist hK hrK hp ZK Z
  exact (Φ sphereExtended).toLinearEquiv.finrank_eq.symm.trans_le
    (ShortProofs.SurgeryHQFT.finrank_obj_sphereSurface_le_one hK hrK ZK)

/-- The three-sphere without ribbons has a number other than zero, whatever its weight. -/
theorem closedValue_sphere_ne_zero (n : ℤ) :
    Z.unit.inv.hom ((Z.unit.hom ≫ Z.map (DecoratedCobordism.plain (C := C)
      (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty) rfl rfl
      (BordismB.sphere 2) n)).hom (1 : k)) ≠ 0 := fun h => by
  have : TensorCat.IsFusion k C := hθ.1.1
  refine FieldTheoryResults.Orbifold.map_plain_sphere_ne_zero hθ
    (fun X => (isSimpleObject_iff_simple_of_isSemisimple k X).2) hr Z ?_
  obtain ⟨c, hc⟩ := DefectTQFT.MappingCylinder.exists_weightFactor Z.isGraphTQFT.1
  let X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty := DecoratedCobordism.plain rfl rfl (BordismB.sphere 2) n
  have e := hc X 0
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  show Z.unit.inv.hom ((Z.map (DefectTQFT.MappingCylinder.reweight X 0)).hom
    (Z.unit.hom.hom (1 : k))) = 0
  rw [e]
  show Z.unit.inv.hom (((c ^ (0 - n) : kˣ) : k) • (Z.map X).hom (Z.unit.hom.hom (1 : k))) = 0
  rw [map_smul]
  exact (congrArg _ h).trans (smul_zero _)

/-- **A connected filling spans the space of two spheres**, in any universe. -/
theorem exists_pairFilling_spanning :
    ∃ B₀ : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface (pairSurface C).surface,
      ConnectedSpace B₀.carrier ∧ ∀ x : Z.obj (pairSurface C), ∃ c : k,
        x = c • SkeinStructure.GraphBasis.fillingVector Z.map Z.unit
          (DecoratedCobordism.plain (S := DecoratedSurface.empty) (S' := pairSurface C) rfl
            (ShortProofs.SurgeryHQFT.marks_pairSurface C) B₀ 0) := by
  have := RT.finite_obj_of_isModular hθ hr Z (sphereSurface C)
  have := RT.finite_obj_of_isModular hθ hr Z (pairSurface C)
  refine ShortProofs.SurgeryHQFT.exists_pairFilling_spanning Z.isGraphTQFT.1 ?_
    (closedValue_sphere_ne_zero hθ hr Z)
  have h := finrank_obj_sphere_le_one hθ hr Z
  rw [← (Z.μ (sphereSurface C) (sphereSurface C)).toLinearEquiv.finrank_eq]
  exact (Module.finrank_tensorProduct ..).trans_le ((Nat.mul_le_mul h h).trans_eq (one_mul 1))

/-- **Connected fillings are enough**: the vector of a filling of a surface that is not empty is a
multiple of that of a connected one. -/
theorem exists_connected_filling {S : DecoratedSurface C} [Nonempty S.surface.carrier]
    (M : DecoratedCobordism DecoratedSurface.empty S) :
    ∃ (M₀ : DecoratedCobordism DecoratedSurface.empty S) (c : k),
      ConnectedSpace M₀.toBordismB.carrier ∧
        DefectTQFT.fillingVector Z.map Z.unit M = c • DefectTQFT.fillingVector Z.map Z.unit M₀ := by
  obtain ⟨B₀, hB₀, hspan⟩ := exists_pairFilling_spanning hθ hr Z
  have : Nonempty M.toBordismB.carrier := ⟨M.toBordismB.outEnd (Classical.arbitrary _)⟩
  let T := M.graph
  have hsub : Sigma.fst '' T.figure.1 ∪ ⋃ w ∈ T.figure.2, range w.1 ⊆ T.support :=
    T.iUnion_chart_image_support_eq ▸ subset_union_left.trans subset_union_left
  obtain ⟨P, hne, hP⟩ := ShortProofs.SurgeryHQFT.exists_componentSystem M.toBordismB
    (K := T.support) T.isClosed_support fun x => by
      obtain ⟨φ, U, -, hcol, -, -, -, h⟩ := SkeinStructure.GraphBasis.exists_freeChart T x
      have h₀ := h 0 (hcol (by simp [Spanning.column, RibbonGraphB.unitSquare]))
      exact ⟨φ 0, h₀.1, h₀.2.2⟩
  obtain ⟨W₀, -, -, T₀, c, hconn, -, h⟩ :=
    ShortProofs.SurgeryHQFT.exists_joining_of_componentSystem (B₀ := B₀) Z.isGraphTQFT.1 hspan
      M.weight P.card M.toBordismB T T.support T.isClosed_support
      (fun z hz => hsub (Or.inl (mem_image_of_mem _ hz)))
      (fun w hw q => hsub (Or.inr (mem_iUnion₂.2 ⟨w, hw, mem_range_self q⟩))) P rfl hne hP
  exact ⟨⟨W₀, T₀, M.weight⟩, c, hconn, h⟩

/-- **Graphs in one connected manifold span** the space of its boundary, which is not empty but may
have several components. -/
theorem span_manifoldVectors_eq_top {S : DecoratedSurface C} [Nonempty S.surface.carrier]
    (B : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface)
    [ConnectedSpace B.carrier] :
    Submodule.span k (SkeinStructure.GraphBasis.manifoldVectors Z.map Z.unit B) = ⊤ := by
  classical
  have : TensorCat.IsFusion k C := hθ.1.1
  have hS : ∀ X : C, Simple X → IsSimpleObject k X := fun X =>
    (isSimpleObject_iff_simple_of_isSemisimple k X).2
  obtain ⟨obj, map, μ, u, hT, hloc, -, hfin, hval⟩ :=
    SkeinStructure.GraphBasis.exists_graphTheory (C := C) hθ hS hr
      (SkeinStructure.GraphBasis.hasUniqueInvariant (C := C) hθ)
      (SkeinStructure.GraphBasis.anomaly_ne_zero hθ hS hr)
      (SkeinStructure.GraphBasis.exists_spansBeside hθ hS hr)
  obtain ⟨a, ha, hloop⟩ := SkeinStructure.GraphBasis.exists_eval_loopExpr_unit (C := C) hθ
  obtain ⟨G, htrade⟩ := SkeinStructure.GraphBasis.exists_hasTradeLaw hθ hS hr hloc.functor
    hloc.universal hval (𝟙_ C)
  obtain ⟨Φ, hnat, -, hu⟩ := FieldTheoryResults.Orbifold.exists_iso_theory hθ hS hr Z hT
  have key : ∀ N : DecoratedCobordism DecoratedSurface.empty S,
      (Φ S).hom.hom (SkeinStructure.GraphBasis.fillingVector map u N) =
        DefectTQFT.fillingVector Z.map Z.unit N := fun N =>
    congrArg (fun f => (ModuleCat.Hom.hom f) (1 : k))
      (show (u.hom ≫ map N) ≫ (Φ S).hom = Z.unit.hom ≫ Z.map N by
        rw [Category.assoc, hnat, ← Category.assoc, hu])
  refine eq_top_iff.2 ((SkeinStructure.GraphBasis.IsUniversalConstruction.span_fillings
    Z.isGraphTQFT.2.1 S).ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨M, rfl⟩
  obtain ⟨M₀, c, hconn, hM⟩ := exists_connected_filling hθ hr Z M
  show DefectTQFT.fillingVector Z.map Z.unit M ∈ _
  rw [hM]
  refine Submodule.smul_mem _ c ?_
  have h := Submodule.mem_map_of_mem (f := (Φ S).hom.hom)
    (SkeinStructure.GraphBasis.fillingVector_mem_span_manifoldVectors hloc htrade ha hloop B M₀)
  rw [Submodule.map_span, key] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨T, n, rfl⟩, rfl⟩
  exact ⟨T, n, key _⟩

/-- **The graphs in one connected manifold at one weight span.** -/
theorem span_graphVectors_eq_top {S : DecoratedSurface C} [Nonempty S.surface.carrier]
    (B : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface)
    [ConnectedSpace B.carrier] (n : ℤ) :
    Submodule.span k (Set.range fun T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) B =>
      DefectTQFT.fillingVector Z.map Z.unit
        (⟨B, T, n⟩ : DecoratedCobordism DecoratedSurface.empty S)) = ⊤ := by
  refine eq_top_iff.2 ((span_manifoldVectors_eq_top hθ hr Z B).ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨T, m, rfl⟩
  obtain ⟨c, hc⟩ := DefectTQFT.MappingCylinder.exists_weightFactor Z.isGraphTQFT.1
  let M : DecoratedCobordism DecoratedSurface.empty S := ⟨B, T, n⟩
  show (Z.unit.hom ≫ Z.map (DefectTQFT.MappingCylinder.reweight M m)).hom (1 : k) ∈ _
  rw [hc, Linear.comp_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, rfl⟩)

end FurtherTheorems.GeneralisedOrbifolds

end
