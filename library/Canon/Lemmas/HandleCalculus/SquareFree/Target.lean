/-
A π-finite space with a class of degree two whose square vanishes and which is seen by a sphere.
-/
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Lemmas.AlgebraicTopology.KanRealization.MapsOut
import Canon.Lemmas.HandleCalculus.SquareFree.Simplicial
import Canon.Lemmas.HomotopyGroup.BasepointChange
import Canon.Lemmas.HomotopyGroup.Sphere
import Canon.Lemmas.SingularHomology.SimplexChain
import Canon.Topology.Homotopy.HomotopyCardinality

/-!
# The realised fibre of the square

The realisation of `HandleCalculus.SquareFree.target` has finite total homotopy.  Singular
simplices retract simplicially to the Kan complex, so the tautological cocycle and cochain give a
singular cocycle `x` over `ℤ/2` and a cochain whose coboundary is `x ⌣ x`.  The sphere of
dimension two of the simplicial set gives a map of `S²` along which `x` separates two simplices
with the same faces.

* `HandleCalculus.SquareFree.hasFiniteTotalHomotopy`
* `HandleCalculus.SquareFree.exists_cocycle`
* `HandleCalculus.SquareFree.exists_target`
-/

noncomputable section

open CategoryTheory Simplicial Opposite
open scoped Topology

namespace HandleCalculus.SquareFree

/-- Every point is joined to a vertex. -/
theorem exists_joined_vertex (x : SSet.toTop.obj target) :
    ∃ w : target _⦋0⦌, Joined (SSet.realizationPoint w) x := by
  obtain ⟨n, σ, t, rfl⟩ := SSet.exists_simplexMap_eq x
  have : PathConnectedSpace (_root_.stdSimplex ℝ (Fin (n + 1))) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_stdSimplex _)
  refine ⟨target.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op σ, ?_⟩
  rw [← SSet.simplexMap_constSimplex (n := 0) _ default, SSet.constSimplex,
    SSet.simplexMap_map, SSet.simplexMap_map]
  exact (PathConnectedSpace.joined _ _).map (SSet.simplexMap σ).continuous

/-- **The realised fibre of the square has finite total homotopy.** -/
theorem hasFiniteTotalHomotopy :
    Topology.HasFiniteTotalHomotopy (SSet.toTop.obj target) := by
  have := kanComplex_target
  have hpi : ∀ (n : ℕ) (x : SSet.toTop.obj target), ∃ w : target _⦋0⦌,
      Nonempty (π_ (n + 1) (SSet.toTop.obj target) x ≃
        π_ (n + 1) (SSet.toTop.obj target) (SSet.realizationPoint w)) := fun n x => by
    obtain ⟨w, hw⟩ := exists_joined_vertex x
    exact ⟨w, ⟨(DeltaGeneratedQuillen.transportMulEquiv hw.somePath n).toEquiv⟩⟩
  refine ⟨3, ⟨fun k x hk => ?_, ?_, fun k x hk => ?_⟩⟩
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    obtain ⟨w, ⟨e⟩⟩ := hpi n x
    have := SSet.subsingleton_pi_of_forall_sphere (v := w) (n := n)
      fun s hs => eq_constSimplex (by omega) hs
    exact e.subsingleton
  · have := finite_target_obj 0
    refine Finite.of_surjective (α := target _⦋0⦌)
      (fun w => (Quotient.mk (pathSetoid _) (SSet.realizationPoint w) : ZerothHomotopy _))
      fun c => ?_
    induction c using Quotient.inductionOn with | h x => ?_
    obtain ⟨w, hw⟩ := exists_joined_vertex x
    exact ⟨w, Quotient.sound hw⟩
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    obtain ⟨w, ⟨e⟩⟩ := hpi n x
    have := finite_target_obj (n + 1)
    have : Finite (π_ (n + 1) (SSet.toTop.obj target) (SSet.realizationPoint w)) :=
      Finite.of_surjective (SSet.sphereClass (v := w) (n := n))
        fun y => SSet.exists_sphereClass_eq y
    exact Finite.of_equiv _ e.symm

/-- The unit of the adjunction sends a simplex to its characteristic map. -/
theorem unit_app_eq {X : SSet.{0}} {n : ℕ} (s : X _⦋n⦌) :
    (sSetTopAdj.unit.app X).app _ s =
      (TopCat.toSSetObjEquiv _ (op ⦋n⦌)).symm (SSet.simplexMap s) := rfl

/-- The unit of the adjunction is a monomorphism. -/
theorem mono_unit (X : SSet.{0}) : Mono (sSetTopAdj.unit.app X) := by
  have : ∀ k, Mono ((sSetTopAdj.unit.app X).app k) := fun k => by
    obtain ⟨⟨n⟩⟩ := k
    refine (mono_iff_injective _).2 fun s t h => SSet.simplexMap_injective ?_
    rw [unit_app_eq, unit_app_eq] at h
    exact (TopCat.toSSetObjEquiv _ _).symm.injective h
  exact NatTrans.mono_of_mono_app _

/-- Singular simplices retract simplicially to the fibre of the square. -/
theorem exists_retraction :
    ∃ h : TopCat.toSSet.obj (SSet.toTop.obj target) ⟶ target,
      ∀ (n : ℕ) (z : target _⦋n⦌),
        h.app _ ((TopCat.toSSetObjEquiv _ (op ⦋n⦌)).symm (SSet.simplexMap z)) = z := by
  have := kanComplex_target
  have := mono_unit target
  let η : target ⟶ TopCat.toSSet.obj (SSet.toTop.obj target) := sSetTopAdj.unit.app target
  let g := inv (SSet.Subcomplex.toRange η)
  have hι : (SSet.Subcomplex.range η).ι = g ≫ η := by
    rw [IsIso.eq_inv_comp]
    rfl
  obtain ⟨h, hh, -⟩ := SSet.exists_hom_homotopicRel (SSet.Subcomplex.range η) g
    (sSetTopAdj.counit.app (SSet.toTop.obj target)).hom fun a => by
    rw [hι, Functor.map_comp, ConcreteCategory.comp_apply]
    exact ConcreteCategory.congr_hom (sSetTopAdj.left_triangle_components target) _
  have e : η ≫ h = 𝟙 target := by
    rw [show η = SSet.Subcomplex.toRange η ≫ (SSet.Subcomplex.range η).ι from rfl,
      Category.assoc, hh, IsIso.hom_inv_id]
  refine ⟨h, fun n z => ?_⟩
  rw [← unit_app_eq]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋n⦌)) z

/-- The tautological cocycle and cochain as singular cochains: a cocycle whose square is the
coboundary of a cochain, with its values on the simplices of the simplicial set. -/
theorem exists_cocycle :
    ∃ (x : AlgebraicTopology.singularCochain (SSet.toTop.obj target) (ZMod 2) 2)
      (u : AlgebraicTopology.singularCochain (SSet.toTop.obj target) (ZMod 2) 3),
      AlgebraicTopology.singularCoboundary (ZMod 2) _ (ZMod 2) 2 x = 0 ∧
        AlgebraicTopology.singularCoboundary (ZMod 2) _ (ZMod 2) 3 u =
          AlgebraicTopology.cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 x x ∧
        ∀ z : target _⦋2⦌, x ((TopCat.toSSetObjEquiv (SSet.toTop.obj target) (op ⦋2⦌)).symm
          (SSet.simplexMap z)) = SSet.cocycleSpace.gen (projection.app _ z) := by
  obtain ⟨h, hh⟩ := exists_retraction
  refine ⟨SSet.pullCochain (h ≫ projection) SSet.cocycleSpace.gen, SSet.pullCochain h primitive,
    SSet.cocycleSpace.coboundary_pullCochain_gen _, ?_, fun z => ?_⟩
  · change SSet.coboundary (SSet.pullCochain h primitive) = _
    rw [SSet.coboundary_pullCochain, coboundary_primitive, ← SSet.pullCochain_comp]
    funext σ
    exact congrArg₂ (· * ·)
      (congrArg SSet.cocycleSpace.gen (NatTrans.naturality_apply (h ≫ projection)
        (AlgebraicTopology.frontFace 2 4).op σ).symm)
      (congrArg SSet.cocycleSpace.gen (NatTrans.naturality_apply (h ≫ projection)
        (AlgebraicTopology.backFace 2 4).op σ).symm)
  · change SSet.cocycleSpace.gen (projection.app _ (h.app _ _)) = _
    rw [hh]

/-- **A π-finite space with a 2-cocycle `x` over `ℤ/2` whose square is exact, and two simplices
of the 2-sphere with the same faces whose images have different values of `x`.** -/
theorem exists_target :
    ∃ (T : Type) (_ : TopologicalSpace T), Topology.HasFiniteTotalHomotopy T ∧
      ∃ (x : AlgebraicTopology.singularCochain T (ZMod 2) 2)
        (u : AlgebraicTopology.singularCochain T (ZMod 2) 3),
        AlgebraicTopology.singularCoboundary (ZMod 2) T (ZMod 2) 2 x = 0 ∧
        AlgebraicTopology.singularCoboundary (ZMod 2) T (ZMod 2) 3 u =
          AlgebraicTopology.cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 x x ∧
        ∃ (a : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, T))
          (σ κ : C(_root_.stdSimplex ℝ (Fin 3), Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
          (∀ i : Fin 3, σ.comp (AlgebraicTopology.stdFace i) =
            κ.comp (AlgebraicTopology.stdFace i)) ∧
          x ((TopCat.toSSetObjEquiv (TopCat.of T) (op ⦋2⦌)).symm (a.comp σ)) ≠
            x ((TopCat.toSSetObjEquiv (TopCat.of T) (op ⦋2⦌)).symm (a.comp κ)) := by
  obtain ⟨x, y, hx, hy, hval⟩ := exists_cocycle
  obtain ⟨v, s, hs, hv, h1⟩ := exists_sphere
  refine ⟨SSet.toTop.obj target, inferInstance, hasFiniteTotalHomotopy, x, y, hx, hy, ?_⟩
  -- the map of the sphere
  let c := SphereCollapse.collapse 2
  have hsurj : Function.Surjective c := SphereCollapse.collapse_surjective two_pos
  obtain ⟨a, ha⟩ := SSet.exists_factor c.1 hsurj (SSet.sphereLoop hs).1 fun u u' e =>
    (SphereCollapse.eq_of_collapse_eq e).elim
      (fun hb => (GenLoop.boundary _ u hb.1).trans (GenLoop.boundary _ u' hb.2).symm)
      (congrArg _)
  obtain ⟨q, hq⟩ := SSet.exists_factor (SimplexCube.cubeSimplex 2)
    (SimplexCube.cubeSimplex_surjective 2) c.1
    fun u u' e => (SimplexCube.eq_or_mem_boundary_of_cubeSimplex_eq e).elim (congrArg _)
      fun hb => (GenLoop.boundary _ u hb.1).trans (GenLoop.boundary _ u' hb.2).symm
  have haq : a.comp q = SSet.simplexMap s := ContinuousMap.ext fun t => by
    obtain ⟨u, rfl⟩ := SimplexCube.cubeSimplex_surjective 2 t
    exact (congrArg a (hq u)).trans (ha u)
  have hnorth : a (SphereCollapse.northPole 2) = SSet.realizationPoint v := by
    obtain ⟨u, hu⟩ : ∃ u : Fin 2 → unitInterval, u ∈ Cube.boundary (Fin 2) :=
      ⟨fun _ => 0, 0, Or.inl rfl⟩
    rw [← GenLoop.boundary c u hu]
    refine (ha u).trans ?_
    exact GenLoop.boundary (SSet.sphereLoop hs) u hu
  refine ⟨a, q, ContinuousMap.const _ (SphereCollapse.northPole 2), fun i => ?_, ?_⟩
  · refine ContinuousMap.ext fun t => ?_
    change q (AlgebraicTopology.stdFace i t) = SphereCollapse.northPole 2
    obtain ⟨u, hu⟩ := SimplexCube.cubeSimplex_surjective 2 (AlgebraicTopology.stdFace i t)
    rw [← hu, hq]
    exact GenLoop.boundary c u (SimplexCube.mem_boundary_of_cubeSimplex_eq_zero
      (by rw [hu]; exact AlgebraicTopology.stdFace_apply_self i t))
  have hκ : a.comp (ContinuousMap.const _ (SphereCollapse.northPole 2)) =
      SSet.simplexMap (SSet.constSimplex v 2) :=
    ContinuousMap.ext fun t => hnorth.trans (SSet.simplexMap_constSimplex v t).symm
  intro e
  rw [haq, hκ] at e
  exact one_ne_zero (α := ZMod 2) (h1.symm.trans ((hval s).symm.trans (e.trans
    ((hval _).trans hv))))

end HandleCalculus.SquareFree
