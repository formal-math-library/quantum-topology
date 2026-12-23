import Canon.LinkPoly.Jones
import Canon.LinkPoly.SymmetrizedAlexander
import Canon.Diagram.Presents
import Canon.Manifold3.BranchedCover
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.SingularHomology.PairAdditivity

/-!
# The link without components

The link of the 3-sphere without components has the Jones polynomial `1` and the Alexander
polynomial `1` in Conway's normalisation, and a double covering of the sphere branched along it,
which is an ordinary two-sheeted covering, has trivial first homology.

* `simplyConnectedSpace_pathComponent`: if every loop of a space is null-homotopic, each path
  component of the space is simply connected.
* `AlgebraicTopology.subsingleton_homology_one_of_loops_nullhomotopic`: the first singular
  homology of a locally path-connected space in which every loop is null-homotopic is trivial.
* `LinkPoly.jones_eq_one_of_numCrossings_eq_zero`: a code without crossings and without loops
  has the Jones polynomial `1`.
* `LinkPoly.symmetrizedAlexander_eq_one_of_numCrossings_eq_zero`: a code without crossings and
  with at most one loop has the symmetrised Alexander polynomial `1`.
* `LinkPoly.numCrossings_eq_zero_and_loops_eq_zero_of_empty`: a diagram of the link without
  components has neither crossings nor loops.
* `LinkPoly.jones_eq_one_and_subsingleton_homology_of_empty`: the two facts on the empty link.
-/

open Set Topology unitInterval
open scoped Manifold

universe v u

section PathComponent

variable {X : Type*} [TopologicalSpace X]

/-- The points of a path lie in the path component of its starting point. -/
theorem Path.mem_pathComponent_source {x y : X} (p : Path x y) (t : I) :
    p t ∈ pathComponent x := by
  rw [mem_pathComponent_iff]
  refine ⟨(p.truncate 0 t).cast ?_ ?_⟩
  · rw [min_eq_left t.2.1, Path.extend_zero]
  · rw [Path.extend_apply]

/-- The points of a homotopy of paths lie in the path component of the starting point. -/
theorem Path.Homotopy.mem_pathComponent {x y : X} {γ γ' : Path x y} (F : γ.Homotopy γ')
    (z : I × I) : F z ∈ pathComponent x :=
  (F.eval z.1).mem_pathComponent_source z.2

/-- If every loop of a space is null-homotopic, then every path component of the space, with
the subspace topology, is simply connected. -/
theorem simplyConnectedSpace_pathComponent
    (h : ∀ (x : X) (γ : Path x x), γ.Homotopic (Path.refl x)) (x : X) :
    SimplyConnectedSpace ↥(pathComponent x) := by
  refine simply_connected_iff_loops_nullhomotopic.2
    ⟨isPathConnected_iff_pathConnectedSpace.1 isPathConnected_pathComponent, fun y γ => ?_⟩
  obtain ⟨F⟩ := h (y : X) (γ.map continuous_subtype_val)
  have hmem : ∀ z, F z ∈ pathComponent x := fun z =>
    (F.mem_pathComponent z).mem_pathComponent y.2
  refine ⟨⟨⟨⟨fun z => ⟨F z, hmem z⟩, F.continuous.subtype_mk _⟩, fun t => Subtype.ext ?_,
    fun t => Subtype.ext ?_⟩, fun s t ht => Subtype.ext ?_⟩⟩
  · exact F.map_zero_left t
  · exact F.map_one_left t
  · exact F.prop' s t ht

end PathComponent

namespace AlgebraicTopology

/-- The first singular homology of a locally path-connected space in which every loop is
null-homotopic is trivial, for coefficients in any commutative ring: the space is the disjoint
union of its path components, which are open and simply connected. -/
theorem subsingleton_homology_one_of_loops_nullhomotopic (R : Type v) [CommRing R] {X : Type u}
    [TopologicalSpace X] [LocallyPathConnectedSpace X]
    (h : ∀ (x : X) (γ : Path x x), γ.Homotopic (Path.refl x)) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{max u v} R) 1).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)) := by
  classical
  let W : {S : Set X // ∃ x, S = pathComponent x} → Set X := fun S => S.1
  have hdisj : Pairwise (Function.onFun Disjoint W) := by
    rintro ⟨S, x, rfl⟩ ⟨T, y, rfl⟩ hne
    refine Set.disjoint_left.2 fun z hzx hzy => hne (Subtype.ext ?_)
    exact (pathComponent_congr hzx).symm.trans (pathComponent_congr hzy)
  have hU : ⋃ j, W j = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨⟨_, x, rfl⟩, mem_pathComponent_self x⟩
  have hopen : ∀ i, ∃ O : Set X, IsOpen O ∧ O ∩ ⋃ j, W j = W i := by
    rintro ⟨S, x, rfl⟩
    exact ⟨pathComponent x, IsOpen.pathComponent x, by rw [hU, Set.inter_univ]⟩
  have hsub : ∀ i, Subsingleton ((singularChainComplexB R ↥(W i)).homology 1) := by
    rintro ⟨S, x, rfl⟩
    have := simplyConnectedSpace_pathComponent h x
    exact Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace
      (A₀ := ModuleCat.of R (ULift.{u} R)) ULift.moduleEquiv
  have hbij := bijective_toModule_homologyMap_iUnion R W hdisj hopen 1
  have hun : Subsingleton (((singularHomologyFunctor (ModuleCat.{max u v} R) 1).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of ↥(⋃ j, W j))) :=
    hbij.surjective.subsingleton
  exact (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of R (ULift.{u} R)) 1
    ((Homeomorph.setCongr hU).trans (Homeomorph.Set.univ X))).symm.toEquiv.subsingleton

end AlgebraicTopology

namespace LinkPoly

open Diagram Metric

/-- A code without crossings and without loops has the Jones polynomial `1`: its only state has
no circle. -/
theorem jones_eq_one_of_numCrossings_eq_zero (P : PD) (o : P.Orientation)
    (hc : P.numCrossings = 0) (hl : P.loops = 0) : jones P o = 1 := by
  have hE : IsEmpty P.Crossing := by
    rw [show P.Crossing = Fin P.numCrossings from rfl, hc]
    infer_instance
  have hD : IsEmpty P.Dart := inferInstanceAs (IsEmpty (P.Crossing × ZMod 4))
  have hU : Unique P.State := Pi.uniqueOfIsEmpty _
  have hcirc : ∀ s : P.State, P.numCircles s = 0 := by
    intro s
    have key : ∀ (β : Type) (inst : Fintype β), IsEmpty β → @Fintype.card β inst = 0 :=
      fun β inst h => @Fintype.card_eq_zero β inst h
    have h0 : numCycles (P.smoothPerm s * P.edgePerm) = 0 :=
      key _ _ ⟨fun q => q.inductionOn fun a => isEmptyElim a⟩
    rw [PD.numCircles, h0, hl]
  have hn : (-1 : LaurentPolynomial ℤ) ^ P.numCrossings = 1 := by rw [hc, pow_zero]
  rw [jones, jonesAt, Fintype.sum_unique, hcirc, hn]
  simp

/-- A code without crossings and with at most one loop has the Conway polynomial `1`: the empty
set of crossings is the only one, and it contributes. -/
theorem conway_eq_one_of_numCrossings_eq_zero (P : PD) (o : P.Orientation)
    (hc : P.numCrossings = 0) (hl : P.loops ≤ 1) : conway P o = 1 := by
  have hcontr : ∀ S : Finset P.Crossing, conway.Contributes P o S := by
    intro S
    unfold conway.Contributes
    rw [dif_neg (by omega)]
    exact hl
  have hcoeff : conway.coeff P o 0 = 1 := by
    unfold conway.coeff
    rw [Finset.powersetCard_zero, Finset.filter_true_of_mem (fun S _ => hcontr S),
      Finset.sum_singleton, Finset.prod_empty]
  have hI : Finset.Iic P.numCrossings = {0} := by
    rw [hc]
    rfl
  rw [conway, hI, Finset.sum_singleton, hcoeff]
  rfl

/-- A code without crossings and with at most one loop has the symmetrised Alexander polynomial
`1`. -/
theorem symmetrizedAlexander_eq_one_of_numCrossings_eq_zero (P : PD) (o : P.Orientation)
    (hc : P.numCrossings = 0) (hl : P.loops ≤ 1) : symmetrizedAlexander P o = 1 := by
  rw [symmetrizedAlexander, conway_eq_one_of_numCrossings_eq_zero P o hc hl, map_one]

/-- A diagram of the link of the 3-sphere without components has neither crossings nor loops. -/
theorem numCrossings_eq_zero_and_loops_eq_zero_of_empty
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K) :
    P.numCrossings = 0 ∧ P.loops = 0 := by
  obtain ⟨L, -, D, ⟨comp, par, hm⟩, -⟩ := hP
  refine ⟨?_, ?_⟩
  · by_contra hne
    exact (comp (⟨0, Nat.pos_of_ne_zero hne⟩, 0)).elim0
  · rw [hm.2.2.2.2.2.2]
    simp

/-- **The empty link.**  The Jones polynomial of a diagram of the link without components is
`1`, and the first homology group with integer coefficients of a double covering of the
3-sphere branched along the empty set is trivial. -/
theorem jones_eq_one_and_subsingleton_homology_of_empty
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (M : Type u) [TopologicalSpace M] (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hp : Manifold3.IsDoubleBranchedCover p K.carrier) :
    jones P o = 1 ∧
      Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) := by
  constructor
  · obtain ⟨hc, hl⟩ := numCrossings_eq_zero_and_loops_eq_zero_of_empty K P o hP
    exact jones_eq_one_of_numCrossings_eq_zero P o hc hl
  · have hK : K.carrier = ∅ := by
      simp [Knot.Link.carrier]
    have hcov : IsCoveringMap p := fun x =>
      (hp.1 x (by rw [hK]; exact Set.notMem_empty x)).to_isEvenlyCovered_preimage
    have hS := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    have hloc : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
    have hM : LocallyPathConnectedSpace M := hcov.locallyPathConnectedSpace
    refine AlgebraicTopology.subsingleton_homology_one_of_loops_nullhomotopic ℤ fun m γ => ?_
    exact Path.Homotopic.Quotient.eq.1
      (hcov.injective_path_homotopic_map m m (Subsingleton.elim _ _))

end LinkPoly
