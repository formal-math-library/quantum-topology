import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdgeMap
import Canon.Lemmas.DerivedGeometry.IndProper.ValueTransport
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges
import Canon.Lemmas.LanglandsTheory.Kashiwara.BoundedTorsion
import Canon.Lemmas.LanglandsTheory.Kashiwara.Equations

/-!
# Bounds on values across a cut-out locus

Let `S` and `O` be cut out in `W` and let a sheaf on a prestack over `W_dR` have zero values at
the points over `S`.  If above degree `b` its values at the points over `O` have no homology,
neither have its values anywhere: extension from the complement of a cut-out locus is left exact,
with the bound unchanged.

## Main results

* `LanglandsTheory.Kashiwara.CutOut.homologyVanishes_valueTuple`: the bound.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat CommDGAlgCat

noncomputable section

namespace LanglandsTheory.Kashiwara

open DerivedGeometry.Prestack DerivedGeometry.ClosedSupport

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} {S O : Set W.obj}

omit [CharZero k] in
/-- A property of the image of a class along an edge is that of its image along the map whose
edge it is. -/
theorem toZeroHomology_edgeAlgebraMap_iff (P : ∀ T : CommDGAlgCat.{u} k, T.zeroHomology → Prop)
    {s t : (DGAlgebra k) _⦋0⦌} {T : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (g : SSet.Edge s t) (φ : (algebraOf s).1 ⟶ T.1) (hg : g.edge = (algebraEdge φ).edge)
    (c : zeroCycles (algebraOf s).1) :
    P (algebraOf t).1 (CommDGAlgCat.toZeroHomology _ (zeroCyclesMap (edgeAlgebraMap g) c)) ↔
      P T.1 (CommDGAlgCat.toZeroHomology T.1 (zeroCyclesMap φ c)) := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq s
  obtain rfl : t = algebraVertex T :=
    (g.tgt_eq.symm.trans (congrArg _ hg)).trans (algebraEdge φ).tgt_eq
  obtain rfl : g = algebraEdge (R := R) φ := SSet.Edge.ext hg
  refine iff_of_eq (congrArg (fun m : R.1 ⟶ T.1 => P T.1
    (CommDGAlgCat.toZeroHomology T.1 (zeroCyclesMap m c))) ?_)
  exact ((Category.id_comp _).trans (Category.comp_id _)).trans (simplexMap_algebraEdge φ)

/-- Every map out of the algebra of a point has an edge over it, at whose end the value has
homology where the base change of the value has. -/
theorem exists_edge_homologyVanishes_baseChange {U : Prestack k} (F : (QCoh U : SSet.{u + 1}) _⦋0⦌)
    {x : (dgPoints U : SSet.{u + 1}) _⦋0⦌} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra U).app _ x = algebraVertex R) {M : SemifreeModule R.1.obj}
    (hM : valueTuple U F x = oneTuple R M) (T : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (φ : R.1 ⟶ T.1) :
    ∃ (y : (dgPoints U : SSet.{u + 1}) _⦋0⦌) (g : SSet.Edge x y),
      (dgPoints.algebra U).app _ g.edge = (algebraEdge φ).edge ∧ ∀ m,
        (∀ a, ((valueTuple U F y).obj a).toDGModule.HomologyVanishes m) →
          (M.baseChange φ.hom).toDGModule.HomologyVanishes m := by
  have hv : SSet.leftFibrations (dgPoints.algebra U) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (isPullback_dgPoints U) U.2
  obtain ⟨g₁, hs, hvg, -⟩ := (isCoCartesianFibration_of_leftFibrations hv).2 x
    (algebraEdge φ).edge ((algebraEdge φ).src_eq.trans hR.symm)
  exact ⟨_, SSet.Edge.mk g₁ hs rfl, hvg, fun m hm =>
    (forall_homologyVanishes_valueTuple_iff F φ hvg (hs.symm ▸ hM) m).1 hm⟩

/-- **Left exactness of extension across a cut-out locus**: if a sheaf over `W_dR` has zero
values over `S` and values without homology above degree `b` over `O`, it has values without
homology above degree `b` at every point. -/
theorem CutOut.homologyVanishes_valueTuple (h : CutOut W S O) {U : Prestack k}
    (t : U ⟶ ClassicalPrestack.deRham W) (F : (QCoh U : SSet.{u + 1}) _⦋0⦌) {b : ℤ}
    (hS : ∀ y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W S), ∀ n a,
      ((valueTuple U F y).obj a).toDGModule.HomologyVanishes n)
    (hO : ∀ y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W O), ∀ n, b < n → ∀ a,
      ((valueTuple U F y).obj a).toDGModule.HomologyVanishes n)
    (x : (dgPoints U : SSet.{u + 1}) _⦋0⦌) {n : ℤ} (hn : b < n) :
    ∀ a, ((valueTuple U F x).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨r, c, hc⟩ := h.exists_equations t x
  let R := algebraOf ((dgPoints.algebra U).app _ x)
  have hR : (dgPoints.algebra U).app _ x = algebraVertex R := CoherentNerve.eq_vertexOf_obj _
  obtain ⟨M, hM⟩ := exists_valueTuple_eq F hR
  rw [hM]
  refine fun _ => homologyVanishes_of_baseChange_koszulIncl M c (fun a m hm => ?_)
    (fun m _ => ?_) n hn
  · obtain ⟨y, g, hg, hy⟩ := exists_edge_homologyVanishes_baseChange F hR hM
      ⟨openPoint (c a), isSemifree_openPoint R.2 (c a)⟩ (openPointIncl (c a))
    refine torsionIn_of_baseChange_openPointIncl (c a) M (hy m ?_)
    refine hO y ((hc y g).2.2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨a, rfl⟩) ?_)) m hm
    exact (toZeroHomology_edgeAlgebraMap_iff (fun _ z => IsUnit z) _ _
      ((SSet.Edge.map_edge _ _).trans hg) (c a)).2 (isUnit_toZeroHomology_openPointIncl (c a))
  · obtain ⟨y, g, hg, hy⟩ := exists_edge_homologyVanishes_baseChange F hR hM
      ⟨koszulAlgebra c, isSemifree_koszulAlgebra R.2 c⟩ (koszulIncl c)
    refine hy m ?_
    refine hS y ((hc y g).1.2 fun a => ?_) m
    refine (toZeroHomology_edgeAlgebraMap_iff (fun _ z => IsNilpotent z) _ _
      ((SSet.Edge.map_edge _ _).trans hg) (c a)).2 ?_
    have h₀ : CommDGAlgCat.toZeroHomology (koszulAlgebra c)
        (zeroCyclesMap (koszulIncl c) (c a)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (exists_koszulGen c a)
    exact h₀ ▸ IsNilpotent.zero

end LanglandsTheory.Kashiwara
