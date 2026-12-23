import Canon.Lemmas.Links2.Proofs.CraneYetter.FacetSum
import Canon.Lemmas.Links2.Proofs.DouglasReutter.RibbonStateSum

/-!
# The Crane–Yetter sum of an ordered oriented combinatorial 4-manifold

`Canon.StateSum.craneYetterSum` is the state sum of Crane, Yetter and Kauffman of an ordered
oriented combinatorial 4-manifold, for a complete family of simple objects of a ribbon category and
bases of the coupling spaces.  It is the official sum `CraneYetter.IsStateSum.stateSum` of the
triangulation that numbers the vertices in their order.  So the official state sums
`CraneYetter.IsStateSum` of a triangulated 4-manifold are its values for the orientations that give
a fundamental cycle.

## Main results

* `Published2.Links.CraneYetter.craneYetterSum_eq_stateSum`: the two sums, for every combinatorial
  manifold.
* `Published2.Links.CraneYetter.isStateSum_iff`: the official state sums of a triangulated manifold.
-/

universe w v u i t t' w'

open CategoryTheory MonoidalCategory TensorCat Canon.StateSum CraneYetter.Bridge
open scoped Manifold

namespace Published2.Links.CraneYetter

section Sum

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsFiniteSemisimpleSpherical k C]
  {ι : Type i} [Fintype ι] [DecidableEq ι] {J : ι → C} (hJ : Canon.IsCompleteSimpleFamily k J)
  (B : VertexBases k J) {V : Type t} [DecidableEq V] [Fintype V]

include hJ in
/-- A renaming of the vertices that keeps the simplices and their signs does not change the state
sum. -/
theorem craneYetterSum_eq_of_equiv {M : Canon.OrientedCombinatorialFourManifold V} {W : Type t'}
    [DecidableEq W] [Fintype W] {N : Canon.OrientedCombinatorialFourManifold W} {g : W ≃ V}
    {E : ∀ n, N.Simplex n ≃ M.Simplex n} (hE : ∀ n (s : N.Simplex n) i, (E n s).1 i = g (s.1 i))
    (hsign : ∀ s, M.sign (E 4 s) = N.sign s) :
    craneYetterSum k J N B = craneYetterSum k J M B := by
  classical
  rw [craneYetterSum_eq_sum_tenJAction hJ, craneYetterSum_eq_sum_tenJAction hJ]
  symm
  refine Fintype.sum_equiv ((E 2).arrowCongr (Equiv.refl _)).symm _ _ fun f =>
    congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ (Fintype.prod_equiv (E 2) _ _ fun _ => rfl).symm)
      (DouglasReutter.tenJAction_comp_equiv hE hsign f).symm
  rw [Fintype.card_congr g, Fintype.card_congr (E 1)]

include hJ in
/-- For every ordered oriented combinatorial 4-manifold `N` the state sum of Crane, Yetter and
Kauffman in a complete family of simple objects and any bases is the official sum of the
triangulation that numbers the vertices of `N` in their order. -/
theorem craneYetterSum_eq_stateSum [IsSemisimple C]
    (N : Canon.OrientedCombinatorialFourManifold V) :
    craneYetterSum k J N B = _root_.CraneYetter.IsStateSum.stateSum k (otherTwist C) J B
      (Triangulation.signOrientation N) := by
  rw [stateSum_eq_craneYetterSum (θ := otherTwist C) (fun _ => rfl)
    (Triangulation.isCombinatorialFourManifold_triangulation N) _ B (by convert hJ)
    (isRibbon_otherTwist C)]
  exact (craneYetterSum_eq_of_equiv hJ B (M := N) (N := combinatorialFourManifold _
      (Triangulation.isCombinatorialFourManifold_triangulation N) (Triangulation.signOrientation N))
    (g := (Triangulation.numbering N).symm)
    (E := fun n => (simplexEquiv _ n).trans (Triangulation.tupleEquiv N n))
    (fun _ s i => congrArg (Triangulation.numbering N).symm (vertex_simplexEquiv s i))
    fun _ => rfl).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type w'} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {T : TriangulationB M}

open Classical in
/-- The official state sums of a triangulation of an oriented manifold, if it is a combinatorial
4-manifold, are the state sums of Crane, Yetter and Kauffman of this combinatorial manifold, for the
orientations that give a fundamental cycle, in any complete family of simple objects and any bases.
The sum of the squares of the dimensions must not vanish, as in the official definition. -/
theorem isStateSum_iff [IsFusion k C] {ι : Type u} [Fintype ι] {J : ι → C}
    (hJ : Canon.IsCompleteSimpleFamily k J) (B : VertexBases k J)
    (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex) (z : k) :
    _root_.CraneYetter.IsStateSum k (otherTwist C) M o T z ↔ familyDimension k J ≠ 0 ∧
      ∃ oT : T.Orientation 4, Manifold.IsFundamentalCycle o oT.singularChain ∧
        z = craneYetterSum k J (combinatorialFourManifold T hT oT) B := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  obtain ⟨R, rfl⟩ := exists_rigidCategory (IsMultitensor.rigid (k := k) (C := C))
  have : Canon.IsFusionCategory k C := IsFusion.toOtherFusionCategory k C
  have : Finite (Canon.SimpleClass C) :=
    Canon.IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
    FacetSum.hasScalarEnd_of_simple hJ s.rep
  let _ := Fintype.ofFinite (Canon.SimpleClass C)
  have : Nonempty (Canon.SimpleClass C) := ⟨Canon.unitClass k C⟩
  have hR := Canon.isCompleteSimpleFamily_rep k (C := C)
  have hC : Canon.IsFiniteSemisimpleSpherical k C := inferInstance
  refine (@FacetSum.isStateSum_iff k _ C _ _ _ _ _ _ _ _ (otherTwist C) E _ _ H _ I M _ _ _ o T
    ⟨inferInstance, isRibbon_otherTwist C⟩ hT z hC _ _ _ _ hR).trans ?_
  rw [hJ.familyDimension_eq hR]
  refine and_congr Iff.rfl (exists_congr fun oT => and_congr_right fun _ => ?_)
  rw [craneYetterSum_eq_of_isCompleteSimpleFamily hJ hR B fun _ _ _ => Module.finBasis k _,
    craneYetterSum_eq_facetSum hT oT hR _ fun _ hs => FacetSum.exists_fourSimplex hT oT hs]
  exact Iff.rfl

end Sum

end Published2.Links.CraneYetter
