/-
The Crane–Yetter sum of an oriented family of 4-simplices and the official state sum.
-/
import Canon.Bridge.Proofs.CraneYetter.Invariant
import Canon.Bridge.Proofs.CraneYetter.Moves.GoodManifold
import Canon.Bridge.Proofs.CraneYetter.Moves.Manifold
import Canon.Bridge.Proofs.StateSum.FourManifold.VertexLinks

/-!
# The Crane–Yetter sum of a triangulation as the sum of its oriented 4-simplices

The proofs form the Crane–Yetter sum `CraneYetter.Bridge.facetSum` of any finite family of oriented
4-simplices: a sum over a label of every triangle and an index of every tetrahedron.  The official
state sum `CraneYetter.IsStateSum` is formed from a triangulation of an oriented 4-manifold and
labels the tetrahedra too.  For the family of the oriented 4-simplices of a triangulated
combinatorial 4-manifold the two sums are equal, so the official state sums of the triangulation
are the sums of these families.  The triangulations of class `C¹` of the 4-manifolds without
boundary are combinatorial.

## Main results

* `Published2.Links.FacetSum.stateSum_eq_facetSum`: the two sums are equal.
* `Published2.Links.FacetSum.isStateSum_iff`: the official state sums of a triangulated
  combinatorial 4-manifold.
* `Published2.Links.FacetSum.isStateSum_iff_of_isOfClass`: the same for triangulations of class
  `C¹`.
-/

universe w v u w' i

open CategoryTheory MonoidalCategory Limits TensorCat Canon.Pachner CraneYetter CraneYetter.Bridge
open scoped Manifold

namespace Published2.Links.FacetSum

section Sum

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsFiniteSemisimpleSpherical k C]
  {θ : 𝟭 C ≅ 𝟭 C} {ι : Type i} [Fintype ι] [Nonempty ι] {J : ι → C}
  {X : Type w'} [TopologicalSpace X] {T : TriangulationB X}
  (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex) (oT : T.Orientation 4)

include hT oT in
/-- Every simplex of a triangulated combinatorial 4-manifold lies in a 4-simplex. -/
theorem exists_fourSimplex {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces) :
    ∃ t ∈ T.complex.faces, t.card = 5 ∧ s ⊆ t := by
  obtain ⟨f, hf, hsf⟩ := ((combinatorialFourManifold T hT oT).exists_mem_superset_iff
    (mem_topFacets_iff hT oT) (T.nonempty_of_mem s hs)).2 hs
  exact ⟨f, (mem_topFacets.1 hf).1, (mem_topFacets.1 hf).2, hsf⟩

include hT in
open Classical in
/-- The official state sum of a triangulated combinatorial 4-manifold, for a complete family of
simple objects and any bases, is the sum of the family of its oriented 4-simplices. -/
theorem stateSum_eq_facetSum [TensorCat.IsSemisimple C] (hr : IsRibbon θ)
    (hθ : ∀ X : C, (Canon.RibbonCategory.twist X).hom = θ.hom.app X)
    (hJ : Canon.IsCompleteSimpleFamily k J)
    (B : ∀ a b c : ι, Module.Basis (Fin (Module.finrank k (J a ⊗ J b ⟶ J c))) k
      (J a ⊗ J b ⟶ J c)) :
    IsStateSum.stateSum k θ J B oT =
      facetSum k J (orientedTuples (topFacets T) (facetSign oT)) :=
  (stateSum_eq_craneYetterSum hθ hT oT B hJ hr).trans
    (craneYetterSum_eq_facetSum hT oT hJ B fun _ hs => exists_fourSimplex hT oT hs)

include hT in
open Classical in
/-- The sum of the oriented 4-simplices of a triangulated combinatorial 4-manifold does not depend
on the complete family of simple objects. -/
theorem facetSum_eq_of_isCompleteSimpleFamily (hJ : Canon.IsCompleteSimpleFamily k J)
    {ι' : Type i} [Fintype ι'] [Nonempty ι'] {J' : ι' → C}
    (hJ' : Canon.IsCompleteSimpleFamily k J') :
    facetSum k J (orientedTuples (topFacets T) (facetSign oT)) =
      facetSum k J' (orientedTuples (topFacets T) (facetSign oT)) := by
  rw [← craneYetterSum_eq_facetSum hT oT hJ (fun _ _ _ => Module.finBasis k _)
    fun _ hs => exists_fourSimplex hT oT hs, ← craneYetterSum_eq_facetSum hT oT hJ'
    (fun _ _ _ => Module.finBasis k _) fun _ hs => exists_fourSimplex hT oT hs]
  exact Canon.StateSum.craneYetterSum_eq_of_isCompleteSimpleFamily hJ hJ' _ _

end Sum

section Relation

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type w'} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M} {T : TriangulationB M}

omit [BraidedCategory C] in
/-- A simple object has only the scalars as endomorphisms when there is a complete family of simple
objects. -/
theorem hasScalarEnd_of_simple [Canon.PivotalCategory C] [Canon.IsFiniteSemisimpleSpherical k C]
    {ι : Type i} [Fintype ι] [DecidableEq ι] {J : ι → C} (hJ : Canon.IsCompleteSimpleFamily k J)
    (X : C) [Simple X] : Canon.HasScalarEnd_o k X := by
  obtain ⟨a, f, g, hfg⟩ : ∃ a, ∃ (f : X ⟶ J a) (g : J a ⟶ X), f ≫ g ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨z, hz⟩ := (hJ.composition_bijective X X).2 (𝟙 X)
    refine id_nonzero X ?_
    rw [← hz]
    suffices h : (DirectSum.toModule k ι (X ⟶ X) fun i =>
        TensorProduct.lift (Linear.comp X (J i) X :
          (X ⟶ J i) →ₗ[k] (J i ⟶ X) →ₗ[k] (X ⟶ X))) = 0 by rw [h]; rfl
    exact DirectSum.linearMap_ext k fun i => TensorProduct.ext' fun f g => by
      simpa using hcon i f g
  have := hJ.hasScalarEnd a
  have := isIso_of_hom_simple hfg
  let g' := g ≫ inv (f ≫ g)
  have h1 : f ≫ g' = 𝟙 X := by rw [← Category.assoc, IsIso.hom_inv_id]
  have h2 : g' ≫ f = Canon.endScalar k (g' ≫ f) • 𝟙 (J a) := (Canon.endScalar_smul_id _).symm
  have h3 : Canon.endScalar k (g' ≫ f) = 1 := by
    have h : (Canon.endScalar k (g' ≫ f) - 1) • f = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      conv_rhs => rw [← Category.id_comp f, ← h1, Category.assoc, h2, Linear.comp_smul,
        Category.comp_id]
    refine sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right fun h0 => hfg ?_)
    rw [h0, zero_comp]
  rw [h3, one_smul] at h2
  let e : X ≅ J a := ⟨f, g', h1, h2⟩
  refine Canon.HasScalarEnd_o.of_finrank k ?_
  rw [← hJ.finrank_end a]
  exact (Linear.homCongr k e e).finrank_eq

open Classical in
/-- The scalar `z` is an official state sum of a triangulated combinatorial 4-manifold with an
orientation exactly when it is the sum of the family of the 4-simplices of the triangulation,
oriented by a fundamental cycle; this holds for every complete family `J` of simple objects.
The sum of the squares of the dimensions must not vanish, as in the official definition. -/
theorem isStateSum_iff (hP : IsPremodular k θ)
    (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex) {z : k} :
    letI := toOtherRibbonCategory θ hP.2
    ∀ [Canon.IsFiniteSemisimpleSpherical k C] {ι : Type u} [Fintype ι] [Nonempty ι] {J : ι → C},
      Canon.IsCompleteSimpleFamily k J →
      (IsStateSum k θ M o T z ↔ Canon.StateSum.familyDimension k J ≠ 0 ∧
        ∃ oT : T.Orientation 4, Manifold.IsFundamentalCycle o oT.singularChain ∧
          z = facetSum k J (orientedTuples (topFacets T) (facetSign oT))) := by
  let _ := toOtherRibbonCategory θ hP.2
  intro _ ι _ _ J hJ
  have : IsFusion k C := hP.1
  have : Canon.IsFusionCategory k C := TensorCat.IsFusion.toOtherFusionCategory k C
  have : Finite (Canon.SimpleClass C) :=
    Canon.IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
    hasScalarEnd_of_simple hJ s.rep
  let _ := Fintype.ofFinite (Canon.SimpleClass C)
  have : Nonempty (Canon.SimpleClass C) := ⟨Canon.unitClass k C⟩
  constructor
  · rintro ⟨S, B, oT, -, hS, -, -, -, hN, hoT, rfl⟩
    have hS' := isCompleteSimpleFamily_of_mk_eq (k := k) hS
    refine ⟨fun h0 => hN ?_, oT, hoT, ?_⟩
    · rw [hJ.familyDimension_eq hS'] at h0
      rw [← h0, ← finsum_comp_equiv otherSimpleClassEquiv, finsum_eq_sum_of_fintype]
      exact Finset.sum_congr rfl fun a _ =>
        congrArg (· ^ 2) (qdim_eq_ribbonScalarDim (fun _ => rfl) _).symm
    · rw [facetSum_eq_of_isCompleteSimpleFamily hT oT hJ hS']
      exact stateSum_eq_facetSum hT oT hP.2 (fun _ => rfl) hS' B
  · rintro ⟨hN, oT, hoT, rfl⟩
    have : NeZero (Canon.sphericalDim k C) := ⟨by
      rw [hJ.familyDimension_eq (Canon.isCompleteSimpleFamily_rep k)] at hN
      exact hN⟩
    have h := isStateSum_craneYetterInvariant (o := o) hT hP oT hoT
    have h' : Canon.craneYetterInvariant k C (combinatorialFourManifold T hT oT) =
        facetSum k J (orientedTuples (topFacets T) (facetSign oT)) := by
      rw [facetSum_eq_of_isCompleteSimpleFamily hT oT hJ (Canon.isCompleteSimpleFamily_rep k)]
      exact craneYetterSum_eq_facetSum hT oT (Canon.isCompleteSimpleFamily_rep k) _
        fun _ hs => exists_fourSimplex hT oT hs
    exact h' ▸ h

open Classical in
/-- The scalar `z` is an official state sum of a triangulation of class `C¹` of an oriented
4-manifold without boundary exactly when it is the sum of the family of its 4-simplices, oriented
by a fundamental cycle. -/
theorem isStateSum_iff_of_isOfClass [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    (hdim : Module.finrank ℝ E = 4) (hP : IsPremodular k θ) (hT : T.IsOfClass I 1) {z : k} :
    letI := toOtherRibbonCategory θ hP.2
    ∀ [Canon.IsFiniteSemisimpleSpherical k C] {ι : Type u} [Fintype ι] [Nonempty ι] {J : ι → C},
      Canon.IsCompleteSimpleFamily k J →
      (IsStateSum k θ M o T z ↔ Canon.StateSum.familyDimension k J ≠ 0 ∧
        ∃ oT : T.Orientation 4, Manifold.IsFundamentalCycle o oT.singularChain ∧
          z = facetSum k J (orientedTuples (topFacets T) (facetSign oT))) :=
  isStateSum_iff hP (hT.isCombinatorialFourManifold hdim)

end Relation

end Published2.Links.FacetSum
