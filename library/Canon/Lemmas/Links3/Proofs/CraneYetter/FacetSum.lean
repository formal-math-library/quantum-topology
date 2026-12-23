/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.CraneYetter.Invariant
import Canon.Bridge.Proofs.CraneYetter.TriangulationIndependence
import Canon.Lemmas.Links3.Proofs.CraneYetter.Frame

/-!
# The Crane–Yetter sum of an oriented family and the official state sum

The proof that the Crane–Yetter invariant does not depend on the triangulation works with
`CraneYetter.Bridge.facetSumWith`, a sum defined for every finite oriented family of 4-simplices
and every choice of frames of the morphism spaces.  The official notion is
`CraneYetter.IsStateSum`: the scalars that are state sums of a triangulation of an oriented
4-manifold.  Here they are shown to agree: for the positively oriented 4-simplices of a
triangulation, and for frames of any size, the sum of the family is the state sum.  So
`facetSumWith` extends the official sum to families that triangulate no manifold.

## Main results

* `Published3.Links.FacetSum.facetSumWith_eq_facetSum`: the sum of a closed family does not depend
  on the frames or on their size.
* `Published3.Links.FacetSum.stateSum_eq_facetSumWith`: the state sum formed with given simple
  objects, bases and signs is the sum of the family.
* `Published3.Links.FacetSum.isStateSum_iff`: a scalar is a state sum of a triangulation of an
  oriented manifold exactly when it is the sum of the family of its 4-simplices, for signs that
  give a fundamental cycle.
-/

universe w v u w' i t

namespace Published3.Links.FacetSum

open CategoryTheory MonoidalCategory TensorCat CraneYetter CraneYetter.Bridge
open Canon.Pachner (orientedTuples)
open scoped Manifold

section Frames

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsFiniteSemisimpleSpherical k C]
  {ι : Type i} {J : ι → C} {m n : ℕ} {V : Type t} [LinearOrder V] {P : Finset (Fin 5 → V)}

/-- Padding the frames with zeros does not change the sum of a closed family. -/
theorem facetSumWith_enlarge [Fintype ι] [Nonempty ι] [NeZero m] [NeZero n]
    (hP : Facets.IsClosed P) (h : m ≤ n) (E : (Fin 4 → V) → FrameFamily k J m) :
    facetSumWith (fun q x y z w => padFrame (E q x y z w) (Fin.castLEEmb h)) P =
      facetSumWith E P := by
  classical
  refine congrArg _ (Finset.sum_congr rfl fun x _ => congrArg _ ?_)
  symm
  refine Fintype.sum_of_injective (fun y q => Fin.castLE h (y q))
    (fun y y' hy => funext fun q => Fin.castLE_injective h (congrFun hy q)) _ _
    (fun y hy => ?_) fun y => ?_
  · -- an index beyond the old size belongs to a zero vector
    obtain ⟨q, hq⟩ : ∃ q, ¬ (y q : ℕ) < m := by
      by_contra hc
      push Not at hc
      exact hy ⟨fun q => ⟨y q, hc q⟩, funext fun q => Fin.ext rfl⟩
    obtain ⟨t₁, -, i₁, -, h₁, -, -, hq₁, -, hup, -, -⟩ := hP.exists_cofaces q.2
    refine Finset.prod_eq_zero h₁ ?_
    obtain ⟨L, hL⟩ := exists_term_eq_vec (fun q x y z w => padFrame (E q x y z w) (Fin.castLEEmb h))
      (Function.updateFinset (fun _ => Classical.arbitrary ι) (Facets.faces P 3) x)
      (Function.updateFinset (fun _ => 0) (Facets.faces P 4) y) t₁ (decide (t₁ ∈ P)) i₁
      (by simpa [Facets.IsUp] using hup)
    rw [hL _ _ fun _ _ => ⟨rfl, rfl⟩]
    have hy' : ∀ q', q' = q.1 →
        ¬ (Function.updateFinset (fun _ => (0 : Fin n)) (Facets.faces P 4) y q' : ℕ) < m := by
      rintro _ rfl
      rwa [Function.updateFinset, dif_pos q.2]
    convert L.map_zero
    refine padFrame_vec_of_notMem _ _ fun hi => ?_
    obtain ⟨i, hi⟩ := hi
    exact hy' _ hq₁ (hi ▸ i.isLt)
  · set j := Function.updateFinset (fun _ => (0 : Fin m)) (Facets.faces P 4) y
    set j' := Function.updateFinset (fun _ => (0 : Fin n)) (Facets.faces P 4)
      fun q => Fin.castLE h (y q)
    have hj : ∀ q, j' q = Fin.castLEEmb h (j q) := fun q => Fin.ext <| by
      simp only [j, j', Function.updateFinset]
      split_ifs <;> simp
    refine Finset.prod_congr rfl fun s _ => ?_
    unfold term
    cases decide (s ∈ P) <;>
      simp only [cond_true, cond_false, posTerm, negTerm, hj, padFrame_vec_apply,
        padFrame_dual_apply]

/-- The sum of a closed family does not depend on the frames, nor on their size. -/
theorem facetSumWith_eq_facetSum [Fintype ι] [Nonempty ι] [NeZero m] (hP : Facets.IsClosed P)
    (E : (Fin 4 → V) → FrameFamily k J m) : facetSumWith E P = facetSum k J P := by
  have : NeZero (max m (frameSize k J)) :=
    ⟨((Nat.pos_of_neZero m).trans_le (le_max_left _ _)).ne'⟩
  rw [facetSum, ← facetSumWith_enlarge hP (le_max_left m (frameSize k J)) E,
    ← facetSumWith_enlarge hP (le_max_right m (frameSize k J)) fun _ => canonicalFrames k J]
  exact facetSumWith_congr hP _ _

end Frames

section Triangulation

variable {X : Type w'} [TopologicalSpace X] {T : TriangulationB X}
  (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex) (oT : T.Orientation 4)

include hT in
/-- The positively oriented 4-simplices of a triangulated combinatorial 4-manifold form a closed
family. -/
theorem isClosed_orientedTuples :
    Facets.IsClosed (orientedTuples (topFacets T) (facetSign oT)) := by
  have hF := (isGoodFacets_topFacets hT oT).toPseudo
  exact hF.isClosed_orientedTuples ((isSignChain_topChain oT).isCoherent hF
    (Canon.Stellar.isCycle_topChain (by norm_num) oT))

include hT oT in
/-- Every simplex of an oriented triangulated combinatorial 4-manifold lies in a 4-simplex. -/
theorem exists_superset (s : Finset (Fin T.numVertices)) (hs : s ∈ T.complex.faces) :
    ∃ t ∈ T.complex.faces, t.card = 5 ∧ s ⊆ t := by
  obtain ⟨f, hf, hsf⟩ := ((combinatorialFourManifold T hT oT).exists_mem_superset_iff
    (mem_topFacets_iff hT oT) (T.nonempty_of_mem s hs)).2 hs
  exact ⟨f, (mem_topFacets.1 hf).1, (mem_topFacets.1 hf).2, hsf⟩

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsFiniteSemisimpleSpherical k C]
  {θ : 𝟭 C ≅ 𝟭 C} {ι : Type i} [Fintype ι] [Nonempty ι] [DecidableEq ι] {J : ι → C}

include hT in
/-- The official state sum of a triangulation with signs `oT`, formed with the members of a
complete family of simple objects and any bases, is the sum of the family of the positively
oriented 4-simplices in any frames. -/
theorem stateSum_eq_facetSumWith [IsSemisimple C] (hr : IsRibbon θ)
    (hθ : ∀ X : C, (Canon.RibbonCategory.twist X).hom = θ.hom.app X)
    (hJ : Canon.IsCompleteSimpleFamily k J) (B : Canon.StateSum.VertexBases k J) {m : ℕ} [NeZero m]
    (E : (Fin 4 → Fin T.numVertices) → FrameFamily k J m) :
    IsStateSum.stateSum k θ J B oT =
      facetSumWith E (orientedTuples (topFacets T) (facetSign oT)) := by
  rw [facetSumWith_eq_facetSum (isClosed_orientedTuples hT oT),
    ← craneYetterSum_eq_facetSum hT oT hJ B (exists_superset hT oT)]
  convert stateSum_eq_craneYetterSum hθ hT oT B hJ hr

end Triangulation

section Manifold

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.IsFusionCategory k C] [Finite (Canon.SimpleClass C)]
  [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep] {θ : 𝟭 C ≅ 𝟭 C}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} {M : Type w'} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M} {T : TriangulationB M}

/-- **The state sums of a triangulation are the sums of the families of its 4-simplices.**  Let
`C` with the twist `θ` be a pre-modular category of non-zero dimension and `T` a triangulation of
an oriented manifold whose vertex links are combinatorial spheres.  Then `z` is a state sum of `T`
exactly when it is the sum of the family of the positive 4-simplices of `T`, for some signs that
give a fundamental cycle, in any frames for any complete family of simple objects. -/
theorem isStateSum_iff (hC : IsPremodular k θ)
    (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex) {ι : Type u} [Fintype ι]
    [Nonempty ι] {J : ι → C} :
    letI := toOtherRibbonCategory θ hC.2
    haveI := Canon.isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
    ∀ [NeZero (Canon.sphericalDim k C)] [DecidableEq ι], Canon.IsCompleteSimpleFamily k J →
      ∀ {m : ℕ} [NeZero m] (E : (Fin 4 → Fin T.numVertices) → FrameFamily k J m) (z : k),
      IsStateSum k θ M o T z ↔ ∃ oT : T.Orientation 4,
        Manifold.IsFundamentalCycle o oT.singularChain ∧
          z = facetSumWith E (orientedTuples (topFacets T) (facetSign oT)) := by
  classical
  let _ := toOtherRibbonCategory θ hC.2
  have := Canon.isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  have : IsFusion k C := hC.1
  intro _ _ hJ m _ E z
  have key : ∀ oT : T.Orientation 4,
      Canon.craneYetterInvariant k C (combinatorialFourManifold T hT oT) =
        facetSumWith E (orientedTuples (topFacets T) (facetSign oT)) := fun oT => by
    rw [facetSumWith_eq_facetSum (isClosed_orientedTuples hT oT),
      ← craneYetterSum_eq_facetSum hT oT hJ (fun _ _ _ => Module.finBasis k _)
        (exists_superset hT oT)]
    unfold Canon.craneYetterInvariant
    convert! Canon.StateSum.craneYetterSum_eq_of_isCompleteSimpleFamily
      (Canon.isCompleteSimpleFamily_rep k) hJ _ _
  constructor
  · intro h
    obtain ⟨oT, hoT, rfl⟩ := exists_eq_craneYetterInvariant hC.2 hT h
    exact ⟨oT, hoT, key oT⟩
  · rintro ⟨oT, hoT, rfl⟩
    rw [← key oT]
    exact isStateSum_craneYetterInvariant hT hC oT hoT

end Manifold

end Published3.Links.FacetSum
