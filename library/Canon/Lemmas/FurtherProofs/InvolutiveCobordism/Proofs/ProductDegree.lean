/-
The degree of the product with a homogeneous chain of torsion generators.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Proofs.CornerMaps
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Proofs.CarriedIndex
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Proofs.TriangleTorsion

/-!
# The degree of products

Three families of a multi-diagram with one basepoint are considered, of which the middle one is
rationally spanned by what it has in common with each of the other two.  So it is for handleslides
and for the two-handles that cancel a one-handle rationally.  Then the product with a homogeneous
chain of torsion generators of the last two families carries torsion generators to torsion
generators and changes the absolute degree by that of the chain less half the number of circles: it
keeps it for the top generator of equivalent families, and lowers it by one half for that of a
single two-handle.

## Main definitions

* `FurtherProofs.InvolutiveCobordism.HasTorsionDegree`: homogeneous chains of torsion generators.

* `FurtherProofs.InvolutiveCobordism.familySpan`: the classes that a family spans.

## Main results

* `FurtherProofs.InvolutiveCobordism.isTorsionAt_of_rightProduct_ne_zero`: torsion generators.
* `FurtherProofs.InvolutiveCobordism.modelDegree_of_rightProduct_ne_zero`: the degree.
-/

open Set HeegaardFloer FloerAnalysis Bruschlinsky
open FloerTheory.AbsoluteGrading
open FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
open FurtherTheory.FloerNaturality FurtherTheory.FloerNaturality.Associativity
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InvolutiveCobordism

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {Ms : GradingModels}

/-- The families of a multi-diagram are families of the diagram of each pair. -/
theorem isDiagramFamily_curve (hij : i ≠ j) (l : Fin N) :
    IsDiagramFamily (D.pair i j hij) (D.curve l) :=
  ⟨D.curve_isSmoothEmbedding l, D.curve_disjoint l, fun k => D.w_notMem k l, D.component l⟩

/-- The chain is made of torsion generators of absolute degree `g`. -/
def HasTorsionDegree (Ms : GradingModels) (D : PointedDiagram) (g : ℚ)
    (θ : D.Generator × ↥(Iic (0 : ℤ)) →₀ ZMod 2) : Prop :=
  ∀ q ∈ θ.support, IsTorsionAt D q.1 ∧ modelDegree Ms D q.1 + 2 * ((q.2 : ℤ) : ℚ) = g

/-- A family of a multi-diagram with one basepoint is an attaching system. -/
theorem isAttachingFamily_curve (hk : D.k = 1) (m : Fin D.k) (i : Fin N) :
    IsAttachingFamily (D.curve i) (D.w m) := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  refine ⟨D.curve_isSmoothEmbedding i, D.curve_disjoint i, ?_, D.w_notMem m i⟩
  refine isPreconnected_of_forall (D.w m) fun p hp => ?_
  obtain ⟨m', hm', -⟩ := D.component i p hp
  exact ⟨_, connectedComponentIn_subset _ _, Subsingleton.elim m' m ▸ hm',
    mem_connectedComponentIn hp, isPreconnected_connectedComponentIn⟩

/-- The rational classes that the circles of a family span. -/
def familySpan (hk : D.k = 1) (m : Fin D.k) (i : Fin N) : Submodule ℚ (H1 D.Surface →ₗ[ℤ] ℚ) :=
  systemSpan ℚ (isAttachingFamily_curve hk m i)

variable (hk : D.k = 1) (m : Fin D.k) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {g : ℚ} {θ : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2} {K : D.FamilyOn} {x : D.Generator i j}
  {y : D.Generator i l} {n : ℤ}

/-- A coefficient of the product with a chain is a triangle with one of its generators. -/
theorem exists_triangle_of_rightProduct_ne_zero (hn : rightProduct m K θ x y n ≠ 0) :
    ∃ q ∈ θ.support, ∃ ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 q.1.1 y.1,
        HasShiftedIndex (D.w m) ψ (0 - 2 * (n + (q.2 : ℤ))) := by
  obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hcount : triangles m K x q.1 y (n + q.2) ≠ 0 := right_ne_zero_of_mul hne
  obtain ⟨u, ψ, hμ, hm, -⟩ := Set.nonempty_of_ncard_ne_zero fun h0 => hcount (by
    rw [triangles, triangleLevelCount, h0, Nat.cast_zero])
  exact ⟨q, hq, ψ, 0, _, (hμ 0).2 rfl, (hm _).2 rfl, rfl⟩

/-- **The product keeps torsion generators** when the middle family is spanned by what it has in
common with each of the others. -/
theorem isTorsionAt_of_rightProduct_ne_zero
    (hmid : familySpan hk m j ≤
      familySpan hk m i ⊓ familySpan hk m j ⊔ familySpan hk m j ⊓ familySpan hk m l)
    (hθ : HasTorsionDegree Ms (D.pair j l hjl) g θ) (hx : IsTorsionAt (D.pair i j hij) x)
    (hn : rightProduct m K θ x y n ≠ 0) : IsTorsionAt (D.pair i l hil) y := by
  obtain ⟨q, hq, ψ, -⟩ := exists_triangle_of_rightProduct_ne_zero m hn
  have hT := isPointedTriple_curve hk m hij hjl hil
  exact isTorsionAt_of_le (D := D.pair i j hij) hk (isDiagramFamily_curve hij i)
    (isDiagramFamily_curve hij j) (isDiagramFamily_curve hij l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) m hT
    (inf_le_of_le_sup hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hmid) hx (hθ q hq).1 ψ

/-- **The degree of the product** with a homogeneous chain of torsion generators, between torsion
generators. -/
theorem modelDegree_of_rightProduct_ne_zero (h : IsGradingFamily Ms)
    (hrel : HasPairRelations (familySpan hk m i) (familySpan hk m j) (familySpan hk m l))
    (hθ : HasTorsionDegree Ms (D.pair j l hjl) g θ) (hx : IsTorsionAt (D.pair i j hij) x)
    (hy : IsTorsionAt (D.pair i l hil) y) (hn : rightProduct m K θ x y n ≠ 0) :
    modelDegree Ms (D.pair i l hil) y - 2 * n =
      modelDegree Ms (D.pair i j hij) x + (g - (D.d : ℚ) / 2) := by
  obtain ⟨q, hq, ψ, hψ⟩ := exists_triangle_of_rightProduct_ne_zero m hn
  obtain ⟨htq, rfl⟩ := hθ q hq
  have hd := modelDegree_triangle_of_pairRelations h (D.pair i j hij) hk
    (isDiagramFamily_curve hij i) (isDiagramFamily_curve hij j) (isDiagramFamily_curve hij l)
    (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil) m
    (isPointedTriple_curve hk m hij hjl hil) hrel hx htq hy hψ
  push_cast at hd
  linarith

end FurtherProofs.InvolutiveCobordism
