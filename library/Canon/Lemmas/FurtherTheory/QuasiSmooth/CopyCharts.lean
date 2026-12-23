import Canon.DerivedGeometry.QuasiSmooth.Basic
import Canon.Lemmas.DerivedGeometry.AffineOpenCopies
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ProductPoints

/-!
# Charts of the copies of an affine prestack

The prestack of countably many copies of the affine prestack of a semifree dg algebra has one
chart for each copy, with that algebra.  All of them cover it; one of them does not when the
algebra has a field as `H₀`.  It is no derived stack unless `H₀` is trivial, as over a product of two
algebras no point lies in different copies over the factors.

## Main results

* `FurtherTheory.QuasiSmoothCopies.chart`: the chart of a copy.
* `FurtherTheory.QuasiSmoothCopies.isCoveredByCharts_range`: the charts cover.
* `FurtherTheory.QuasiSmoothCopies.not_isDerivedStack_copies`: the copies are no derived stack.
* `FurtherTheory.QuasiSmoothCopies.not_isCoveredByCharts_copy`: those at one copy do not.
-/

universe u

open CategoryTheory Simplicial Opposite CommDGAlgCat
open DerivedGeometry DerivedGeometry.DG

noncomputable section

namespace FurtherTheory.QuasiSmoothCopies

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The animated algebra of a semifree dg algebra. -/
abbrev animated : (animatedAlgebras k) _⦋0⦌ :=
  (toAnimated k).app _ (algebraVertex R)

/-- Countably many copies of the affine prestack of a semifree dg algebra. -/
abbrev copies : Prestack k :=
  AffineOpenCopies.copiesPrestack (animated R)

/-- The chart of the copy `n`. -/
def chart (n : ℕ) : Prestack.AffineChart (copies R) :=
  ⟨⟨(AffineOpenCopies.copyPoint (animated R) n, algebraVertex R),
      Prestack.Spec.proj_identityPoint (animated R)⟩,
    AffineOpenCopies.copySet (animated R) n, AffineOpenCopies.isZariskiOpen_copySet _ n,
    AffineOpenCopies.copyMap_mem _ n _, AffineOpenCopies.isStronglyInitial_copyPoint _ n⟩

/-- The chart of a copy has the algebra it was made from. -/
theorem algebra_chart (n : ℕ) : (chart R n).algebra = R :=
  rfl

/-- The charts of the copies cover. -/
theorem isCoveredByCharts_range : (copies R).IsCoveredByCharts (Set.range (chart R)) := by
  intro x hx
  have := hx.nontrivial
  have hx' : Nontrivial (AffineOpenCopies.element (animated R) x).1 :=
    (AffineOpenCopies.element_fst (animated R) x).symm ▸ this
  obtain ⟨n, hn⟩ : ∃ n, x ∈ AffineOpenCopies.copySet (animated R) n :=
    ⟨_, fun h => rfl (a := ((AffineOpenCopies.element (animated R) x).2 ⟨hx'⟩).down)⟩
  obtain ⟨e⟩ := (AffineOpenCopies.isStronglyInitial_copyPoint (animated R) n).nonempty_edge
    ⟨x, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hn⟩
  exact ⟨_, ⟨n, rfl⟩, ⟨e.map (InfinityCat.fullSubcomplex (copies R).points
    (AffineOpenCopies.copySet (animated R) n)).ι⟩⟩

/-- The copies of the affine derived scheme of a quasi-smooth algebra are covered by quasi-smooth
charts. -/
theorem isCoveredByCharts_copies (h : IsQuasiSmoothAlgebra R) :
    (copies R).IsCoveredByCharts {y | IsQuasiSmoothAlgebra y.algebra} := fun x hx =>
  let ⟨y, hy, he⟩ := isCoveredByCharts_range R x hx
  ⟨y, by obtain ⟨n, rfl⟩ := hy; exact h, he⟩

/-- The copies of an affine prestack whose algebra has nontrivial `π₀` are no derived stack: over a
product of two algebras no point lies in one copy over one factor and in another over the other. -/
theorem not_isDerivedStack_copies (A : (animatedAlgebras k) _⦋0⦌)
    (hA : Nontrivial (pointRing (animatedAlgebras.piZero k) (Prestack.Spec A).proj
      (Prestack.Spec.identityPoint A))) :
    ¬ IsDerivedStack (AffineOpenCopies.copiesPrestack A).obj := by
  intro h
  have key : ∀ n : Fin 2, ∃ z : DiscretePoint (AffineOpenCopies.copiesPrestack A).proj,
      Nontrivial z.R ∧ z.pt ∈ AffineOpenCopies.copySet A n := by
    intro n
    have hn : Nontrivial (pointRing (animatedAlgebras.piZero k)
      (AffineOpenCopies.copiesPrestack A).proj (AffineOpenCopies.copyPoint A n)) := hA
    obtain ⟨z, hz, e, -⟩ := exists_edge_discretePoint h.1 (AffineOpenCopies.copyPoint A n) (𝟙 _)
    refine ⟨⟨z, _, hz⟩, hn, fun h' => ?_⟩
    obtain ⟨h'', heq⟩ := AffineOpenCopies.index_eq_of_edge A e h'
    exact congrArg ULift.down heq
  choose x hx hxn using key
  obtain ⟨y, -, e, -⟩ := DiscretePoint.exists_product h.1 h.2.1 x
    (R := CommAlgCat.of k (∀ i, (x i).R)) (fun i => CommAlgCat.ofHom (Pi.evalAlgHom k _ i))
    Function.bijective_id
  have hy : ∀ i, PLift (Nontrivial (AffineOpenCopies.element A (x i).pt).1) := fun i =>
    ⟨by rw [AffineOpenCopies.element_fst]
        exact (x i).ringIso.hom.hom.toRingHom.domain_nontrivial⟩
  obtain ⟨h₀, he₀⟩ := AffineOpenCopies.index_eq_of_edge A (e 0) (hy 0)
  obtain ⟨h₁, he₁⟩ := AffineOpenCopies.index_eq_of_edge A (e 1) (hy 1)
  rw [Subsingleton.elim h₁ h₀] at he₁
  exact absurd ((hxn 0 (hy 0)).symm.trans
    ((congrArg ULift.down (he₀.trans he₁.symm)).trans (hxn 1 (hy 1)))) (by decide)

/-- When the algebra has a field as `π₀`, the charts at one copy, of which there is one, do not
reach the others. -/
theorem not_isCoveredByCharts_copy
    (hA : IsField (pointRing (animatedAlgebras.piZero k) (Prestack.Spec (animated R)).proj
      (Prestack.Spec.identityPoint (animated R)))) (n : ℕ) :
    ({y | y.1.1.1 = AffineOpenCopies.copyPoint (animated R) n} :
        Set (Prestack.AffineChart (copies R))).Nonempty ∧
      ¬ (copies R).IsCoveredByCharts
        {y | y.1.1.1 = AffineOpenCopies.copyPoint (animated R) n} := by
  refine ⟨⟨chart R n, rfl⟩, fun h => ?_⟩
  obtain ⟨y, hy, ⟨e⟩⟩ := h (AffineOpenCopies.copyPoint (animated R) (n + 1)) hA
  revert e
  rw [show y.1.1.1 = _ from hy]
  intro e
  have hne : Nontrivial (AffineOpenCopies.element (animated R)
      (AffineOpenCopies.copyPoint (animated R) (n + 1))).1 :=
    (AffineOpenCopies.element_fst (animated R) _).symm ▸ hA.nontrivial
  obtain ⟨h', he⟩ := AffineOpenCopies.index_eq_of_edge (animated R) e ⟨hne⟩
  exact Nat.succ_ne_self n (congrArg ULift.down he)

end FurtherTheory.QuasiSmoothCopies

end
