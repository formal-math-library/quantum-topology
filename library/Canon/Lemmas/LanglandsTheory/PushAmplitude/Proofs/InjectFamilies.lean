import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.DetectChart
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.InjectTop
import Canon.Lemmas.LanglandsTheory.StratumFamilies

/-!
# Strata of vanishing off sections, from families

Let a scheme proper over a base map to the de Rham prestack of a classical prestack with loci.
Suppose that for every family over a domain of finite type some `r` and a non-empty open part are
such that off the loci the values of a crystal at the field points of that part vanish above
`m - 2 r`, and its subfamilies over one point of the base have dimension at most `r`.  Then every
irreducible closed subset has a stratum as asked by the injectivity of sections in the top degree.

## Main definitions and results

* `LanglandsTheory.VanishesOffSections`: the property of a field point.
* `LanglandsTheory.exists_stratum_vanishesOffSections`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  AlgebraicGeometry DerivedGeometry InfinityCat InfinityFoundations

noncomputable section

namespace LanglandsTheory

open DerivedGeometry.Prestack Kashiwara

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {W : ClassicalPrestack k}
  {Y : Over (Spec (CommRingCat.of k))}

/-- The predicate of families: off the loci, the values of a crystal at the dg points with a given
field point of a stage vanish above `m - 2 r`. -/
def VanishesOffSections {X : Over (Spec (CommRingCat.of k))}
    (g : (schemeDeRham k).obj X ⟶ W.deRham) {ι : Type} (O : ι → Set W.obj)
    (M : qcohHo.obj (op W.deRham)) (m : ℤ) (r : ℕ)
    (z : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements) : Prop :=
  ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (p : (dgPoints ((schemeDeRham k).obj X) : SSet.{u + 1}) _⦋0⦌),
    (dgPoints.algebra ((schemeDeRham k).obj X)).app _ p = algebraVertex R → IsFieldAlgebra R →
      ClassicalPrestack.classicalPointAt p = z →
        (∀ i, (dgPointsMap g).app _ p ∈ dgPointsIn
          ((Hom.points (𝟙 W.deRham)).app _ ⁻¹' deRhamSet W (O i))) →
          ∀ n, m - 2 * (r : ℤ) < n → ∀ a, ((valueTuple W.deRham M.as.as
            ((dgPointsMap g).app _ p)).obj a).toDGModule.HomologyVanishes n

/-- **The strata of the bound on pushes from families**: if every family on a stage has an open
part where the values off the sections are bounded against the dimension of its subfamilies over
one point, every irreducible closed subset has a stratum as `injective_top_of_strata` asks. -/
theorem exists_stratum_vanishesOffSections {X : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
    [IsProper f.left] (hY : IsSeparatedFiniteType Y)
    (g : (schemeDeRham k).obj X ⟶ W.deRham) {ι : Type} {O : ι → Set W.obj}
    {M : qcohHo.obj (op W.deRham)} {m : ℤ}
    (hfam : ∀ a : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements, IsDomain a.1 →
      Algebra.FiniteType k a.1 → ∃ (g₀ : a.1) (r : ℕ), g₀ ≠ 0 ∧
        (∀ z : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements, IsField z.1 →
          ∀ φ : a ⟶ z, φ.val g₀ ≠ 0 → VanishesOffSections g O M m r z) ∧
        ∀ b : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements,
          Algebra.FiniteType k b.1 → _root_.IsReduced b.1 → IsImmersion b.2.left →
          (∀ s : b.1 ⟶ CommAlgCat.of k k, ∃ φ : a ⟶ (⟨CommAlgCat.of k k,
            ((Scheme.schemePoints (CommRingCat.of k)).obj X).map s b.2⟩ :
              ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements), φ.val g₀ ≠ 0) →
          (∀ s s' : b.1 ⟶ CommAlgCat.of k k,
            ((Scheme.schemePoints (CommRingCat.of k)).obj X).map s b.2 ≫ f =
              ((Scheme.schemePoints (CommRingCat.of k)).obj X).map s' b.2 ≫ f) →
          ringKrullDim b.1 ≤ r)
    {Z : Set X.left} (hZ : IsClosed Z) (hZi : IsIrreducible Z) :
    ∃ (V : Set X.left) (r : ℕ), IsOpen V ∧ (Z ∩ V).Nonempty ∧
      (∀ y, IsClosed {y} → topologicalKrullDim ↥(Z ∩ V ∩ f.left ⁻¹' {y}) ≤ r) ∧
      ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
        (p : (dgPoints ((schemeDeRham k).obj X) : SSet.{u + 1}) _⦋0⦌),
        (dgPoints.algebra ((schemeDeRham k).obj X)).app _ p = algebraVertex R →
          IsFieldAlgebra R →
            ClosedSupport.pointRange (ClassicalPrestack.classicalPointAt p) ⊆ Z ∩ V →
              (∀ i, (dgPointsMap g).app _ p ∈
                dgPointsIn ((Hom.points (𝟙 W.deRham)).app _ ⁻¹' deRhamSet W (O i))) →
                ∀ n, m - 2 * (r : ℤ) < n → ∀ a, ((valueTuple W.deRham M.as.as
                  ((dgPointsMap g).app _ p)).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨-, hftY, -⟩ := id hY
  obtain ⟨-, hftX, -⟩ := IsSeparatedFiniteType.of_isProper f hY
  obtain ⟨V, r, hV, hne, hdim, hP⟩ := exists_stratum_of_families f hfam hZ hZi
  refine ⟨V, r, hV, hne, hdim, fun R p hp hR hpV => ?_⟩
  exact hP (ClassicalPrestack.classicalPointAt p) (isField_classicalPointAt hR hp) hpV R p hp hR rfl

end LanglandsTheory

end
