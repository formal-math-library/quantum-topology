import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.Loops
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.Schubert.Bridge.OrbitClauses

/-!
# Schubert cells as arc orbits

In a uniformiser at a rational point of the curve a point of the affine Grassmannian there is the
class of a loop.  It lies in a Schubert cell exactly when the loop lies in the arc orbit of the
cocharacter, and in a Schubert variety exactly when it lies in the Zariski closure of that orbit.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 2.1.5.

## Main results

* `LanglandsStatement.exists_loop_mem_orbitPoints_iff`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra SatakeTheory.PointFibre
  LanglandsTheory

namespace LanglandsStatement

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (P : HopfAlgebra.BorelTorus k H Λ) {x : testScheme (CommAlgCat.of k k) ⟶ X}

attribute [local instance] zariskiTopologyPoints in
/-- **The Schubert cells are the arc orbits and the Schubert varieties their closures.** -/
theorem exists_loop_mem_orbitPoints_iff [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (ht : IsUniformizerAt (ratPoint x) t)
    (A : GrassmannianPoint X (hopfGroup k H) (Fin 1) (CommAlgCat.of k k)) (hx : A.points 0 = x) :
    ∃ g : LoopGroup k H k,
      GrassmannianPoint.fibreClass ht A (GrassmannianPoint.points_eq_constantPoint hx) =
        loopTorsorClass k H (CommAlgCat.of k k) g ∧
      ∀ l : Λ →+ ℤ, P.IsDominant l →
        (A ∈ orbitPoints P x l ↔ loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l) ∧
        (A ∈ orbitClosurePoints P x l ↔
          loopQuotientPoint k H (CommAlgCat.of k k) g ∈ closure (P.arcOrbit l)) := by
  obtain ⟨g, hg, h⟩ := GrassmannianPoint.exists_loop_hasPosition_iff P ht A hx
  have key : ∀ l : Λ →+ ℤ, P.IsDominant l → (A ∈ orbitPoints P x l ↔
      loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l) := fun l hl =>
    (and_iff_right hx).trans ((and_iff_right hl).trans (h l))
  refine ⟨g, hg, fun l hl => ⟨key l hl, ?_⟩⟩
  rw [SatakePackage.HopfAlgebra.BorelTorus.closure_arcOrbit_eq P hH hl, Set.mem_iUnion₂]
  exact ⟨fun ⟨_, μ, hμ, h⟩ => ⟨μ, ⟨h.2.1, hμ⟩, (key μ h.2.1).1 h⟩,
    fun ⟨μ, hμ, h⟩ => ⟨hl, μ, hμ.2, (key μ hμ.1).2 h⟩⟩

end LanglandsStatement

end
