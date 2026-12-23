import Canon.ClassicalLanglands.AssociatedBundle
import Canon.ClassicalLanglands.TorsorMap
import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.Basic

/-!
# Discs with no puncture, for tests

The functions on a disc with a point and no puncture are not zero over a non-zero algebra, and
neither are those on a trivial torsor over them.  The point over `ℚ` with its only point gives such
a disc.

## Main results

* `LanglandsStatement.UnpuncturedDisc.nontrivial_functions`.
* `LanglandsStatement.UnpuncturedDisc.nontrivial_trivialTotal`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  Opposite ClassicalLanglands
open scoped MonObj

namespace LanglandsStatement.UnpuncturedDisc

section Functions

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {D : PuncturedDiscData X}

/-- With no puncture and a point the functions on the disc are not zero over a non-zero
algebra: they have values along the graph of the point. -/
theorem nontrivial_functions [Nontrivial D.algebra] (h : D.punctured = ∅)
    (hp : D.points.Nonempty) :
    Nontrivial (PuncturedDiscData.functionsFunctor.obj D) := by
  obtain ⟨p, hp⟩ := hp
  let σ : (testScheme D.algebra).left ⟶ pullback X.hom (testScheme D.algebra).hom :=
    pullback.lift (D.tuple ⟨p, hp⟩).left (𝟙 _)
      ((Over.w (D.tuple ⟨p, hp⟩)).trans (Category.id_comp _).symm)
  have hle : graphsIdeal D.tuple ^ (0 + 1) ≤ σ.ker := by
    rw [zero_add, pow_one]
    exact graphsIdeal_le_ker D.tuple ⟨p, hp⟩
  let g : (testScheme D.algebra).left ⟶ (graphsNeighbourhood D.tuple).obj 0 :=
    σ.toImage ≫ Scheme.IdealSheafData.inclusion hle
  let ev : discRing D.tuple ⟶ CommRingCat.of D.algebra :=
    limit.π ((graphsNeighbourhood D.tuple).op ⋙ Scheme.Γ) (op 0) ≫ g.appTop ≫
      (Scheme.ΓSpecIso _).hom
  have hn : Nontrivial (discRing D.tuple) := ev.hom.domain_nontrivial
  have htop : puncturedAt D.tuple D.puncturedLabels = ⊤ := by
    refine eq_top_iff.2 fun q _ hq => ?_
    obtain ⟨i, hi, -⟩ := Set.mem_iUnion₂.1 hq
    change i.1 ∈ D.punctured at hi
    rw [h] at hi
    cases hi
  change Nontrivial Γ(Spec (discRing D.tuple), puncturedAt D.tuple D.puncturedLabels)
  rw [htop]
  exact (Scheme.ΓSpecIso (discRing D.tuple)).commRingCatIsoToRingEquiv.toRingHom.domain_nontrivial

end Functions

section Torsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The group of a Hopf algebra. -/
abbrev group (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] :
    Over (Spec (CommRingCat.of k)) :=
  (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))

/-- The functions on a trivial torsor over a ring other than zero are not zero: the unit section
gives them values. -/
theorem nontrivial_trivialTotal [Flat (group k H).hom]
    [LocallyOfFinitePresentation (group k H).hom] (R : CommAlgCat.{u} k) [Nontrivial R] :
    Nontrivial (totalSections (testScheme R).hom
      (SchemeTorsor.trivial (group k H) (testScheme R)).proj.left ⊤) := by
  let s : testScheme R ⟶ (SchemeTorsor.trivial (group k H) (testScheme R)).tot :=
    lift (𝟙 _) (toUnit _ ≫ η[group k H])
  let ev : Γ((SchemeTorsor.trivial (group k H) (testScheme R)).tot.left, ⊤) ⟶ CommRingCat.of R :=
    s.left.appTop ≫ (Scheme.ΓSpecIso _).hom
  exact ev.hom.domain_nontrivial

end Torsor

/-- The spectrum of `ℚ` as a curve. -/
abbrev point : Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk (𝟙 _)

instance : IsProper point.hom :=
  inferInstanceAs (IsProper (𝟙 (Spec (CommRingCat.of ℚ))))

/-- The rational point of the point. -/
def rational : testScheme (CommAlgCat.of ℚ ℚ) ⟶ point :=
  Over.homMk (testScheme (CommAlgCat.of ℚ ℚ)).hom (Category.comp_id _)

/-- The disc around it with no puncture. -/
@[reducible] def disc : PuncturedDiscData point :=
  ⟨CommAlgCat.of ℚ ℚ, {rational}, ∅, Finset.empty_subset _⟩

/-- Its functions are not zero. -/
theorem nontrivial_disc : Nontrivial (PuncturedDiscData.functionsFunctor.obj disc) :=
  nontrivial_functions rfl (Finset.singleton_nonempty _)

/-- The multiplicative group is flat over `ℚ`. -/
theorem flat_multiplicative : Flat (group ℚ (LaurentPolynomial ℚ)).hom :=
  (HasRingHomProperty.Spec_iff (P := @Flat)).2
    (RingHom.flat_algebraMap_iff.2 (inferInstanceAs (Module.Flat ℚ (LaurentPolynomial ℚ))))

/-- The multiplicative group is of finite presentation over `ℚ`. -/
theorem locallyOfFinitePresentation_multiplicative :
    LocallyOfFinitePresentation (group ℚ (LaurentPolynomial ℚ)).hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
    (RingHom.finitePresentation_algebraMap.2
      (Algebra.FinitePresentation.of_finiteType.1 inferInstance))

end LanglandsStatement.UnpuncturedDisc

end
