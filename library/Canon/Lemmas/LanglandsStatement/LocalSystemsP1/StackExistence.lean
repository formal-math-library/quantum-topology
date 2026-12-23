import Canon.DerivedGeometry.ClassifyingStack
import Canon.LanglandsStatement.AdjointQuotient
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.InfinityCat.UniversalMapFactor

/-!
# The origin of the adjoint quotient stack

The classifying stack and the stackification of the adjoint quotient exist, and the origin of
the Lie algebra extends to a map between them.

* `LanglandsStatement.exists_classifyingStack_origin`.
-/

universe u

open CategoryTheory DerivedGeometry InfinityCat

namespace LanglandsStatement

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- There are a classifying stack, a quotient stack of the Lie algebra and a map extending the
origin, up to natural equivalence over animated algebras. -/
theorem exists_classifyingStack_origin :
    ∃ (BG Q : Prestack k)
      (η : (ClassicalPrestack.classifying (affineGroupFunctor k H)).animatedPoints ⟶ BG.obj)
      (η' : (adjointQuotient k H).animatedPoints ⟶ Q.obj) (z : BG.obj ⟶ Q.obj),
      IsClassifyingStack k H η ∧ SSet.IsUniversalMapTo IsDerivedStack η' ∧
      AreNaturallyEquivalentOver Q.obj.hom (η ≫ z).left
        (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H) ≫ η').left := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨W, η, h⟩ := exists_isUniversalMapTo_isDerivedStack (classifyingPoints k H)
  obtain ⟨Q, η', h'⟩ := exists_isUniversalMapTo_isDerivedStack (adjointQuotient k H).animatedPoints
  obtain ⟨z, hz⟩ := (h.2.2 Q h'.1 h'.2.1).exists_comp_areNaturallyEquivalentOver h'.1
    (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H) ≫ η')
  exact ⟨⟨W, h.1⟩, ⟨Q, h'.1⟩, η, η', z, h, h', hz⟩

end LanglandsStatement
