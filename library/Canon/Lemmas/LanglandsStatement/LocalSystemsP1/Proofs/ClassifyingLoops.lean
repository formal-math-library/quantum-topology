import Canon.Lemmas.AlgebraicGroup.GeneralLinearHopf
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.ReductiveLoops

/-!
# The loops of the classifying stack of the structure group

A connected reductive group `G = Spec H` is a closed subgroup of some `GL_n`.  So once, for each
`n`, some derived stack under the points of `pt/GL_n` has loops `GL_n` at the trivial torsor,
every classifying stack of `G` has loops `G` there, as the comparison of local systems on the
projective line with the self-intersection of the origin requires.

## Main result

* `LanglandsStatement.ProjectiveLine.isInitialOver_torsorArrows_of_isClassifyingStack`
-/

universe u

open CategoryTheory Limits Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftLocalization InfinityCat.mappingFibration DerivedGeometry
open Module.GeneralLinearBasis

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **The loops of `BG` at the trivial torsor are `G`**, given those of the general linear
groups. -/
theorem isInitialOver_torsorArrows_of_isClassifyingStack
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hG : HopfAlgebra.IsReductive k H)
    (hGL : ∀ n : ℕ, ∃ (S : Over (animatedAlgebras k))
      (ηS : classifyingPoints k (CoordRing k n) ⟶ S), IsDerivedStack S ∧
      ∀ R : TrivialTorsors k (CoordRing k n), IsInitialOver
        (pullback.snd (sliceEnd (torsorVertex (CoordRing k n) ηS)) (arrowTarget S.left) ≫
          arrowSource S.left)
        ((torsorArrows ηS).app _ (universalPair R)))
    {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    (R : TrivialTorsors k H) :
    IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget BG.obj.left) ≫
        arrowSource BG.obj.left)
      ((torsorArrows η).app _ (universalPair R)) := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨n, π, hπ⟩ := HopfAlgebra.exists_surjective_bialgHom_coordRing k H
  obtain ⟨S, ηS, hS, hloop⟩ := hGL n
  exact isInitialOver_torsorArrows_of_isReductive hT hG π hπ ηS hS hloop hη R

end LanglandsStatement.ProjectiveLine

end
