import Canon.LanglandsStatement.LanglandsFunctor.Proofs.CoarseFunctor
import Canon.LanglandsStatement.SatakeFunctor.Proofs
import Canon.Lemmas.Checks.Cases.HyperellipticGenus
import Canon.Lemmas.MainEquivalence.Groups.SimpleFactor

/-!
# Every curve has coarse Langlands functors

Let two connected reductive groups with pinnings be dual.  For every smooth projective curve there
is a coarse Langlands functor, which preserves colimits: the canonical bundle has a square root, and
the classifying stack of the dual group, the determinant line, a Satake functor and the vacuum
coefficient exist.  Every connected reductive group has a dual, and complex curves have every genus.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `LanglandsStatement.exists_isLanglandsFunctor`: the functor for a given curve and dual groups.
* `LanglandsStatement.exists_isLanglandsFunctor_curveGenus`: functors in every genus.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry

noncomputable section

namespace LanglandsStatement

/-- **Every smooth projective curve has a coarse Langlands functor** for dual pinned groups, which
preserves colimits. -/
theorem exists_isLanglandsFunctor {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] {H Hd : Type u}
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
    (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd) {Λ : Type u}
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : HopfAlgebra.Pinning k H Λ}
    {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd) :
    ∃ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj)
      (L : StackLine (bunStack X (hopfGroup k H)))
      (S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}))
      (coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k))
      (c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)),
      SSet.PreservesSmallColimits.{u} c ∧ IsLanglandsFunctor η S coeff c := by
  obtain ⟨θ⟩ := MainEquivalence.nonempty_canonicalSquareRoot X
  obtain ⟨⟨BG, η, hη⟩, h⟩ := coarseFunctor_proved k X θ H hG P Hd hGd Pd hdual
  obtain ⟨⟨L, F, χ, e, d, hL, hF, hχ, he, hd, V, hV, ⟨i⟩⟩, hall⟩ := h BG η hη
  obtain ⟨S, hS⟩ := ((satakeFunctor_exists_proved k X θ H hG P Hd hGd Pd hdual).2 BG η hη).1
  obtain ⟨⟨coeff, hcoeff⟩, h'⟩ := (hall L hL).2 F χ e d hF hχ he hd V i
  exact ⟨BG, η, L, S, coeff, (h' coeff hcoeff S hS).1⟩

/-- **Langlands functors in every genus.** There is a smooth projective complex curve of genus `g`,
and on it every connected reductive group has a dual group with a coarse Langlands functor. -/
theorem exists_isLanglandsFunctor_curveGenus (g : ℕ) :
    ∃ (X : Over (Spec (CommRingCat.of ℂ))) (_ : IsSmoothProjectiveCurve X.hom),
      SatakeTheory.MainEquivalence.curveGenus X = g ∧ ∀ {H : Type} [CommRing H] [HopfAlgebra ℂ H]
        [Algebra.FiniteType ℂ H] [ConnectedSpace (PrimeSpectrum H)], HopfAlgebra.IsReductive ℂ H →
        ∃ (Hd : Type) (_ : CommRing Hd) (_ : HopfAlgebra ℂ Hd) (BG : Prestack ℂ)
          (η : classifyingPoints ℂ Hd ⟶ BG.obj) (L : StackLine (bunStack X (hopfGroup ℂ H)))
          (S : representationFamily X BG ⟶ (automorphicFamily ℂ H X : SSet.{1}))
          (coeff : (halfTwisted L : SSet.{1}) ⟶ Prestack.QCoh (Prestack.point ℂ))
          (c : (halfTwisted L : SSet.{1}) ⟶ Prestack.QCoh (localSystems X BG)),
          SSet.PreservesSmallColimits.{0} c ∧ IsLanglandsFunctor η S coeff c := by
  obtain ⟨X, hX, hg⟩ := Checks.HyperellipticCurve.exists_curveGenus_eq g
  refine ⟨X, hX, hg, fun {H} _ _ _ _ hG ↦ ?_⟩
  obtain ⟨Λ, _, _, _, ⟨P⟩⟩ := hG.exists_pinning
  obtain ⟨Hd, _, _, Pd, ⟨hGd, _⟩, hdual⟩ := MainEquivalence.exists_isDual hG P
  exact ⟨Hd, _, _, exists_isLanglandsFunctor X hG hGd hdual⟩

end LanglandsStatement

end
