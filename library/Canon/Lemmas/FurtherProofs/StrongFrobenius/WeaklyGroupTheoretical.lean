/-
Weakly group-theoretical fusion categories have integral weights.
-/
import Canon.Lemmas.GaloisPresentation.VectorSpaces
import Canon.Lemmas.FurtherNotions.UpperCentral.Chain
import Canon.Lemmas.FurtherProofs.StrongFrobenius.GradedDual
import Canon.Lemmas.FurtherProofs.StrongFrobenius.TwoPrimes
import Canon.Lemmas.TensorCat.MoritaEquivalence
import Canon.TensorCat.Solvable

/-!
# Weakly group-theoretical fusion categories have integral weights

Over an algebraically closed field of characteristic zero every fusion category that is Morita
equivalent to a nilpotent one has integral weights
(`hasIntegralWeights_of_isWeaklyGroupTheoretical`), a theorem of Etingof, Nikshych and Ostrik.  The
proof is by induction along the extensions that build the nilpotent category `D`, for all fusion
categories of bimodules over a connected special Frobenius algebra of `D` at once.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

namespace FurtherProofs.StrongFrobenius

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]

/-- The bimodules over a connected special Frobenius algebra of a nilpotent fusion category have
integral weights. -/
theorem hasIntegralWeights_of_isNilpotent {D : Type (max u v)} [Category.{v} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [hF : IsFusion k D] (hD : IsNilpotent k D) :
    ∀ (E : Type (max u v)) [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
      [IsFusion k E], IsAlgebraDual k E D → HasIntegralWeights k E := by
  have := hF.toIsSemisimple
  revert hF
  refine IsNilpotent.induction_of_isSemisimple (motive := fun D _ _ _ _ => ∀ [IsFusion k D]
    (E : Type (max u v)) [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [IsFusion k E], IsAlgebraDual k E D → HasIntegralWeights k E) ?_ ?_ hD
  · intro D _ _ _ _ hD _ E _ _ _ _ _ h
    have : IsFusion k (FGModuleCat.{w} k) := hD.isFusion
    refine hasIntegralWeights_of_FPdimCat_eq_one k ?_
    rw [(h.isTensorEquivalent_fgModuleCat k hD).FPdimCat_eq,
      FrobeniusPerron.FPdimCat_fgModuleCat]
  · intro D _ _ _ _ _ _ G _ γ hγ _ _ ih _ E _ _ _ _ _ h
    have hfin : Finite G := γ.finite_of_isFusion k hγ
    let e : G ≃* Shrink.{0} G := Shrink.mulEquiv.symm
    have : Finite (Shrink.{0} G) := Finite.of_equiv G e.toEquiv
    have : IsFusion k (γ.component 1).FullSubcategory :=
      IsThickMonoidal.isFusion_fullSubcategory k (γ.component 1)
    have : IsFusion k ((γ.relabel e).component 1).FullSubcategory :=
      IsThickMonoidal.isFusion_fullSubcategory k ((γ.relabel e).component 1)
    refine hasIntegralWeights_of_isAlgebraDual k (γ.relabel e) (γ.relabel_isFaithful e hγ)
      (fun E' _ _ _ _ _ hE' => ih E' ?_) h
    obtain ⟨_, _, _, _, _, B, hB, -, -, hE'⟩ := hE'
    exact isAlgebraDual_of_isMoritaEquivalent k
      (γ.isTensorEquivalent_component_one_of_eq _ (γ.relabel_component_one e)).symm
      (isMoritaEquivalent_bimodCat inferInstance B hB.isSeparableAlgebra hE')

/-- A weakly group-theoretical fusion category over an algebraically closed field of characteristic
zero has integral weights. -/
theorem hasIntegralWeights_of_isWeaklyGroupTheoretical {C : Type (max u v)} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
    (h : IsWeaklyGroupTheoretical k C) : HasIntegralWeights k C := by
  obtain ⟨-, D, _, _, _, _, _, hD, hCD⟩ := h
  exact hasIntegralWeights_of_isNilpotent hD C
    (isAlgebraDual_of_isMoritaEquivalent k (IsTensorEquivalent.refl k D) hCD.symm)

end FurtherProofs.StrongFrobenius
