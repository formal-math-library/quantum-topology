import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.NonzeroSpectrum
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SolutionSet
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.StageConnected

/-!
# The value at the point does not corepresent the term `1`

The term `1` of the Eilenberg–MacLane spectrum of a group with two elements is connected, while
the term `0` has two components.  So no spectrum has universal arrows from the point both to
`Ω^∞` and to the term `1`.

## Main results

* `FoundationalLemmas.SigmaInfinity.not_isUniversalArrow_firstTerm`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
  InfinityCat.EilenbergMacLaneSquares

open InfinityFoundations (spectra omegaInfinity staircase staircaseVertex)

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

/-- The term `1` of a spectrum, as an unpointed space. -/
abbrev firstTerm : spectra.{u} ⟶ infinityCategoryOfSpaces.{u} :=
  (spectra.objects (pointedObjectCategory infinityCategoryOfSpaces.{u} : SSet.{u + 1})).ι ≫
    evalAt _ (staircaseVertex 1) ≫ pointedObjectCategory.forget infinityCategoryOfSpaces.{u}

/-- No spectrum has universal arrows from the point both to `Ω^∞` and to the term `1`. -/
theorem not_isUniversalArrow_firstTerm {S : spectra.{u} _⦋0⦌}
    {e : Edge kanComplexNerve.point.{u} (omegaInfinity.{u}.app _ S)}
    (he : IsUniversalArrow omegaInfinity.{u} e)
    (e' : Edge kanComplexNerve.point.{u} (firstTerm.{u}.app _ S)) :
    ¬ IsUniversalArrow firstTerm.{u} e' := fun he' => by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have := InfinityFoundations.quasicategory_spectra.{u}
  obtain ⟨E, hE⟩ := exists_eilenbergMacLane_spectrum.{u}
  have hE₀ : omegaInfinity.{u}.app _ E =
      CoherentNerve.vertexOf (stage (ULift.{u} (ZMod 2)) 0) := hE 0
  have hE₁ : firstTerm.{u}.app _ E =
      CoherentNerve.vertexOf (stage (ULift.{u} (ZMod 2)) 1) := hE 1
  obtain ⟨a₀, b₀, hab⟩ := exists_two_classes_stage_zero.{u}
  obtain ⟨g, hg⟩ := he.exists_compStruct (a₀.ofEq rfl hE₀.symm)
  obtain ⟨g', hg'⟩ := he.exists_compStruct (b₀.ofEq rfl hE₀.symm)
  have key : ∀ c c' : Edge kanComplexNerve.point.{u} (firstTerm.{u}.app _ E),
      Truncated.HomotopyCategory.homMk c.toTruncated =
        Truncated.HomotopyCategory.homMk c'.toTruncated := fun c c' =>
    homMk_eq_of_ofEq hE₁ c c' (homotopyHom_eq_of_stage_succ _ 0 _ _)
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (E := infinityCategoryOfSpaces.{u})
    (Truncated.HomotopyCategory.homMk e'.toTruncated ≫
      Truncated.HomotopyCategory.homMk (g.map firstTerm.{u}).toTruncated)
  obtain ⟨c', hc'⟩ := TwoCells.exists_homMk_eq (E := infinityCategoryOfSpaces.{u})
    (Truncated.HomotopyCategory.homMk e'.toTruncated ≫
      Truncated.HomotopyCategory.homMk (g'.map firstTerm.{u}).toTruncated)
  have hgg : Truncated.HomotopyCategory.homMk g.toTruncated =
      Truncated.HomotopyCategory.homMk g'.toTruncated :=
    he'.homotopic ((TwoCells.nonempty_compStruct_iff _ _ _).2 hc.symm)
      ((TwoCells.nonempty_compStruct_iff _ _ _).2 (hc'.symm.trans (key c' c)))
  refine hab (homMk_eq_of_ofEq hE₀.symm a₀ b₀
    (((TwoCells.nonempty_compStruct_iff _ _ _).1 hg).symm.trans
      (Eq.trans ?_ ((TwoCells.nonempty_compStruct_iff _ _ _).1 hg'))))
  exact congrArg (_ ≫ ·) (congrArg ((hoFunctor.map omegaInfinity.{u}).toFunctor.map) hgg)

end FoundationalLemmas.SigmaInfinity
