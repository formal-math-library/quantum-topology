/-
The functor of a cap with two fundamental ends exists, and its value is not zero.
-/
import Canon.Lemmas.FloerLinks.Webster.DerivedExists
import Canon.Lemmas.KhovanovStudies.WebsterCapValue.Evaluation

/-!
# A cap with two fundamental ends

Above the empty sequence the bimodule of a cap is zero in the blocks with black strands, so a cap
exists as soon as the block below it has resolutions in `C↑`. For two fundamental ends that block
has them, so the evaluation is the functor of a cap, and it does not vanish.

## Main results

* `KhovanovStudies.WebsterCapValue.exists_isCap_of_hasUpperResolutions`
* `KhovanovStudies.WebsterCapValue.exists_isCap_fundamental`
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace KhovanovStudies.WebsterCapValue

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I k : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)]

omit [Fintype I] in
/-- A cap above the empty sequence exists if the block below it has resolutions in `C↑`: in the
other blocks its bimodule is zero. -/
theorem exists_isCap_of_hasUpperResolutions (w : List I) (lamPlus : Fin 2 → I → ℕ)
    (h : FloerLinks.Webster.HasUpperResolutions C Q D lamPlus
      ((0 : Multiset I) + capContent C w lamPlus (0 : Fin 1))) :
    ∃ Φ : Cat C Q D lamPlus ⥤ Cat C Q D (lamPlus ∘ gapSkip (0 : Fin 1)),
      IsCap C D Q w lamPlus (0 : Fin 1) Φ := by
  have key : ∀ ν : Multiset I, ∃ K, IsDerivedTensor (capBimodule C Q D w lamPlus (0 : Fin 1) ν) K :=
    fun ν => by
    by_cases hν : ν = 0
    · subst hν
      have := finite_capBimodule C D Q w lamPlus (0 : Fin 1) 0
      obtain ⟨K, hK⟩ := FloerLinks.Webster.exists_isLeftDerived C Q D h
        (tensorWith (capBimodule C Q D w lamPlus (0 : Fin 1) 0)) (isDegreeBounded_tensorWith C Q D _)
      exact ⟨K, this, hK⟩
    · have := subsingleton_capBimodule C D Q w lamPlus hν
      exact ⟨_, isDerivedTensor_zero _⟩
  choose K hK using key
  exact ⟨Functor.pi' fun ν => Pi.eval _ (ν + capContent C w lamPlus (0 : Fin 1)) ⋙ K ν,
    fun ν => ⟨K ν, hK ν, ⟨Iso.refl _⟩⟩⟩

omit [Fintype I] in
/-- **The evaluation exists.** For every index `i` a functor is that of a cap with two fundamental
ends, and it sends some object to one with cohomology in bidegree `(0, 0)`. -/
theorem exists_isCap_fundamental (i : I)
    (s : StendhalTriple (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)) :
    ∃ (Φ : Cat C Q D (fundamentalEnds (I := I)) ⥤
        Cat C Q D (fundamentalEnds ∘ gapSkip (0 : Fin 1))) (X : Cat C Q D (fundamentalEnds (I := I))),
      IsCap C D Q [i] fundamentalEnds (0 : Fin 1) Φ ∧
        ¬IsZero ((cohomology C Q D _ s 0 0).obj ((Φ.obj X) (0 : Multiset I))) := by
  obtain ⟨Φ, hΦ⟩ := exists_isCap_of_hasUpperResolutions C D Q [i] fundamentalEnds
    (hasUpperResolutions_fundamentalEnds (C := C) (D := D) Q i)
  obtain ⟨X, hX⟩ := exists_obj_eq_middleProjective C D Q i
  exact ⟨Φ, X, hΦ, (cohomology_isCap_fundamental C D Q i hΦ hX s).1⟩

end KhovanovStudies.WebsterCapValue
