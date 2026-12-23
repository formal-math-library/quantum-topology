import Canon.AlgebraicTopology.StableHomotopy.AndersonDual
import Canon.Lemmas.StableHomotopy.FiberVanishing
import Canon.Lemmas.StableHomotopy.PositiveStemCharacter
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Homotopy groups of the fibre of the exponential map of spectra

Let `f : H → I` be the exponential map from the Eilenberg–MacLane spectrum of `ℂ` to the spectrum
that represents the characters of `π_0`.  The homotopy fibre of `f` has `π_0` the kernel of the
exponential, the infinite cyclic group `2πi ℤ`; its homotopy groups in positive degrees and in
degree `-1` are trivial, and its homotopy group in degree `-j - 1`, for `j ≥ 1`, is the group of
characters of the `j`-th homotopy group of the sphere spectrum.

## Main results

* `FurtherNotions.CharacterDual.injective_fiberProj`, `FurtherNotions.CharacterDual.range_fiberProj`:
  the group `π_0` of the fibre is the kernel of the exponential.
* `FurtherNotions.CharacterDual.subsingleton_fiber_of_pos`,
  `FurtherNotions.CharacterDual.subsingleton_fiber_neg_one`: the trivial homotopy groups.
* `FurtherNotions.CharacterDual.nonempty_mulEquiv_fiber`: the homotopy groups in degrees below `-1`.
-/

open CategoryTheory SequentialSpectrum

namespace FurtherNotions.CharacterDual

variable {H I : SequentialSpectrum.{0}} {θ : H.homotopyGroup 0 →* Multiplicative ℂ}
  {ε : I.homotopyGroup 0 →* ℂˣ} {f : H ⟶ I}

/-- The projection of the fibre of the exponential map is injective on `π_0`. -/
theorem injective_fiberProj (hH : H.IsEilenbergMacLane θ) (hI : I.IsBrownComenetzDual ε) :
    Function.Injective (θ.comp ((fiberProj f).homotopyGroupMap 0)) :=
  hH.1.1.comp (injective_homotopyGroupMap_fiberProj f 0
    (subsingleton_homotopyGroup_of_pos_of_character I ε (fun B => (hI B).1.1) _ (by omega)))

/-- The group `π_0` of the fibre of the exponential map is the kernel of the exponential. -/
theorem range_fiberProj (hH : H.IsEilenbergMacLane θ) (hI : I.IsBrownComenetzDual ε)
    (hf : RepresentsExponential f θ ε) :
    Set.range (θ.comp ((fiberProj f).homotopyGroupMap 0)) =
      {z | Complex.exp (Multiplicative.toAdd z) = 1} := by
  have hε : Function.Injective ε := injective_character_of_sphereUnit I ε (hI _).1.1
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    refine (hf _).symm.trans ?_
    rw [homotopyGroupMap_fiberProj_comp, map_one, Units.val_one]
  · intro (hz : Complex.exp (Multiplicative.toAdd z) = 1)
    obtain ⟨y, rfl⟩ := hH.1.2 z
    have h1 : f.homotopyGroupMap 0 y = 1 :=
      hε ((Units.ext (((hf y).trans hz).trans Units.val_one.symm)).trans (map_one ε).symm)
    obtain ⟨x, rfl⟩ := exists_homotopyGroupMap_fiberProj_eq f 0 y h1
    exact ⟨x, rfl⟩

/-- The homotopy groups of the fibre of the exponential map in positive degrees are trivial. -/
theorem subsingleton_fiber_of_pos (hH : H.IsEilenbergMacLane θ) (hI : I.IsBrownComenetzDual ε)
    {k : ℤ} (hk : 0 < k) : Subsingleton ((fiber f).homotopyGroup k) :=
  subsingleton_homotopyGroup_fiber f k (hH.2 k hk.ne')
    (subsingleton_homotopyGroup_of_pos_of_character I ε (fun B => (hI B).1.1) _ (by omega))

/-- The exponential map is onto on `π_0`. -/
theorem surjective_homotopyGroupMap (hH : H.IsEilenbergMacLane θ) (hI : I.IsBrownComenetzDual ε)
    (hf : RepresentsExponential f θ ε) : Function.Surjective (f.homotopyGroupMap 0) := by
  intro w
  obtain ⟨x, hx⟩ := hH.1.2 (Multiplicative.ofAdd (Complex.log (ε w)))
  refine ⟨x, injective_character_of_sphereUnit I ε (hI _).1.1 (Units.ext ((hf x).trans ?_))⟩
  rw [hx, toAdd_ofAdd, Complex.exp_log (ε w).ne_zero]

/-- The homotopy group of the fibre of the exponential map in degree `-1` is trivial. -/
theorem subsingleton_fiber_neg_one (hH : H.IsEilenbergMacLane θ) (hI : I.IsBrownComenetzDual ε)
    (hf : RepresentsExponential f θ ε) : Subsingleton ((fiber f).homotopyGroup (-1)) :=
  subsingleton_homotopyGroup_fiber_of_surjective f (-1) (hH.2 (-1) (by omega))
    (surjective_homotopyGroupMap hH hI hf)

/-- The homotopy group of the fibre of the exponential map in degree `-j - 1`, for `j ≥ 1`, is the
group of characters of the `j`-th homotopy group of the sphere spectrum. -/
theorem nonempty_mulEquiv_fiber (f : H ⟶ I) (hH : H.IsEilenbergMacLane θ)
    (hI : I.IsBrownComenetzDual ε) {j : ℕ} (hj : 1 ≤ j) :
    Nonempty ((fiber f).homotopyGroup (-(j : ℤ) - 1) ≃*
      (sphereSpectrum.{0}.homotopyGroup j →* ℂˣ)) := by
  obtain ⟨e⟩ := nonempty_mulEquiv_homotopyGroup_neg_character I ε (fun B => (hI B).1) j
  obtain ⟨c⟩ := nonempty_mulEquiv_homotopyGroup_of_eq I (show -(j : ℤ) - 1 + 1 = -(j : ℤ) by omega)
  have h := bijective_fiberBoundary f (-(j : ℤ) - 1) (hH.2 _ (by omega)) (hH.2 _ (by omega))
  exact ⟨(MulEquiv.ofBijective _ h).symm.trans (c.trans e)⟩

end FurtherNotions.CharacterDual
