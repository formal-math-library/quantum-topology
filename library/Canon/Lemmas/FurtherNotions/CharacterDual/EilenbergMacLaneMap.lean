import Canon.Lemmas.FurtherNotions.CharacterDual.EilenbergMacLane

/-!
# Maps of Eilenberg–MacLane spectra

## Main results

* `FurtherNotions.CharacterDual.exists_map_isEilenbergMacLane`: a homomorphism of abelian groups is the
  effect on `π_0` of a map of Eilenberg–MacLane spectra.
-/

open FoundationalLemmas.EilenbergMacLaneSpectrum

namespace FurtherNotions.CharacterDual

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

variable (A) in
/-- The homomorphism to `π_0` of the Eilenberg–MacLane spectrum. -/
noncomputable def classHom : Multiplicative A →* (spectrumOf A).homotopyGroup 0 :=
  MonoidHom.mk' (fun a => classOf a.toAdd) fun a b => classOf_add a.toAdd b.toAdd

variable (A) in
/-- The elements of the coefficients are those of `π_0`, as groups. -/
noncomputable def classEquiv : Multiplicative A ≃* (spectrumOf A).homotopyGroup 0 :=
  MulEquiv.ofBijective (classHom A) ((bijective_classOf A).comp Multiplicative.toAdd.bijective)

/-- A homomorphism of abelian groups is the effect on `π_0` of a map of Eilenberg–MacLane
spectra. -/
theorem exists_map_isEilenbergMacLane (φ : A →+ B) :
    ∃ (H I : SequentialSpectrum.{0}) (θ : H.homotopyGroup 0 →* Multiplicative A)
      (ε : I.homotopyGroup 0 →* Multiplicative B) (f : H ⟶ I), H.IsEilenbergMacLane θ ∧
        I.IsEilenbergMacLane ε ∧ ∀ x, ε (f.homotopyGroupMap 0 x) =
          Multiplicative.ofAdd (φ (Multiplicative.toAdd (θ x))) := by
  refine ⟨spectrumOf A, spectrumOf B, (classEquiv A).symm, (classEquiv B).symm, spectrumMap φ,
    ⟨(classEquiv A).symm.bijective, fun k hk => subsingleton_homotopyGroup A hk⟩,
    ⟨(classEquiv B).symm.bijective, fun k hk => subsingleton_homotopyGroup B hk⟩, fun x => ?_⟩
  obtain ⟨a, rfl⟩ := (classEquiv A).surjective x
  refine (MulEquiv.symm_apply_eq _).2 ((spectrumMap_classOf φ a.toAdd).trans ?_)
  exact congrArg (fun b => classOf (φ (Multiplicative.toAdd b)))
    ((classEquiv A).symm_apply_apply a).symm

end FurtherNotions.CharacterDual
