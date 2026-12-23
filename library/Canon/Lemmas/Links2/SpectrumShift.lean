import Canon.CobordismProgram.InfiniteLoop

/-!
# Maps of desuspensions

* `Published2.SpectrumShift.desuspendMap`: the map of desuspensions of a map of spectra.
* `Published2.SpectrumShift.iterateDesuspendMap`: the same for the iterated desuspension.
-/

open CategoryTheory CobordismProgram

namespace Published2.SpectrumShift

variable {E E' E'' : SequentialSpectrum.{0}}

/-- The map of the desuspensions of a map of spectra: the identity of the point in the index `0` and
the maps of spaces moved up by one. -/
def desuspendMap (f : E ⟶ E') : desuspend E ⟶ desuspend E' where
  app
    | 0 => ContinuousMap.id Unit
    | q + 1 => f.app q
  app_base
    | 0 => rfl
    | q + 1 => f.app_base q
  app_structMap
    | 0 => fun _ _ => f.app_base 0
    | q + 1 => f.app_structMap q

/-- The identity induces the identity of the desuspension. -/
theorem desuspendMap_id : desuspendMap (𝟙 E) = 𝟙 (desuspend E) :=
  SequentialSpectrum.hom_ext fun q x => by cases q <;> rfl

/-- The desuspension respects the composition of maps. -/
theorem desuspendMap_comp (f : E ⟶ E') (g : E' ⟶ E'') :
    desuspendMap (f ≫ g) = desuspendMap f ≫ desuspendMap g :=
  SequentialSpectrum.hom_ext fun q x => by cases q <;> rfl

/-- The map of the iterated desuspensions of a map of spectra. -/
def iterateDesuspendMap (j : ℕ) {E E' : SequentialSpectrum.{0}} (f : E ⟶ E') :
    desuspend^[j] E ⟶ desuspend^[j] E' :=
  match j with
  | 0 => f
  | j + 1 => iterateDesuspendMap j (desuspendMap f)

/-- The identity induces the identity of the iterated desuspension. -/
theorem iterateDesuspendMap_id (j : ℕ) (E : SequentialSpectrum.{0}) :
    iterateDesuspendMap j (𝟙 E) = 𝟙 (desuspend^[j] E) := by
  induction j generalizing E with
  | zero => rfl
  | succ j ih => exact (congrArg (iterateDesuspendMap j) desuspendMap_id).trans (ih _)

/-- The iterated desuspension respects the composition of maps. -/
theorem iterateDesuspendMap_comp (j : ℕ) {E E' E'' : SequentialSpectrum.{0}} (f : E ⟶ E')
    (g : E' ⟶ E'') :
    iterateDesuspendMap j (f ≫ g) = iterateDesuspendMap j f ≫ iterateDesuspendMap j g := by
  induction j generalizing E E' E'' with
  | zero => rfl
  | succ j ih => exact (congrArg (iterateDesuspendMap j) (desuspendMap_comp f g)).trans (ih _ _)

end Published2.SpectrumShift
