import Canon.CobordismProgram.InfiniteLoop
import Canon.Lemmas.Links2.SpectrumColimit
import Canon.Lemmas.StableHomotopy.LoopSuspensionAdjunction

/-!
# The infinite loop spaces of a sequence of spectra

Let `F 0`, `F 1`, … be sequential spectra with maps `F m ∧ S¹ → F (m + 1)`.  This file makes the
infinite loop spaces `Ω^∞ (F m)` into a spectrum of simplicial sets.

* `Published2.LoopLevels.spectrum F φ`: the spectrum with the levels `Ω^∞ (F m)`.
* `Published2.LoopLevels.map`: the map of these spectra that maps of the terms induce.
-/

universe u

open CategoryTheory CobordismProgram SequentialSpectrum
open scoped unitInterval Topology

namespace Published2.LoopLevels

variable (F : ℕ → SequentialSpectrum.{0}) (φ : ∀ m, suspensionFunctor.obj (F m) ⟶ F (m + 1))

section Stage

variable (q : ℕ)

/-- The map `(F m)_q × I → (F (m + 1))_q` given by the map `F m ∧ S¹ → F (m + 1)`. -/
def act (m : ℕ) : C((F m).space q × I, (F (m + 1)).space q) :=
  ((φ m).app q).comp ((F m).suspensionMk q)

variable {F φ} in
/-- The map `(F m)_q × I → (F (m + 1))_q` sends the collapsed points to the base point. -/
theorem act_eq_base {m : ℕ} {p : (F m).space q × I} (hp : (F m).IsCollapsed I {0, 1} q p) :
    act F φ q m p = (F (m + 1)).base q :=
  (congrArg ((φ m).app q) ((F m).smashSpace_eq_base 0 hp)).trans ((φ m).app_base q)

/-- A number `t` and a loop `γ` of dimension `q` in `(F m)_q` give the loop `x ↦ [γ(x), t]` in
`(F (m + 1))_q`. -/
def actLoop (m : ℕ) (t : I) (γ : GenLoop (Fin q) ((F m).space q) ((F m).base q)) :
    GenLoop (Fin q) ((F (m + 1)).space q) ((F (m + 1)).base q) :=
  ⟨(act F φ q m).comp ⟨fun x => (γ x, t), γ.1.continuous.prodMk continuous_const⟩,
    fun x hx => act_eq_base q (Or.inl (γ.2 x hx))⟩

/-- The loop `x ↦ [γ(x), t]` depends continuously on `t` and `γ`. -/
theorem continuous_actLoop (m : ℕ) :
    Continuous fun p : I × GenLoop (Fin q) ((F m).space q) ((F m).base q) =>
      actLoop F φ q m p.1 p.2 := by
  refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  exact (act F φ q m).continuous.comp ((continuous_eval.comp
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_fst.comp continuous_fst))

/-- The spectrum of the loop spaces `Ω^q (F m)_q`, for `m = 0, 1, …` and one number `q`. -/
def stage : SequentialSpectrum.{0} where
  space m := GenLoop (Fin q) ((F m).space q) ((F m).base q)
  base _ := GenLoop.const
  structMap m := ⟨fun p => actLoop F φ q m p.1 p.2, continuous_actLoop F φ q m⟩
  structMap_zero _ _ := GenLoop.ext _ _ fun _ => act_eq_base q (Or.inr (Or.inl rfl))
  structMap_one _ _ := GenLoop.ext _ _ fun _ => act_eq_base q (Or.inr (Or.inr rfl))
  structMap_base _ _ := GenLoop.ext _ _ fun _ => act_eq_base q (Or.inl rfl)

/-- The suspension of loops, from `Ω^q (F m)_q` to `Ω^{q+1} (F m)_{q+1}`. -/
noncomputable def stageSucc : stage F φ q ⟶ stage F φ (q + 1) where
  app m := (loopStageSucc (F m) q).hom
  app_base m := (F m).suspendLoop_const q q
  app_structMap m t (γ : GenLoop (Fin q) ((F m).space q) ((F m).base q)) :=
    GenLoop.ext _ _ fun x =>
      ((φ m).app_structMap q (x 0) ((F m).suspensionMk q (γ fun i => x i.succ, t))).symm

end Stage

/-- The spectra of loop spaces, for `q = 0, 1, …`, as spectra of simplicial sets. -/
noncomputable abbrev stages (q : ℕ) : SSet.Spectrum.{0} := singularSpectrum.obj (stage F φ q)

/-- The suspension of loops as a map of spectra of simplicial sets. -/
noncomputable abbrev stagesSucc (q : ℕ) : stages F φ q ⟶ stages F φ (q + 1) :=
  singularSpectrum.map (stageSucc F φ q)

/-- The spectrum with the levels `Ω^∞ (F m)`. -/
noncomputable def spectrum : SSet.Spectrum.{0} :=
  let S := SpectrumColimit.spectrum (stages F φ) (stagesSucc F φ)
  SSet.Spectrum.mk (fun m => infiniteLoop.obj (F m)) S.base S.σ S.σ_base S.σ_boundary

/-- The map of the loop spaces `Ω^q (F m)_q` to the infinite loop spaces `Ω^∞ (F m)`. -/
noncomputable def ι (q : ℕ) : stages F φ q ⟶ spectrum F φ :=
  SpectrumColimit.ι (stages F φ) (stagesSucc F φ) q

/-- Two maps out of the spectrum of infinite loop spaces are equal if they agree on the loop
spaces. -/
theorem hom_ext {X : SSet.Spectrum.{0}} {f g : spectrum F φ ⟶ X}
    (h : ∀ q, ι F φ q ≫ f = ι F φ q ≫ g) : f = g :=
  SpectrumColimit.hom_ext _ _ h

section Map

variable {F φ} {F' : ℕ → SequentialSpectrum.{0}} {φ' : ∀ m, suspensionFunctor.obj (F' m) ⟶ F' (m + 1)}
  (f : ∀ m, F m ⟶ F' m) (hf : ∀ m, φ m ≫ f (m + 1) = suspensionFunctor.map (f m) ≫ φ' m)

/-- The map of loop spaces that maps of the terms induce. -/
noncomputable def stageMap (q : ℕ) : stage F φ q ⟶ stage F' φ' q where
  app m := (loopStageMap (f m) q).hom
  app_base m := GenLoop.ext _ _ fun _ => (f m).app_base q
  app_structMap m t (γ : GenLoop (Fin q) ((F m).space q) ((F m).base q)) :=
    GenLoop.ext _ _ fun x =>
      congrArg (fun g => SequentialSpectrum.Hom.app g q ((F m).suspensionMk q (γ x, t))) (hf m)

/-- The maps of loop spaces commute with the suspension of loops. -/
theorem stageSucc_stageMap (q : ℕ) :
    stageSucc F φ q ≫ stageMap f hf (q + 1) = stageMap f hf q ≫ stageSucc F' φ' q :=
  SequentialSpectrum.hom_ext fun m γ => SequentialSpectrum.Hom.mapLoop_suspendLoop (f m) q q γ

/-- The map of spectra with the levels `Ω^∞ (F m)` that maps of the terms induce. -/
noncomputable def map : spectrum F φ ⟶ spectrum F' φ' :=
  SpectrumColimit.desc (stages F φ) (stagesSucc F φ)
    (fun q => singularSpectrum.map (stageMap f hf q) ≫ ι F' φ' q) fun q =>
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        ((singularSpectrum.map_comp _ _).symm.trans ((congrArg _ (stageSucc_stageMap f hf q)).trans
          (singularSpectrum.map_comp _ _)))).trans ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (SpectrumColimit.comp_ι (stages F' φ') (stagesSucc F' φ') q))))

/-- The map of infinite loop spaces on a loop space. -/
theorem ι_map (q : ℕ) :
    ι F φ q ≫ map f hf = singularSpectrum.map (stageMap f hf q) ≫ ι F' φ' q :=
  SpectrumColimit.ι_desc _ _ _ _ q

/-- In the level `m` the map is `Ω^∞` of the map of the terms. -/
theorem map_app (m : ℕ) : SSet.Spectrum.Hom.app (map f hf) m = infiniteLoop.map (f m) :=
  rfl

end Map

end Published2.LoopLevels
