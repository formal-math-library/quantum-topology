import Canon.Lemmas.FoundationalLemmas.OmegaExamples.RealizedOmegaSpectrum
import Canon.Lemmas.HomotopyGroup.LoopCurry

/-!
# Homotopy groups of the levels of an Ω-spectrum

If the adjoint maps `X_k → Ω X_{k+1}` of a spectrum are weak homotopy equivalences, the suspension
homomorphisms are injective, and `π_{m+1} (X_{k+1})` corresponds to `π_m (X_k)` for every `m`,
`m = 0` included, where the latter is the set of path components.

## Main results

* `FoundationalLemmas.EilenbergMacLaneSpectrum.nonempty_stageEquiv`: the bijection of the levels.
* `FoundationalLemmas.EilenbergMacLaneSpectrum.suspensionHom_injective`: injectivity of suspension.
-/

noncomputable section

open CategoryTheory
open FoundationalLemmas.OmegaExamples (toLoops toLoops_base)
open scoped unitInterval Topology

namespace FoundationalLemmas.EilenbergMacLaneSpectrum

/-- A cube of loops is a cube of one more dimension, also in dimension zero. -/
def cubesOfLoops {W : Type*} [TopologicalSpace W] (w : W) (m : ℕ) :
    HomotopyGroup (Fin m) (Path w w) (Path.refl w) ≃ HomotopyGroup (Fin (m + 1)) W w where
  toFun := Quotient.map GenLoop.ofLoops fun _ _ h => GenLoop.ofLoops_homotopic h
  invFun := Quotient.map GenLoop.toLoops fun _ _ h => GenLoop.toLoops_homotopic h
  left_inv := by
    rintro ⟨γ⟩
    exact congrArg Quotient.mk' (GenLoop.toLoops_ofLoops γ)
  right_inv := by
    rintro ⟨δ⟩
    exact congrArg Quotient.mk' (GenLoop.ofLoops_toLoops δ)

/-- The cyclic rotation of coordinates that moves the last one to the front. -/
def lastToFront (m : ℕ) : C(Fin (m + 1) → I, Fin (m + 1) → I) :=
  ⟨fun z => Fin.cons (z (Fin.last m)) (Fin.init z),
    continuous_pi fun i => by
      induction i using Fin.cases with
      | zero => simpa using continuous_apply (Fin.last m)
      | succ j => simpa [Fin.init] using continuous_apply j.castSucc⟩

/-- The rotation keeps the boundary of the cube. -/
theorem lastToFront_mem_boundary {m : ℕ} {z : Fin (m + 1) → I}
    (hz : z ∈ Cube.boundary (Fin (m + 1))) : lastToFront m z ∈ Cube.boundary (Fin (m + 1)) := by
  obtain ⟨i, hi⟩ := hz
  induction i using Fin.lastCases with
  | last => exact ⟨0, by simpa [lastToFront] using hi⟩
  | cast j => exact ⟨j.succ, by simpa [lastToFront, Fin.init] using hi⟩

variable (X : SequentialSpectrum.{0})

/-- The class of the adjoint of a cube, among the cubes of loops. -/
def adjointClass (k m : ℕ) : HomotopyGroup (Fin m) (X.space k) (X.base k) →
    HomotopyGroup (Fin m) (Path (X.base (k + 1)) (X.base (k + 1))) (Path.refl (X.base (k + 1))) :=
  Quotient.map'
    (fun γ => ⟨(toLoops X k).comp γ.1, fun t ht =>
      (congrArg (toLoops X k) (γ.2 t ht)).trans (toLoops_base X k)⟩)
    fun _ _ h => ContinuousMap.HomotopicRel.comp_continuousMap h (toLoops X k)

/-- The adjoint map induces a bijection on the cubes when it is a weak homotopy equivalence. -/
theorem bijective_adjointClass {k : ℕ} (h : (toLoops X k).IsWeakHomotopyEquiv) (m : ℕ) :
    Function.Bijective (adjointClass X k m) := by
  suffices key : ∀ (w : Path (X.base (k + 1)) (X.base (k + 1))) (hw : toLoops X k (X.base k) = w),
      Function.Bijective (Quotient.map' (s₁ := GenLoop.Homotopic.setoid (Fin m) (X.base k))
        (s₂ := GenLoop.Homotopic.setoid (Fin m) w)
        (fun γ => ⟨(toLoops X k).comp γ.1, fun t ht =>
          (congrArg (toLoops X k) (γ.2 t ht)).trans hw⟩)
        fun _ _ h => ContinuousMap.HomotopicRel.comp_continuousMap h (toLoops X k)) from
    key _ (toLoops_base X k)
  rintro w rfl
  exact h.2 m (X.base k)

/-- **The levels of an Ω-spectrum**: `π_{m+1} (X_{k+1})` is `π_m (X_k)`, for every `m`. -/
theorem nonempty_stageEquiv {k : ℕ} (h : (toLoops X k).IsWeakHomotopyEquiv) (m : ℕ) :
    Nonempty (HomotopyGroup (Fin (m + 1)) (X.space (k + 1)) (X.base (k + 1)) ≃
      HomotopyGroup (Fin m) (X.space k) (X.base k)) :=
  ⟨((Equiv.ofBijective _ (bijective_adjointClass X h m)).trans (cubesOfLoops _ m)).symm⟩

/-- **The suspension homomorphism of an Ω-spectrum is injective.** -/
theorem suspensionHom_injective {k : ℕ} (h : (toLoops X k).IsWeakHomotopyEquiv) (m : ℕ)
    [Nonempty (Fin m)] : Function.Injective (X.suspensionHom k m) := by
  rintro ⟨p⟩ ⟨q⟩ hpq
  refine (bijective_adjointClass X h m).1 ((cubesOfLoops _ m).injective (Quotient.sound ?_))
  obtain ⟨H⟩ := Quotient.exact hpq
  exact ⟨{
    toFun := fun tz => H (tz.1, lastToFront m tz.2)
    continuous_toFun :=
      H.continuous.comp (continuous_fst.prodMk ((lastToFront m).continuous.comp continuous_snd))
    map_zero_left := fun z => ContinuousMap.HomotopyWith.apply_zero H _
    map_one_left := fun z => ContinuousMap.HomotopyWith.apply_one H _
    prop' := fun t z hz => H.eq_fst t (lastToFront_mem_boundary hz) }⟩

end FoundationalLemmas.EilenbergMacLaneSpectrum
