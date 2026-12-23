import Canon.Lemmas.FurtherNotions.FermionTwist.CoreSigns
import Canon.Lemmas.FurtherNotions.FermionTwist.Transport
import Canon.Lemmas.Supergeometry.Line.CoreComponents
import Canon.Lemmas.Supergeometry.Line.EmptyLocus

/-!
# Spinors on the fibres of a family

## Main definitions

* `FurtherNotions.Spinors Y A s`: the spinors on the points of the set `A` over the parameter `s`.
* `FurtherNotions.pullSpinors h t`: the pullback of spinors along the germ of an isometry.
* `FurtherNotions.moveSpinors h s t`: the parallel transport of spinors.
-/

open TopologicalSpace Set Filter Topology Supermanifold

noncomputable section

namespace FurtherNotions

variable {S S' S'' : Supermanifold.{0}} {f : Supermanifold.Hom S' S} {g : Supermanifold.Hom S'' S'}

/-- The spinors on the points of the set `A` over the parameter `s`: functions that are constant in
each chart up to the sign between charts. -/
abbrev Spinors (Y : LineFamily S) (A : Set Y.total.space) (s : S.space) : Type :=
  (signs Y A).spinors (fun x => Y.proj x.1) ℝ s

variable {Y'' : LineFamily S''} {Y' : LineFamily S'} {Y Z : LineFamily S}
  {Z' : LineFamily S'} {A'' : Set Y''.total.space} {A' : Set Y'.total.space}
  {A : Set Y.total.space} {C : Set Z.total.space} {C' : Set Z'.total.space}

/-- The pullback of spinors along the germ of an isometry. -/
def pullSpinors {φ : Germ A' A} (h : LineFamily.IsIsometricGerm f Y' Y φ) (t : S'.space) :
    Spinors Y A (f t) →ₗ[ℝ] Spinors Y' A' t :=
  (isMap_germSign h).pull h.proj_toFun t

theorem pullSpinors_apply {φ : Germ A' A} (h : LineFamily.IsIsometricGerm f Y' Y φ) (t : S'.space)
    (a : Spinors Y A (f t)) (x : {x : A' // Y'.proj x.1 = t}) : (pullSpinors h t a).1 x =
      germSign φ x.1 • a.1 ⟨φ.toFun x.1, (h.proj_toFun x.1).trans (congrArg f x.2)⟩ := rfl

theorem pullSpinors_comp {φ : Germ A' A} {ψ : Germ A'' A'} {χ : Germ A'' A}
    (hφ : LineFamily.IsIsometricGerm f Y' Y φ) (hψ : LineFamily.IsIsometricGerm g Y'' Y' ψ)
    (hχ : LineFamily.IsIsometricGerm (f.comp g) Y'' Y χ) (e : φ.comp ψ = χ) (t : S''.space)
    (a : Spinors Y A (f (g t))) :
    pullSpinors hψ t (pullSpinors hφ (g t) a) = pullSpinors hχ t a := by
  subst e
  refine Subtype.ext (funext fun x => ?_)
  refine (smul_smul _ _ _).trans ?_
  refine congrArg₂ (· • a.1 ·) (germSign_comp hφ hψ x.1).symm (Subtype.ext ?_)
  exact (Germ.toFun_comp φ ψ x.1).symm

/-- Pullbacks along the sides of a commutative square. -/
theorem pullSpinors_comm {φ : Germ A' A} {ψ : Germ C' A'} {φ' : Germ C A} {ψ' : Germ C' C}
    (hφ : LineFamily.IsIsometricGerm f Y' Y φ) (hψ : LineFamily.IsIsometricGerm (.id S') Z' Y' ψ)
    (hφ' : LineFamily.IsIsometricGerm (.id S) Z Y φ') (hψ' : LineFamily.IsIsometricGerm f Z' Z ψ')
    (e : φ.comp ψ = φ'.comp ψ') (t : S'.space) (a : Spinors Y A (f t)) :
    pullSpinors hψ t (pullSpinors hφ t a) = pullSpinors hψ' t (pullSpinors hφ' (f t) a) := by
  refine Subtype.ext (funext fun x => ?_)
  refine (smul_smul _ _ _).trans (Eq.trans ?_ (smul_smul _ _ _).symm)
  refine congrArg₂ (· • a.1 ·) ((germSign_comp hφ hψ x.1).symm.trans ((congrArg (germSign · x.1)
    e).trans (germSign_comp hφ' hψ' x.1))) (Subtype.ext ?_)
  exact (Germ.toFun_comp φ ψ x.1).symm.trans ((congrArg (Germ.toFun · x.1) e).trans
    (Germ.toFun_comp φ' ψ' x.1))

theorem pullSpinors_id (h : LineFamily.IsIsometricGerm (.id S) Y Y (.id A)) (s : S.space)
    (a : Spinors Y A s) : pullSpinors h s a = a :=
  Subtype.ext (funext fun x => (congrArg (· • a.1 x) (germSign_ofSubset subset_rfl x.1)).trans
    (one_smul _ _))

theorem pullSpinors_flip (h : LineFamily.IsIsometricGerm (parityHom S) Y Y (.flip A)) (s : S.space)
    (a : Spinors Y A s) : pullSpinors h s a = -a :=
  Subtype.ext (funext fun x => (congrArg (· • a.1 x) (germSign_flip x.1)).trans
    ((Units.neg_smul _ _).trans (congrArg _ (one_smul _ _))))

/-- The points of the set `A` over a parameter form a compact and locally connected space, also for
variable parameters. -/
class IsFibrewiseCompact (Y : LineFamily S) (A : Set Y.total.space) : Prop where
  isFibrewiseConnected : FurtherTheory.IsFibrewiseConnected fun x : A => Y.proj x.1
  isProperMap : IsProperMap fun x : A => Y.proj x.1

instance {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁) : IsFibrewiseCompact B.family B.core :=
  ⟨B.isFibrewiseConnected, B.isProperMap_core⟩

instance (Y : LineObject S) : IsFibrewiseCompact Y.toLineFamily (range Y.incl) :=
  LineBordism.core_refl Y ▸ (inferInstance : IsFibrewiseCompact Y.refl.family Y.refl.core)

instance [IsFibrewiseCompact Y A] (s : S.space) : CompactSpace {x : A // Y.proj x.1 = s} :=
  isCompact_iff_compactSpace.1
    (IsFibrewiseCompact.isProperMap.isCompact_preimage (isCompact_singleton (x := s)))

section Move

variable (Y A) [IsFibrewiseCompact Y A] [IsFibrewiseCompact Y' A']

instance (s : S.space) : FiniteDimensional ℝ (Spinors Y A s) :=
  SignSystem.finiteDimensional_spinors IsFibrewiseCompact.isFibrewiseConnected
    IsFibrewiseCompact.isProperMap _ s

/-- The parallel transport of spinors. -/
def moveSpinors : ∀ s t : S.space, Spinors Y A s →ₗ[ℝ] Spinors Y A t :=
  (SignSystem.exists_move IsFibrewiseCompact.isFibrewiseConnected IsFibrewiseCompact.isProperMap
    (signs Y A)).choose

theorem moveSpinors_spec : (∀ s, moveSpinors Y A s s = LinearMap.id) ∧ ∀ s, ∀ᶠ t in 𝓝 s,
    Function.Bijective (moveSpinors Y A s t) ∧
      (∀ a, SignSystem.IsFlatAt (fun t => moveSpinors Y A s t a) t) ∧
      ∀ᶠ r in 𝓝 t, moveSpinors Y A t r ∘ₗ moveSpinors Y A s t = moveSpinors Y A s r :=
  (SignSystem.exists_move IsFibrewiseCompact.isFibrewiseConnected IsFibrewiseCompact.isProperMap
    (signs Y A)).choose_spec

theorem moveSpinors_self (s : S.space) : moveSpinors Y A s s = LinearMap.id :=
  (moveSpinors_spec Y A).1 s

theorem eventually_move (s : S.space) : ∀ᶠ t in 𝓝 s, Function.Bijective (moveSpinors Y A s t) ∧
    ∀ᶠ r in 𝓝 t, ∀ a, moveSpinors Y A t r (moveSpinors Y A s t a) = moveSpinors Y A s r a :=
  ((moveSpinors_spec Y A).2 s).mono fun _ h => ⟨h.1, h.2.2.mono fun _ h => LinearMap.congr_fun h⟩

variable {Y A}

theorem isFlatAt_move (s : S.space) (a : Spinors Y A s) :
    SignSystem.IsFlatAt (fun t => moveSpinors Y A s t a) s :=
  ((moveSpinors_spec Y A).2 s).self_of_nhds.2.1 a

/-- Transport commutes with pullbacks. -/
theorem eventually_move_pull {φ : Germ A' A} (h : LineFamily.IsIsometricGerm f Y' Y φ)
    (t : S'.space) : ∀ᶠ r in 𝓝 t, ∀ a, moveSpinors Y' A' t r (pullSpinors h t a) =
      pullSpinors h r (moveSpinors Y A (f t) (f r) a) := by
  refine (SignSystem.IsFlatAt.eventually_linearMap_eq
    (a := fun r => moveSpinors Y' A' t r ∘ₗ pullSpinors h t)
    (b := fun r => pullSpinors h r ∘ₗ moveSpinors Y A (f t) (f r))
    (IsFibrewiseCompact.isProperMap (A := A')).isClosedMap (fun a => isFlatAt_move t _)
    (fun a => (isFlatAt_move (f t) a).pull (isMap_germSign h) h.proj_toFun) ?_).mono
    fun _ h => LinearMap.congr_fun h
  rw [moveSpinors_self, moveSpinors_self]
  rfl

end Move

end FurtherNotions

end
