import Canon.Lemmas.FurtherNotions.FermionTwist.LocalSystem.Identities

/-!
# Linear forms with values in an algebra

An algebra acts on a module from the left.  The linear maps from the module to the algebra are the
fibres of a local system if the algebras and the modules are.

## Main definitions

* `FurtherNotions.linearForms l μ`: the linear maps from the module to the algebra.
* `FurtherNotions.LocalSystem.dual l μ`: their local system.
* `FurtherNotions.LocalSystem.eval l μ`: the evaluation of linear forms.
-/

open TopologicalSpace Filter
open scoped Topology

noncomputable section

universe u

namespace FurtherNotions

section LinearForms

variable {A A' M M' : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup A'] [Module ℝ A']
  [AddCommGroup M] [Module ℝ M] [AddCommGroup M'] [Module ℝ M'] {l : A →ₗ[ℝ] M →ₗ[ℝ] M}
  {μ : A →ₗ[ℝ] A →ₗ[ℝ] A} {l' : A' →ₗ[ℝ] M' →ₗ[ℝ] M'} {μ' : A' →ₗ[ℝ] A' →ₗ[ℝ] A'}

variable (l μ) in
/-- The linear maps to the algebra `A`, with the multiplication `μ`, from the module `M`, with the
action `l`. -/
def linearForms : Submodule ℝ (M →ₗ[ℝ] A) where
  carrier := {φ | ∀ a x, φ (l a x) = μ a (φ x)}
  zero_mem' a _ := (map_zero (μ a)).symm
  add_mem' h h' a x := (congrArg₂ (· + ·) (h a x) (h' a x)).trans (map_add (μ a) _ _).symm
  smul_mem' c _ h a x := (congrArg (c • ·) (h a x)).trans (map_smul (μ a) c _).symm

/-- Isomorphisms of modules and algebras give isomorphisms of the linear maps. -/
def linearForms.congr (e : M ≃ₗ[ℝ] M') (f : A ≃ₗ[ℝ] A') (h : ∀ a x, e (l a x) = l' (f a) (e x))
    (h' : ∀ a b, f (μ a b) = μ' (f a) (f b)) : linearForms l μ ≃ₗ[ℝ] linearForms l' μ' where
  toFun φ := ⟨f.toLinearMap.comp (φ.1.comp e.symm.toLinearMap), fun a x => by
    obtain ⟨a, rfl⟩ := f.surjective a
    obtain ⟨x, rfl⟩ := e.surjective x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← h, LinearEquiv.symm_apply_apply, φ.2 a,
      h']⟩
  invFun φ := ⟨f.symm.toLinearMap.comp (φ.1.comp e.toLinearMap), fun a x => f.injective (by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, h, h',
      φ.2 (f a)])⟩
  map_add' φ ψ := Subtype.ext (LinearMap.ext fun x => map_add f _ _)
  map_smul' c φ := Subtype.ext (LinearMap.ext fun x => map_smul f c _)
  left_inv φ := Subtype.ext (LinearMap.ext fun x => (f.symm_apply_apply _).trans
    (congrArg φ.1 (e.symm_apply_apply x)))
  right_inv φ := Subtype.ext (LinearMap.ext fun x => (f.apply_symm_apply _).trans
    (congrArg φ.1 (e.apply_symm_apply x)))

theorem linearForms.congr_apply {e : M ≃ₗ[ℝ] M'} {f : A ≃ₗ[ℝ] A'}
    (h : ∀ a x, e (l a x) = l' (f a) (e x)) (h' : ∀ a b, f (μ a b) = μ' (f a) (f b))
    (φ : linearForms l μ) (x : M) : (congr e f h h' φ).1 (e x) = f (φ.1 x) :=
  congrArg (fun x => f (φ.1 x)) (e.symm_apply_apply x)

end LinearForms

namespace LocalSystem

open Supermanifold

variable {T S : Supermanifold.{u}} {A M : LocalSystem S} (l : Mul A M M) (μ : Mul A A A)

/-- The grading involution of a fibre as an isomorphism. -/
def parityEquiv (L : LocalSystem S) (s : S.space) : L.fibre s ≃ₗ[ℝ] L.fibre s :=
  .ofInvolutive (L.parity s) (L.parity_parity s)

/-- The structures of the fibres over `s` and `t` are carried to each other. -/
def IsMoved (s t : S.space) : Prop :=
  Function.Bijective (M.move s t) ∧ Function.Bijective (A.move s t) ∧
    (∀ a x, M.move s t (l.app s a x) = l.app t (A.move s t a) (M.move s t x)) ∧
      ∀ a b, A.move s t (μ.app s a b) = μ.app t (A.move s t a) (A.move s t b)

theorem eventually_isMoved (s : S.space) : ∀ᶠ t in 𝓝 s, IsMoved l μ s t :=
  ((M.move_move s).mono fun _ h => h.1).and (((A.move_move s).mono fun _ h => h.1).and
    ((l.app_move s).and (μ.app_move s)))

/-- The isomorphism of the linear forms on neighbouring fibres. -/
def IsMoved.equiv {l : Mul A M M} {μ : Mul A A A} {s t : S.space} (h : IsMoved l μ s t) :
    linearForms (l.app s) (μ.app s) ≃ₗ[ℝ] linearForms (l.app t) (μ.app t) :=
  linearForms.congr (.ofBijective _ h.1) (.ofBijective _ h.2.1) h.2.2.1 h.2.2.2

theorem IsMoved.equiv_apply {l : Mul A M M} {μ : Mul A A A} {s t : S.space} (h : IsMoved l μ s t)
    (φ : linearForms (l.app s) (μ.app s)) (x : M.fibre s) :
    (h.equiv φ).1 (M.move s t x) = A.move s t (φ.1 x) :=
  linearForms.congr_apply (e := .ofBijective _ h.1) _ _ φ x

theorem IsMoved.ext {l : Mul A M M} {μ : Mul A A A} {s t : S.space} (h : IsMoved l μ s t)
    {φ ψ : linearForms (l.app t) (μ.app t)}
    (e : ∀ x, φ.1 (M.move s t x) = ψ.1 (M.move s t x)) : φ = ψ :=
  Subtype.ext (LinearMap.ext (h.1.2.forall.2 e))

open Classical in
/-- The local system of linear forms. -/
def dual : LocalSystem S where
  fibre s := linearForms (l.app s) (μ.app s)
  parity s := (linearForms.congr (M.parityEquiv s) (A.parityEquiv s) (l.app_parity s)
    (μ.app_parity s)).toLinearMap
  parity_parity s φ := Subtype.ext (LinearMap.ext fun x => (A.parity_parity s _).trans
    (congrArg φ.1 (M.parity_parity s x)))
  move s t := if h : IsMoved l μ s t then h.equiv.toLinearMap else 0
  move_parity s := ((eventually_isMoved l μ s).and ((A.move_parity s).and (M.move_parity s))).mono
    fun t h φ => by
      rw [dif_pos h.1]
      refine h.1.ext fun x => (h.1.equiv_apply _ _).trans ((h.2.1 _).trans
        (congrArg (A.parity t) ?_))
      exact (h.1.equiv_apply φ _).symm.trans (congrArg (h.1.equiv φ).1 (h.2.2 x))
  move_move s := ((eventually_isMoved l μ s).and ((eventually_isMoved l μ s).eventually_nhds.and
    ((A.move_move s).and (M.move_move s)))).mono fun t h => by
      refine ⟨by rw [dif_pos h.1]; exact h.1.equiv.bijective, ?_⟩
      filter_upwards [h.2.1, eventually_isMoved l μ t, h.2.2.1.2, h.2.2.2.2] with r hs ht hA hM φ
      rw [dif_pos h.1, dif_pos hs, dif_pos ht]
      refine hs.ext fun x => Eq.trans ?_ ((hA _).trans (hs.equiv_apply φ x).symm)
      refine (congrArg (ht.equiv (h.1.equiv φ)).1 (hM x).symm).trans ?_
      exact (ht.equiv_apply _ _).trans (congrArg (A.move t r) (h.1.equiv_apply φ x))

variable {l μ} in
theorem move_dual {s t : S.space} (h : IsMoved l μ s t) (φ : (dual l μ).fibre s) :
    (dual l μ).move s t φ = h.equiv φ :=
  congrFun (congrArg DFunLike.coe (dif_pos h)) φ

/-- The evaluation of linear forms. -/
def eval : Mul M (dual l μ) A where
  app s := (linearForms (l.app s) (μ.app s)).subtype.flip
  app_parity s x φ := congrArg (fun x => A.parity s (φ.1 x)) (M.parity_parity s x).symm
  app_move s := (eventually_isMoved l μ s).mono fun t h x φ =>
    (h.equiv_apply φ x).symm.trans (congrArg (fun φ => φ.1 (M.move s t x)) (move_dual h φ).symm)

section Map

variable {f : Supermanifold.Hom T S} {A' M' : LocalSystem T} {l μ} {l' : Mul A' M' M'}
  {μ' : Mul A' A' A'} {φ : Map f M M'} {ψ : Map f A A'} (hφ : ∀ t, Function.Bijective (φ.app t))
  (hψ : ∀ t, Function.Bijective (ψ.app t))
  (h : ∀ t a x, φ.app t (l.app (f t) a x) = l'.app t (ψ.app t a) (φ.app t x))
  (h' : ∀ t a b, ψ.app t (μ.app (f t) a b) = μ'.app t (ψ.app t a) (ψ.app t b))

/-- The isomorphism of linear forms that belongs to isomorphisms of the modules and the algebras. -/
def Map.dualEquiv (t : T.space) : linearForms (l.app (f t)) (μ.app (f t)) ≃ₗ[ℝ]
    linearForms (l'.app t) (μ'.app t) :=
  linearForms.congr (.ofBijective _ (hφ t)) (.ofBijective _ (hψ t)) (h t) (h' t)

theorem Map.dualEquiv_apply (t : T.space) (ω : linearForms (l.app (f t)) (μ.app (f t)))
    (x : M.fibre (f t)) : (dualEquiv hφ hψ h h' t ω).1 (φ.app t x) = ψ.app t (ω.1 x) :=
  linearForms.congr_apply (e := .ofBijective _ (hφ t)) (f := .ofBijective _ (hψ t)) (h t) (h' t) ω x

/-- The map of linear forms that belongs to isomorphisms of the modules and the algebras. -/
def Map.dual : Map f (LocalSystem.dual l μ) (LocalSystem.dual l' μ') where
  app t := (dualEquiv hφ hψ h h' t).toLinearMap
  app_parity t ω := by
    refine Subtype.ext (LinearMap.ext ((hφ t).2.forall.2 fun x => ?_))
    refine (dualEquiv_apply hφ hψ h h' t _ x).trans ((ψ.app_parity t _).trans ?_)
    refine congrArg (A'.parity t) ((dualEquiv_apply hφ hψ h h' t ω _).symm.trans ?_)
    exact congrArg (dualEquiv hφ hψ h h' t ω).1 (φ.app_parity t x)
  app_move t := by
    filter_upwards [eventually_isMoved l' μ' t, f.toContinuousMap.continuous.continuousAt.eventually
      (eventually_isMoved l μ (f t)), φ.app_move t, ψ.app_move t] with r hr hf hφr hψr ω
    refine (move_dual hr _).trans (Eq.trans (hr.ext ((hφ t).2.forall.2 fun x => ?_))
      (congrArg (dualEquiv hφ hψ h h' r) (move_dual hf ω).symm))
    refine (hr.equiv_apply _ _).trans ((congrArg (A'.move t r)
      (dualEquiv_apply hφ hψ h h' t ω x)).trans ((hψr _).trans ?_))
    refine (congrArg (ψ.app r) (hf.equiv_apply ω x).symm).trans ?_
    refine (dualEquiv_apply hφ hψ h h' r _ _).symm.trans ?_
    exact congrArg (dualEquiv hφ hψ h h' r (hf.equiv ω)).1 (hφr x).symm

end Map

end LocalSystem

end FurtherNotions

end
