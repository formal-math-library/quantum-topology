import Canon.Lemmas.LanglandsStatement.Hecke.BandCompletion
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Gluing modules over a completion and the complement of the divisor

Let `T` have the quotients of `S` by the powers of `f` and let `f` be regular on `T`. A module
over `S` on which `f` is regular stays so over `T`. A module on which `f` is invertible and a
`T`-module on which `f` is regular, with the same localisation over `T[1/f]`, glue to a module
over `S`: the pairs of elements that agree have the first module as localisation and the second as
base change to `T`. No finiteness or Noetherian hypothesis is needed.

## Main results

* `BeilinsonDrinfeldGrassmannian.IsPowerCompletion.isSMulRegular_tensor`
* `BeilinsonDrinfeldGrassmannian.isLocalizedModule_glue`
* `BeilinsonDrinfeldGrassmannian.IsPowerCompletion.bijective_glue`
-/

open TensorProduct

namespace BeilinsonDrinfeldGrassmannian

variable {S T : Type*} [CommRing S] [CommRing T] [Algebra S T] {f : S} (hT : IsPowerCompletion f T)
include hT

/-- The map to `T` followed by reduction modulo a power of `f` lifts to a retraction. -/
theorem IsPowerCompletion.exists_retraction (e : ℕ) :
    ∃ π : T →ₗ[S] S ⧸ Ideal.span {f ^ e}, ∀ s, π (algebraMap S T s) = Submodule.Quotient.mk s := by
  let φ : (S ⧸ Ideal.span {f ^ e}) →ₗ[S] T ⧸ (Ideal.span {algebraMap S T f ^ e}).restrictScalars S :=
    Submodule.mapQ _ _ (Algebra.linearMap S T) fun s hs => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hs
      exact Ideal.mem_span_singleton'.2 ⟨algebraMap S T c, by simp⟩
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    induction y using Submodule.Quotient.induction_on with
    | H s =>
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hy
      exact (Submodule.Quotient.mk_eq_zero _).2 (hT.dvd e s hy)
  have hsurj : Function.Surjective φ := fun y => by
    induction y using Submodule.Quotient.induction_on with
    | H t =>
      obtain ⟨s, hs⟩ := hT.surjective e t
      refine ⟨Submodule.Quotient.mk s, ?_⟩
      rw [Submodule.mapQ_apply]
      exact ((Submodule.Quotient.eq _).2 hs).symm
  let E := LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩
  refine ⟨E.symm.toLinearMap ∘ₗ Submodule.mkQ _, fun s => ?_⟩
  exact E.symm_apply_eq.2 rfl

section

variable {M : Type*} [AddCommGroup M] [Module S M]

/-- An element whose image over `T` is divisible by a power of `f` is divisible by it. -/
theorem IsPowerCompletion.exists_smul_eq_of_tensor {e : ℕ} {m : M} {z : T ⊗[S] M}
    (h : f ^ e • z = 1 ⊗ₜ m) : ∃ m', f ^ e • m' = m := by
  obtain ⟨π, hπ⟩ := hT.exists_retraction e
  have h' := congrArg (TensorProduct.map π (LinearMap.id (R := S) (M := M))) h
  rw [map_smul, TensorProduct.map_tmul, ← map_one (algebraMap S T), hπ, LinearMap.id_apply] at h'
  have h'' := congrArg (TensorProduct.quotTensorEquivQuotSMul M (Ideal.span {f ^ e})) h'
  erw [map_smul, TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul] at h''
  have h0 : Submodule.Quotient.mk (p := Ideal.span {f ^ e} • (⊤ : Submodule S M)) m = 0 := by
    rw [← h'']
    induction (TensorProduct.quotTensorEquivQuotSMul M (Ideal.span {f ^ e}))
      (TensorProduct.map π LinearMap.id z) using Submodule.Quotient.induction_on with
    | H x =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
  rw [Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at h0
  obtain ⟨x, -, hx⟩ := h0
  exact ⟨x, hx⟩

/-- Modulo every power of `f` an element over `T` comes from the module. -/
theorem IsPowerCompletion.exists_eq_tmul_add (e : ℕ) (z : T ⊗[S] M) :
    ∃ (m : M) (y : T ⊗[S] M), z = 1 ⊗ₜ m + f ^ e • y := by
  induction z with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul t m =>
    obtain ⟨s, hs⟩ := hT.surjective e t
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hs
    refine ⟨s • m, c ⊗ₜ m, ?_⟩
    rw [tmul_smul, smul_tmul', smul_tmul', ← add_tmul, Algebra.smul_def, Algebra.smul_def,
      mul_one, map_pow, mul_comm _ c, hc, add_sub_cancel]
  | add x y hx hy =>
    obtain ⟨m, u, rfl⟩ := hx
    obtain ⟨n, v, rfl⟩ := hy
    exact ⟨m + n, u + v, by rw [tmul_add, smul_add]; abel⟩

/-- If `f` is regular on a module then it is regular on its base change to `T`. -/
theorem IsPowerCompletion.isSMulRegular_tensor (hM : IsSMulRegular M f) :
    IsSMulRegular (T ⊗[S] M) f := by
  classical
  let p : (M →₀ S) →ₗ[S] M := Finsupp.linearCombination S id
  have hp : Function.Surjective p := fun m => ⟨Finsupp.single m 1, by simp [p]⟩
  have hex : Function.Exact (LinearMap.ker p).subtype p := LinearMap.exact_subtype_ker_map p
  have hex' := lTensor_exact (R := S) (M := ↥(LinearMap.ker p)) (N := M →₀ S) (P := M) T hex hp
  have hreg : ∀ w : T ⊗[S] (M →₀ S), f • w = 0 → w = 0 := by
    intro w hw
    let E := TensorProduct.finsuppScalarRight S S T M
    refine E.injective ?_
    rw [map_zero]
    refine Finsupp.ext fun i => hT.regular _ ?_
    rw [← Algebra.smul_def]
    have := congrArg (fun z => E z i) hw
    simpa using this
  suffices ∀ z : T ⊗[S] M, f • z = 0 → z = 0 from
    fun a b h => sub_eq_zero.1 (this _ ((smul_sub f a b).trans (sub_eq_zero.2 h)))
  intro z hz
  obtain ⟨w, rfl⟩ := LinearMap.lTensor_surjective T hp z
  rw [← map_smul] at hz
  obtain ⟨κ, hκ⟩ := (hex' _).1 hz
  obtain ⟨k, y, rfl⟩ := hT.exists_eq_tmul_add (M := ↥(LinearMap.ker p)) 1 κ
  rw [pow_one, map_add, map_smul, LinearMap.lTensor_tmul, ← eq_sub_iff_add_eq] at hκ
  obtain ⟨x, hx⟩ := hT.exists_smul_eq_of_tensor (e := 1) (z := w - _)
    (by rw [pow_one]; exact (smul_sub f _ _).trans hκ.symm)
  rw [pow_one] at hx
  have hpx : p x = 0 := (isSMulRegular_iff_right_eq_zero_of_smul.1 hM) _ (by
    rw [← map_smul, hx]
    exact LinearMap.mem_ker.1 k.2)
  have hw : w = (LinearMap.lTensor T (LinearMap.ker p).subtype) ((1 : T) ⊗ₜ ⟨x, hpx⟩ + y) := by
    rw [← sub_eq_zero]
    refine hreg _ ?_
    rw [map_add, LinearMap.lTensor_tmul, smul_sub, smul_add, ← tmul_smul, sub_eq_zero]
    have : f • (Submodule.subtype (LinearMap.ker p) ⟨x, hpx⟩) = (k : M →₀ S) := hx
    rw [this]
    exact (sub_eq_iff_eq_add.1 hκ.symm)
  rw [hw]
  exact hex'.apply_apply_eq_zero _

end

section

variable {M' N N' : Type*} [AddCommGroup M'] [Module S M'] [AddCommGroup N] [Module S N]
  [Module T N] [IsScalarTower S T N] [AddCommGroup N'] [Module S N'] [Module T N']
  [IsScalarTower S T N'] (iN : N →ₗ[T] N')
  [IsLocalizedModule (Submonoid.powers f) (iN.restrictScalars S)] (θ : M' →ₗ[S] N')

omit hT in
/-- The glued module: the pairs of elements that agree. -/
abbrev gluedModule : Submodule S (M' × N) :=
  LinearMap.ker (θ.coprod (-iN.restrictScalars S) : M' × N →ₗ[S] N')

omit hT in
/-- The localisation of the glued module is the first module. -/
theorem isLocalizedModule_glue (hN : IsSMulRegular N f)
    (hM' : IsUnit (algebraMap S (Module.End S M') f)) :
    IsLocalizedModule (Submonoid.powers f) ((LinearMap.fst S M' N).comp (gluedModule iN θ).subtype) where
  map_units := by
    rintro ⟨_, e, rfl⟩
    rw [map_pow]
    exact hM'.pow e
  surj m' := by
    obtain ⟨⟨n, ⟨_, e, rfl⟩⟩, hn⟩ :=
      IsLocalizedModule.surj (Submonoid.powers f) (iN.restrictScalars S) (θ m')
    refine ⟨⟨⟨(f ^ e • m', n), ?_⟩, ⟨_, e, rfl⟩⟩, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.coprod_apply, map_smul, LinearMap.neg_apply, ← hn]
    exact (sub_eq_add_neg _ _).symm.trans (sub_eq_zero.2 rfl)
  exists_of_eq := by
    rintro ⟨⟨a, m⟩, ha⟩ ⟨⟨b, n⟩, hb⟩ (rfl : a = b)
    rw [LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg,
      sub_eq_zero] at ha hb
    refine ⟨1, ?_⟩
    have : m = n := by
      obtain ⟨⟨_, e, rfl⟩, he⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers f)
        (iN.restrictScalars S)).1 (ha.symm.trans hb)
      exact hN.pow e he
    subst this
    rfl

/-- The base change to `T` of the glued module is the second module. -/
theorem IsPowerCompletion.bijective_glue (hN : IsSMulRegular N f)
    (hM' : IsUnit (algebraMap S (Module.End S M') f))
    (hθ : Function.Bijective (θ.liftBaseChange T)) :
    Function.Bijective (((LinearMap.snd S M' N).comp (gluedModule iN θ).subtype).liftBaseChange T) := by
  set g := ((LinearMap.snd S M' N).comp (gluedModule iN θ).subtype).liftBaseChange T
  have hloc := isLocalizedModule_glue iN θ hN hM'
  have hinjN : Function.Injective iN := fun a b hab => by
    obtain ⟨⟨_, e, rfl⟩, he⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers f)
      (iN.restrictScalars S)).1 (show (iN.restrictScalars S) a = iN.restrictScalars S b from hab)
    exact hN.pow e he
  have hcomm : ∀ m : (gluedModule iN θ), θ (m : M' × N).1 = iN (m : M' × N).2 := fun m => by
    have := LinearMap.mem_ker.1 m.2
    rwa [LinearMap.coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg, sub_eq_zero] at this
  have hg : iN.comp g = (θ.liftBaseChange T).comp
      ((((LinearMap.fst S M' N).comp (gluedModule iN θ).subtype)).baseChange T) :=
    TensorProduct.AlgebraTensorModule.ext fun t m => by simp [g, hcomm m]
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro z hz
    have h0 : LinearMap.lTensor T ((LinearMap.fst S M' N).comp (gluedModule iN θ).subtype) z = 0 := by
      apply hθ.1
      rw [map_zero]
      refine Eq.trans ?_ (map_zero iN)
      rw [← hz]
      exact (LinearMap.congr_fun hg z).symm
    have hreg := hT.isSMulRegular_tensor (M := gluedModule iN θ) (isSMulRegular_iff_right_eq_zero_of_smul.2
      fun m hm => by
        have h2 := isSMulRegular_iff_right_eq_zero_of_smul.1 hN _
          (congrArg (fun w : (gluedModule iN θ) => (w : M' × N).2) hm)
        have h1 := ((Module.End.isUnit_iff _).1 hM').1.eq_iff.1
          ((congrArg (fun w : (gluedModule iN θ) => (w : M' × N).1) hm).trans (map_zero _).symm)
        exact Subtype.ext (Prod.ext h1 h2))
    obtain ⟨⟨_, e, rfl⟩, he⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers f)
      (AlgebraTensorModule.rTensor S T ((LinearMap.fst S M' N).comp (gluedModule iN θ).subtype))
      (m := TensorProduct.comm S T _ z)).1 (by
        refine Eq.trans ?_ ((congrArg (TensorProduct.comm S T M') h0).trans (map_zero _))
        exact LinearMap.rTensor_comm _ z)
    refine (hreg.pow e).eq_iff.1 ((TensorProduct.comm S T _).injective ?_)
    rw [smul_zero, map_zero, map_smul]
    exact he
  · have hmem : ∀ m', ∃ (d : ℕ) (y : T ⊗[S] (gluedModule iN θ)), iN (g y) = f ^ d • θ m' := by
      intro m'
      obtain ⟨⟨m, ⟨_, d, rfl⟩⟩, hm⟩ :=
        IsLocalizedModule.surj (Submonoid.powers f) ((LinearMap.fst S M' N).comp (gluedModule iN θ).subtype) m'
      refine ⟨d, 1 ⊗ₜ m, ?_⟩
      rw [← map_smul]
      change _ = θ ((f ^ d) • m')
      rw [show f ^ d • m' = (m : M' × N).1 from hm, hcomm m]
      simp [g]
    have hA : ∀ z : T ⊗[S] M', ∃ (a : M') (y : T ⊗[S] (gluedModule iN θ)),
        θ.liftBaseChange T z = θ a + iN (g y) := by
      intro z
      induction z with
      | zero => exact ⟨0, 0, by simp⟩
      | tmul t m' =>
        obtain ⟨d, y, hy⟩ := hmem m'
        obtain ⟨s, hs⟩ := hT.surjective d t
        obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 hs
        refine ⟨s • m', u • y, ?_⟩
        rw [map_smul θ, map_smul g, map_smul iN, hy, LinearMap.liftBaseChange_tmul,
          ← algebraMap_smul T s, ← algebraMap_smul T (f ^ d), smul_smul, ← add_smul, map_pow, hu,
          add_sub_cancel]
      | add x y hx hy =>
        obtain ⟨a, u, hau⟩ := hx
        obtain ⟨b, v, hbv⟩ := hy
        exact ⟨a + b, u + v, by simp only [map_add, hau, hbv]; abel⟩
    intro n
    obtain ⟨z, hz⟩ := hθ.2 (iN n)
    obtain ⟨a, y, hay⟩ := hA z
    rw [hz] at hay
    have hmem' : (a, n - g y) ∈ (gluedModule iN θ) := by
      rw [LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.neg_apply,
        LinearMap.restrictScalars_apply, map_sub, hay]
      abel
    exact ⟨1 ⊗ₜ ⟨(a, n - g y), hmem'⟩ + y, by rw [map_add]; simp [g]⟩

end

end BeilinsonDrinfeldGrassmannian
