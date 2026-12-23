import Canon.MatrixFactorization.Equivariant.Category
import Canon.OblomkovRozansky.Space
import Mathlib.Algebra.Polynomial.Roots

/-!
# Scaling the matrices of a configuration

A one-parameter subgroup of `T_sc` multiplies all the matrices `X` and `Y_k` of a configuration by
the square of the parameter.  So the values of a homogeneous field have at least a certain weight,
and up to higher weights they are its values where these matrices vanish.

## Main definitions

* `FurtherNotions.OblomkovRozansky.scaling`: the one-parameter subgroup.
* `FurtherNotions.OblomkovRozansky.lowest`: the vectors whose weights are at least a given one.

## Main results

* `FurtherNotions.OblomkovRozansky.field_mem_lowest`: homogeneous fields raise the weights.
* `FurtherNotions.OblomkovRozansky.field_sub_mem_lowest`: up to higher weights they are constant.
-/

noncomputable section

open Matrix MatrixFactorization OblomkovRozansky MatrixFactorization.BorelSpace
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherNotions.OblomkovRozansky

/-! ### Polynomials in one variable -/

theorem exists_polynomial {p : ℂ → ℂ} (hp : p ∈ polyRing) :
    ∃ P : Polynomial ℂ, ∀ t, p t = P.eval t := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx => exact ⟨Polynomial.X, fun t => by rw [Set.mem_singleton_iff.1 hx]; simp⟩
  | algebraMap c => exact ⟨Polynomial.C c, fun t => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP⟩ := hx
    obtain ⟨Q, hQ⟩ := hy
    exact ⟨P + Q, fun t => by simp [hP, hQ]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP⟩ := hx
    obtain ⟨Q, hQ⟩ := hy
    exact ⟨P * Q, fun t => by simp [hP, hQ]⟩

theorem eval_mem_polyRing (P : Polynomial ℂ) : (fun t => P.eval t) ∈ polyRing := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    convert polyRing.add_mem hP hQ using 1
    exact funext fun t => Polynomial.eval_add
  | monomial n c =>
    convert polyRing.mul_mem (polyRing.algebraMap_mem c) (polyRing.pow_mem id_mem_polyRing n)
      using 1
    exact funext fun t => Polynomial.eval_monomial

/-- A polynomial that is a multiple of an integer power of the variable, up to the value zero. -/
theorem exponent_nonneg {p : ℂ → ℂ} (hp : p ∈ polyRing) {m : ℤ} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ s : ℂˣ, p s = (s : ℂ) ^ m * c) : 0 ≤ m ∧ (m = 0 → p 0 = c) := by
  obtain ⟨P, hP⟩ := exists_polynomial hp
  have key : ∀ Q : Polynomial ℂ, (∀ s : ℂˣ, Q.eval (s : ℂ) = 0) → Q = 0 := fun Q hQ =>
    Q.eq_zero_of_infinite_isRoot (Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => ((k + 1 : ℕ) : ℂ)) (fun a b hab => by simpa using hab) fun k =>
        hQ (Units.mk0 _ (Nat.cast_ne_zero.2 k.succ_ne_zero)))
  constructor
  · by_contra! hm
    obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat hm.le
    have hk : k ≠ 0 := by rintro rfl; simp at hm
    have e := key (Polynomial.X ^ k * P - Polynomial.C c) fun s => by
      have h' := h s
      rw [hP] at h'
      simp [h']
    have := congrArg (Polynomial.eval 0) e
    simp [hk, hc] at this
  · rintro rfl
    have e := key (P - Polynomial.C c) fun s => by
      have h' := h s
      rw [hP] at h'
      simp [h']
    have := congrArg (Polynomial.eval 0) e
    rw [hP]
    simpa [sub_eq_zero] using this

/-- A polynomial curve through zero is a multiple of the variable. -/
theorem exists_eq_smul {W : Type*} [AddCommGroup W] [Module ℂ W] {p : ℂ → W}
    (hp : p ∈ regularMaps polyRing W) : ∃ q ∈ regularMaps polyRing W, ∀ t, p t = p 0 + t • q t := by
  refine regularMaps_induction
    (P := fun p => ∃ q ∈ regularMaps polyRing W, ∀ t, p t = p 0 + t • q t) hp (fun a ha w => ?_)
    fun f g hf hg => ?_
  · obtain ⟨P, hP⟩ := exists_polynomial ha
    refine ⟨fun t => P.divX.eval t • w, smul_vec_mem_regularMaps (eval_mem_polyRing _) w,
      fun t => ?_⟩
    have e := congrArg (Polynomial.eval t) P.divX_mul_X_add
    simp only [hP, smul_smul, ← add_smul]
    rw [← e]
    simp [mul_comm, Polynomial.coeff_zero_eq_eval_zero, add_comm]
  · obtain ⟨q, hq, eq⟩ := hf
    obtain ⟨r, hr, er⟩ := hg
    refine ⟨q + r, add_mem hq hr, fun t => ?_⟩
    simp only [Pi.add_apply]
    rw [eq t, er t, smul_add]
    abel

theorem apply_mem_polyMaps {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
    [Module ℂ W'] {L : ℂ → W →ₗ[ℂ] W'} (hL : ∀ w, (fun t => L t w) ∈ regularMaps polyRing W')
    {q : ℂ → W} (hq : q ∈ regularMaps polyRing W) :
    (fun t => L t (q t)) ∈ regularMaps polyRing W' := by
  refine regularMaps_induction (P := fun q => (fun t => L t (q t)) ∈ regularMaps polyRing W') hq
    (fun a ha w => ?_) fun f g hf hg => ?_
  · simpa using smul_mem_regularMaps ha (hL w)
  · simpa [Pi.add_def] using add_mem hf hg

/-! ### The one-parameter subgroup -/

variable {n ℓ : ℕ}

variable (n ℓ) in
/-- The one-parameter subgroup `s ↦ (s⁻¹, s²)` of `T_sc`. -/
def scaling : ℂˣ →* StrongGroup (GL (Fin n) ℂ) n ℓ where
  toFun s := (1, 1, (s⁻¹, s ^ 2))
  map_one' := by simp
  map_mul' s t := by simp [mul_pow, mul_comm]

/-- The configuration with all matrices multiplied by a number. -/
def scale (t : ℂ) (z : ConfigPoint n ℓ) : ConfigPoint n ℓ where
  X := t • z.X
  g := z.g
  Y k := t • z.Y k
  Y_strict k i j h := by simp [z.Y_strict k i j h]

theorem scaling_smul (s : ℂˣ) (z : ConfigPoint n ℓ) :
    strongIncl (GL (Fin n) ℂ) n ℓ (scaling n ℓ s) • z = scale ((s : ℂ) ^ 2) z := by
  refine ConfigPoint.ext ?_ ?_ ?_
  · simp [smul_X, scaling, scale, strongIncl]
  · funext k
    simp [smul_g, scaling, scale, strongIncl]
  · funext k
    have e : (s⁻¹ ^ 2 * (s ^ 2) ^ 2 : ℂˣ) = s ^ 2 := by
      rw [sq (s ^ 2), ← mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, one_mul]
    rw [smul_Y]
    simp only [scaling, scale, strongIncl, MonoidHom.coe_mk, OneHom.coe_mk, e]
    simp

theorem scale_mem_polyRing {a : ConfigPoint n ℓ → ℂ} (ha : a ∈ configRing n ℓ)
    (z : ConfigPoint n ℓ) : (fun t => a (scale t z)) ∈ polyRing := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨c, rfl⟩) | ⟨q, rfl⟩
    · exact polyRing.mul_mem id_mem_polyRing (polyRing.algebraMap_mem (z.X q.1 q.2))
    · exact polyRing.algebraMap_mem ((z.g q.1).val q.2.1 q.2.2)
    · exact polyRing.algebraMap_mem ((z.g c).val.det)⁻¹
    · exact polyRing.mul_mem id_mem_polyRing (polyRing.algebraMap_mem (z.Y q.1 q.2.1 q.2.2))
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

theorem scale_vec_mem_polyRing {W : Type*} [AddCommGroup W] [Module ℂ W]
    {f : ConfigPoint n ℓ → W} (hf : f ∈ regularMaps (configRing n ℓ) W) (z : ConfigPoint n ℓ) :
    (fun t => f (scale (t ^ 2) z)) ∈ regularMaps polyRing W :=
  comp_mem_regularMaps (R' := polyRing) (fun t => scale (t ^ 2) z) (fun a ha => by
    obtain ⟨P, hP⟩ := exists_polynomial (scale_mem_polyRing ha z)
    have e : (fun t => a (scale (t ^ 2) z)) = fun t => (P.comp (Polynomial.X ^ 2)).eval t :=
      funext fun t => by simp [hP]
    rw [e]
    exact eval_mem_polyRing _) hf

/-- The configuration with vanishing matrices. -/
theorem scale_zero_smul (s : ℂˣ) (z : ConfigPoint n ℓ) :
    strongIncl (GL (Fin n) ℂ) n ℓ (scaling n ℓ s) • scale 0 z = scale 0 z := by
  rw [scaling_smul]
  refine ConfigPoint.ext ?_ rfl ?_ <;> simp [scale]

theorem monomialWeight_scaling (T : Finset (Root n ℓ)) (s : ℂˣ) :
    (monomialWeight (GL (Fin n) ℂ) T (scaling n ℓ s) : ℂ) = (s : ℂ) ^ (-2 * (T.card : ℤ)) := by
  have e : ∀ a : Root n ℓ, rootWeight (GL (Fin n) ℂ) a (scaling n ℓ s) = (s ^ 2)⁻¹ := fun a => by
    simp [rootWeight, scaling]
  rw [monomialWeight, MonoidHom.finsetProd_apply, Finset.prod_congr rfl fun a _ => e a,
    Finset.prod_const, zpow_mul, zpow_natCast]
  simp

variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

/-- The vectors whose weights under the one-parameter subgroup are at least `e`. -/
def lowest (ρ : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n ℓ) W) (e : ℤ) : Submodule ℂ W where
  carrier := {w | ∃ p ∈ regularMaps polyRing W, ∀ s : ℂˣ,
    ρ (strongIncl _ n ℓ (scaling n ℓ s)) w = (s : ℂ) ^ e • p s}
  add_mem' := by
    rintro v w ⟨p, hp, ep⟩ ⟨q, hq, eq⟩
    exact ⟨p + q, add_mem hp hq, fun s => by simp [ep, eq]⟩
  zero_mem' := ⟨0, Submodule.zero_mem _, fun s => by simp⟩
  smul_mem' := by
    rintro c w ⟨p, hp, ep⟩
    exact ⟨c • p, Submodule.smul_mem _ c hp, fun s => by simp [ep, smul_comm c]⟩

variable {ρ : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n ℓ) W} {σ : W →ₗ[ℂ] W}
  {ρ' : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n ℓ) W'} {σ' : W' →ₗ[ℂ] W'}

theorem lowest_antitone : Antitone (lowest ρ) := by
  rintro e e' h w ⟨p, hp, ep⟩
  obtain ⟨k, rfl⟩ := Int.le.dest h
  refine ⟨fun t => t ^ k • p t, smul_mem_regularMaps (polyRing.pow_mem id_mem_polyRing k) hp,
    fun s => ?_⟩
  rw [ep, smul_smul, zpow_add₀ s.ne_zero, zpow_natCast]

variable {p : ℤ} {f : (configurationSpace n ℓ).Field W W'}
  (hf : (configurationSpace n ℓ).IsHomogeneous ρ σ ρ' σ' p f)
include hf

theorem field_scaling (T : Finset (Root n ℓ)) (z : ConfigPoint n ℓ) (w : W) (s : ℂˣ) :
    ρ' (strongIncl _ n ℓ (scaling n ℓ s)) (f T z w) = (s : ℂ) ^ (2 * (T.card - p)) •
      f T (scale ((s : ℂ) ^ 2) z) (ρ (strongIncl _ n ℓ (scaling n ℓ s)) w) := by
  have h := hf.equivariant (scaling n ℓ s) T z w
  rw [monomialWeight_scaling] at h
  rw [← scaling_smul]
  refine Eq.trans ?_ (congrArg _ h.symm)
  have e : ((scaling n ℓ s).2.2.2 : ℂ) ^ p = (s : ℂ) ^ (2 * p) := by
    simp [scaling, zpow_mul]
  rw [e, smul_smul, ← zpow_add₀ s.ne_zero, ← zpow_add₀ s.ne_zero]
  ring_nf
  simp

/-- A homogeneous field raises the weights. -/
theorem field_mem_lowest (T : Finset (Root n ℓ)) (z : ConfigPoint n ℓ) {e : ℤ} {w : W}
    (hw : w ∈ lowest ρ e) : f T z w ∈ lowest ρ' (e + 2 * (T.card - p)) := by
  obtain ⟨q, hq, eq⟩ := hw
  refine ⟨fun t => f T (scale (t ^ 2) z) (q t), apply_mem_polyMaps
    (fun v => scale_vec_mem_polyRing (hf.regular T v) z) hq, fun s => ?_⟩
  rw [field_scaling hf, eq, map_smul, smul_smul, ← zpow_add₀ s.ne_zero, add_comm]

/-- Up to higher weights a homogeneous field has its values where the matrices vanish. -/
theorem field_sub_mem_lowest (T : Finset (Root n ℓ)) (z : ConfigPoint n ℓ) {e : ℤ} {w : W}
    (hw : w ∈ lowest ρ e) :
    f T z w - f T (scale 0 z) w ∈ lowest ρ' (e + 2 * (T.card - p) + 1) := by
  obtain ⟨q, hq, eq⟩ := hw
  have h₁ := apply_mem_polyMaps (L := fun t => f T (scale (t ^ 2) z))
    (fun v => scale_vec_mem_polyRing (hf.regular T v) z) hq
  have h₂ := linearMap_comp_mem_regularMaps (f T (scale 0 z)) hq
  obtain ⟨r, hr, er⟩ := exists_eq_smul (sub_mem h₁ h₂)
  refine ⟨r, hr, fun s => ?_⟩
  have e₀ := er s
  simp only [Pi.sub_apply] at e₀
  rw [zero_pow two_ne_zero, sub_self, zero_add] at e₀
  rw [map_sub, field_scaling hf, field_scaling hf, eq, map_smul, map_smul,
    show scale ((s : ℂ) ^ 2) (scale 0 z) = scale 0 z from
      (scaling_smul s _).symm.trans (scale_zero_smul s z), ← smul_sub, ← smul_sub, e₀]
  simp only [smul_smul]
  rw [← mul_assoc, ← zpow_add₀ s.ne_zero, ← zpow_add_one₀ s.ne_zero, add_comm e]

end FurtherNotions.OblomkovRozansky
