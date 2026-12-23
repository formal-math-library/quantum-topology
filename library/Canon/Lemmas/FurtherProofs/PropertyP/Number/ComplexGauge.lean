/-
Complex gauge transformations of connections over Kähler manifolds of complex dimension two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Class
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Hessian
import Canon.Lemmas.FurtherProofs.PropertyP.Number.KaehlerCokernel
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.HomDeriv

/-!
# Complex gauge transformations

Let `s` be a complex structure which commutes with the deformation operator.  The complex
quaternions `p + r √-1` act on the values of forms, where `√-1` is left multiplication of the form
part by `s`.  The functions `p` and `r` with determinant one carry a connection `B` to the
connection `A` for which `p + r √-1` is holomorphic.  If the self-dual curvature of `B` is a
multiple of the Kähler form, then that of `A` is one too, and it is given by the Laplacians of `p`
and `r`.

## Main definitions

* `FurtherProofs.PropertyP.complexRight s p r`: multiplication by a complex quaternion.
* `FurtherProofs.PropertyP.IsComplexGauge e s A B p r`: complex gauge transformations from the
  connection `B` to the connection `A`.
* `FurtherProofs.PropertyP.complexShift e s p r B`: the difference of the two connections.

## Main results

* `FurtherProofs.PropertyP.IsComplexGauge.trans`: compositions.
* `FurtherProofs.PropertyP.isComplexGauge_add`: every connection has a transform.
* `FurtherProofs.PropertyP.isCarried_complexShift`: the difference is twisted with imaginary
  values.
* `FurtherProofs.PropertyP.IsComplexGauge.selfDualForm_eq`: the self-dual curvature.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Algebra

/-- A function as a pair of a function and a self-dual two-form. -/
def functionForm : ℍ[ℝ] →L[ℝ] FormSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (Fin.cons v 0)
      map_add' := fun a b => by
        ext i : 1
        refine Fin.cases rfl (fun i => ?_) i
        simp
      map_smul' := fun c a => by
        ext i : 1
        refine Fin.cases rfl (fun i => ?_) i
        simp }

@[simp]
theorem functionForm_apply_zero (v : ℍ[ℝ]) : functionForm v 0 = v := rfl

@[simp]
theorem functionForm_apply_succ (v : ℍ[ℝ]) (i : Fin 3) : functionForm v i.succ = 0 := rfl

theorem norm_functionForm (v : ℍ[ℝ]) : ‖functionForm v‖ = ‖v‖ := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_succ]
  simp [Real.sqrt_sq]

/-- Right multiplication of the coefficients of forms. -/
def valueRight (p : ℍ[ℝ]) : FormSpace →L[ℝ] FormSpace :=
  mapForm ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip p)

@[simp]
theorem valueRight_apply (p : ℍ[ℝ]) (a : FormSpace) (i : Fin 4) : valueRight p a i = a i * p := rfl

theorem valueRight_valueRight (p q : ℍ[ℝ]) (a : FormSpace) :
    valueRight q (valueRight p a) = valueRight (p * q) a := by
  ext i : 1
  simp [mul_assoc]

theorem valueRight_add (p q : ℍ[ℝ]) (a : FormSpace) :
    valueRight (p + q) a = valueRight p a + valueRight q a := by
  ext i : 1
  simp [mul_add]

theorem valueRight_sub (p q : ℍ[ℝ]) (a : FormSpace) :
    valueRight (p - q) a = valueRight p a - valueRight q a := by
  ext i : 1
  simp [mul_sub]

theorem valueRight_formLeft (p s : ℍ[ℝ]) (a : FormSpace) :
    valueRight p (formLeft s a) = formLeft s (valueRight p a) :=
  mapForm_formLeft _ s a

theorem valueRight_functionForm (p v : ℍ[ℝ]) :
    valueRight p (functionForm v) = functionForm (v * p) := by
  ext i : 1
  exact Fin.cases rfl (fun i => zero_mul p) i

/-- Right multiplication of twisted forms by twisted functions. -/
theorem valueRight_twistForm {G : Type*} {q : G → ℍ[ℝ]} {g : G} (hq : q g ≠ 0) (v : ℍ[ℝ])
    (a : FormSpace) :
    valueRight (q g * v * (q g)⁻¹) (twistForm q g a) = twistForm q g (valueRight v a) := by
  ext i : 1
  simp only [valueRight_apply, twistForm_apply, mul_assoc, inv_mul_cancel_left₀ hq]

/-- Right multiplication of the coefficients of forms by the complex quaternion `p + r √-1`, where
the complex structure is left multiplication of the form part by `s`. -/
def complexRight (s p r : ℍ[ℝ]) : FormSpace →L[ℝ] FormSpace :=
  valueRight p + (formLeft s).comp (valueRight r)

theorem complexRight_apply (s p r : ℍ[ℝ]) (a : FormSpace) :
    complexRight s p r a = valueRight p a + formLeft s (valueRight r a) := rfl

/-- The complex quaternions of determinant one. -/
theorem norm_sq_eq_and_inner_eq_iff {p r : ℍ[ℝ]} : ‖p‖ ^ 2 = 1 + ‖r‖ ^ 2 ∧ ⟪p, r⟫ = 0 ↔
    p * star p - r * star r = 1 ∧ p * star r + r * star p = 0 := by
  have h1 : p * star p - r * star r = ((‖p‖ ^ 2 - ‖r‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    rw [Quaternion.self_mul_star, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_eq_norm_mul_self, ← sq, ← sq, Quaternion.coe_sub]
  have h2 : p * star r + r * star p = ((2 * ⟪p, r⟫ : ℝ) : ℍ[ℝ]) := by
    have h3 := Quaternion.self_add_star (p * star r)
    rw [star_mul, star_star, ← Quaternion.inner_def] at h3
    push_cast
    exact h3
  rw [h1, h2, ← Quaternion.coe_one, ← Quaternion.coe_zero, Quaternion.coe_inj, Quaternion.coe_inj,
    sub_eq_iff_eq_add, mul_eq_zero_iff_left two_ne_zero]

/-- Products of complex quaternions of determinant one. -/
theorem norm_sq_eq_and_inner_eq_mul {p r p' r' : ℍ[ℝ]} (h : ‖p‖ ^ 2 = 1 + ‖r‖ ^ 2 ∧ ⟪p, r⟫ = 0)
    (h' : ‖p'‖ ^ 2 = 1 + ‖r'‖ ^ 2 ∧ ⟪p', r'⟫ = 0) :
    ‖p * p' - r * r'‖ ^ 2 = 1 + ‖p * r' + r * p'‖ ^ 2 ∧ ⟪p * p' - r * r', p * r' + r * p'⟫ = 0 := by
  rw [norm_sq_eq_and_inner_eq_iff] at h h' ⊢
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  simp only [star_sub, star_add, star_mul]
  constructor
  · refine Eq.trans (b := p * (p' * star p' - r' * star r') * star p -
      p * (p' * star r' + r' * star p') * star r - r * (p' * star r' + r' * star p') * star p -
        r * (p' * star p' - r' * star r') * star r) (by noncomm_ring) ?_
    rw [h3, h4]
    simpa using h1
  · refine Eq.trans (b := p * (p' * star r' + r' * star p') * star p +
      p * (p' * star p' - r' * star r') * star r + r * (p' * star p' - r' * star r') * star p -
        r * (p' * star r' + r' * star p') * star r) (by noncomm_ring) ?_
    rw [h3, h4]
    simpa using h2

variable {s : ℍ[ℝ]} (hs : s * s = -1)
include hs

theorem norm_eq_one_of_mul_self : ‖s‖ = 1 := by
  have h := congrArg norm hs
  rw [norm_mul, norm_neg, norm_one] at h
  exact (mul_self_eq_one_iff.1 h).resolve_right fun h1 => by linarith [norm_nonneg s]

/-- Right multiplications compose. -/
theorem complexRight_complexRight (p r p' r' : ℍ[ℝ]) (a : FormSpace) :
    complexRight s p' r' (complexRight s p r a) =
      complexRight s (p * p' - r * r') (p * r' + r * p') a := by
  simp only [complexRight_apply, map_add, valueRight_formLeft, valueRight_valueRight,
    formLeft_formLeft, hs, formLeft_neg_one, valueRight_add, valueRight_sub]
  abel

/-- Right multiplications are bounded. -/
theorem norm_complexRight_le (p r : ℍ[ℝ]) (a : FormSpace) :
    ‖complexRight s p r a‖ ≤ (‖p‖ + ‖r‖) * ‖a‖ := by
  have h1 : ∀ q, ‖valueRight q a‖ = ‖q‖ * ‖a‖ := fun q => by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [valueRight_apply, norm_mul, mul_pow, mul_comm]
  rw [complexRight_apply, add_mul]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_formLeft, h1, h1, norm_eq_one_of_mul_self hs, one_mul]

variable {p r : ℍ[ℝ]} (h1 : ‖p‖ ^ 2 = 1 + ‖r‖ ^ 2) (h2 : ⟪p, r⟫ = 0)
include h1 h2

/-- The inverse of a complex quaternion of determinant one, on the left. -/
theorem complexRight_star_complexRight (a : FormSpace) :
    complexRight s (star p) (star r) (complexRight s p r a) = a := by
  rw [complexRight_complexRight hs]
  obtain ⟨h3, h4⟩ := norm_sq_eq_and_inner_eq_iff.1 ⟨h1, h2⟩
  have h5 : valueRight 0 a = 0 := by
    ext i : 1
    simp
  have h6 : valueRight 1 a = a := by
    ext i : 1
    simp
  rw [h3, h4, complexRight_apply, h5, h6, map_zero, add_zero]

/-- The inverse of a complex quaternion of determinant one, on the right. -/
theorem complexRight_complexRight_star (a : FormSpace) :
    complexRight s p r (complexRight s (star p) (star r) a) = a := by
  have h := complexRight_star_complexRight hs (p := star p) (r := star r)
    (by rwa [Quaternion.norm_star, Quaternion.norm_star]) (by
      rwa [real_inner_comm, Quaternion.inner_def, star_star, re_mul_comm,
        ← Quaternion.inner_def]) a
  rwa [star_star, star_star] at h

/-- **Self-dual forms along the Kähler form** are determined by their product with a complex
quaternion of determinant one. -/
theorem eq_formLeft_of_complexRight_eq {a b : ℍ[ℝ]} {v : FormSpace} (h0 : v 0 = 0)
    (h : complexRight s p r v = functionForm a + formLeft s (functionForm b)) :
    v = formLeft s (functionForm (a * star r + b * star p)) ∧ a * star p = b * star r := by
  have h3 := congrArg (complexRight s (star p) (star r)) h
  rw [complexRight_star_complexRight hs h1 h2] at h3
  have h4 : v = functionForm (a * star p - b * star r) +
      formLeft s (functionForm (a * star r + b * star p)) := by
    rw [h3]
    simp only [complexRight_apply, map_add, map_sub, valueRight_formLeft, valueRight_functionForm,
      formLeft_formLeft, hs, formLeft_neg_one]
    abel
  have h5 : ∀ c, formLeft s (functionForm c) 0 = 0 := fun c => by
    have h6 := re_eq_zero_of_mul_self hs
    have h7 : ∀ i : Fin 3, functionForm c i.succ = 0 := fun i => rfl
    have h8 : functionForm c 1 = 0 := h7 0
    have h9 : functionForm c 2 = 0 := h7 1
    have h10 : functionForm c 3 = 0 := h7 2
    simp [formLeft, h6, h8, h9, h10]
  have h6 : a * star p - b * star r = 0 := by
    have h7 := congrArg (fun w : FormSpace => w 0) h4
    simp only [PiLp.add_apply, h5, functionForm_apply_zero, add_zero, h0] at h7
    exact h7.symm
  rw [h6, map_zero, zero_add] at h4
  exact ⟨h4, sub_eq_zero.1 h6⟩

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {A B : Fin 4 → M → ℍ[ℝ]} {s p r : M → ℍ[ℝ]} {x : M}

section Gauge

/-- The covariant derivative of a composition. -/
theorem homDeriv_fun_mul {f g : M → ℍ[ℝ]} (A B C : Fin 4 → M → ℍ[ℝ])
    (hf : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f x) (hg : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) g x)
    (i : Fin 4) : homDeriv e A C (fun y => f y * g y) i x =
      homDeriv e A B f i x * g x + f x * homDeriv e B C g i x := by
  rw [homDeriv, frameDeriv_fun_mul e i hf hg, homDeriv, homDeriv]
  noncomm_ring

/-- The functions `p` and `r` are the two parts of a complex gauge transformation of determinant one
from the connection `B` to the connection `A`, for the complex structure `s`. -/
structure IsComplexGauge (e : Fin 4 → (x : M) → TangentSpace I x) (s : M → ℍ[ℝ])
    (A B : Fin 4 → M → ℍ[ℝ]) (p r : M → ℍ[ℝ]) : Prop where
  contMDiff_left : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ p
  contMDiff_right : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ r
  norm_sq_eq (x : M) : ‖p x‖ ^ 2 = 1 + ‖r x‖ ^ 2
  inner_eq_zero (x : M) : ⟪p x, r x⟫ = 0
  homDeriv_eq (x : M) :
    toForm (homDeriv e A B p) x + formLeft (s x) (toForm (homDeriv e A B r) x) = 0

theorem IsComplexGauge.norm_right_le (h : IsComplexGauge e s A B p r) (x : M) : ‖r x‖ ≤ ‖p x‖ :=
  abs_le_of_sq_le_sq' (by linarith [h.norm_sq_eq x]) (norm_nonneg _) |>.2

/-- **Complex gauge transformations compose.** -/
theorem IsComplexGauge.trans {C : Fin 4 → M → ℍ[ℝ]} {p' r' : M → ℍ[ℝ]}
    (h : IsComplexGauge e s A B p r) (h' : IsComplexGauge e s B C p' r')
    (hs2 : ∀ x, s x * s x = -1) :
    IsComplexGauge e s A C (fun x => p x * p' x - r x * r' x) fun x => p x * r' x + r x * p' x := by
  have hmul : ∀ {f g : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f → ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g →
      ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => f x * g x := fun hf hg =>
    contDiff_mul.comp_contMDiff (hf.prodMk_space hg)
  have hd : ∀ {f g : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f → ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g → ∀ x,
      toForm (homDeriv e A C fun y => f y * g y) x =
        valueRight (g x) (toForm (homDeriv e A B f) x) +
          mapForm (ContinuousLinearMap.mul ℝ ℍ[ℝ] (f x)) (toForm (homDeriv e B C g) x) :=
    fun hf hg x => by
      ext i : 1
      exact homDeriv_fun_mul A B C (hf.mdifferentiableAt (by simp))
        (hg.mdifferentiableAt (by simp)) i
  have hadd : ∀ {f g : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f → ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g → ∀ x,
      toForm (homDeriv e A C (f + g)) x =
        toForm (homDeriv e A C f) x + toForm (homDeriv e A C g) x := fun {f g} hf hg x => by
    ext i : 1
    have h1 : frameDeriv e i (f + g) x = frameDeriv e i f x + frameDeriv e i g x :=
      frameDeriv_fun_add e i (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
    simp only [toForm_apply, PiLp.add_apply, homDeriv_apply, h1, Pi.add_apply, mul_add, add_mul]
    abel
  have hp := h.contMDiff_left
  have hr := h.contMDiff_right
  have hp' := h'.contMDiff_left
  have hr' := h'.contMDiff_right
  have hdet := fun x => norm_sq_eq_and_inner_eq_mul ⟨h.norm_sq_eq x, h.inner_eq_zero x⟩
    ⟨h'.norm_sq_eq x, h'.inner_eq_zero x⟩
  refine ⟨(hmul hp hp').sub (hmul hr hr'), (hmul hp hr').add (hmul hr hp'), fun x => (hdet x).1,
    fun x => (hdet x).2, fun x => ?_⟩
  have h1 : toForm (homDeriv e A C fun x => p x * p' x) x =
      toForm (homDeriv e A C fun x => p x * p' x - r x * r' x) x +
        toForm (homDeriv e A C fun x => r x * r' x) x := by
    rw [← hadd ((hmul hp hp').sub (hmul hr hr')) (hmul hr hr')]
    exact congrArg (fun f => toForm (homDeriv e A C f) x)
      (funext fun y => (sub_add_cancel _ _).symm)
  have h2 : toForm (homDeriv e A C fun x => p x * r' x + r x * p' x) x =
      toForm (homDeriv e A C fun x => p x * r' x) x +
        toForm (homDeriv e A C fun x => r x * p' x) x := hadd (hmul hp hr') (hmul hr hp') x
  rw [← sub_eq_iff_eq_add.2 h1, h2, hd hp hp', hd hr hr', hd hp hr', hd hr hp',
    eq_neg_of_add_eq_zero_left (h.homDeriv_eq x), eq_neg_of_add_eq_zero_left (h'.homDeriv_eq x)]
  simp only [map_add, map_neg, valueRight_formLeft, mapForm_formLeft, formLeft_formLeft, hs2,
    formLeft_neg_one]
  abel

/-- The form which the complex gauge transformation with the parts `p` and `r` adds to the
connection `B`. -/
def complexShift (e : Fin 4 → (x : M) → TangentSpace I x) (s p r : M → ℍ[ℝ])
    (B : Fin 4 → M → ℍ[ℝ]) (x : M) : FormSpace :=
  -complexRight (s x) (star (p x)) (star (r x))
    (covForm e B p x + formLeft (s x) (covForm e B r x))

/-- The covariant derivative from `B` to `B + w`. -/
theorem toForm_homDeriv_add (w : M → FormSpace) (f : M → ℍ[ℝ]) (x : M) :
    toForm (homDeriv e (B + components w) B f) x = covForm e B f x + valueRight (f x) (w x) := by
  ext i : 1
  simp only [toForm_apply, homDeriv_apply, Pi.add_apply, PiLp.add_apply, covForm_apply,
    valueRight_apply, components, Ring.lie_def, add_mul]
  abel

/-- **Complex gauge transformations exist** for all functions of determinant one. -/
theorem isComplexGauge_add (hs2 : ∀ x, s x * s x = -1) (hp : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ p)
    (hr : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ r) (h1 : ∀ x, ‖p x‖ ^ 2 = 1 + ‖r x‖ ^ 2)
    (h2 : ∀ x, ⟪p x, r x⟫ = 0) :
    IsComplexGauge e s (B + components (complexShift e s p r B)) B p r where
  contMDiff_left := hp
  contMDiff_right := hr
  norm_sq_eq := h1
  inner_eq_zero := h2
  homDeriv_eq x := by
    have h3 := complexRight_complexRight_star (hs2 x) (h1 x) (h2 x)
      (covForm e B p x + formLeft (s x) (covForm e B r x))
    rw [toForm_homDeriv_add, toForm_homDeriv_add, map_add, add_add_add_comm,
      ← complexRight_apply, complexShift, map_neg, h3, add_neg_cancel]

/-- The form of a complex gauge transformation is twisted with imaginary values. -/
theorem isCarried_complexShift {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
    (ht : IsTwist e q) (hsG : ∀ (g : G) x, s (g • x) = s x)
    (hB : IsConnection I q B) (hp : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ p) (hr : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ r)
    (hpt : IsTwisted q p) (hrt : IsTwisted q r) (h1 : ∀ x, ‖p x‖ ^ 2 = 1 + ‖r x‖ ^ 2)
    (h2 : ∀ x, ⟪p x, r x⟫ = 0) (hs2 : ∀ x, s x * s x = -1) :
    IsCarried (twistForm q) imaginaryForms (complexShift e s p r B) := by
  have h3 : complexShift e s p r B = fun x =>
      -(valueRight (star (p x)) (covForm e B p x) - valueRight (star (r x)) (covForm e B r x)) -
        formLeft (s x) (valueRight (star (p x)) (covForm e B r x) +
          valueRight (star (r x)) (covForm e B p x)) := funext fun x => by
    simp only [complexShift, complexRight_apply, map_add, valueRight_formLeft, formLeft_formLeft,
      hs2, formLeft_neg_one]
    abel
  have hB0 := fun i => (hB i).2.1
  have hpd := fun x => hp.mdifferentiableAt (x := x) (by simp)
  have hrd := fun x => hr.mdifferentiableAt (x := x) (by simp)
  have hinv : ∀ g, star (q g) = (q g)⁻¹ := fun g => (inv_eq_of_mul_eq_one_left (by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ht.norm_eq_one g]
    simp)).symm
  have hcov : ∀ {f : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f → IsTwisted q f → ∀ g x,
      covForm e B f (g • x) = twistForm q g (covForm e B f x) := fun hf hft g x => by
    ext i : 1
    exact ((hft.frameDeriv ht (hf.mdifferentiable (by simp)) i).add
      ((hB i).2.2.lie ht.ne_zero hft)) g x
  have hstar : ∀ {f : M → ℍ[ℝ]}, IsTwisted q f → ∀ g x, star (f (g • x)) =
      q g * star (f x) * (q g)⁻¹ := fun hft g x => by
    rw [hft, star_mul, star_mul, ← hinv, star_star, mul_assoc]
  rw [h3]
  refine ⟨fun x => sub_mem (neg_mem fun i => ?_) (formLeft_mem_imaginaryForms _ fun i => ?_),
    fun g x => ?_⟩
  · have h4 := frameDeriv_fun_inner (e := e) (hB0 i x) (hpd x) (hpd x)
    have h5 := frameDeriv_fun_inner (e := e) (hB0 i x) (hrd x) (hrd x)
    have h6 : (fun y => ⟪p y, p y⟫) = fun y => 1 + ⟪r y, r y⟫ := funext fun y => by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h1]
    have h7 : MDifferentiableAt I 𝓘(ℝ) (fun y => ⟪r y, r y⟫) x :=
      (contMDiff_bilin (innerSL ℝ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ) hr hr).mdifferentiableAt (by simp)
    rw [h6, frameDeriv_fun_add e i mdifferentiableAt_const h7, frameDeriv_fun_const, h5,
      real_inner_comm (covDeriv e B r i x), real_inner_comm (covDeriv e B p i x)] at h4
    rw [PiLp.sub_apply, valueRight_apply, valueRight_apply, Quaternion.re_sub,
      ← Quaternion.inner_def, ← Quaternion.inner_def, covForm_apply, covForm_apply]
    simp only [covDeriv] at h4
    linarith
  · have h4 := frameDeriv_fun_inner (e := e) (hB0 i x) (hpd x) (hrd x)
    simp only [h2, frameDeriv_fun_const] at h4
    rw [PiLp.add_apply, valueRight_apply, valueRight_apply, Quaternion.re_add,
      ← Quaternion.inner_def, ← Quaternion.inner_def, covForm_apply, covForm_apply, real_inner_comm,
      add_comm]
    exact h4.symm
  · simp only [hcov hp hpt, hcov hr hrt, hstar hpt, hstar hrt, valueRight_twistForm (ht.ne_zero g),
      hsG, map_sub, map_add, map_neg]
    simp only [twistForm, mapForm_formLeft]

/-- Products of smooth forms and functions. -/
theorem contMDiff_complexRight (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hp : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ p)
    (hr : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ r) {w : M → FormSpace} (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) :
    ContMDiff I 𝓘(ℝ, FormSpace) ∞ fun x => complexRight (s x) (p x) (r x) (w x) := by
  have h1 : ∀ {g : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g →
      ContMDiff I 𝓘(ℝ, FormSpace) ∞ fun x => valueRight (g x) (w x) := fun hg =>
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.contMDiff.comp
      (contMDiff_pi_space.2 fun i => contDiff_mul.comp_contMDiff
        (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).contDiff.comp_contMDiff hw).prodMk_space
          hg))
  exact (h1 hp).add ((isBoundedLinearMap_formLeft.contDiff.comp_contMDiff hs).clm_apply (h1 hr))

end Gauge

variable [IsManifold I ∞ M]

/-- The Laplacian of a function with values in the homomorphisms from the bundle with the connection
`B` to the one with the connection `A`. -/
def homLaplacian (he : IsLocalFrameOn I E ∞ e univ) (A B : Fin 4 → M → ℍ[ℝ]) (f : M → ℍ[ℝ])
    (x : M) : ℍ[ℝ] :=
  ∑ i, (homDeriv e A B (homDeriv e A B f i) i x + frameDivergence he i x • homDeriv e A B f i x)

/-- The deformation operator on forms with values in these homomorphisms. -/
def homDeformationAt (he : IsLocalFrameOn I E ∞ e univ) (A B : Fin 4 → M → ℍ[ℝ])
    (w : M → FormSpace) (x : M) : FormSpace :=
  deformationAt he 0 w x + ∑ k, deformationSymbol k
    (mapForm (ContinuousLinearMap.mul ℝ ℍ[ℝ] (A k x)) (w x) - valueRight (B k x) (w x))

variable {he : IsLocalFrameOn I E ∞ e univ}

/-- The operator is complex linear over Kähler manifolds. -/
theorem homDeformationAt_formLeft (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    (h0 : leftCommutator he s x = 0) {w : M → FormSpace}
    (hw : MDifferentiableAt I 𝓘(ℝ, FormSpace) w x) :
    homDeformationAt he A B (fun y => formLeft (s y) (w y)) x =
      formLeft (s x) (homDeformationAt he A B w x) := by
  simp only [homDeformationAt, deformationAt_formLeft hs h0 hw, mapForm_formLeft,
    valueRight_formLeft, map_add, map_sum, map_sub, deformationSymbol_formLeft]

variable (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i))
  {f : M → ℍ[ℝ]} (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f)
include hB

/-- The form of a complex gauge transformation is smooth. -/
theorem contMDiff_complexShift (he : IsLocalFrameOn I E ∞ e univ) (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    (hp : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ p) (hr : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ r) :
    ContMDiff I 𝓘(ℝ, FormSpace) ∞ (complexShift e s p r B) := by
  have h1 : ∀ {g : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g →
      ContMDiff I 𝓘(ℝ, FormSpace) ∞ (covForm e B g) := fun hg =>
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.contMDiff.comp
      (contMDiff_pi_space.2 fun i => contMDiff_covDeriv he hB hg i)
  have h2 : ∀ {g : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g →
      ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => star (g x) := fun hg =>
    conjugation.contDiff.comp_contMDiff hg
  have h3 : ContMDiff I 𝓘(ℝ, FormSpace) ∞ fun x => covForm e B p x +
      formLeft (s x) (covForm e B r x) :=
    (h1 hp).add ((isBoundedLinearMap_formLeft.contDiff.comp_contMDiff hs).clm_apply (h1 hr))
  exact ContMDiff.neg (contMDiff_complexRight hs (h2 hp) (h2 hr) h3)

include hf in
/-- The Laplacian of functions from the bundle with the connection `B` to that with `B + w`. -/
theorem homLaplacian_add {w : M → FormSpace} (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (x : M) :
    homLaplacian he (B + components w) B f x =
      covLaplacian he B f x + covDivergence he B (components w) x * f x +
        ∑ i, (2 * (w x i * covDeriv e B f i x) + w x i * w x i * f x) := by
  have hw' : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (components w i) := fun i =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).contDiff.comp_contMDiff hw
  have h1 : ∀ (g : M → ℍ[ℝ]) i y, homDeriv e (B + components w) B g i y =
      covDeriv e B g i y + w y i * g y := fun g i y =>
    congrArg (fun a : FormSpace => a i) (toForm_homDeriv_add w g y)
  have hd := fun i => contMDiff_covDeriv he hB hf i
  rw [covLaplacian_apply, covDivergence, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : homDeriv e (B + components w) B f i = fun y => covDeriv e B f i y +
      components w i y * f y := funext fun y => h1 f i y
  have h3 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => components w i y * f y) x :=
    (contDiff_mul.comp_contMDiff ((hw' i).prodMk_space hf) x).mdifferentiableAt (by simp)
  have h5 : covDeriv e B (fun y => components w i y * f y) i x =
      covDeriv e B (components w i) i x * f x + components w i x * covDeriv e B f i x := by
    simp only [covDeriv_eq_homDeriv]
    exact homDeriv_fun_mul B B B ((hw' i).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp)) i
  rw [h1, h2, covDeriv_fun_add B ((hd i).mdifferentiableAt (by simp)) h3,
    h5]
  have h4 : covDeriv e B (components w i) i x =
      frameDeriv e i (components w i) x + ⁅B i x, components w i x⁆ := rfl
  rw [h4]
  simp only [components, smul_add, add_mul, mul_add, smul_mul_assoc, two_mul, mul_assoc]
  abel

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M]
include hA

include hf in
/-- **The operator on covariant derivatives** of functions. -/
theorem homDeformationAt_homDeriv (x : M) : homDeformationAt he A B (toForm (homDeriv e A B f)) x =
    functionForm (homLaplacian he A B f x) +
      (valueRight (f x) (selfDualForm (selfDualCurvature he A) x) -
        mapForm (ContinuousLinearMap.mul ℝ ℍ[ℝ] (f x))
          (selfDualForm (selfDualCurvature he B) x)) := by
  have hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ (toForm (homDeriv e A B f)) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.contMDiff.comp
      (contMDiff_pi_space.2 fun i => contMDiff_homDeriv he hA hB hf i)
  have h1 : ∀ j l, covExtDeriv he 0 (homDeriv e A B f) j l x +
      (A j x * homDeriv e A B f l x - homDeriv e A B f l x * B j x) -
      (A l x * homDeriv e A B f j x - homDeriv e A B f j x * B l x) =
        curvature he A j l x * f x - f x * curvature he B j l x := fun j l => by
    rw [← homDeriv_comm he hA hB hf j l x, homDeriv_apply e A B (homDeriv e A B f j),
      homDeriv_apply e A B (homDeriv e A B f l), covExtDeriv, extDeriv]
    simp only [Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero, sub_zero, add_zero]
    abel
  have h2 : components (toForm (homDeriv e A B f)) = homDeriv e A B f := rfl
  rw [homDeformationAt, deformationAt_eq (hw.mdifferentiableAt (by simp)), h2]
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [PiLp.add_apply, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply,
      deformationSymbol_apply_zero, mapForm_apply, valueRight_apply, toForm_apply,
      functionForm_apply_zero, deformation, Fin.cons_zero, covDivergence, homLaplacian,
      selfDualForm, zero_mul, map_zero, sub_zero, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [homDeriv_apply e A B (homDeriv e A B f i)]
    simp only [Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero, sub_zero, add_zero,
      ContinuousLinearMap.mul_apply']
    abel
  · simp only [PiLp.add_apply, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply,
      deformationSymbol_apply_succ, mapForm_apply, valueRight_apply, toForm_apply,
      functionForm_apply_succ, deformation, Fin.cons_succ, selfDualForm, selfDualCurvature,
      selfDual, ContinuousLinearMap.mul_apply', Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_add]
    have h3 := h1 0 i.succ
    have h4 := h1 (i + 1).succ (i + 2).succ
    rw [add_mul, mul_add, add_sub_add_comm, ← h3, ← h4]
    abel

/-- **The self-dual curvature under complex gauge transformations**, if that of the first connection
is a multiple of the Kähler form. -/
theorem IsComplexGauge.selfDualForm_eq (h : IsComplexGauge e s A B p r)
    (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hs2 : ∀ x, s x * s x = -1)
    (h0 : leftCommutator he s x = 0) {φ : ℍ[ℝ]}
    (hφ : selfDualForm (selfDualCurvature he B) x = formLeft (s x) (functionForm φ)) :
    selfDualForm (selfDualCurvature he A) x = formLeft (s x) (functionForm
      ((p x * φ - homLaplacian he A B r x) * star (p x) -
        (homLaplacian he A B p x + r x * φ) * star (r x))) ∧
      (p x * φ - homLaplacian he A B r x) * star (r x) +
        (homLaplacian he A B p x + r x * φ) * star (p x) = 0 := by
  have hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ (toForm (homDeriv e A B p)) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.contMDiff.comp
      (contMDiff_pi_space.2 fun i => contMDiff_homDeriv he hA hB h.contMDiff_left i)
  have h1 : toForm (homDeriv e A B r) = fun y => formLeft (s y) (toForm (homDeriv e A B p) y) :=
    funext fun y => by
      have h2 := congrArg (formLeft (s y)) (h.homDeriv_eq y)
      rw [map_add, formLeft_formLeft, hs2, formLeft_neg_one, map_zero] at h2
      exact (sub_eq_zero.1 ((sub_eq_add_neg _ _).trans h2)).symm
  have h2 := homDeformationAt_homDeriv (he := he) hA hB h.contMDiff_right x
  rw [h1, homDeformationAt_formLeft hs h0 (hw.mdifferentiableAt (by simp)),
    homDeformationAt_homDeriv hA hB h.contMDiff_left x, hφ] at h2
  have h3 := congrArg (formLeft (s x)) h2
  have h4 : ∀ v w : ℍ[ℝ], mapForm (ContinuousLinearMap.mul ℝ ℍ[ℝ] v) (functionForm w) =
      functionForm (v * w) := fun v w => by
    ext i : 1
    exact Fin.cases rfl (fun i => mul_zero v) i
  simp only [map_add, map_sub, map_neg, formLeft_formLeft, hs2, formLeft_neg_one, mapForm_formLeft,
    h4] at h3
  have h5 := eq_formLeft_of_complexRight_eq (hs2 x) (h.norm_sq_eq x) (h.inner_eq_zero x)
    (a := -(homLaplacian he A B p x + r x * φ)) (b := p x * φ - homLaplacian he A B r x)
    (v := selfDualForm (selfDualCurvature he A) x) rfl (by
      rw [complexRight_apply, map_neg, map_add, map_sub, map_sub, ← sub_eq_zero]
      rw [← sub_eq_zero, ← neg_eq_zero] at h3
      rw [← h3]
      abel)
  refine ⟨h5.1.trans ?_, ?_⟩
  · rw [neg_mul, neg_add_eq_sub]
  · rw [← h5.2, neg_mul, neg_add_cancel]

end FurtherProofs.PropertyP
