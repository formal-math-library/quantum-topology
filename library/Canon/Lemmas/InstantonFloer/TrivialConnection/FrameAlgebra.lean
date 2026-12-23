/-
The spectral gap of the signature operator of the 3-sphere, from the commutators of a frame.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# The spectral gap of the Hessian on the 3-sphere

The left-invariant frame of the 3-sphere acts on functions by three antisymmetric operators with the
commutators `[e₀, e₁] = 2 e₂`, `[e₁, e₂] = 2 e₀`, `[e₂, e₀] = 2 e₁`.  From these relations alone it
follows that the symbol `K₀` of the Hessian of the Chern-Simons functional, on pairs of a function
and a 1-form, satisfies `|(τ + K₀ - 3/2) u| ≥ 3/2 |u|` for every antisymmetric operator `τ` that
commutes with the frame.  So `τ + K₀ + Z` is bounded below for the diagonal matrices `Z` whose
entries lie strictly between `-3` and `0`.

## Main definitions

* `SingularInstanton.TrivialConnection.IsFrameAction`: operators with these commutators.
* `SingularInstanton.TrivialConnection.frameSymbol`: the operator `K₀ + Z`.

## Main results

* `SingularInstanton.TrivialConnection.IsFrameAction.le_inner`: the estimate.
-/

open scoped RealInnerProductSpace

namespace SingularInstanton.TrivialConnection

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A lower bound for the norm of a sum, from the inequality of the arithmetic and geometric means.
-/
theorem norm_add_sq_ge {θ : ℝ} (hθ : 0 < θ) (x y : E) :
    (1 - θ) * ‖x‖ ^ 2 + (1 - θ⁻¹) * ‖y‖ ^ 2 ≤ ‖x + y‖ ^ 2 := by
  have h : 0 ≤ θ⁻¹ * ‖θ • x + y‖ ^ 2 := by positivity
  rw [norm_add_sq_real, norm_smul, inner_smul_left, mul_pow, Real.norm_eq_abs, sq_abs] at h
  rw [norm_add_sq_real]
  have e : θ⁻¹ * (θ ^ 2 * ‖x‖ ^ 2 + 2 * (θ * ⟪x, y⟫) + ‖y‖ ^ 2) =
      θ * ‖x‖ ^ 2 + 2 * ⟪x, y⟫ + θ⁻¹ * ‖y‖ ^ 2 := by
    field_simp
  have h' : 0 ≤ θ * ‖x‖ ^ 2 + 2 * ⟪x, y⟫ + θ⁻¹ * ‖y‖ ^ 2 := e ▸ h
  linarith

section Gap

variable {e : Fin 3 → E → E} {τ : E → E} (he : ∀ a f g, ⟪e a f, g⟫ = -⟪f, e a g⟫)
  (hc : ∀ a f g, ⟪e a f, e (a + 1) g⟫ - ⟪e (a + 1) f, e a g⟫ = -(2 * ⟪f, e (a + 2) g⟫))
  (h1 : ∀ f g, ⟪τ f, g⟫ = -⟪f, τ g⟫) (h2 : ∀ a f g, ⟪τ f, e a g⟫ = ⟪e a f, τ g⟫)
include he hc h1 h2

/-- Minus three halves has the distance three halves from the spectrum. -/
theorem norm_sq_le_of_frame (g : E) (b : Fin 3 → E) :
    9 / 4 * (‖g‖ ^ 2 + ∑ a, ‖b a‖ ^ 2) ≤
      ‖τ g + ∑ a, e a (b a) - (3 / 2 : ℝ) • g‖ ^ 2 +
        ∑ a, ‖τ (b a) + (e (a + 1) (b (a + 2)) - e (a + 2) (b (a + 1)) - e a g) -
          (3 / 2 : ℝ) • b a‖ ^ 2 := by
  have ex : ∀ t k u : E, ‖t + k - (3 / 2 : ℝ) • u‖ ^ 2 =
      ‖t‖ ^ 2 + ‖k‖ ^ 2 + 9 / 4 * ‖u‖ ^ 2 + 2 * ⟪t, k⟫ - 3 * ⟪t, u⟫ - 3 * ⟪k, u⟫ := fun t k u => by
    rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left, inner_smul_right, inner_smul_right,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have s1 : ∀ x y z : E, ‖x + y + z‖ ^ 2 =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 + 2 * ⟪x, y⟫ + 2 * ⟪x, z⟫ + 2 * ⟪y, z⟫ := fun x y z => by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]
    ring
  have s2 : ∀ x y z : E, ‖x - y - z‖ ^ 2 =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 - 2 * ⟪x, y⟫ - 2 * ⟪x, z⟫ + 2 * ⟪y, z⟫ := fun x y z => by
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_left]
    ring
  have b1 : ∀ x y z : E, ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := fun x y z => by
    have h := norm_add₃_le (a := x) (b := y) (c := z)
    nlinarith [norm_nonneg (x + y + z), norm_nonneg x, norm_nonneg y, norm_nonneg z,
      sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ - ‖z‖), sq_nonneg (‖y‖ - ‖z‖)]
  have b2 : ∀ x y z : E, ‖x - y - z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := fun x y z => by
    have h := b1 x (-y) (-z)
    rwa [norm_neg, norm_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
  have t0 : ∀ f, ⟪τ f, f⟫ = 0 := fun f => by
    linarith [h1 f f, real_inner_comm f (τ f)]
  have f1 : (1 : Fin 3) + 1 = 2 := rfl
  have f2 : (1 : Fin 3) + 2 = 0 := rfl
  have f3 : (2 : Fin 3) + 1 = 0 := rfl
  have f4 : (2 : Fin 3) + 2 = 1 := rfl
  have c0 := fun f g => hc 0 f g
  have c1 := fun f g => hc 1 f g
  have c2 := fun f g => hc 2 f g
  simp only [zero_add, f1, f2, f3, f4] at c0 c1 c2
  have k0 := b1 (e 0 (b 0)) (e 1 (b 1)) (e 2 (b 2))
  have k1 := b2 (e 1 (b 2)) (e 2 (b 1)) (e 0 g)
  have k2 := b2 (e 2 (b 0)) (e 0 (b 2)) (e 1 g)
  have k3 := b2 (e 0 (b 1)) (e 1 (b 0)) (e 2 g)
  rw [s1] at k0
  rw [s2] at k1 k2 k3
  have h3 : ∀ a f g, ⟪τ f, e a g⟫ = ⟪τ g, e a f⟫ := fun a f g =>
    (h2 a f g).trans (real_inner_comm _ _)
  have h4 : ∀ a f g, ⟪e a f, g⟫ = -⟪e a g, f⟫ := fun a f g => by
    rw [he, real_inner_comm]
  have h5 : ∀ a f g, ⟪f, e a g⟫ = ⟪e a g, f⟫ := fun a f g => real_inner_comm _ _
  simp only [ex, t0, Fin.sum_univ_three, s1, s2, zero_add, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, f1, f2, f3, f4]
  have p0 := sq_nonneg ‖τ g‖
  have p1 := sq_nonneg ‖τ (b 0)‖
  have p2 := sq_nonneg ‖τ (b 1)‖
  have p3 := sq_nonneg ‖τ (b 2)‖
  linarith [c0 (b 0) (b 1), c1 (b 1) (b 2), c2 (b 2) (b 0), c0 (b 2) g, c1 (b 0) g, c2 (b 1) g,
    real_inner_comm (e 1 (b 0)) (e 0 (b 1)), real_inner_comm (e 2 (b 1)) (e 1 (b 2)),
    real_inner_comm (e 0 (b 2)) (e 2 (b 0)), real_inner_comm (e 2 (b 2)) (e 0 (b 0)),
    h3 0 g (b 0), h3 1 g (b 1), h3 2 g (b 2), h3 1 (b 0) (b 2), h3 2 (b 0) (b 1),
    h3 0 (b 1) (b 2), h4 0 (b 0) g, h4 1 (b 1) g, h4 2 (b 2) g, h4 1 (b 2) (b 0),
    h4 2 (b 1) (b 0), h4 0 (b 2) (b 1), h5 2 (b 0) (b 1), h5 0 (b 1) (b 2), h5 1 (b 2) (b 0),
    h5 0 (b 0) g, h5 1 (b 1) g, h5 2 (b 2) g]

/-- The estimate for operators that differ by small multiples of the components. -/
theorem norm_sq_le_of_frame_add (g : E) (b : Fin 3 → E) {δ z₀ : ℝ} {z : Fin 3 → ℝ} (h0 : 0 ≤ δ)
    (h3 : δ < 3 / 2) (hz₀ : |3 / 2 + z₀| ≤ 3 / 2 - δ) (hz : ∀ a, |3 / 2 + z a| ≤ 3 / 2 - δ) :
    δ ^ 2 * (‖g‖ ^ 2 + ∑ a, ‖b a‖ ^ 2) ≤
      ‖τ g + ∑ a, e a (b a) + z₀ • g‖ ^ 2 +
        ∑ a, ‖τ (b a) + (e (a + 1) (b (a + 2)) - e (a + 2) (b (a + 1)) - e a g) +
          z a • b a‖ ^ 2 := by
  have hθ : 0 < 1 - 2 / 3 * δ := by linarith
  have key : ∀ (x u : E) {y : ℝ}, |3 / 2 + y| ≤ 3 / 2 - δ →
      2 / 3 * δ * ‖x - (3 / 2 : ℝ) • u‖ ^ 2 - 2 / 3 * δ * (3 / 2) * (3 / 2 - δ) * ‖u‖ ^ 2 ≤
        ‖x + y • u‖ ^ 2 := fun x u y hy => by
    have h4 := norm_add_sq_ge hθ (x - (3 / 2 : ℝ) • u) ((3 / 2 + y) • u)
    rw [show x - (3 / 2 : ℝ) • u + (3 / 2 + y) • u = x + y • u by module, norm_smul, mul_pow,
      Real.norm_eq_abs] at h4
    refine le_trans ?_ h4
    have h5 : |3 / 2 + y| ^ 2 ≤ (3 / 2 - δ) ^ 2 := by gcongr
    have h6 : (1 - (1 - 2 / 3 * δ)⁻¹) * (3 / 2 - δ) ^ 2 = -(2 / 3 * δ * (3 / 2) * (3 / 2 - δ)) := by
      have e : 3 / 2 - δ = 3 / 2 * (1 - 2 / 3 * δ) := by ring
      rw [e]
      generalize hθ' : 1 - 2 / 3 * δ = θ at hθ
      field_simp
      linear_combination -3 * hθ'
    have h7 : 1 - (1 - 2 / 3 * δ)⁻¹ ≤ 0 := by
      rw [sub_nonpos]
      exact (one_le_inv₀ hθ).2 (by linarith)
    have h8 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left h5 h7) (sq_nonneg ‖u‖)
    rw [h6] at h8
    linarith
  have h9 := norm_sq_le_of_frame he hc h1 h2 g b
  have h10 := key (τ g + ∑ a, e a (b a)) g hz₀
  have h11 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    key (τ (b a) + (e (a + 1) (b (a + 2)) - e (a + 2) (b (a + 1)) - e a g)) (b a) (hz a)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h11
  have h12 := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ 2 / 3 * δ)
  nlinarith

end Gap

section Core

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- The inner product of pairs of a function and a 1-form, for that of functions. -/
@[instance_reducible]
def pairCore (c : PreInnerProductSpace.Core ℝ M) :
    PreInnerProductSpace.Core ℝ (M × (Fin 3 → M)) where
  inner p q := c.inner p.1 q.1 + ∑ a, c.inner (p.2 a) (q.2 a)
  conj_inner_symm p q := by
    simp only [conj_trivial]
    exact congrArg₂ (· + ·) (c.conj_inner_symm p.1 q.1)
      (Finset.sum_congr rfl fun a _ => c.conj_inner_symm (p.2 a) (q.2 a))
  re_inner_nonneg p := add_nonneg (c.re_inner_nonneg p.1)
    (Finset.sum_nonneg fun a _ => c.re_inner_nonneg (p.2 a))
  add_left p q r := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, c.add_left, Finset.sum_add_distrib]
    ring
  smul_left p q r := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, c.smul_left, mul_add, Finset.mul_sum]

/-- The operator `K₀ + Z` on pairs of a function and a 1-form, for the derivatives `e` of functions
along the frame: `K₀` is the symbol of the Hessian of the Chern-Simons functional and `Z` the
diagonal matrix with the entries `z₀`, `z 0`, `z 1`, `z 2`. -/
def frameSymbol (e : Fin 3 → M →ₗ[ℝ] M) (z₀ : ℝ) (z : Fin 3 → ℝ) :
    (M × (Fin 3 → M)) →ₗ[ℝ] M × (Fin 3 → M) where
  toFun p := (∑ a, e a (p.2 a) + z₀ • p.1, fun a => e (a + 1) (p.2 (a + 2)) -
    e (a + 2) (p.2 (a + 1)) - e a p.1 + z a • p.2 a)
  map_add' p q := Prod.ext (by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
      module) (funext fun a => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
      module)
  map_smul' c p := Prod.ext (by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply,
        ← Finset.smul_sum]
      module) (funext fun a => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply]
      module)

/-- The operator `K₀ + Z` for a sum of two diagonal matrices. -/
theorem frameSymbol_add (e : Fin 3 → M →ₗ[ℝ] M) (z₀ w₀ : ℝ) (z w : Fin 3 → ℝ)
    (p : M × (Fin 3 → M)) : frameSymbol e (z₀ + w₀) (fun a => z a + w a) p =
      frameSymbol e z₀ z p + (w₀ • p.1, fun a => w a • p.2 a) := by
  refine Prod.ext ?_ (funext fun a => ?_) <;>
    simp only [frameSymbol, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
      Pi.add_apply] <;> module

/-- A linear map on each component of pairs of a function and a 1-form. -/
def onPairs {M' : Type*} [AddCommGroup M'] [Module ℝ M'] (T : M →ₗ[ℝ] M') :
    (M × (Fin 3 → M)) →ₗ[ℝ] M' × (Fin 3 → M') :=
  T.prodMap (T.compLeft (Fin 3))

/-- Maps that commute with the derivatives commute with `K₀ + Z`. -/
theorem frameSymbol_onPairs {M' : Type*} [AddCommGroup M'] [Module ℝ M'] {e : Fin 3 → M →ₗ[ℝ] M}
    {e' : Fin 3 → M' →ₗ[ℝ] M'} {T : M →ₗ[ℝ] M'} (hT : ∀ a f, e' a (T f) = T (e a f)) (z₀ : ℝ)
    (z : Fin 3 → ℝ) (p : M × (Fin 3 → M)) :
    frameSymbol e' z₀ z (onPairs T p) = onPairs T (frameSymbol e z₀ z p) := by
  refine Prod.ext ?_ (funext fun a => ?_)
  · show ∑ a, e' a (T (p.2 a)) + z₀ • T p.1 = T (∑ a, e a (p.2 a) + z₀ • p.1)
    simp only [hT, map_add, map_sum, map_smul]
  · show e' (a + 1) (T (p.2 (a + 2))) - e' (a + 2) (T (p.2 (a + 1))) - e' a (T p.1) +
        z a • T (p.2 a) =
      T (e (a + 1) (p.2 (a + 2)) - e (a + 2) (p.2 (a + 1)) - e a p.1 + z a • p.2 a)
    simp only [hT, map_add, map_sub, map_smul]

/-- Three operators that are antisymmetric for the form `c` and have the commutators
`[e₀, e₁] = 2 e₂`, `[e₁, e₂] = 2 e₀`, `[e₂, e₀] = 2 e₁` of the left-invariant frame of the
3-sphere. -/
structure IsFrameAction (c : PreInnerProductSpace.Core ℝ M) (e : Fin 3 → M →ₗ[ℝ] M) : Prop where
  antisymm : ∀ a f g, c.inner (e a f) g = -c.inner f (e a g)
  comm : ∀ a f, e (a + 1) (e (a + 2) f) - e (a + 2) (e (a + 1) f) = (2 : ℝ) • e a f

namespace IsFrameAction

variable {c : PreInnerProductSpace.Core ℝ M} {e : Fin 3 → M →ₗ[ℝ] M} (h : IsFrameAction c e)
include h

/-- The operator `K₀ + Z` is symmetric. -/
theorem inner_frameSymbol (z₀ : ℝ) (z : Fin 3 → ℝ) (p q : M × (Fin 3 → M)) :
    (pairCore c).inner (frameSymbol e z₀ z p) q = (pairCore c).inner p (frameSymbol e z₀ z q) := by
  let i1 : SeminormedAddCommGroup M := @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ M _ _ _ c
  let i2 : InnerProductSpace ℝ M := InnerProductSpace.ofCore c
  have f1 : (1 : Fin 3) + 1 = 2 := rfl
  have f2 : (1 : Fin 3) + 2 = 0 := rfl
  have f3 : (2 : Fin 3) + 1 = 0 := rfl
  have f4 : (2 : Fin 3) + 2 = 1 := rfl
  have he : ∀ a (f g : M), ⟪e a f, g⟫ = -⟪f, e a g⟫ := h.antisymm
  show ⟪_, _⟫ + ∑ a, ⟪_, _⟫ = ⟪_, _⟫ + ∑ a, ⟪_, _⟫
  simp only [frameSymbol, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three, zero_add, f1, f2, f3,
    f4, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, he, conj_trivial]
  ring

/-- The estimate for `τ + K₀ + Z` if `τ` is antisymmetric and commutes with the operators. -/
theorem le_inner {τ : M →ₗ[ℝ] M} (h1 : ∀ f g, c.inner (τ f) g = -c.inner f (τ g))
    (h2 : ∀ a f, τ (e a f) = e a (τ f)) {δ z₀ : ℝ} {z : Fin 3 → ℝ} (h0 : 0 ≤ δ) (h3 : δ < 3 / 2)
    (hz₀ : |3 / 2 + z₀| ≤ 3 / 2 - δ) (hz : ∀ a, |3 / 2 + z a| ≤ 3 / 2 - δ)
    {p q : M × (Fin 3 → M)} (hq : q = (τ p.1, fun a => τ (p.2 a)) + frameSymbol e z₀ z p) :
    δ ^ 2 * (pairCore c).inner p p ≤ (pairCore c).inner q q := by
  let i1 : SeminormedAddCommGroup M := @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ M _ _ _ c
  let i2 : InnerProductSpace ℝ M := InnerProductSpace.ofCore c
  have he : ∀ a (f g : M), ⟪e a f, g⟫ = -⟪f, e a g⟫ := h.antisymm
  have hτ : ∀ f g : M, ⟪τ f, g⟫ = -⟪f, τ g⟫ := h1
  have hc : ∀ a (f g : M), ⟪e a f, e (a + 1) g⟫ - ⟪e (a + 1) f, e a g⟫ =
      -(2 * ⟪f, e (a + 2) g⟫) := fun a f g => by
    have e1 : a + 2 + 1 = a := by revert a; decide
    have e2 : a + 2 + 2 = a + 1 := by revert a; decide
    have h4 := h.comm (a + 2) g
    rw [e1, e2] at h4
    have h5 : ⟪f, e a (e (a + 1) g) - e (a + 1) (e a g)⟫ = 2 * ⟪f, e (a + 2) g⟫ := by
      rw [h4, inner_smul_right]
    rw [inner_sub_right] at h5
    rw [he, he]
    linarith
  have hn : ∀ f : M, c.inner f f = ‖f‖ ^ 2 := fun f => real_inner_self_eq_norm_sq f
  have h5 := norm_sq_le_of_frame_add (e := fun a => e a) (τ := τ) he hc hτ
    (fun a f g => by rw [hτ, h2, he]) p.1 p.2 h0 h3 hz₀ hz
  subst hq
  show δ ^ 2 * (c.inner _ _ + ∑ a, c.inner _ _) ≤ c.inner _ _ + ∑ a, c.inner _ _
  simp only [hn]
  refine h5.trans_eq (congrArg₂ (· + ·) (congrArg (‖·‖ ^ 2) (add_assoc _ _ _))
    (Finset.sum_congr rfl fun a _ => congrArg (‖·‖ ^ 2) (add_assoc _ _ _)))

end IsFrameAction

end Core

end SingularInstanton.TrivialConnection
