/-
Signature of real quadratic forms: additivity and the elementary changes used for Goeritz forms.
-/
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.QuadraticForm.Real

/-!
# Signature of real quadratic forms

Mathlib defines `sigPos Q` and `sigNeg Q`, the largest dimensions of subspaces on which a quadratic
form is positive, respectively negative, definite.  Here their difference `Goeritz.sig Q` is studied
for real forms on finite-dimensional spaces: it is additive on orthogonal sums, is not changed by
pulling a form back along a surjective linear map, changes by `±1` when a square of a linear form
is added in a direction of the radical, and is not changed by a hyperbolic summand.

These are the algebraic steps behind the invariance of the signature of a link computed from the
Goeritz form of a diagram.
-/

open QuadraticMap Module

namespace Goeritz

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The signature of a real quadratic form: the largest dimension of a subspace on which it is
positive definite minus the largest dimension of a subspace on which it is negative definite. -/
noncomputable def sig (Q : QuadraticForm ℝ V) : ℤ := (sigPos Q : ℤ) - (sigNeg Q : ℤ)

/-- Equivalent forms have the same signature. -/
theorem sig_congr {Q : QuadraticForm ℝ V} {Q' : QuadraticForm ℝ W} (h : Equivalent Q Q') :
    sig Q = sig Q' := by
  unfold sig
  rw [h.sigPos_eq, h.sigNeg_eq]

/-- The signature of the opposite form is the opposite signature. -/
theorem sig_neg (Q : QuadraticForm ℝ V) : sig (-Q) = -sig Q := by
  unfold sig
  rw [sigPos_neg, sigNeg_neg]
  ring

/-- The orthogonal sum of two weighted sums of squares is the weighted sum of squares of the
combined weights. -/
noncomputable def weightedSumSquaresProd {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι → ℝ)
    (w' : κ → ℝ) :
    IsometryEquiv ((weightedSumSquares ℝ w).prod (weightedSumSquares ℝ w'))
      (weightedSumSquares ℝ (Sum.elim w w')) where
  __ := (LinearEquiv.sumArrowLequivProdArrow ι κ ℝ ℝ).symm
  map_app' := by
    rintro ⟨x, y⟩
    simp [weightedSumSquares_apply, Fintype.sum_sum_type, LinearEquiv.sumArrowLequivProdArrow]

/-- The largest dimension of a positive definite subspace is additive on orthogonal sums. -/
theorem sigPos_prod [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (Q : QuadraticForm ℝ V)
    (Q' : QuadraticForm ℝ W) : sigPos (Q.prod Q') = sigPos Q + sigPos Q' := by
  obtain ⟨w, hw⟩ := Q.equivalent_weightedSumSquares
  obtain ⟨w', hw'⟩ := Q'.equivalent_weightedSumSquares
  have h : Equivalent (Q.prod Q') (weightedSumSquares ℝ (Sum.elim w w')) :=
    (hw.prod hw').trans ⟨weightedSumSquaresProd w w'⟩
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares h,
    QuadraticForm.sigPos_of_equiv_weightedSumSquares hw,
    QuadraticForm.sigPos_of_equiv_weightedSumSquares hw']
  have : {i | 0 < Sum.elim w w' i} = Sum.inl '' {i | 0 < w i} ∪ Sum.inr '' {i | 0 < w' i} := by
    ext (i | i) <;> simp
  rw [this, Set.ncard_union_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]
  rw [Set.disjoint_left]
  rintro _ ⟨i, _, rfl⟩ ⟨j, _, h⟩
  exact Sum.inr_ne_inl h

/-- The orthogonal sum of the opposite forms is the opposite of the orthogonal sum. -/
theorem neg_prod (Q : QuadraticForm ℝ V) (Q' : QuadraticForm ℝ W) :
    (-Q).prod (-Q') = -(Q.prod Q') := by
  ext ⟨x, y⟩
  simp [add_comm]

/-- The largest dimension of a negative definite subspace is additive on orthogonal sums. -/
theorem sigNeg_prod [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (Q : QuadraticForm ℝ V)
    (Q' : QuadraticForm ℝ W) : sigNeg (Q.prod Q') = sigNeg Q + sigNeg Q' := by
  rw [← sigPos_neg, ← neg_prod, sigPos_prod, sigPos_neg, sigPos_neg]

/-- The signature is additive on orthogonal sums. -/
theorem sig_prod [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (Q : QuadraticForm ℝ V)
    (Q' : QuadraticForm ℝ W) : sig (Q.prod Q') = sig Q + sig Q' := by
  unfold sig
  rw [sigPos_prod, sigNeg_prod]
  push_cast
  ring

/-- A linear map that is injective on a subspace keeps its dimension. -/
theorem finrank_map_of_injOn [FiniteDimensional ℝ V] (f : V →ₗ[ℝ] W) (U : Submodule ℝ V)
    (h : ∀ u ∈ U, f u = 0 → u = 0) : finrank ℝ (U.map f) = finrank ℝ U := by
  rw [← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  intro a b hab
  have h1 : f (a - b : V) = 0 := by
    simpa [sub_eq_zero] using hab
  have h2 := h _ (U.sub_mem a.2 b.2) h1
  exact Subtype.ext (sub_eq_zero.1 h2)

/-- If a form `Q'` on `W` is positive on the nonzero vectors of the image of a subspace `U` under
a linear map `f` that is injective on `U`, the dimension of `U` is at most `sigPos Q'`. -/
theorem finrank_le_sigPos_of_map [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (Q' : QuadraticForm ℝ W) (f : V →ₗ[ℝ] W) (U : Submodule ℝ V)
    (h : ∀ u ∈ U, u ≠ 0 → 0 < Q' (f u)) : finrank ℝ U ≤ sigPos Q' := by
  have hinj : ∀ u ∈ U, f u = 0 → u = 0 := by
    intro u hu h0
    by_contra hne
    have := h u hu hne
    simp [h0] at this
  rw [← finrank_map_of_injOn f U hinj]
  apply le_sigPos_of_posDef
  rintro ⟨y, hy⟩ hne
  obtain ⟨u, hu, rfl⟩ := hy
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hne
  simpa using h u hu hu0

/-- Pulling a form back along a surjective linear map does not change the largest dimension of a
positive definite subspace. -/
theorem sigPos_comp_of_surjective [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (Q : QuadraticForm ℝ W) (f : V →ₗ[ℝ] W) (hf : Function.Surjective f) :
    sigPos (Q.comp f) = sigPos Q := by
  apply le_antisymm
  · obtain ⟨U, hU, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (Q.comp f)
    rw [← hU]
    apply finrank_le_sigPos_of_map Q f U
    intro u hu hne
    simpa using hpos ⟨u, hu⟩ (by simpa using hne)
  · obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
    obtain ⟨U, hU, hpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
    rw [← hU]
    apply finrank_le_sigPos_of_map (Q.comp f) g U
    intro u hu hne
    have h1 : f (g u) = u := by
      have := congrArg (fun φ => φ u) hg
      simpa using this
    simpa [h1] using hpos ⟨u, hu⟩ (by simpa using hne)

/-- Pulling a form back along a surjective linear map does not change the largest dimension of a
negative definite subspace. -/
theorem sigNeg_comp_of_surjective [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (Q : QuadraticForm ℝ W) (f : V →ₗ[ℝ] W) (hf : Function.Surjective f) :
    sigNeg (Q.comp f) = sigNeg Q := by
  have h : -(Q.comp f) = (-Q).comp f := by
    ext x
    simp
  rw [← sigPos_neg, h, sigPos_comp_of_surjective _ _ hf, sigPos_neg]

/-- Pulling a form back along a surjective linear map does not change its signature. -/
theorem sig_comp_of_surjective [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (Q : QuadraticForm ℝ W) (f : V →ₗ[ℝ] W) (hf : Function.Surjective f) :
    sig (Q.comp f) = sig Q := by
  unfold sig
  rw [sigPos_comp_of_surjective _ _ hf, sigNeg_comp_of_surjective _ _ hf]

/-- A form without positive values has no positive definite subspace other than zero. -/
theorem sigPos_eq_zero_of_nonpos [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V)
    (h : ∀ x, Q x ≤ 0) : sigPos Q = 0 := by
  have := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := Q) (V := ⊤) (fun x _ => h x)
  rw [finrank_top] at this
  omega

/-- A form without negative values has no negative definite subspace other than zero. -/
theorem sigNeg_eq_zero_of_nonneg [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V)
    (h : ∀ x, 0 ≤ Q x) : sigNeg Q = 0 := by
  rw [← sigPos_neg]
  apply sigPos_eq_zero_of_nonpos
  intro x
  simpa using h x

/-- The zero form has signature zero. -/
theorem sig_zero [FiniteDimensional ℝ V] : sig (0 : QuadraticForm ℝ V) = 0 := by
  unfold sig
  rw [sigPos_eq_zero_of_nonpos _ (fun x => by simp), sigNeg_eq_zero_of_nonneg _ (fun x => by simp)]
  simp

/-- The signature of the form `a * y ^ 2` on the real line, for positive `a`. -/
theorem sig_smul_sq_of_pos {a : ℝ} (ha : 0 < a) : sig (a • (sq : QuadraticForm ℝ ℝ)) = 1 := by
  unfold sig
  have h1 : sigNeg (a • (sq : QuadraticForm ℝ ℝ)) = 0 := by
    apply sigNeg_eq_zero_of_nonneg
    intro x
    simp only [smul_apply, sq_apply, smul_eq_mul]
    exact mul_nonneg ha.le (mul_self_nonneg x)
  have h2 : sigPos (a • (sq : QuadraticForm ℝ ℝ)) = 1 := by
    apply le_antisymm
    · simpa using sigPos_le_finrank (a • (sq : QuadraticForm ℝ ℝ))
    · have : ((a • (sq : QuadraticForm ℝ ℝ)).restrict ⊤).PosDef := by
        rintro ⟨x, hx⟩ hne
        have hx0 : x ≠ 0 := by
          rintro rfl
          exact hne rfl
        simp only [restrict_apply, smul_apply, sq_apply, smul_eq_mul]
        exact mul_pos ha (mul_self_pos.2 hx0)
      simpa using le_sigPos_of_posDef _ this
  rw [h1, h2]
  simp

/-- A form that is equivalent to its opposite has signature zero. -/
theorem sig_eq_zero_of_equivalent_neg {Q : QuadraticForm ℝ V} (h : Equivalent Q (-Q)) :
    sig Q = 0 := by
  have := sig_congr h
  rw [sig_neg] at this
  exact self_eq_neg.1 this

/-- The hyperbolic plane: the form `(a, t) ↦ a * t` on `ℝ × ℝ`. -/
noncomputable def hyp : QuadraticForm ℝ (ℝ × ℝ) :=
  linMulLin (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ)

/-- The value of the hyperbolic plane at a pair. -/
@[simp] theorem hyp_apply (p : ℝ × ℝ) : hyp p = p.1 * p.2 := rfl

/-- The hyperbolic plane has signature zero. -/
theorem sig_hyp : sig hyp = 0 := by
  apply sig_eq_zero_of_equivalent_neg
  refine ⟨{ toLinearEquiv := (LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.neg ℝ), map_app' := ?_ }⟩
  rintro ⟨a, t⟩
  simp

/-- A form that splits as an orthogonal sum along a linear equivalence has the sum of the
signatures. -/
theorem sig_of_equiv_prod {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂]
    [Module ℝ V₂] [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] (e : V ≃ₗ[ℝ] V₁ × V₂)
    (Q : QuadraticForm ℝ V) (Q₁ : QuadraticForm ℝ V₁) (Q₂ : QuadraticForm ℝ V₂)
    (h : ∀ v, Q v = Q₁ (e v).1 + Q₂ (e v).2) : sig Q = sig Q₁ + sig Q₂ := by
  have : Equivalent Q (Q₁.prod Q₂) := ⟨{ toLinearEquiv := e, map_app' := fun v => by simp [h] }⟩
  rw [sig_congr this, sig_prod]

/-- The component of a vector in the kernel of the linear form `l`, along a vector `b` with
`l b ≠ 0`. -/
theorem splitKer_mem (l : V →ₗ[ℝ] ℝ) (b : V) (hb : l b ≠ 0) (v : V) :
    v - ((l b)⁻¹ * l v) • b ∈ LinearMap.ker l := by
  rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
  field_simp
  ring

/-- The splitting of a space along a linear form `l` and a vector `b` with `l b ≠ 0`: a vector `v`
goes to its component in the kernel of `l` and its coordinate along `b`. -/
noncomputable def splitKer (l : V →ₗ[ℝ] ℝ) (b : V) (hb : l b ≠ 0) :
    V ≃ₗ[ℝ] LinearMap.ker l × ℝ where
  toFun v := (⟨v - ((l b)⁻¹ * l v) • b, splitKer_mem l b hb v⟩, (l b)⁻¹ * l v)
  map_add' v w := by
    apply Prod.ext
    · apply Subtype.ext
      simp only [map_add, Prod.fst_add, Submodule.coe_add]
      module
    · simp only [map_add, Prod.snd_add]
      ring
  map_smul' a v := by
    apply Prod.ext
    · apply Subtype.ext
      simp only [map_smul, smul_eq_mul, RingHom.id_apply, Prod.smul_fst, Submodule.coe_smul]
      module
    · simp only [map_smul, smul_eq_mul, RingHom.id_apply, Prod.smul_snd]
      ring
  invFun p := (p.1 : V) + p.2 • b
  left_inv v := by
    simp
  right_inv := by
    rintro ⟨⟨k, hk⟩, t⟩
    have hk' : l k = 0 := hk
    apply Prod.ext
    · apply Subtype.ext
      simp only [map_add, hk', map_smul, smul_eq_mul, zero_add]
      have : (l b)⁻¹ * (t * l b) = t := by field_simp
      rw [this]
      simp
    · simp only [map_add, hk', map_smul, smul_eq_mul, zero_add]
      field_simp

/-- The kernel component of `splitKer`. -/
theorem splitKer_fst (l : V →ₗ[ℝ] ℝ) (b : V) (hb : l b ≠ 0) (v : V) :
    ((splitKer l b hb v).1 : V) = v - ((l b)⁻¹ * l v) • b := rfl

/-- The coordinate along `b` of `splitKer`. -/
theorem splitKer_snd (l : V →ₗ[ℝ] ℝ) (b : V) (hb : l b ≠ 0) (v : V) :
    (splitKer l b hb v).2 = (l b)⁻¹ * l v := rfl

/-- A vector is the sum of its two components under `splitKer`. -/
theorem splitKer_eq (l : V →ₗ[ℝ] ℝ) (b : V) (hb : l b ≠ 0) (v : V) :
    v = ((splitKer l b hb v).1 : V) + (splitKer l b hb v).2 • b := by
  rw [splitKer_fst, splitKer_snd]
  simp

/-- Restricting a form to the kernel of a linear form `l` does not change the signature, if some
vector `b` with `l b ≠ 0` lies in the radical of the form. -/
theorem sig_restrict_ker [FiniteDimensional ℝ V] (P : QuadraticForm ℝ V) (l : V →ₗ[ℝ] ℝ) (b : V)
    (hb : l b ≠ 0) (hP : ∀ (v : V) (t : ℝ), P (v + t • b) = P v) :
    sig (P.restrict (LinearMap.ker l)) = sig P := by
  have h := sig_of_equiv_prod (splitKer l b hb) P (P.restrict (LinearMap.ker l))
    (0 : QuadraticForm ℝ ℝ) (fun v => by
      conv_lhs => rw [splitKer_eq l b hb v, hP]
      simp)
  rw [h, sig_zero, add_zero]

/-- Adding `s` times the square of a linear form `l` to a form `P` changes the signature by `1`
for positive `s`, if some vector `b` with `l b ≠ 0` lies in the radical of `P`. -/
theorem sig_add_sq_of_pos [FiniteDimensional ℝ V] (Q P : QuadraticForm ℝ V) (l : V →ₗ[ℝ] ℝ)
    (b : V) (hb : l b ≠ 0) (hP : ∀ (v : V) (t : ℝ), P (v + t • b) = P v) {s : ℝ} (hs : 0 < s)
    (hQ : ∀ v, Q v = P v + s * l v ^ 2) : sig Q = sig P + 1 := by
  have h := sig_of_equiv_prod (splitKer l b hb) Q (P.restrict (LinearMap.ker l))
    ((s * l b ^ 2) • (sq : QuadraticForm ℝ ℝ)) (fun v => by
      rw [hQ]
      conv_lhs => rw [splitKer_eq l b hb v, hP]
      simp only [restrict_apply, splitKer_snd, smul_apply, sq_apply, smul_eq_mul, map_add,
        map_smul]
      have : l ((splitKer l b hb v).1 : V) = 0 := (splitKer l b hb v).1.2
      rw [this]
      field_simp
      ring)
  rw [h, sig_restrict_ker P l b hb hP, sig_smul_sq_of_pos (by positivity)]

/-- The signature of a form does not depend on the way the underlying subspace is written. -/
theorem sig_restrict_congr (P : QuadraticForm ℝ V) {K K' : Submodule ℝ V} (h : K = K') :
    sig (P.restrict K) = sig (P.restrict K') := by
  subst h
  rfl

section Hyperbolic

variable (P : QuadraticForm ℝ V) (z y : V →ₗ[ℝ] ℝ) (b k₀ : V)

/-- The projection used to split off a hyperbolic plane: it removes the components of a vector
along `k₀` and `b`. -/
noncomputable def hypProj : V →ₗ[ℝ] V :=
  LinearMap.id - z.smulRight k₀ - ((y b)⁻¹ • y).smulRight b

/-- The formula for `hypProj`. -/
theorem hypProj_apply (v : V) :
    hypProj z y b k₀ v = v - z v • k₀ - ((y b)⁻¹ * y v) • b := by
  simp [hypProj]

/-- The second coordinate of the hyperbolic plane that is split off. -/
noncomputable def hypCoord : V →ₗ[ℝ] ℝ :=
  (P.polarBilin.flip k₀).comp (hypProj z y b k₀) + P k₀ • z + y

/-- The formula for `hypCoord`. -/
theorem hypCoord_apply (v : V) :
    hypCoord P z y b k₀ v = polar P (hypProj z y b k₀ v) k₀ + P k₀ * z v + y v := by
  simp [hypCoord]

variable {z y b k₀}

/-- The projection `hypProj` takes its values in the common kernel of `z` and `y`. -/
theorem hypProj_mem (hzb : z b = 0) (hyb : y b ≠ 0) (hzk : z k₀ = 1) (hyk : y k₀ = 0) (v : V) :
    hypProj z y b k₀ v ∈ LinearMap.ker z ⊓ LinearMap.ker y := by
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, hypProj_apply]
  constructor
  · simp [hzb, hzk]
  · simp only [map_sub, map_smul, smul_eq_mul, hyk, mul_zero, sub_zero]
    field_simp
    ring

/-- The splitting of a space into the common kernel of two linear forms `z`, `y` and a plane, with
coordinates adapted to a form `P`. -/
noncomputable def hypSplit (hzb : z b = 0) (hyb : y b ≠ 0) (hzk : z k₀ = 1) (hyk : y k₀ = 0) :
    V ≃ₗ[ℝ] ↥(LinearMap.ker z ⊓ LinearMap.ker y) × (ℝ × ℝ) where
  toFun v := (⟨hypProj z y b k₀ v, hypProj_mem hzb hyb hzk hyk v⟩, (z v, hypCoord P z y b k₀ v))
  map_add' v w := by
    apply Prod.ext
    · apply Subtype.ext
      simp
    · simp
  map_smul' a v := by
    apply Prod.ext
    · apply Subtype.ext
      simp
    · simp
  invFun p := (p.1 : V) + p.2.1 • k₀ + ((y b)⁻¹ * (p.2.2 - polar P p.1 k₀ - P k₀ * p.2.1)) • b
  left_inv v := by
    simp only [hypCoord_apply, hypProj_apply]
    have : (y b)⁻¹ * (polar P (v - z v • k₀ - ((y b)⁻¹ * y v) • b) k₀ + P k₀ * z v + y v -
        polar P (v - z v • k₀ - ((y b)⁻¹ * y v) • b) k₀ - P k₀ * z v) = (y b)⁻¹ * y v := by
      ring
    rw [this]
    module
  right_inv := by
    rintro ⟨⟨k, hk⟩, a, t⟩
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hk
    obtain ⟨hzk', hyk'⟩ := hk
    have h1 : hypProj z y b k₀ (k + a • k₀ + ((y b)⁻¹ * (t - polar P k k₀ - P k₀ * a)) • b) =
        k := by
      rw [hypProj_apply]
      simp only [map_add, map_smul, smul_eq_mul, hzk', hzb, hzk, hyk', hyk, mul_zero, add_zero,
        zero_add, mul_one]
      have : (y b)⁻¹ * ((y b)⁻¹ * (t - polar P k k₀ - P k₀ * a) * y b) =
          (y b)⁻¹ * (t - polar P k k₀ - P k₀ * a) := by
        field_simp
      rw [this]
      module
    apply Prod.ext
    · apply Subtype.ext
      exact h1
    · apply Prod.ext
      · simp [hzk', hzb, hzk]
      · simp only [hypCoord_apply]
        rw [h1]
        simp only [map_add, map_smul, smul_eq_mul, hzk', hzb, hzk, hyk', hyk, mul_zero, add_zero,
          zero_add, mul_one]
        field_simp
        ring

/-- The formula for `hypSplit`. -/
theorem hypSplit_apply (hzb : z b = 0) (hyb : y b ≠ 0) (hzk : z k₀ = 1) (hyk : y k₀ = 0) (v : V) :
    hypSplit P hzb hyb hzk hyk v =
      (⟨hypProj z y b k₀ v, hypProj_mem hzb hyb hzk hyk v⟩, (z v, hypCoord P z y b k₀ v)) := rfl

end Hyperbolic

/-- A hyperbolic summand does not change the signature.  Let `Q = P + z * y` for linear forms `z`
and `y`, and let `b` be a vector of the radical of `P` with `z b = 0` and `y b ≠ 0`.  Then `Q` has
the signature of the restriction of `P` to the common kernel of `z` and `y`. -/
theorem sig_add_mul [FiniteDimensional ℝ V] (Q P : QuadraticForm ℝ V) (z y : V →ₗ[ℝ] ℝ) (b : V)
    (hzb : z b = 0) (hyb : y b ≠ 0) (hP : ∀ (v : V) (t : ℝ), P (v + t • b) = P v)
    (hQ : ∀ v, Q v = P v + z v * y v) :
    sig Q = sig (P.restrict (LinearMap.ker z ⊓ LinearMap.ker y)) := by
  by_cases hz : z = 0
  · have hQP : Q = P := by
      ext v
      simp [hQ, hz]
    have hK : LinearMap.ker z ⊓ LinearMap.ker y = LinearMap.ker y := by
      rw [hz, LinearMap.ker_zero, top_inf_eq]
    rw [hQP, sig_restrict_congr P hK, sig_restrict_ker P y b hyb hP]
  · obtain ⟨v₀, hv₀⟩ : ∃ v₀, z v₀ ≠ 0 := by
      by_contra hcon
      exact hz (LinearMap.ext fun v => by_contra fun h => hcon ⟨v, h⟩)
    set k₀ : V := (z v₀)⁻¹ • (v₀ - ((y b)⁻¹ * y v₀) • b) with hk₀
    have hzk : z k₀ = 1 := by
      simp only [hk₀, map_smul, map_sub, smul_eq_mul, hzb, mul_zero, sub_zero]
      field_simp
    have hyk : y k₀ = 0 := by
      simp only [hk₀, map_smul, map_sub, smul_eq_mul]
      field_simp
      ring
    have h := sig_of_equiv_prod (hypSplit P hzb hyb hzk hyk) Q
      (P.restrict (LinearMap.ker z ⊓ LinearMap.ker y)) hyp (fun v => by
        rw [hypSplit_apply, hQ]
        simp only [restrict_apply, hyp_apply, hypCoord_apply]
        have hv : v = hypProj z y b k₀ v + z v • k₀ + ((y b)⁻¹ * y v) • b := by
          rw [hypProj_apply]
          module
        have hPv : P v = P (hypProj z y b k₀ v) + z v * z v * P k₀ +
            z v * polar P (hypProj z y b k₀ v) k₀ := by
          conv_lhs => rw [hv, hP]
          rw [QuadraticMap.map_add P, QuadraticMap.map_smul, polar_smul_right]
          simp only [smul_eq_mul]
        rw [hPv]
        ring)
    rw [h, sig_hyp, add_zero]

/-- For a form without negative values, a vector on which the form vanishes is orthogonal to
every vector. -/
theorem polar_eq_zero_of_nonneg (Q : QuadraticForm ℝ V) (h : ∀ x, 0 ≤ Q x) {x : V} (hx : Q x = 0)
    (y : V) : polar Q x y = 0 := by
  by_contra hp
  have key : ∀ t : ℝ, Q (y + t • x) = Q y + t * polar Q x y := by
    intro t
    rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, hx, polar_smul_right, polar_comm]
    simp
  have h1 := h (y + (-(Q y + 1) / polar Q x y) • x)
  rw [key] at h1
  have : -(Q y + 1) / polar Q x y * polar Q x y = -(Q y + 1) := by
    field_simp
  rw [this] at h1
  linarith

/-- The radical of a form without negative values is the set of vectors on which it vanishes. -/
theorem mem_radical_of_nonneg (Q : QuadraticForm ℝ V) (h : ∀ x, 0 ≤ Q x) (x : V) :
    x ∈ Q.radical ↔ Q x = 0 := by
  constructor
  · intro hx
    exact hx.1
  · intro hx
    refine ⟨hx, ?_⟩
    ext y
    simpa using polar_eq_zero_of_nonneg Q h hx y

/-- For a form without negative values, the largest dimension of a positive definite subspace and
the dimension of a subspace `Z` consisting of the vectors on which the form vanishes add up to the
dimension of the space. -/
theorem sigPos_add_finrank_of_nonneg [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V)
    (h : ∀ x, 0 ≤ Q x) (Z : Submodule ℝ V) (hZ : ∀ x, x ∈ Z ↔ Q x = 0) :
    sigPos Q + finrank ℝ Z = finrank ℝ V := by
  have h1 := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  rw [sigNeg_eq_zero_of_nonneg Q h, add_zero] at h1
  have h2 : Q.radical = Z := by
    ext x
    rw [mem_radical_of_nonneg Q h, hZ]
  rw [← h2]
  exact h1

/-- The signature of a form without negative values. -/
theorem sig_of_nonneg [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V)
    (h : ∀ x, 0 ≤ Q x) (Z : Submodule ℝ V) (hZ : ∀ x, x ∈ Z ↔ Q x = 0) :
    sig Q = (finrank ℝ V : ℤ) - finrank ℝ Z := by
  unfold sig
  rw [sigNeg_eq_zero_of_nonneg Q h, ← sigPos_add_finrank_of_nonneg Q h Z hZ]
  push_cast
  ring

/-- Pulling a form on a subspace `U'` back to a subspace `U` along a linear map that carries `U`
into `U'` does not increase the largest dimension of a positive definite subspace. -/
theorem sigPos_restrict_comp_le [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (Q : QuadraticForm ℝ W) (f : V →ₗ[ℝ] W) (U : Submodule ℝ V) (U' : Submodule ℝ W)
    (hf : ∀ u ∈ U, f u ∈ U') :
    sigPos ((Q.comp f).restrict U) ≤ sigPos (Q.restrict U') := by
  obtain ⟨P, hP, hpos⟩ := exists_finrank_eq_sigPos_and_posDef ((Q.comp f).restrict U)
  rw [← hP]
  apply finrank_le_sigPos_of_map (Q.restrict U') (f.restrict hf) P
  intro u hu hne
  simpa using hpos ⟨u, hu⟩ (by simpa using hne)

/-- Pulling a form on a subspace `U'` back to a subspace `U` along a linear map that carries `U`
into `U'` does not increase the largest dimension of a negative definite subspace. -/
theorem sigNeg_restrict_comp_le [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (Q : QuadraticForm ℝ W) (f : V →ₗ[ℝ] W) (U : Submodule ℝ V) (U' : Submodule ℝ W)
    (hf : ∀ u ∈ U, f u ∈ U') :
    sigNeg ((Q.comp f).restrict U) ≤ sigNeg (Q.restrict U') := by
  have h1 : -((Q.comp f).restrict U) = ((-Q).comp f).restrict U := by
    ext x
    simp
  have h2 : -(Q.restrict U') = (-Q).restrict U' := by
    ext x
    simp
  rw [← sigPos_neg, ← sigPos_neg, h1, h2]
  exact sigPos_restrict_comp_le (-Q) f U U' hf

/-- Pulling a form on a subspace `U'` back to a subspace `U` along a linear map that carries `U`
onto `U'` does not change the signature. -/
theorem sig_restrict_comp_of_surjOn [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (Q : QuadraticForm ℝ W) (f : V →ₗ[ℝ] W) (U : Submodule ℝ V) (U' : Submodule ℝ W)
    (hf : ∀ u ∈ U, f u ∈ U') (hs : ∀ u' ∈ U', ∃ u ∈ U, f u = u') :
    sig ((Q.comp f).restrict U) = sig (Q.restrict U') := by
  have h : (Q.comp f).restrict U = (Q.restrict U').comp (f.restrict hf) := by
    ext x
    rfl
  rw [h]
  apply sig_comp_of_surjective
  rintro ⟨u', hu'⟩
  obtain ⟨u, hu, rfl⟩ := hs u' hu'
  exact ⟨⟨u, hu⟩, rfl⟩

/-- Enlarging a subspace by a vector that the form does not see does not change the signature of
the restricted form. -/
theorem sig_restrict_of_invisible [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V)
    (U₀ U : Submodule ℝ V) (χ : V) (h0 : U₀ ≤ U) (hχ : χ ∈ U)
    (hU : ∀ u ∈ U, ∃ w ∈ U₀, ∃ t : ℝ, u = w + t • χ)
    (hQ : ∀ (v : V) (t : ℝ), Q (v + t • χ) = Q v) :
    sig (Q.restrict U) = sig (Q.restrict U₀) := by
  let f : (U₀ × ℝ) →ₗ[ℝ] U :=
    (Submodule.inclusion h0).coprod ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (⟨χ, hχ⟩ : U))
  have hf : Function.Surjective f := by
    rintro ⟨u, hu⟩
    obtain ⟨w, hw, t, rfl⟩ := hU u hu
    refine ⟨(⟨w, hw⟩, t), ?_⟩
    apply Subtype.ext
    simp [f]
  have h : (Q.restrict U).comp f = (Q.restrict U₀).prod (0 : QuadraticForm ℝ ℝ) := by
    ext ⟨w, t⟩
    simp [f, hQ]
  rw [← sig_comp_of_surjective (Q.restrict U) f hf, h, sig_prod, sig_zero, add_zero]

/-- Two forms obtained from a form `P` by adding the same multiple of the squares of two linear
forms are equivalent, if some vector that `P` does not see lies in the kernel of neither linear
form. -/
theorem equivalent_add_sq (Q Q' P : QuadraticForm ℝ V) (l l' : V →ₗ[ℝ] ℝ) (b : V)
    (hb : l b ≠ 0) (hb' : l' b ≠ 0) (hP : ∀ (v : V) (t : ℝ), P (v + t • b) = P v) (s : ℝ)
    (hQ : ∀ v, Q v = P v + s * l v ^ 2) (hQ' : ∀ v, Q' v = P v + s * l' v ^ 2) :
    Equivalent Q Q' := by
  let φ : V →ₗ[ℝ] V := LinearMap.id + ((l' b)⁻¹ • (l - l')).smulRight b
  let ψ : V →ₗ[ℝ] V := LinearMap.id + ((l b)⁻¹ • (l' - l)).smulRight b
  have hφ : ∀ v, φ v = v + ((l' b)⁻¹ * (l v - l' v)) • b := fun v => by simp [φ]
  have hψ : ∀ v, ψ v = v + ((l b)⁻¹ * (l' v - l v)) • b := fun v => by simp [ψ]
  have h1 : ∀ v, l' (φ v) = l v := by
    intro v
    rw [hφ, map_add, map_smul, smul_eq_mul]
    field_simp
    ring
  have h2 : ∀ v, l (ψ v) = l' v := by
    intro v
    rw [hψ, map_add, map_smul, smul_eq_mul]
    field_simp
    ring
  refine ⟨{ toLinearEquiv := LinearEquiv.ofLinearMap φ ψ ?_ ?_, map_app' := ?_ }⟩
  · ext v
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [hφ, hψ, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have e : (l' b)⁻¹ * (l v + (l b)⁻¹ * (l' v - l v) * l b
        - (l' v + (l b)⁻¹ * (l' v - l v) * l' b)) = -((l b)⁻¹ * (l' v - l v)) := by
      field_simp
      ring
    rw [e]
    module
  · ext v
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [hψ, hφ, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have e : (l b)⁻¹ * (l' v + (l' b)⁻¹ * (l v - l' v) * l' b
        - (l v + (l' b)⁻¹ * (l v - l' v) * l b)) = -((l' b)⁻¹ * (l v - l' v)) := by
      field_simp
      ring
    rw [e]
    module
  · intro v
    change Q' (φ v) = Q v
    rw [hQ', hQ, h1, hφ, hP]

end Goeritz
