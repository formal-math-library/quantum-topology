/-
The Poisson identity of a frame at a point.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.PoissonCommutator
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.PoissonVariation

/-!
# The Poisson identity of a frame

Let `Z` be a family of vector functions with covectors `b`, `⟨b, Z⟩ = 1`, for which the one-form
`⟨b, dZ⟩` does not depend on the parameter and whose derivatives along the parameters are `q_i(Z) b`
up to multiples of `Z`.  Along the complex directions in which `Z` is constant let the derivatives
of `b` take all values orthogonal to `Z`.  Then the Poisson bracket of the symbols of `q_i` and
`q_j` is minus twice the pairing times the symbol of their exterior derivative, up to a multiple of
the square of the pairing.

The derivative of the covector satisfies Hamilton's equations up to a remainder that is closed,
hence constant where `Z` is; the commutator of the two derivatives gives the first derivative of the
cubic form of `PoissonCubic`, and its derivatives along the fibres give the second and the third.

## Main result

* `FurtherTheory.Faithful.SecondOrder.exists_eval_bracket_symbol`
-/

open Filter Matrix MvPolynomial
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful.SecondOrder

open smoothGerm

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The germ of a polynomial of two sets of functions. -/
theorem isGermOf_aeval_sumElim {σ : Type*} {x : E} {z β : σ → smoothGerm x} {Z b : E → σ → ℂ}
    (hz : ∀ i, IsGermOf (z i) fun y => Z y i) (hβ : ∀ i, IsGermOf (β i) fun y => b y i)
    (P : MvPolynomial (σ ⊕ σ) ℂ) :
    IsGermOf (aeval (Sum.elim z β) P) fun y => eval (Sum.elim (Z y) (b y)) P := by
  have h := isGermOf_aeval (γ := Sum.elim z β)
    (f := Sum.elim (fun i y => Z y i) fun i y => b y i) (by rintro (i | i); exacts [hz i, hβ i]) P
  have e : ∀ y, (fun i => Sum.elim (fun i y => Z y i) (fun i y => b y i) i y) =
      Sum.elim (Z y) (b y) := fun y => by ext (i | i) <;> rfl
  simpa only [e] using h

/-- The derivation along a complex combination of two vectors. -/
def complexDeriv {x : E} (v v' : E) : Derivation ℂ (smoothGerm x) (smoothGerm x) :=
  smoothGerm.deriv v + Complex.I • smoothGerm.deriv v'

/-- The value of the derivation along a complex combination of two vectors. -/
theorem complexDeriv_apply {x : E} (v v' : E) (γ : smoothGerm x) :
    complexDeriv v v' γ = smoothGerm.deriv v γ + Complex.I • smoothGerm.deriv v' γ :=
  rfl

/-- The derivative of a vector function along a complex combination of two vectors. -/
theorem value_complexDeriv {x : E} {f : E → Fin m → ℂ} (hf : DifferentiableAt ℝ f x)
    {γ : Fin m → smoothGerm x} (hγ : ∀ a, IsGermOf (γ a) fun y => f y a) (v v' : E) (a : Fin m) :
    value x (complexDeriv v v' (γ a)) = (fderiv ℝ f x v + Complex.I • fderiv ℝ f x v') a := by
  rw [complexDeriv_apply, map_add, map_smul, value_deriv hf hγ, value_deriv hf hγ]
  rfl

/-- The rest of the variation of the covector in Hamilton's equation. -/
def remainder (q : Fin m → Fin m → MvPolynomial (Fin m) ℂ) (Z b c : E → Fin m → ℂ) (μ : E → ℂ)
    (x : E) (a : Fin m) : ℂ :=
  c x a + eval (Sum.elim (Z x) (b x)) (pderiv (.inl a) (symbol q)) / 2 + μ x * b x a

variable {O : Set E} {q : Fin m → Fin m → MvPolynomial (Fin m) ℂ} {Z b c : E → Fin m → ℂ}
  {μ : E → ℂ}

/-- The remainder is orthogonal to `Z`. -/
theorem IsVariation.sum_remainder_mul (h : IsVariation q Z b O c μ) (hq : ∀ a e, q a e = q e a)
    (hq2 : ∀ a e, (q a e).IsHomogeneous 2)
    (hb : ∀ x ∈ O, b x ⬝ᵥ Z x = 1) {x : E} (hx : x ∈ O) :
    ∑ a, remainder q Z b c μ x a * Z x a = 0 := by
  have h1 := h.sum_eq_zero x hx
  have h2 := congrArg (eval (Sum.elim (Z x) (b x))) (sum_inl_mul_pderiv_symbol hq2)
  have h3 := congrArg (eval (Sum.elim (Z x) (b x))) (sum_inr_mul_pderiv_symbol hq)
  have h4 : ∑ a, b x a * Z x a = 1 := hb x hx
  simp only [map_sum, map_mul, eval_X, Sum.elim_inl, Sum.elim_inr, nsmul_eq_mul, map_natCast,
    eval_pderiv_inr_symbol hq, mul_left_comm _ (2 : ℂ), ← Finset.mul_sum] at h2 h3
  simp only [remainder, velocity, add_mul, mul_add, Finset.sum_add_distrib, div_mul_eq_mul_div,
    ← Finset.sum_div, mul_left_comm _ (μ x), mul_assoc, ← Finset.mul_sum, h4] at h1 ⊢
  simp only [mul_comm (Z x _)] at h2
  push_cast at h2 h3
  linear_combination h1 + h2 / 2 - h3 / 2

/-- **The remainder is constant where `Z` is.** -/
theorem IsVariation.value_eq_zero (h : IsVariation q Z b O c μ) (hO : IsOpen O)
    (hq : ∀ a e, q a e = q e a) (hq2 : ∀ a e, (q a e).IsHomogeneous 2)
    (hZs : ContDiffOn ℝ ∞ Z O) (hbs : ContDiffOn ℝ ∞ b O) (hb : ∀ x ∈ O, b x ⬝ᵥ Z x = 1) {x : E}
    (hx : x ∈ O) (hspan : ∀ β : Fin m → ℂ, β ⬝ᵥ Z x = 0 → (∀ v, β ⬝ᵥ fderiv ℝ Z x v = 0) → β = 0)
    {v v' : E} (hv : fderiv ℝ Z x v + Complex.I • fderiv ℝ Z x v' = 0) {γ : Fin m → smoothGerm x}
    (hγ : ∀ a, IsGermOf (γ a) fun x => remainder q Z b c μ x a) (a : Fin m) :
    value x (complexDeriv v v' (γ a)) = 0 := by
  have hOx := hO.mem_nhds hx
  have hZg : ∀ a, ContDiffAt ℝ ∞ (fun x => Z x a) x := fun a =>
    contDiffAt_pi.1 (hZs.contDiffAt hOx) a
  have hbg : ∀ a, ContDiffAt ℝ ∞ (fun x => b x a) x := fun a =>
    contDiffAt_pi.1 (hbs.contDiffAt hOx) a
  have hcg : ∀ a, ContDiffAt ℝ ∞ (fun x => c x a) x := fun a =>
    contDiffAt_pi.1 (h.contDiffOn.contDiffAt hOx) a
  let z : Fin m → smoothGerm x := fun a => smoothGerm.mk _ (hZg a)
  let β : Fin m → smoothGerm x := fun a => smoothGerm.mk _ (hbg a)
  let κ : Fin m → smoothGerm x := fun a => smoothGerm.mk _ (hcg a)
  let ν : smoothGerm x := smoothGerm.mk μ (h.contDiffOn_scalar.contDiffAt hOx)
  have hz : ∀ a, IsGermOf (z a) fun x => Z x a := fun a => isGermOf_mk _
  have hβ : ∀ a, IsGermOf (β a) fun x => b x a := fun a => isGermOf_mk _
  have hκ : ∀ a, IsGermOf (κ a) fun x => c x a := fun a => isGermOf_mk _
  have hν : IsGermOf ν μ := isGermOf_mk _
  have h0 : IsGermOf (0 : smoothGerm x) fun _ => 0 := rfl
  have h1 : IsGermOf (1 : smoothGerm x) fun _ => 1 := rfl
  have hV : ∀ a, IsGermOf (∑ e, aeval z (q a e) * β e + ν * z a) fun x => velocity q Z b μ x a :=
    fun a => (IsGermOf.sum fun e _ => (isGermOf_aeval hz (q a e)).mul (hβ e)).add (hν.mul (hz a))
  have hb1 : ∑ a, β a * z a = 1 :=
    (IsGermOf.sum fun a _ => (hβ a).mul (hz a)).ext h1 (by filter_upwards [hOx] using hb)
  have hγe : ∀ a, γ a = κ a + (1 / 2 : ℂ) • aeval (Sum.elim z β) (pderiv (.inl a) (symbol q)) +
      ν * β a := fun a =>
    (hγ a).ext (((hκ a).add ((isGermOf_aeval_sumElim hz hβ _).smul _)).add (hν.mul (hβ a)))
      (.of_forall fun y => by simp only [remainder]; ring)
  have hw : ∀ w, ∑ a, γ a * smoothGerm.deriv w (z a) =
      smoothGerm.deriv w (-(ν + (1 / 2 : ℂ) • aeval (Sum.elim z β) (symbol q))) := by
    intro w
    simp only [hγe]
    refine sum_mul_derivation hq hb1 _ ?_
    exact (IsGermOf.sum fun a _ => ((hκ a).mul ((hz a).deriv w)).add
      ((hβ a).mul ((hV a).deriv w))).ext h0
        (by filter_upwards [hOx] with y hy using h.sum_fderiv_eq_zero y hy w)
  set U : Derivation ℂ (smoothGerm x) (smoothGerm x) := complexDeriv v v' with hU
  have hUa : ∀ g, U g = smoothGerm.deriv v g + Complex.I • smoothGerm.deriv v' g := fun g => rfl
  have hUw : ∀ w g, U (smoothGerm.deriv w g) = smoothGerm.deriv w (U g) := fun w g => by
    rw [hUa, hUa, map_add, Derivation.map_smul, deriv_comm v, deriv_comm v']
  have hZd := (hZs.contDiffAt hOx).differentiableAt (by simp)
  have hUz : ∀ a, value x (U (z a)) = 0 := fun a =>
    (value_complexDeriv hZd hz v v' a).trans (congrFun hv a)
  have h2 : ∑ a, γ a * U (z a) = U (-(ν + (1 / 2 : ℂ) • aeval (Sum.elim z β) (symbol q))) := by
    rw [hUa, ← hw, ← hw, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [hUa, mul_add, mul_smul_comm]
  have h3 : ∑ a, γ a * z a = 0 := (IsGermOf.sum fun a _ => (hγ a).mul (hz a)).ext h0
    (by filter_upwards [hOx] with y hy using h.sum_remainder_mul hq hq2 hb hy)
  refine congrFun (hspan (fun a => value x (U (γ a))) ?_ fun w => ?_) a
  · have h4 := congrArg (value x) (congrArg U h3)
    simp only [map_sum, Derivation.leibniz, map_add, smul_eq_mul, map_mul, hUz, mul_zero, zero_add,
      map_zero, (hz _).value_eq] at h4
    rw [← h4]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · have h4 := congrArg (value x) (congrArg U (hw w))
    have h5 := congrArg (value x) (congrArg (smoothGerm.deriv w) h2)
    rw [← hUw, ← h4] at h5
    simp only [map_sum, Derivation.leibniz, map_add, smul_eq_mul, map_mul, hUz, zero_mul, add_zero,
      hUw, Finset.sum_add_distrib, Finset.sum_const_zero, value_deriv hZd hz] at h5
    rw [left_eq_add] at h5
    rw [← h5]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _


/-- Where `Z` is fixed and `b` moves by `δ`, a polynomial of `Z` and `b` moves by its derivative. -/
theorem value_derivation_aeval {x : E} {z β : Fin m → smoothGerm x}
    (hz : ∀ i, IsGermOf (z i) fun y => Z y i) (hβ : ∀ i, IsGermOf (β i) fun y => b y i)
    {U : Derivation ℂ (smoothGerm x) (smoothGerm x)} {δ : Fin m → ℂ}
    (hUz : ∀ a, value x (U (z a)) = 0) (hUβ : ∀ a, value x (U (β a)) = δ a)
    (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) :
    value x (U (aeval (Sum.elim z β) P)) = eval (Sum.elim (Z x) (b x)) (along δ P) := by
  rw [derivation_aeval, Fintype.sum_sum_type, along_apply]
  simp only [Sum.elim_inl, Sum.elim_inr, map_add, map_sum, map_mul, hUz, hUβ, mul_zero,
    Finset.sum_const_zero, zero_add, (isGermOf_aeval_sumElim hz hβ _).value_eq, eval_C]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- The second derivative along a vector. -/
theorem along_along (δ : Fin m → ℂ) (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) :
    along δ (along δ P) = ∑ a, ∑ e, C (δ a) * (C (δ e) *
      pderiv (.inr a) (pderiv (.inr e) P)) := by
  rw [along_apply, along_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by rw [pderiv_C_mul]

/-- If the second derivatives along the vectors orthogonal to `Z` vanish everywhere, so do the third
ones. -/
theorem eval_along_along_along_eq_zero (hO : IsOpen O) (hZs : ContDiffOn ℝ ∞ Z O)
    (hbs : ContDiffOn ℝ ∞ b O) (hb : ∀ x ∈ O, b x ⬝ᵥ Z x = 1)
    (hstar : ∀ x ∈ O, ∀ δ : Fin m → ℂ, δ ⬝ᵥ Z x = 0 → ∃ v v' : E,
      fderiv ℝ Z x v + Complex.I • fderiv ℝ Z x v' = 0 ∧
        fderiv ℝ b x v + Complex.I • fderiv ℝ b x v' = δ) {P : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (h2 : ∀ x ∈ O, ∀ δ, δ ⬝ᵥ Z x = 0 →
      eval (Sum.elim (Z x) (b x)) (along δ (along δ P)) = 0) {x : E} (hx : x ∈ O) {δ : Fin m → ℂ}
    (hδ : δ ⬝ᵥ Z x = 0) : eval (Sum.elim (Z x) (b x)) (along δ (along δ (along δ P))) = 0 := by
  have hOx := hO.mem_nhds hx
  obtain ⟨v, v', hv, hv'⟩ := hstar x hx δ hδ
  have hZa : ∀ a, ContDiffAt ℝ ∞ (fun x => Z x a) x := contDiffAt_pi.1 (hZs.contDiffAt hOx)
  have hba : ∀ a, ContDiffAt ℝ ∞ (fun x => b x a) x := contDiffAt_pi.1 (hbs.contDiffAt hOx)
  let z : Fin m → smoothGerm x := fun a => smoothGerm.mk _ (hZa a)
  let β : Fin m → smoothGerm x := fun a => smoothGerm.mk _ (hba a)
  have hz : ∀ a, IsGermOf (z a) fun x => Z x a := fun a => isGermOf_mk _
  have hβ : ∀ a, IsGermOf (β a) fun x => b x a := fun a => isGermOf_mk _
  have hUz : ∀ a, value x (complexDeriv v v' (z a)) = 0 := fun a =>
    (value_complexDeriv ((hZs.contDiffAt hOx).differentiableAt (by simp)) hz v v' a).trans
      (congrFun hv a)
  have hUβ : ∀ a, value x (complexDeriv v v' (β a)) = δ a := fun a =>
    (value_complexDeriv ((hbs.contDiffAt hOx).differentiableAt (by simp)) hβ v v' a).trans
      (congrFun hv' a)
  let d : Fin m → smoothGerm x := fun a =>
    algebraMap ℂ _ (δ a) - (∑ e, δ e • z e) * β a
  have hd : ∀ a, IsGermOf (d a) fun y => δ a - (δ ⬝ᵥ Z y) * b y a := fun a =>
    .sub rfl ((IsGermOf.sum fun e _ => (hz e).smul (δ e)).mul (hβ a))
  have hδx : ∑ e, δ e * Z x e = 0 := hδ
  have hUd : ∀ a, value x (complexDeriv v v' (d a)) = 0 := fun a => by
    simp only [d, map_sub, Derivation.map_algebraMap, Derivation.leibniz, map_sum,
      Derivation.map_smul, map_add, map_smul, smul_eq_mul, map_mul, hUz, (hz _).value_eq, hδx]
    simp
  have key : ∑ a, ∑ e, d a * (d e * aeval (Sum.elim z β) (pderiv (.inr a) (pderiv (.inr e) P))) =
      0 := by
    refine (IsGermOf.sum fun a _ => IsGermOf.sum fun e _ => (hd a).mul ((hd e).mul
      (isGermOf_aeval_sumElim hz hβ _))).ext (f' := fun _ => 0) rfl ?_
    filter_upwards [hOx] with y hy
    have h3 := h2 y hy (fun a => δ a - (δ ⬝ᵥ Z y) * b y a) (by
      have h5 := sub_dotProduct δ ((δ ⬝ᵥ Z y) • b y) (Z y)
      rwa [smul_dotProduct, hb y hy, smul_eq_mul, mul_one, sub_self] at h5)
    simpa [along_along] using h3
  have h4 := congrArg (value x) (congrArg (complexDeriv v v') key)
  simp only [map_sum, Derivation.leibniz, map_add, smul_eq_mul, map_mul, hUd, mul_zero, add_zero,
    value_derivation_aeval hz hβ hUz hUβ, (hd _).value_eq, map_zero, hδ, zero_mul, sub_zero] at h4
  rw [along_along δ P, ← h4]
  simp only [map_sum, Derivation.leibniz, along_C, smul_eq_mul, mul_zero, add_zero, map_mul, eval_C]


/-- The second derivatives of the bracket of the symbols of two commuting variations, plus twice the
pairing times the symbol of `r`, vanish along the vectors orthogonal to `Z`. -/
theorem eval_along_along_eq_zero (hO : IsOpen O) {q' r : Fin m → Fin m → MvPolynomial (Fin m) ℂ}
    {c' : E → Fin m → ℂ} {μ' : E → ℂ} (h : IsVariation q Z b O c μ)
    (h' : IsVariation q' Z b O c' μ')
    (hq : ∀ a e, q a e = q e a) (hq2 : ∀ a e, (q a e).IsHomogeneous 2)
    (hq' : ∀ a e, q' a e = q' e a) (hq2' : ∀ a e, (q' a e).IsHomogeneous 2)
    (hr : ∀ a e, r a e = r e a)
    (hZs : ContDiffOn ℝ ∞ Z O) (hbs : ContDiffOn ℝ ∞ b O) (hb : ∀ x ∈ O, b x ⬝ᵥ Z x = 1)
    (hcomm : ∀ x ∈ O, ∃ l : ℂ, ∀ a, ∑ e, eval (Z x) (r a e) * b x e +
        (∑ e, (∑ d, eval (Z x) (pderiv d (q' a e)) * velocity q Z b μ x d) * b x e +
          ∑ e, eval (Z x) (q' a e) * c x e + μ' x * velocity q Z b μ x a) -
        (∑ e, (∑ d, eval (Z x) (pderiv d (q a e)) * velocity q' Z b μ' x d) * b x e +
          ∑ e, eval (Z x) (q a e) * c' x e + μ x * velocity q' Z b μ' x a) = l * Z x a)
    {x : E} (hx : x ∈ O)
    (hspan : ∀ β : Fin m → ℂ, β ⬝ᵥ Z x = 0 → (∀ v, β ⬝ᵥ fderiv ℝ Z x v = 0) → β = 0)
    (hstar : ∀ δ : Fin m → ℂ, δ ⬝ᵥ Z x = 0 → ∃ v v' : E,
      fderiv ℝ Z x v + Complex.I • fderiv ℝ Z x v' = 0 ∧
        fderiv ℝ b x v + Complex.I • fderiv ℝ b x v' = δ) {δ : Fin m → ℂ} (hδ : δ ⬝ᵥ Z x = 0) :
    eval (Sum.elim (Z x) (b x)) (along δ (along δ
      (bracket (symbol q) (symbol q') + 2 • (symbol r * pairing (Fin m))))) = 0 := by
  set P := bracket (symbol q) (symbol q') + 2 • (symbol r * pairing (Fin m)) with hP
  have hOx := hO.mem_nhds hx
  obtain ⟨v, v', hv, hv'⟩ := hstar δ hδ
  have hZa : ∀ a, ContDiffAt ℝ ∞ (fun x => Z x a) x := contDiffAt_pi.1 (hZs.contDiffAt hOx)
  have hba : ∀ a, ContDiffAt ℝ ∞ (fun x => b x a) x := contDiffAt_pi.1 (hbs.contDiffAt hOx)
  let z : Fin m → smoothGerm x := fun a => smoothGerm.mk _ (hZa a)
  let β : Fin m → smoothGerm x := fun a => smoothGerm.mk _ (hba a)
  have hz : ∀ a, IsGermOf (z a) fun x => Z x a := fun a => isGermOf_mk _
  have hβ : ∀ a, IsGermOf (β a) fun x => b x a := fun a => isGermOf_mk _
  have hUz : ∀ a, value x (complexDeriv v v' (z a)) = 0 := fun a =>
    (value_complexDeriv ((hZs.contDiffAt hOx).differentiableAt (by simp)) hz v v' a).trans
      (congrFun hv a)
  have hUβ : ∀ a, value x (complexDeriv v v' (β a)) = δ a := fun a =>
    (value_complexDeriv ((hbs.contDiffAt hOx).differentiableAt (by simp)) hβ v v' a).trans
      (congrFun hv' a)
  have hrem : ∀ {q c μ}, IsVariation q Z b O c μ → ∀ a,
      ContDiffAt ℝ ∞ (fun x => remainder q Z b c μ x a) x := fun {q c μ} h a =>
    ((contDiffAt_pi.1 (h.contDiffOn.contDiffAt hOx) a).add
      ((isGermOf_aeval_sumElim hz hβ _).contDiffAt.div_const 2)).add
        ((h.contDiffOn_scalar.contDiffAt hOx).mul (hba a))
  let γ : Fin m → smoothGerm x := fun a => smoothGerm.mk _ (hrem h a)
  let γ' : Fin m → smoothGerm x := fun a => smoothGerm.mk _ (hrem h' a)
  have hγ : ∀ a, IsGermOf (γ a) fun x => remainder q Z b c μ x a := fun a => isGermOf_mk _
  have hγ' : ∀ a, IsGermOf (γ' a) fun x => remainder q' Z b c' μ' x a := fun a => isGermOf_mk _
  have hUγ : ∀ a, value x (complexDeriv v v' (γ a)) = 0 :=
    h.value_eq_zero hO hq hq2 hZs hbs hb hx hspan hv hγ
  have hUγ' : ∀ a, value x (complexDeriv v v' (γ' a)) = 0 :=
    h'.value_eq_zero hO hq' hq2' hZs hbs hb hx hspan hv hγ'
  have hUq : ∀ p : MvPolynomial (Fin m) ℂ, value x (complexDeriv v v' (aeval z p)) = 0 :=
      fun p => by
    simp only [derivation_aeval, map_sum, map_mul, hUz, mul_zero, Finset.sum_const_zero]
  let G : Fin m → smoothGerm x := fun a => aeval (Sum.elim z β) (pderiv (.inr a) P) +
    4 * (∑ e, aeval z (q' a e) * γ e - ∑ e, aeval z (q a e) * γ' e)
  have hG : ∀ a, IsGermOf (G a) fun y => eval (Sum.elim (Z y) (b y)) (pderiv (.inr a) P) +
      4 * (∑ e, eval (Z y) (q' a e) * remainder q Z b c μ y e -
        ∑ e, eval (Z y) (q a e) * remainder q' Z b c' μ' y e) := fun a =>
    (isGermOf_aeval_sumElim hz hβ _).add (.mul rfl
      ((IsGermOf.sum fun e _ => (isGermOf_aeval hz _).mul (hγ e)).sub
        (IsGermOf.sum fun e _ => (isGermOf_aeval hz _).mul (hγ' e))))
  have key : ∀ a, G a = (∑ e, β e * G e) * z a := fun a => by
    refine (hG a).ext ((IsGermOf.sum fun e _ => (hβ e).mul (hG e)).mul (hz a)) ?_
    filter_upwards [hOx] with y hy
    obtain ⟨l, hl⟩ := hcomm y hy
    have h3 : ∀ a, eval (Sum.elim (Z y) (b y)) (pderiv (.inr a) P) +
        4 * (∑ e, eval (Z y) (q' a e) * remainder q Z b c μ y e -
          ∑ e, eval (Z y) (q a e) * remainder q' Z b c' μ' y e) =
        (4 * l + 2 * eval (Sum.elim (Z y) (b y)) (symbol r)) * Z y a := fun a => by
      rw [hP, eval_pderiv_inr_cubic hq2 hq2' hq hq' hr (hb y hy) (fun d => rfl) (fun d => rfl) a
        (hl a)]
      exact sub_add_cancel _ _
    simp only [h3, mul_left_comm (b y _), ← Finset.mul_sum]
    rw [show ∑ e, b y e * Z y e = 1 from hb y hy, mul_one]
  have h4 : ∀ a, eval (Sum.elim (Z x) (b x)) (along δ (pderiv (.inr a) P)) =
      value x (complexDeriv v v' (∑ e, β e * G e)) * Z x a := fun a => by
    have h5 := congrArg (value x) (congrArg (complexDeriv v v') (key a))
    have h6 : complexDeriv v v' (4 : smoothGerm x) = 0 := Derivation.map_natCast _ 4
    simp only [G, map_add, map_sub, Derivation.leibniz, smul_eq_mul, map_mul, map_sum, h6, mul_zero,
      add_zero, value_derivation_aeval hz hβ hUz hUβ, hUγ, hUγ', hUq, hUz, Finset.sum_const_zero,
      sub_zero, zero_add, (hz _).value_eq] at h5 ⊢
    rw [h5, mul_comm]
  rw [along_apply δ P, map_sum, map_sum]
  simp only [Derivation.leibniz, along_C, smul_eq_mul, mul_zero, add_zero, map_mul, eval_C, h4]
  have h7 : ∑ a, δ a * Z x a = 0 := hδ
  rw [← mul_zero (value x (complexDeriv v v' (∑ e, β e * G e))), ← h7, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _

/-- **The Poisson identity at a point**: for a family of maps `Z y` to `ℂ ^ m` with covectors `b`,
`⟨b, Z⟩ = 1`, for which the one-form `⟨b, dZ⟩` along the fibres does not depend on the parameter
`y`, and whose derivatives in the parameters are given by the tensors `q`, up to multiples of `Z`,
the bracket of the symbols of two of the tensors is their exterior derivative, up to the square of
the pairing. -/
theorem exists_eval_bracket_symbol {N : ℕ}
    {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}
    {W : Set (EuclideanSpace ℝ (Fin N))} (hW : IsOpen W) {O : Set E} (hO : IsOpen O)
    (hq2 : ∀ y ∈ W, ∀ i a e, (q y i a e).IsHomogeneous 2)
    (hqs : ∀ i a e s, ContDiffOn ℝ ∞ (fun y => (q y i a e).coeff s) W)
    (hqt : ∀ y ∈ W, ∀ i a e, q y i a e = q y i e a)
    {Z b : EuclideanSpace ℝ (Fin N) × E → Fin m → ℂ} (hZ : ContDiffOn ℝ ∞ Z (W ×ˢ O))
    (hb : ContDiffOn ℝ ∞ b (W ×ˢ O)) (hbZ : ∀ y ∈ W, ∀ x ∈ O, b (y, x) ⬝ᵥ Z (y, x) = 1)
    {ϑ : E → E → ℂ} (hϑ : ∀ y ∈ W, ∀ x ∈ O, ∀ v, b (y, x) ⬝ᵥ fderiv ℝ Z (y, x) (0, v) = ϑ x v)
    (hi : ∀ y ∈ W, ∀ x ∈ O, ∀ i, ∃ μ : ℂ, fderiv ℝ Z (y, x) (EuclideanSpace.single i 1, 0) =
      (Matrix.of fun a e => eval (Z (y, x)) (q y i a e)) *ᵥ b (y, x) + μ • Z (y, x))
    (hspan : ∀ y ∈ W, ∀ x ∈ O, ∀ β : Fin m → ℂ, β ⬝ᵥ Z (y, x) = 0 →
      (∀ v, β ⬝ᵥ fderiv ℝ Z (y, x) (0, v) = 0) → β = 0)
    (hstar : ∀ y ∈ W, ∀ x ∈ O, ∀ δ : Fin m → ℂ, δ ⬝ᵥ Z (y, x) = 0 → ∃ v v' : E,
      fderiv ℝ Z (y, x) (0, v) + Complex.I • fderiv ℝ Z (y, x) (0, v') = 0 ∧
        fderiv ℝ b (y, x) (0, v) + Complex.I • fderiv ℝ b (y, x) (0, v') = δ)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ W) {x : E} (hx : x ∈ O) {i j : Fin N}
    {r : Fin m → Fin m → MvPolynomial (Fin m) ℂ}
    (hr : ∀ a e s, (r a e).coeff s =
      deriv (fun t : ℝ => (q (y + t • EuclideanSpace.single i 1) j a e).coeff s) 0 -
        deriv (fun t : ℝ => (q (y + t • EuclideanSpace.single j 1) i a e).coeff s) 0) :
    ∃ w : Fin m → ℂ, ∀ β : Fin m → ℂ, eval (Sum.elim (Z (y, x)) β)
      (bracket (symbol (q y i)) (symbol (q y j)) + 2 • (symbol r * pairing (Fin m))) =
        (β ⬝ᵥ Z (y, x)) ^ 2 * (β ⬝ᵥ w) := by
  have h : ∀ i, IsVariation (q y i) (fun x => Z (y, x)) (fun x => b (y, x)) O
      (fun x => fderiv ℝ b (y, x) (EuclideanSpace.single i 1, 0))
      fun x => scalarPart q Z b i (y, x) := fun i =>
    isVariation hW hO hZ hb hbZ hϑ hy fun x hx => hi y hy x hx i
  have hvel : ∀ i, ∀ x ∈ O, ∀ a, velocity (q y i) (fun x => Z (y, x)) (fun x => b (y, x))
      (fun x => scalarPart q Z b i (y, x)) x a =
        fderiv ℝ Z (y, x) (EuclideanSpace.single i 1, 0) a := fun i x hx a => by
    obtain ⟨μ, hμ⟩ := hi y hy x hx i
    rw [velocity, scalarPart, hμ, dotProduct_add, dotProduct_smul, hbZ y hy x hx]
    simp [mulVec, dotProduct]
  have hmem : ∀ x ∈ O, (y, x) ∈ W ×ˢ O := fun x hx => ⟨hy, hx⟩
  have hfib : ContDiffOn ℝ ∞ (fun x : E => (y, x)) O := contDiffOn_const.prodMk contDiffOn_id
  have hZs : ContDiffOn ℝ ∞ (fun x => Z (y, x)) O := hZ.comp hfib hmem
  have hbs : ContDiffOn ℝ ∞ (fun x => b (y, x)) O := hb.comp hfib hmem
  have hfd : ∀ {f : EuclideanSpace ℝ (Fin N) × E → Fin m → ℂ}, ContDiffOn ℝ ∞ f (W ×ˢ O) →
      ∀ x ∈ O, ∀ v, fderiv ℝ (fun x => f (y, x)) x v = fderiv ℝ f (y, x) (0, v) :=
    fun {f} hf x hx v => by
      have h1 := ((hf.contDiffAt ((hW.prod hO).mem_nhds (hmem x hx))).differentiableAt
        (by simp)).hasFDerivAt
      exact congrArg (fun L : E →L[ℝ] Fin m → ℂ => L v)
        (h1.comp x (hasFDerivAt_prodMk_right y x)).fderiv
  have hqr : ∀ a e, r a e = r e a := fun a e => by
    have hev : ∀ w : EuclideanSpace ℝ (Fin N), ∀ᶠ t : ℝ in 𝓝 0, y + t • w ∈ W := fun w =>
      (Continuous.tendsto' (by fun_prop) _ _ (by simp) :
        Tendsto (fun t : ℝ => y + t • w) (𝓝 0) (𝓝 y)).eventually (hW.mem_nhds hy)
    ext s
    rw [hr, hr]
    refine congrArg₂ (· - ·) (EventuallyEq.deriv_eq ?_) (EventuallyEq.deriv_eq ?_)
    · filter_upwards [hev _] with t ht using by rw [hqt _ ht]
    · filter_upwards [hev _] with t ht using by rw [hqt _ ht]
  have hst : ∀ x ∈ O, ∀ δ : Fin m → ℂ, δ ⬝ᵥ Z (y, x) = 0 → ∃ v v' : E,
      fderiv ℝ (fun x => Z (y, x)) x v + Complex.I • fderiv ℝ (fun x => Z (y, x)) x v' = 0 ∧
        fderiv ℝ (fun x => b (y, x)) x v + Complex.I • fderiv ℝ (fun x => b (y, x)) x v' = δ :=
    fun x hx δ hδ => by
      simpa only [hfd hZ x hx, hfd hb x hx] using hstar y hy x hx δ hδ
  have h2 : ∀ x ∈ O, ∀ δ : Fin m → ℂ, δ ⬝ᵥ Z (y, x) = 0 →
      eval (Sum.elim (Z (y, x)) (b (y, x))) (along δ (along δ
        (bracket (symbol (q y i)) (symbol (q y j)) + 2 • (symbol r * pairing (Fin m))))) = 0 :=
    fun x hx δ hδ => eval_along_along_eq_zero hO (h i) (h j) (hqt y hy i) (hq2 y hy i) (hqt y hy j)
      (hq2 y hy j) hqr hZs hbs (hbZ y hy) (fun x hx => by
        simpa only [hvel _ x hx] using exists_commutator hW hO hq2 hqs hZ hb hbZ hi hy hr hx) hx
      (by simpa only [hfd hZ x hx] using hspan y hy x hx) (hst x hx) hδ
  exact exists_eval_eq_sq_mul (bracket_add_mem_cubicForms (hqt y hy i) (hqt y hy j) r)
    (hbZ y hy x hx) (h2 x hx) fun δ hδ =>
      eval_along_along_along_eq_zero hO hZs hbs (hbZ y hy) hst h2 hx hδ

end FurtherTheory.Faithful.SecondOrder
