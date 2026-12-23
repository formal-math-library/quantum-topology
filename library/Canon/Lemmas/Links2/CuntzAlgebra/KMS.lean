/-
KMS states of the Cuntz algebras.
-/
import Canon.Lemmas.Links2.CuntzAlgebra.Monomials
import Canon.Published2.KMSState
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# KMS states of the Cuntz algebras

For the gauge action with the weights `w` on the Cuntz algebra of two or more letters, a state `φ`
is a KMS state at the inverse temperature `β` exactly when `φ (s μ * star (s ν))` is `exp (-β w μ)`
for `μ = ν` and `0` for two different words. Such a state exists exactly when the numbers
`exp (-β w i)` add up to one.
-/

noncomputable section

open scoped ComplexOrder

namespace Published2

/-- A state of a C*-algebra is continuous. -/
theorem continuous_of_isState {A : Type*} [CStarAlgebra A] {φ : A →ₗ[ℂ] ℂ}
    (h : CStarAlgebra.IsState φ) : Continuous φ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let ψ : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ φ fun x hx => by
    obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hx
    exact h.apply_star_mul_self_nonneg y
  exact map_continuous ψ

/-- A state of a C*-algebra has norm at most one. -/
theorem norm_apply_le_of_isState {A : Type*} [CStarAlgebra A] {φ : A →ₗ[ℂ] ℂ}
    (h : CStarAlgebra.IsState φ) (x : A) : ‖φ x‖ ≤ ‖x‖ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let ψ : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ φ fun x hx => by
    obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hx
    exact h.apply_star_mul_self_nonneg y
  have h1 (y : A) : ‖ψ.toPreGNS y‖ ≤ ‖y‖ := by
    have h2 := congrArg norm (ψ.preGNS_norm_sq (ψ.toPreGNS y))
    have h3 := ψ.norm_apply_le_of_nonneg (star y * y) (star_mul_self_nonneg y)
    have h4 : ψ 1 = 1 := h.apply_one
    rw [h4, norm_one, one_mul, CStarRing.norm_star_mul_self] at h3
    rw [ψ.ofPreGNS_toPreGNS] at h2
    have h5 : ‖((‖ψ.toPreGNS y‖ : ℂ) ^ 2)‖ = ‖ψ.toPreGNS y‖ ^ 2 := by simp
    rw [h5] at h2
    nlinarith [norm_nonneg (ψ.toPreGNS y), norm_nonneg y]
  have h6 := norm_inner_le_norm (𝕜 := ℂ) (ψ.toPreGNS 1) (ψ.toPreGNS x)
  rw [ψ.preGNS_inner_def, ψ.ofPreGNS_toPreGNS, ψ.ofPreGNS_toPreGNS, star_one, one_mul] at h6
  have h7 : ‖ψ.toPreGNS 1‖ ≤ 1 := by
    have h2 := congrArg norm (ψ.preGNS_norm_sq (ψ.toPreGNS 1))
    have h4 : ψ 1 = 1 := h.apply_one
    rw [ψ.ofPreGNS_toPreGNS, star_one, one_mul, h4] at h2
    have h5 : ‖((‖ψ.toPreGNS 1‖ : ℂ) ^ 2)‖ = ‖ψ.toPreGNS 1‖ ^ 2 := by simp
    rw [h5, norm_one] at h2
    nlinarith [norm_nonneg (ψ.toPreGNS 1)]
  calc ‖φ x‖ ≤ ‖ψ.toPreGNS 1‖ * ‖ψ.toPreGNS x‖ := h6
    _ ≤ 1 * ‖x‖ := mul_le_mul h7 (h1 x) (norm_nonneg _) zero_le_one
    _ = ‖x‖ := one_mul _

namespace CuntzAlgebra

universe u

variable {ι : Type u} [Fintype ι] {w : ι → ℝ} {β : ℝ} {φ : CuntzAlgebra ι →ₗ[ℂ] ℂ}

/-- For a KMS state a homogeneous element may be moved to the other side. -/
theorem apply_mul_of_isKMSState (h : IsKMSState (gaugeAction w) β φ) {k : ℝ} {b : CuntzAlgebra ι}
    (hb : b ∈ spectralSubspace w k) (a : CuntzAlgebra ι) :
    φ (b * a) = Real.exp (-(β * k)) * φ (a * b) := by
  have h1 := h.apply_mul (b := b) (f := fun z => Complex.exp (Complex.I * (z * k)) • b)
    (by fun_prop) (fun t => ?_) a
  · rw [← h1, mul_smul_comm, map_smul, smul_eq_mul]
    congr 1
    push_cast
    congr 1
    ring_nf
    rw [Complex.I_sq]
    ring
  · rw [hb t, Circle.coe_exp]
    push_cast
    ring_nf

/-- At a KMS state the numbers `exp (-β w i)` add up to one. -/
theorem sum_exp_of_isKMSState (h : IsKMSState (gaugeAction w) β φ) :
    ∑ i, Real.exp (-(β * w i)) = 1 := by
  have h1 := h.isState.apply_one
  rw [← isCuntzFamily_gen.sum_mul_star, map_sum] at h1
  simp only [apply_mul_of_isKMSState h (gen_mem_spectralSubspace w _),
    isCuntzFamily_gen.star_mul_self, h.isState.apply_one, mul_one] at h1
  exact_mod_cast h1

/-- If the numbers `exp (-β w i)` add up to one for two or more letters, the weights are positive in
the units of the temperature. -/
theorem mul_weight_pos [Nontrivial ι] (h : ∑ i, Real.exp (-(β * w i)) = 1) (i : ι) :
    0 < β * w i := by
  classical
  obtain ⟨j, hj⟩ := exists_ne i
  have h1 := Finset.add_sum_erase _ (fun i => Real.exp (-(β * w i))) (Finset.mem_univ i)
  have h2 := Finset.single_le_sum (f := fun i => Real.exp (-(β * w i)))
    (fun i _ => (Real.exp_pos _).le) (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  have h3 := Real.exp_pos (-(β * w j))
  have h4 : Real.exp (-(β * w i)) < 1 := by
    linarith
  rw [Real.exp_lt_one_iff] at h4
  linarith

theorem mul_weight_sum_pos [Nontrivial ι] (h : ∑ i, Real.exp (-(β * w i)) = 1) {μ : List ι}
    (hμ : μ ≠ []) : 0 < β * (μ.map w).sum := by
  induction μ with
  | nil => exact (hμ rfl).elim
  | cons i μ ih =>
    rw [List.map_cons, List.sum_cons, mul_add]
    rcases eq_or_ne μ [] with rfl | h1
    · simpa using mul_weight_pos h i
    · exact add_pos (mul_weight_pos h i) (ih h1)

/-- The values of a KMS state. -/
theorem apply_monomial_of_isKMSState [Nontrivial ι] [DecidableEq ι]
    (h : IsKMSState (gaugeAction w) β φ) (μ ν : List ι) :
    φ ((μ.map gen).prod * star (ν.map gen).prod) =
      if μ = ν then (Real.exp (-(β * (μ.map w).sum)) : ℂ) else 0 := by
  have h0 := sum_exp_of_isKMSState h
  have h1 {k : ℝ} (hk : β * k ≠ 0) {b : CuntzAlgebra ι} (hb : b ∈ spectralSubspace w k) :
      φ b = 0 := by
    have h2 := apply_mul_of_isKMSState h hb 1
    rw [mul_one, one_mul] at h2
    have h3 : (1 - Real.exp (-(β * k)) : ℂ) * φ b = 0 := by rw [sub_mul, one_mul, ← h2, sub_self]
    refine (mul_eq_zero.1 h3).resolve_left fun h4 => hk ?_
    have h5 : Real.exp (-(β * k)) = 1 := by exact_mod_cast (sub_eq_zero.1 h4).symm
    rw [Real.exp_eq_one_iff] at h5
    linarith
  have h2 : ∀ μ ν : List ι,
      φ (star (ν.map gen).prod * (μ.map gen).prod) = if μ = ν then 1 else 0 := by
    intro μ
    induction μ with
    | nil =>
      rintro (_ | ⟨j, ν⟩)
      · simpa using h.isState.apply_one
      · rw [List.map_nil, List.prod_nil, mul_one, if_neg (List.cons_ne_nil _ _).symm]
        refine h1 ?_ (star_mem_spectralSubspace (prod_mem_spectralSubspace w _))
        rw [mul_neg, neg_ne_zero]
        exact (mul_weight_sum_pos h0 (List.cons_ne_nil j ν)).ne'
    | cons i μ ih =>
      rintro (_ | ⟨j, ν⟩)
      · rw [List.map_nil, List.prod_nil, star_one, one_mul, if_neg (List.cons_ne_nil _ _)]
        exact h1 (mul_weight_sum_pos h0 (List.cons_ne_nil i μ)).ne' (prod_mem_spectralSubspace w _)
      · rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, star_mul, mul_assoc,
          ← mul_assoc (star (gen j))]
        rcases eq_or_ne j i with rfl | hij
        · rw [isCuntzFamily_gen.star_mul_self, one_mul, ih ν]
          simp
        · rw [isCuntzFamily_gen.star_mul_of_ne hij, zero_mul, mul_zero, map_zero,
            if_neg fun e => hij (List.cons.inj e).1.symm]
  rw [apply_mul_of_isKMSState h (prod_mem_spectralSubspace w μ), h2]
  split_ifs <;> simp

/-- A continuous functional is determined by its values at the monomials. -/
theorem ext_of_monomial {φ ψ : CuntzAlgebra ι →ₗ[ℂ] ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : ∀ μ ν : List ι, φ ((μ.map gen).prod * star (ν.map gen).prod) =
      ψ ((μ.map gen).prod * star (ν.map gen).prod)) : φ = ψ := by
  refine DFunLike.coe_injective (Continuous.ext_on dense_monomialSpan hφ hψ
    (LinearMap.eqOn_span ?_))
  rintro _ ⟨μ, ν, -, rfl⟩
  exact h μ ν

/-- A state with the values of a KMS state at the monomials. -/
def HasKMSValues [DecidableEq ι] (w : ι → ℝ) (β : ℝ) (φ : CuntzAlgebra ι →ₗ[ℂ] ℂ) : Prop :=
  ∀ μ ν : List ι, φ ((μ.map gen).prod * star (ν.map gen).prod) =
    if μ = ν then (Real.exp (-(β * (μ.map w).sum)) : ℂ) else 0

section Converse

variable [DecidableEq ι] (hφ : Continuous φ) (h : HasKMSValues w β φ)

include hφ h

theorem HasKMSValues.gen_mul (i : ι) (x : CuntzAlgebra ι) :
    φ (gen i * x) = Real.exp (-(β * w i)) * φ (x * gen i) := by
  refine LinearMap.congr_fun (f := φ ∘ₗ LinearMap.mulLeft ℂ (gen i))
    (g := (Real.exp (-(β * w i)) : ℂ) • φ ∘ₗ LinearMap.mulRight ℂ (gen i))
    (ext_of_monomial (hφ.comp (continuous_const_mul _))
      ((hφ.comp (continuous_mul_const _)).const_smul _) fun μ ν => ?_) x
  change φ (gen i * (_ * _)) = (Real.exp (-(β * w i)) : ℂ) * φ (_ * _ * gen i)
  rw [← mul_assoc, ← List.prod_cons, ← List.map_cons, h, mul_assoc]
  rcases ν with _ | ⟨j, ν⟩
  · have h1 : (μ.map gen).prod * (star ([].map gen).prod * gen i) =
        ((μ ++ [i]).map gen).prod * star (([] : List ι).map gen).prod := by simp
    rw [h1, h, if_neg (List.cons_ne_nil _ _), if_neg (by simp), mul_zero]
  · rw [List.map_cons (f := gen), List.prod_cons, star_mul, mul_assoc]
    rcases eq_or_ne j i with rfl | hij
    · rw [isCuntzFamily_gen.star_mul_self, mul_one, h]
      simp only [List.cons.injEq, true_and, List.map_cons, List.sum_cons]
      split_ifs
      · rw [← Complex.ofReal_mul, ← Real.exp_add]
        ring_nf
      · rw [mul_zero]
    · rw [isCuntzFamily_gen.star_mul_of_ne hij, mul_zero, mul_zero, map_zero, mul_zero,
        if_neg fun e => hij (List.cons.inj e).1.symm]

theorem HasKMSValues.star_gen_mul (i : ι) (x : CuntzAlgebra ι) :
    φ (star (gen i) * x) = Real.exp (β * w i) * φ (x * star (gen i)) := by
  refine LinearMap.congr_fun (f := φ ∘ₗ LinearMap.mulLeft ℂ (star (gen i)))
    (g := (Real.exp (β * w i) : ℂ) • φ ∘ₗ LinearMap.mulRight ℂ (star (gen i)))
    (ext_of_monomial (hφ.comp (continuous_const_mul _))
      ((hφ.comp (continuous_mul_const _)).const_smul _) fun μ ν => ?_) x
  change φ (star (gen i) * (_ * _)) = (Real.exp (β * w i) : ℂ) * φ (_ * _ * star (gen i))
  rw [mul_assoc _ _ (star (gen i)), ← star_mul, ← List.prod_cons, ← List.map_cons, h, ← mul_assoc]
  rcases μ with _ | ⟨j, μ⟩
  · have h1 : star (gen i) * ([].map gen).prod * star (ν.map gen).prod =
        (([] : List ι).map gen).prod * star ((ν ++ [i]).map gen).prod := by simp
    rw [h1, h, if_neg (by simp), if_neg (List.cons_ne_nil _ _).symm, mul_zero]
  · rw [List.map_cons (f := gen), List.prod_cons, ← mul_assoc]
    rcases eq_or_ne i j with rfl | hij
    · rw [isCuntzFamily_gen.star_mul_self, one_mul, h]
      simp only [List.cons.injEq, true_and, List.map_cons, List.sum_cons]
      split_ifs
      · rw [← Complex.ofReal_mul, ← Real.exp_add]
        ring_nf
      · rw [mul_zero]
    · rw [isCuntzFamily_gen.star_mul_of_ne hij, zero_mul, zero_mul, map_zero,
        if_neg fun e => hij (List.cons.inj e).1.symm, mul_zero]

theorem HasKMSValues.monomial_mul (μ ν : List ι) (x : CuntzAlgebra ι) :
    φ ((μ.map gen).prod * star (ν.map gen).prod * x) =
      Real.exp (-(β * ((μ.map w).sum - (ν.map w).sum))) *
        φ (x * ((μ.map gen).prod * star (ν.map gen).prod)) := by
  have h1 (μ : List ι) (x : CuntzAlgebra ι) : φ ((μ.map gen).prod * x) =
      Real.exp (-(β * (μ.map w).sum)) * φ (x * (μ.map gen).prod) := by
    induction μ generalizing x with
    | nil => simp
    | cons i μ ih =>
      rw [List.map_cons, List.prod_cons, mul_assoc, h.gen_mul hφ, mul_assoc, ih, ← mul_assoc,
        ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, List.map_cons, List.sum_cons]
      ring_nf
  have h2 (ν : List ι) (x : CuntzAlgebra ι) : φ (star (ν.map gen).prod * x) =
      Real.exp (β * (ν.map w).sum) * φ (x * star (ν.map gen).prod) := by
    induction ν generalizing x with
    | nil => simp
    | cons i ν ih =>
      rw [List.map_cons, List.prod_cons, star_mul, mul_assoc, ih, mul_assoc, h.star_gen_mul hφ,
        ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, List.map_cons,
        List.sum_cons]
      ring_nf
  rw [mul_assoc, h1, mul_assoc, h2, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  ring_nf

theorem HasKMSValues.apply_gaugeAction (t : ℝ) (x : CuntzAlgebra ι) :
    φ (gaugeAction w t x) = φ x := by
  refine LinearMap.congr_fun (f := φ ∘ₗ (gaugeAction w t).toAlgHom.toLinearMap)
    (ext_of_monomial (hφ.comp (continuous_gaugeAction w t)) hφ fun μ ν => ?_) x
  change φ (gaugeAction w t _) = _
  rw [monomialSpan_le_spectralSubspace w _ (monomial_mem μ ν) t, map_smul, h]
  split_ifs with h1
  · simp [h1]
  · simp

end Converse

/-- A state with the values of a KMS state at the monomials is a KMS state. -/
theorem isKMSState_of_hasKMSValues [DecidableEq ι] (hφ : CStarAlgebra.IsState φ)
    (h : HasKMSValues w β φ) : IsKMSState (gaugeAction w) β φ where
  map_zero := gaugeAction_zero w
  map_add := gaugeAction_add w
  continuous := continuous_gaugeAction_apply w
  isState := hφ
  apply_mul {b f} hf hb a := by
    have hc := continuous_of_isState hφ
    refine LinearMap.congr_fun (f := φ ∘ₗ LinearMap.mulRight ℂ (f (Complex.I * β)))
      (g := φ ∘ₗ LinearMap.mulLeft ℂ b) (ext_of_monomial (hc.comp (continuous_mul_const _))
        (hc.comp (continuous_const_mul _)) fun μ ν => ?_) a
    set m := (μ.map gen).prod * star (ν.map gen).prod with hm
    set d := (μ.map w).sum - (ν.map w).sum with hd
    change φ (m * f (Complex.I * β)) = φ (b * m)
    have h1 (t : ℝ) : φ (m * f t) = Complex.exp (-(Complex.I * t * d)) * φ (m * b) := by
      have h2 : m ∈ spectralSubspace w d := monomialSpan_le_spectralSubspace w d (monomial_mem μ ν)
      have h3 : gaugeAction w (-t) m = Complex.exp (-(Complex.I * t * d)) • m := by
        rw [h2 (-t), Circle.coe_exp]
        push_cast
        ring_nf
      rw [hb, ← h.apply_gaugeAction hc (-t), map_mul, h3, smul_mul_assoc, map_smul, smul_eq_mul,
        ← StarAlgHom.comp_apply, ← gaugeAction_add, neg_add_cancel, gaugeAction_zero]
      rfl
    have h4 : (fun z => φ (m * f z)) = fun z => Complex.exp (-(Complex.I * z * d)) * φ (m * b) := by
      let ψ : CuntzAlgebra ι →L[ℂ] ℂ := ⟨φ, hc⟩
      have h5 : Differentiable ℂ fun z => φ (m * f z) :=
        ψ.differentiable.comp (hf.const_mul m)
      have h6 : Differentiable ℂ fun z => Complex.exp (-(Complex.I * z * d)) * φ (m * b) := by
        fun_prop
      refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0) (fun z _ => h5.analyticAt z)
        (fun z _ => h6.analyticAt z) ?_
      have h7 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 1)) Filter.atTop
          (nhdsWithin 0 {0}ᶜ) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Filter.Eventually.of_forall fun n => one_div_ne_zero (Nat.cast_add_one_ne_zero n)⟩
      refine h7.frequently (Filter.Eventually.of_forall fun n => ?_).frequently
      have h8 := h1 (1 / ((n : ℝ) + 1))
      push_cast at h8
      exact h8
    rw [congrFun h4, h.monomial_mul hc, ← hm, ← hd, ← mul_assoc, Complex.ofReal_exp,
      ← Complex.exp_add]
    push_cast
    ring_nf
    simp

/-- The transfer operator on functionals: the sum of `exp (-β w i)` times
`x ↦ ψ (star (s i) * x * s i)`. -/
def transfer (w : ι → ℝ) (β : ℝ) (ψ : CuntzAlgebra ι →ₗ[ℂ] ℂ) : CuntzAlgebra ι →ₗ[ℂ] ℂ :=
  ∑ i, (Real.exp (-(β * w i)) : ℂ) •
    ψ ∘ₗ LinearMap.mulLeft ℂ (star (gen i)) ∘ₗ LinearMap.mulRight ℂ (gen i)

theorem transfer_apply (ψ : CuntzAlgebra ι →ₗ[ℂ] ℂ) (x : CuntzAlgebra ι) :
    transfer w β ψ x = ∑ i, (Real.exp (-(β * w i)) : ℂ) * ψ (star (gen i) * (x * gen i)) := by
  simp [transfer]

theorem isState_transfer (h : ∑ i, Real.exp (-(β * w i)) = 1) {ψ : CuntzAlgebra ι →ₗ[ℂ] ℂ}
    (hψ : CStarAlgebra.IsState ψ) : CStarAlgebra.IsState (transfer w β ψ) where
  apply_star_mul_self_nonneg a := by
    rw [transfer_apply]
    refine Finset.sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast (Real.exp_pos _).le) ?_
    have h1 := hψ.apply_star_mul_self_nonneg (a * gen i)
    rwa [star_mul, mul_assoc, ← mul_assoc (star a)] at h1
  apply_one := by
    rw [transfer_apply]
    simp only [one_mul, isCuntzFamily_gen.star_mul_self, hψ.apply_one, mul_one]
    exact_mod_cast h

/-- The transfer operator removes equal first letters of a monomial. -/
theorem transfer_gen_mul [DecidableEq ι] (ψ : CuntzAlgebra ι →ₗ[ℂ] ℂ) (i j : ι)
    (x : CuntzAlgebra ι) : transfer w β ψ (gen i * x * star (gen j)) =
      if i = j then (Real.exp (-(β * w i)) : ℂ) * ψ x else 0 := by
  rw [transfer_apply, Finset.sum_eq_single i]
  · rw [mul_assoc, mul_assoc, ← mul_assoc, isCuntzFamily_gen.star_mul_self, one_mul]
    split_ifs with hij
    · rw [hij, isCuntzFamily_gen.star_mul_self, mul_one]
    · rw [isCuntzFamily_gen.star_mul_of_ne (Ne.symm hij), mul_zero, map_zero, mul_zero]
  · intro l _ hl
    rw [mul_assoc, mul_assoc, ← mul_assoc, isCuntzFamily_gen.star_mul_of_ne hl, zero_mul, map_zero,
      mul_zero]
  · exact fun h => (h (Finset.mem_univ i)).elim

/-- The transfer operator turns a word. -/
theorem transfer_gen_mul' (ψ : CuntzAlgebra ι →ₗ[ℂ] ℂ) (i : ι) (x : CuntzAlgebra ι) :
    transfer w β ψ (gen i * x) = (Real.exp (-(β * w i)) : ℂ) * ψ (x * gen i) := by
  rw [transfer_apply, Finset.sum_eq_single i]
  · rw [mul_assoc, ← mul_assoc, isCuntzFamily_gen.star_mul_self, one_mul]
  · intro l _ hl
    rw [mul_assoc, ← mul_assoc, isCuntzFamily_gen.star_mul_of_ne hl, zero_mul, map_zero, mul_zero]
  · exact fun h => (h (Finset.mem_univ i)).elim

theorem transfer_mul_star (ψ : CuntzAlgebra ι →ₗ[ℂ] ℂ) (i : ι) (x : CuntzAlgebra ι) :
    transfer w β ψ (x * star (gen i)) =
      (Real.exp (-(β * w i)) : ℂ) * ψ (star (gen i) * x) := by
  rw [transfer_apply, Finset.sum_eq_single i]
  · rw [mul_assoc, isCuntzFamily_gen.star_mul_self, mul_one]
  · intro l _ hl
    rw [mul_assoc, isCuntzFamily_gen.star_mul_of_ne (Ne.symm hl), mul_zero, mul_zero, map_zero,
      mul_zero]
  · exact fun h => (h (Finset.mem_univ i)).elim

theorem isState_iterate_transfer (h : ∑ i, Real.exp (-(β * w i)) = 1)
    {ψ : CuntzAlgebra ι →ₗ[ℂ] ℂ} (hψ : CStarAlgebra.IsState ψ) (k : ℕ) :
    CStarAlgebra.IsState ((transfer w β)^[k] ψ) := by
  induction k with
  | zero => exact hψ
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact isState_transfer h ih

/-- The transfer operator makes the values at a nonempty word small. -/
theorem norm_iterate_transfer_le {r : ℝ} (hr : ∀ i, Real.exp (-(β * w i)) ≤ r) {ψ : CuntzAlgebra ι →ₗ[ℂ] ℂ}
    (hψ : CStarAlgebra.IsState ψ) (k : ℕ) {μ : List ι} (hμ : μ ≠ []) :
    ‖(transfer w β)^[k] ψ (μ.map gen).prod‖ ≤ r ^ k ∧
      ‖(transfer w β)^[k] ψ (star (μ.map gen).prod)‖ ≤ r ^ k := by
  have h1 (μ : List ι) : ‖((μ.map gen).prod : CuntzAlgebra ι)‖ ≤ 1 := by
    have h2 : star ((μ.map gen).prod : CuntzAlgebra ι) * (μ.map gen).prod = 1 := by
      induction μ with
      | nil => simp
      | cons i μ ih =>
        rw [List.map_cons, List.prod_cons, star_mul, mul_assoc, ← mul_assoc (star (gen i)),
          isCuntzFamily_gen.star_mul_self, one_mul, ih]
    have h3 := CStarRing.norm_star_mul_self (x := ((μ.map gen).prod : CuntzAlgebra ι))
    have h4 := CStarRing.norm_star_mul_self (x := (1 : CuntzAlgebra ι))
    rw [star_one, one_mul] at h4
    rw [h2] at h3
    nlinarith [norm_nonneg ((μ.map gen).prod : CuntzAlgebra ι), norm_nonneg (1 : CuntzAlgebra ι),
      sq_nonneg (‖(1 : CuntzAlgebra ι)‖ - 1)]
  induction k generalizing μ with
  | zero =>
    refine ⟨(norm_apply_le_of_isState hψ _).trans ((h1 μ).trans (pow_zero r).ge), ?_⟩
    refine (norm_apply_le_of_isState hψ _).trans ?_
    rw [norm_star]
    exact (h1 μ).trans (pow_zero r).ge
  | succ k ih =>
    obtain ⟨i, μ, rfl⟩ := List.exists_cons_of_ne_nil hμ
    have h2 := ih (μ := μ ++ [i]) (by simp)
    have h3 : ‖(Real.exp (-(β * w i)) : ℂ)‖ ≤ r := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hr i
    have h4 : 0 ≤ r := (norm_nonneg _).trans h3
    rw [Function.iterate_succ_apply', List.map_cons, List.prod_cons, star_mul, transfer_gen_mul',
      transfer_mul_star, ← star_mul, norm_mul, norm_mul, pow_succ']
    have h5 : ((μ.map gen).prod * gen i : CuntzAlgebra ι) = ((μ ++ [i]).map gen).prod := by simp
    rw [h5]
    exact ⟨mul_le_mul h3 h2.1 (norm_nonneg _) h4, mul_le_mul h3 h2.2 (norm_nonneg _) h4⟩

/-- Under the iterates of the transfer operator the values at the monomials converge to those of a
KMS state. -/
theorem tendsto_iterate_transfer [Nontrivial ι] [DecidableEq ι]
    (h : ∑ i, Real.exp (-(β * w i)) = 1) {ψ : CuntzAlgebra ι →ₗ[ℂ] ℂ}
    (hψ : CStarAlgebra.IsState ψ) (μ ν : List ι) :
    Filter.Tendsto (fun k => (transfer w β)^[k] ψ ((μ.map gen).prod * star (ν.map gen).prod))
      Filter.atTop (nhds (if μ = ν then (Real.exp (-(β * (μ.map w).sum)) : ℂ) else 0)) := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => Real.exp (-(β * w i))
  have h0 : Real.exp (-(β * w i₀)) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith [mul_weight_pos h i₀]
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le h0
  induction μ generalizing ν with
  | nil =>
    rcases ν with _ | ⟨j, ν⟩
    · simp [(isState_iterate_transfer h hψ _).apply_one]
    · rw [if_neg (List.cons_ne_nil _ _).symm]
      refine squeeze_zero_norm (fun k => ?_) h1
      simpa using! (norm_iterate_transfer_le hi₀ hψ k (List.cons_ne_nil j ν)).2
  | cons i μ ih =>
    rcases ν with _ | ⟨j, ν⟩
    · rw [if_neg (List.cons_ne_nil _ _)]
      refine squeeze_zero_norm (fun k => ?_) h1
      simpa using! (norm_iterate_transfer_le hi₀ hψ k (List.cons_ne_nil i μ)).1
    · rw [← Filter.tendsto_add_atTop_iff_nat 1]
      have h2 (k : ℕ) : (transfer w β)^[k + 1] ψ
          (((i :: μ).map gen).prod * star ((j :: ν).map gen).prod) =
          if i = j then (Real.exp (-(β * w i)) : ℂ) *
            (transfer w β)^[k] ψ ((μ.map gen).prod * star (ν.map gen).prod) else 0 := by
        rw [Function.iterate_succ_apply', ← transfer_gen_mul]
        simp only [List.map_cons, List.prod_cons, star_mul, mul_assoc]
      simp only [h2, List.cons.injEq]
      by_cases hij : i = j
      · simp only [hij, if_true, true_and]
        convert (ih ν).const_mul (Real.exp (-(β * w j)) : ℂ) using 2
        split_ifs
        · rw [← Complex.ofReal_mul, ← Real.exp_add, List.map_cons, List.sum_cons]
          ring_nf
        · rw [mul_zero]
      · simp [hij]

/-- If the numbers `exp (-β w i)` add up to one, for two or more letters, then there is a state with
the values of a KMS state, provided that there is any state. -/
theorem exists_hasKMSValues [Nontrivial ι] [DecidableEq ι] (h : ∑ i, Real.exp (-(β * w i)) = 1)
    {ψ : CuntzAlgebra ι →ₗ[ℂ] ℂ} (hψ : CStarAlgebra.IsState ψ) :
    ∃ φ : CuntzAlgebra ι →ₗ[ℂ] ℂ, CStarAlgebra.IsState φ ∧ HasKMSValues w β φ := by
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have h1 (x : CuntzAlgebra ι) :
      ∃ c : ℂ, Filter.Tendsto (fun k => (transfer w β)^[k] ψ x) U (nhds c) := by
    obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) ‖x‖).ultrafilter_le_nhds
      (U.map fun k => (transfer w β)^[k] ψ x) (by
        rw [Filter.le_principal_iff]
        refine Filter.mem_map.2 (Filter.univ_mem' fun k => ?_)
        simpa using norm_apply_le_of_isState (isState_iterate_transfer h hψ k) x)
    exact ⟨c, hc⟩
  choose φ hφ using h1
  refine ⟨{ toFun := φ
            map_add' := fun x y => ?_
            map_smul' := fun c x => ?_ }, ⟨fun a => ?_, ?_⟩, fun μ ν => ?_⟩
  · refine tendsto_nhds_unique (hφ (x + y)) ?_
    simpa only [map_add] using (hφ x).add (hφ y)
  · refine tendsto_nhds_unique (hφ (c • x)) ?_
    simpa only [map_smul, RingHom.id_apply] using (hφ x).const_smul c
  · exact ge_of_tendsto' (hφ _) fun k =>
      (isState_iterate_transfer h hψ k).apply_star_mul_self_nonneg a
  · refine tendsto_nhds_unique (hφ 1) ?_
    simp only [(isState_iterate_transfer h hψ _).apply_one]
    exact tendsto_const_nhds
  · exact tendsto_nhds_unique (hφ _)
      ((tendsto_iterate_transfer h hψ μ ν).mono_left Nat.hyperfilter_le_atTop)

end CuntzAlgebra

end Published2
