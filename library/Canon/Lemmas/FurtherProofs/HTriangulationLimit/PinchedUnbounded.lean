import Canon.Lemmas.FurtherProofs.HTriangulationLimit.Laplace
import Canon.Lemmas.FurtherProofs.HTriangulationLimit.PinchLimit
import Canon.Lemmas.FurtherProofs.HTriangulationLimit.PinchedValue
import Canon.Lemmas.FurtherProofs.HTriangulationLimit.PoleWeight

/-!
# Unbounded partition values of pinched triangulations

When the first angles `πa` of the two tetrahedra of a pinched triangulation tend to zero and the
other angles are fixed, the partition value grows like `1 / a`, unless an integral over the
remaining variables vanishes.  As a function of the third angles this integral is a Laplace
transform of a function without zeros, so it does not vanish for some angles near any given ones.

## Main results

* `FurtherProofs.HTriangulationLimit.IsPinched.exists_lt_norm`: the partition values are unbounded
  near each choice of angles for which only the first angles of the two tetrahedra vanish.
-/

noncomputable section

open Complex Filter MeasureTheory QuantisationTheory.FiveTwo QuantumTeichmuller
open scoped Real RealInnerProductSpace Topology

namespace FurtherProofs.HTriangulationLimit

variable {X : OrderedTriangulation}

/-- The weight of a tetrahedron is continuous. -/
theorem continuous_signedWeight {b : ℂ} (hb : IsParameter b) (ε : ℤˣ) {a : ℝ} (ha : 0 < a)
    (ha2 : a < 2) (c : ℝ) : Continuous (signedWeight b ε a c) := by
  have h1 : Continuous fun u => positiveWeight b a c u 0 := by
    have h0 : |a - 1| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have hd : Continuous fun u : ℝ => dilogAt b u (a - 1) :=
      continuous_iff_continuousAt.2 fun u => by
        refine ContinuousAt.comp (g := faddeevPhiC b)
          (hb.differentiableAt_faddeevPhiC ?_).continuousAt (by fun_prop)
        have : |halfWidth b * (a - 1)| < halfWidth b := by
          rw [abs_mul, abs_of_pos hb.halfWidth_pos]
          exact mul_lt_of_lt_one_right hb.halfWidth_pos h0
        simpa using this
    refine Continuous.div (by fun_prop) hd fun u => hb.dilogAt_ne_zero h0
  unfold signedWeight
  split_ifs
  · exact h1
  · exact continuous_conj.comp h1

/-- The weight of a tetrahedron has no zero. -/
theorem signedWeight_ne_zero {b : ℂ} (hb : IsParameter b) (ε : ℤˣ) {a : ℝ} (ha : 0 < a)
    (ha2 : a < 2) (c u : ℝ) : signedWeight b ε a c u ≠ 0 := by
  have h1 : positiveWeight b a c u 0 ≠ 0 :=
    div_ne_zero (exp_ne_zero _) (hb.dilogAt_ne_zero (by
      rw [abs_lt]
      constructor <;> linarith))
  unfold signedWeight
  split_ifs
  · exact h1
  · simpa using h1

/-- Changing the third angle multiplies the weight by an exponential and a constant. -/
theorem exists_signedWeight_add (b : ℂ) (ε : ℤˣ) (a c d : ℝ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ u : ℝ,
    signedWeight b ε a (c + d) u =
      κ * exp (2 * π * halfWidth b * d * u : ℝ) * signedWeight b ε a c u := by
  set w := weightPhase (2 * halfWidth b) a (c + d) - weightPhase (2 * halfWidth b) a c with hw
  have h1 : ∀ u : ℝ, positiveWeight b a (c + d) u 0 =
      exp (w * I) * exp (2 * π * halfWidth b * d * u : ℝ) * positiveWeight b a c u 0 := fun u => by
    rw [positiveWeight, positiveWeight, ← exp_add, mul_div_assoc', ← exp_add]
    congr 2
    rw [hw]
    push_cast
    ring
  unfold signedWeight
  split_ifs
  · exact ⟨_, exp_ne_zero _, h1⟩
  · refine ⟨starRingEnd ℂ (exp (w * I)), by simp, fun u => ?_⟩
    rw [h1, map_mul, map_mul, ← exp_conj (ofReal _), conj_ofReal]

variable {b : ℝ} (hb : 0 < b)
include hb

/-- The product of the weights of two tetrahedra of opposite signs with the same variable and the
same first angle is bounded by the kernel of two poles. -/
theorem exists_norm_pair_mul_le (ε : ℤˣ) {c c' : ℝ} (hc : 0 < c) (hc1 : c < 1) (hc' : 0 < c')
    (hc1' : c' < 1) :
    ∃ K κ a₀ : ℝ, 0 < K ∧ 0 < κ ∧ 0 < a₀ ∧ ∀ a, 0 < a → a ≤ a₀ → ∀ u : ℝ,
      ‖signedWeight b ε a c u * signedWeight b (-ε) a c' u‖ *
        (u ^ 2 + (halfWidth (b : ℂ) * a) ^ 2) ≤ K * Real.exp (-κ * |u|) := by
  obtain ⟨K, κ, a₀, hK, hκ, ha₀, h⟩ := exists_norm_positiveWeight_mul_le hb hc hc1
  obtain ⟨K', κ', a₀', hK', hκ', ha₀', h'⟩ := exists_norm_positiveWeight_mul_le hb hc' hc1'
  refine ⟨K * K', κ + κ', min a₀ a₀', mul_pos hK hK', add_pos hκ hκ', lt_min ha₀ ha₀',
    fun a ha ha1 u => ?_⟩
  have h1 := mul_le_mul (h a ha (ha1.trans (min_le_left _ _)) u)
    (h' a ha (ha1.trans (min_le_right _ _)) u) (by positivity) (by positivity)
  have h2 : ‖(u : ℂ) + (halfWidth (b : ℂ) * a : ℝ) * I‖ *
      ‖(u : ℂ) + (halfWidth (b : ℂ) * a : ℝ) * I‖ = u ^ 2 + (halfWidth (b : ℂ) * a) ^ 2 := by
    rw [← sq, ← normSq_eq_norm_sq, normSq_add_mul_I]
  rw [norm_mul, norm_signedWeight, norm_signedWeight, ← h2]
  refine le_of_eq_of_le (by ring) (h1.trans_eq ?_)
  rw [neg_add, add_mul, Real.exp_add]
  ring

/-- The rescaled product of the two weights tends to the kernel of two poles. -/
theorem exists_tendsto_pair (ε : ℤˣ) (c c' : ℝ) : ∃ C : ℂ, C ≠ 0 ∧ ∀ v : ℝ,
    Tendsto (fun a : ℝ => (a : ℂ) ^ 2 *
      (signedWeight b ε a c (a * v) * signedWeight b (-ε) a c' (a * v))) (𝓝[>] 0)
      (𝓝 (C * ((v ^ 2 + halfWidth (b : ℂ) ^ 2)⁻¹ : ℝ))) := by
  have key : ∀ c c' : ℝ, ∃ C : ℂ, C ≠ 0 ∧ ∀ v : ℝ, Tendsto (fun a : ℝ => (a : ℂ) ^ 2 *
      (positiveWeight b a c (a * v) 0 * starRingEnd ℂ (positiveWeight b a c' (a * v) 0))) (𝓝[>] 0)
      (𝓝 (C * ((v ^ 2 + halfWidth (b : ℂ) ^ 2)⁻¹ : ℝ))) := fun c c' => by
    obtain ⟨C, hC, h⟩ := exists_tendsto_positiveWeight hb c
    obtain ⟨C', hC', h'⟩ := exists_tendsto_positiveWeight hb c'
    refine ⟨C * starRingEnd ℂ C', mul_ne_zero hC (by simpa using hC'), fun v => ?_⟩
    refine (((h v).mul ((continuous_conj.tendsto _).comp (h' v))).congr fun a => ?_).trans_eq ?_
    · simp only [Function.comp_apply, map_mul, conj_ofReal]
      ring
    · congr 1
      have h2 : ((v : ℂ) + halfWidth (b : ℂ) * I) * ((v : ℂ) - halfWidth (b : ℂ) * I) =
          v ^ 2 + halfWidth (b : ℂ) ^ 2 := by
        linear_combination (-(halfWidth (b : ℂ) : ℂ) ^ 2) * I_sq
      simp only [map_mul, map_inv₀, map_add, conj_ofReal, conj_I, mul_neg, ← sub_eq_add_neg]
      push_cast
      rw [← h2, mul_inv]
      ring
  rcases Int.units_eq_one_or ε with rfl | rfl
  · obtain ⟨C, hC, h⟩ := key c c'
    exact ⟨C, hC, fun v => by simpa [signedWeight] using h v⟩
  · obtain ⟨C, hC, h⟩ := key c' c
    exact ⟨C, hC, fun v => by simpa [signedWeight, mul_comm] using h v⟩

omit hb

open Classical in
/-- The phase times the weights of all tetrahedra but `c` and `c'`, for the angles `β`. -/
def remainder (b : ℂ) (c c' : X.Tet) (β : X.Tet → Fin 3 → ℝ) (x : X.Face → ℝ) : ℂ :=
  exp (2 * π * I * phase X x) *
    ∏ t ∈ ({c, c'} : Finset X.Tet)ᶜ,
      signedWeight b (X.sign t) (β t 0 / π) (β t 2 / π) (difference X t x)

variable {c c' : X.Tet} {w : X.Face → ℝ}

/-- The integrand is the product of the weights of `c` and `c'` and the remainder. -/
theorem integrand_eq_mul_remainder {b : ℂ} (hb : IsParameter b) (hc : c ≠ c') (α : X.Shape)
    (x : X.Face → ℝ) : α.integrand b x =
      signedWeight b (X.sign c) (α.angle c 0 / π) (α.angle c 2 / π) (difference X c x) *
        signedWeight b (X.sign c') (α.angle c' 0 / π) (α.angle c' 2 / π) (difference X c' x) *
          remainder b c c' α.angle x := by
  classical
  rw [integrand_eq hb, ← Finset.prod_mul_prod_compl {c, c'}, Finset.prod_pair hc, remainder]
  ring

/-- The remainder is continuous when the first angles of its tetrahedra are positive. -/
theorem continuous_remainder {b : ℂ} (hb : IsParameter b) {β : X.Tet → Fin 3 → ℝ}
    (hβ : ∀ t, t ≠ c → t ≠ c' → 0 < β t 0 ∧ β t 0 < π) : Continuous (remainder b c c' β) := by
  have hd : ∀ t, Continuous (difference X t) := fun t =>
    (difference X t).continuous_of_finiteDimensional
  have hp : Continuous (phase X) := by
    unfold phase
    fun_prop
  refine Continuous.mul (by fun_prop) (continuous_finsetProd _ fun t ht => ?_)
  have ht' : t ≠ c ∧ t ≠ c' := by simpa using ht
  have h := hβ t ht'.1 ht'.2
  exact (continuous_signedWeight hb _ (div_pos h.1 Real.pi_pos)
    (((div_lt_one Real.pi_pos).2 h.2).trans one_lt_two) _).comp (hd t)

/-- The remainder has no zero. -/
theorem remainder_ne_zero {b : ℂ} (hb : IsParameter b) {β : X.Tet → Fin 3 → ℝ}
    (hβ : ∀ t, t ≠ c → t ≠ c' → 0 < β t 0 ∧ β t 0 < π) (x : X.Face → ℝ) :
    remainder b c c' β x ≠ 0 := by
  refine mul_ne_zero (exp_ne_zero _) (Finset.prod_ne_zero_iff.2 fun t ht => ?_)
  have ht' : t ≠ c ∧ t ≠ c' := by simpa using ht
  have h := hβ t ht'.1 ht'.2
  exact signedWeight_ne_zero hb _ (div_pos h.1 Real.pi_pos)
    (((div_lt_one Real.pi_pos).2 h.2).trans one_lt_two) _ _

/-- The remainder, times exponentials at `c` and `c'`, decays exponentially on a space on which the
variables of the dilogarithms have no common zero. -/
theorem exists_norm_mul_remainder_le {b : ℂ} (hb : IsParameter b) (hc : c ≠ c')
    {β : X.Tet → Fin 3 → ℝ}
    (hβ : ∀ t, t ≠ c → t ≠ c' → (0 < β t 0 ∧ 0 < β t 2) ∧ β t 0 + β t 2 < π) {κ₀ : ℝ}
    (hκ₀ : 0 < κ₀) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E →ₗ[ℝ] X.Face → ℝ) (h0 : ∀ q, (∀ t, difference X t (L q) = 0) → q = 0) :
    ∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧ ∀ q, Real.exp (-κ₀ * |difference X c (L q)|) *
      Real.exp (-κ₀ * |difference X c' (L q)|) * ‖remainder b c c' β (L q)‖ ≤
        K * Real.exp (-κ * ‖q‖) := by
  classical
  obtain ⟨K, κ, hK, hκ, h⟩ := exists_norm_prod_le_exp Finset.univ
    (f := fun t q => if t ∈ ({c, c'} : Finset X.Tet) then
        ((Real.exp (-κ₀ * |difference X t (L q)|) : ℝ) : ℂ)
      else signedWeight b (X.sign t) (β t 0 / π) (β t 2 / π) (difference X t (L q)))
    (fun t => difference X t ∘ₗ L) (fun t _ => by
      by_cases ht : t ∈ ({c, c'} : Finset X.Tet)
      · refine ⟨1, κ₀, one_pos, hκ₀, fun q => ?_⟩
        rw [if_pos ht, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
        rfl
      · have ht' : t ≠ c ∧ t ≠ c' := by simpa using ht
        have h1 := hβ t ht'.1 ht'.2
        obtain ⟨K, κ, hK, hκ, h⟩ := exists_norm_signedWeight_le hb (div_pos h1.1.1 Real.pi_pos)
          (div_pos h1.1.2 Real.pi_pos) (by
            rw [← add_div, div_lt_one Real.pi_pos]
            exact h1.2)
        refine ⟨K, κ, hK, hκ, fun q => ?_⟩
        rw [if_neg ht]
        exact h _ _) fun q hq => h0 q fun t => hq t (Finset.mem_univ t)
  refine ⟨K, κ, hK, hκ, fun q => le_of_eq_of_le ?_ (h q)⟩
  rw [← Finset.prod_mul_prod_compl {c, c'}, Finset.prod_pair hc, remainder, norm_mul, norm_mul,
    norm_mul, norm_exp]
  have e1 : (2 * π * I * phase X (L q) : ℂ).re = 0 := by simp
  have e2 : ∏ t ∈ ({c, c'} : Finset X.Tet)ᶜ, (if t ∈ ({c, c'} : Finset X.Tet) then
        ((Real.exp (-κ₀ * |difference X t (L q)|) : ℝ) : ℂ)
      else signedWeight b (X.sign t) (β t 0 / π) (β t 2 / π) (difference X t (L q))) =
      ∏ t ∈ ({c, c'} : Finset X.Tet)ᶜ,
        signedWeight b (X.sign t) (β t 0 / π) (β t 2 / π) (difference X t (L q)) :=
    Finset.prod_congr rfl fun t ht => if_neg (Finset.mem_compl.1 ht)
  rw [e1, e2, Real.exp_zero, one_mul, if_pos (by simp), if_pos (by simp), Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le]

include hb

/-- **The growth of the integrals**: as the first angles `πa` of `c` and `c'` tend to zero, the
integral of the integrand grows like `1 / a`, with a multiple of the integral of the remainder over
the points where the variable at `c` vanishes as its coefficient. -/
theorem IsPinched.exists_tendsto_mul_integral (h : IsPinched X c c' w) {r : ℕ}
    {L : ℝ × EuclideanSpace ℝ (Fin r) →ₗ[ℝ] X.Face → ℝ} (hF : ∀ q, X.faceForms (L q) = 0)
    (hd : ∀ q, difference X c (L q) = q.1) (h0 : ∀ q, (∀ t, difference X t (L q) = 0) → q = 0)
    {β : X.Tet → Fin 3 → ℝ}
    (hβ : ∀ t, t ≠ c → t ≠ c' → (0 < β t 0 ∧ 0 < β t 2) ∧ β t 0 + β t 2 < π)
    (hc : 0 < β c 2 ∧ β c 2 < π) (hc' : 0 < β c' 2 ∧ β c' 2 < π) :
    ∃ C : ℂ, C ≠ 0 ∧ Tendsto (fun a : ℝ => (a : ℂ) * ∫ q,
      signedWeight b (X.sign c) a (β c 2 / π) (difference X c (L q)) *
        signedWeight b (X.sign c') a (β c' 2 / π) (difference X c' (L q)) *
          remainder b c c' β (L q)) (𝓝[>] 0)
      (𝓝 (C * ∫ y, remainder b c c' β (L (0, y)))) := by
  have hP := isParameter_ofReal hb
  have hh := hP.halfWidth_pos
  have hd' : ∀ q, difference X c' (L q) = q.1 := fun q => (h.pinch _ (hF q)).trans (hd q)
  obtain ⟨K, κ, a₀, hK, hκ, ha₀, hle⟩ := exists_norm_pair_mul_le hb (X.sign c)
    (div_pos hc.1 Real.pi_pos) ((div_lt_one Real.pi_pos).2 hc.2) (div_pos hc'.1 Real.pi_pos)
    ((div_lt_one Real.pi_pos).2 hc'.2)
  obtain ⟨C, hC, hlim⟩ := exists_tendsto_pair hb (X.sign c) (β c 2 / π) (β c' 2 / π)
  obtain ⟨K', κ', hK', hκ', hle'⟩ := exists_norm_mul_remainder_le hP h.ne hβ (half_pos hκ) L h0
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have hrc := (continuous_remainder (X := X) (c := c) (c' := c') hP (β := β) fun t h1 h2 => by
    have := hβ t h1 h2
    exact ⟨this.1.1, by linarith [this.1.2]⟩).comp hLc
  simp only [hd, hd', h.sign_eq] at hle' ⊢
  refine ⟨C * (π / halfWidth (b : ℂ) : ℝ), mul_ne_zero hC (by
    exact_mod_cast (div_pos Real.pi_pos hh).ne'), ?_⟩
  refine tendsto_mul_integral_pinch (μ := volume) (K := K * K') hh hκ' ?_ ?_ fun p => ?_
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with a ha
    have h1 := fun (ε : ℤˣ) (γ : ℝ) =>
      (continuous_signedWeight hP ε ha.1 (ha.2.trans one_lt_two) γ).comp
        (continuous_fst (X := ℝ) (Y := EuclideanSpace ℝ (Fin r)))
    exact ((h1 _ _).mul (h1 _ _)).mul hrc
  · filter_upwards [Ioc_mem_nhdsGT ha₀] with a ha p
    have h1 := hle a ha.1 ha.2 p.1
    have h2 : Real.exp (-κ * |p.1|) =
        Real.exp (-(κ / 2) * |p.1|) * Real.exp (-(κ / 2) * |p.1|) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [norm_mul, mul_right_comm]
    refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans ?_
    rw [h2, mul_assoc K, mul_assoc K]
    refine mul_le_mul_of_nonneg_left ((hle' p).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 ?_) hK'.le)) hK.le
    rw [neg_mul, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (norm_snd_le p) hκ'.le)
  · have h1 : Tendsto (fun a : ℝ => remainder b c c' β (L (a * p.1, p.2))) (𝓝[>] 0)
        (𝓝 (remainder b c c' β (L (0, p.2)))) :=
      ((hrc.comp (by fun_prop : Continuous fun a : ℝ => (a * p.1, p.2))).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds
    refine ((hlim p.1).mul h1).congr fun a => ?_
    ring

/-- Near any angles there are some with the same first angles for which the integral of the
remainder over the points where the variable at `c` vanishes is not zero. -/
theorem IsPinched.exists_integral_remainder_ne_zero (h : IsPinched X c c' w) {r : ℕ}
    {L : ℝ × EuclideanSpace ℝ (Fin r) →ₗ[ℝ] X.Face → ℝ} (hF : ∀ q, X.faceForms (L q) = 0)
    (hd : ∀ q, difference X c (L q) = q.1) (h0 : ∀ q, (∀ t, difference X t (L q) = 0) → q = 0)
    {β : X.Tet → Fin 3 → ℝ}
    (hβ : ∀ t, t ≠ c → t ≠ c' → (0 < β t 0 ∧ 0 < β t 2) ∧ β t 0 + β t 2 < π)
    {V : Set (X.Tet → Fin 3 → ℝ)} (hV : V ∈ 𝓝 β) :
    ∃ β' ∈ V, (∀ t, β' t 0 = β t 0) ∧ (∀ t, ∑ j, β' t j = ∑ j, β t j) ∧
      ∫ y, remainder b c c' β' (L (0, y)) ≠ 0 := by
  classical
  have hP := isParameter_ofReal hb
  have hh := hP.halfWidth_pos
  set l := halfWidth (b : ℂ) with hl
  have hd' : ∀ q, difference X c' (L q) = q.1 := fun q => (h.pinch _ (hF q)).trans (hd q)
  set D : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] X.Tet → ℝ := LinearMap.pi fun t =>
    difference X t ∘ₗ L ∘ₗ LinearMap.inr ℝ ℝ _ with hD
  have hDa : ∀ y t, D y t = difference X t (L (0, y)) := fun y t => rfl
  obtain ⟨R, hR⟩ := D.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun y hy =>
    congrArg Prod.snd (h0 (0, y) fun t => congrFun hy t))
  -- the angles
  set e : X.Tet → EuclideanSpace ℝ (Fin r) := fun t => R fun t' => if t = t' then 1 else 0
  set δ : EuclideanSpace ℝ (Fin r) → X.Tet → ℝ := fun ξ t => ⟪ξ, e t⟫ / (2 * l) with hδ
  set β' : EuclideanSpace ℝ (Fin r) → X.Tet → Fin 3 → ℝ := fun ξ t =>
    ![β t 0, β t 1 - δ ξ t, β t 2 + δ ξ t] with hβ'
  have hc : Continuous β' := by
    refine continuous_pi fun t => continuous_pi fun j => ?_
    have hδc : Continuous fun ξ => δ ξ t := by fun_prop
    fin_cases j
    · exact continuous_const
    · exact continuous_const.sub hδc
    · exact continuous_const.add hδc
  have h00 : β' 0 = β := by
    funext t j
    fin_cases j <;> simp [hβ', hδ]
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt (x := 0)
    (show V ∈ 𝓝 (β' 0) by rwa [h00]))
  by_contra! hall
  -- the Laplace transform
  have hinner : ∀ ξ y, ∑ t ∈ ({c, c'} : Finset X.Tet)ᶜ,
      2 * π * l * (δ ξ t / π) * difference X t (L (0, y)) = ⟪ξ, y⟫ := fun ξ y => by
    have h1 : ∀ t, 2 * π * l * (δ ξ t / π) * difference X t (L (0, y)) = D y t * ⟪ξ, e t⟫ :=
      fun t => by
        rw [hDa, hδ]
        have := Real.pi_ne_zero
        field_simp
    have h2 : R (D y) = y := LinearMap.congr_fun hR y
    rw [Finset.sum_congr rfl fun t _ => h1 t]
    conv_rhs => rw [← h2, LinearMap.pi_apply_eq_sum_univ, inner_sum]
    simp only [inner_smul_right]
    refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
    have ht' : t = c ∨ t = c' := by simpa [or_iff_not_imp_left] using ht
    rcases ht' with ht' | ht' <;> simp [hDa, ht', hd, hd']
  have hrem : ∀ ξ, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, remainder b c c' (β' ξ) (L (0, y)) =
      κ * (exp (⟪ξ, y⟫ : ℝ) * remainder b c c' β (L (0, y))) := fun ξ => by
    choose κ hκ hκs using fun t => exists_signedWeight_add (b : ℂ) (X.sign t) (β t 0 / π)
      (β t 2 / π) (δ ξ t / π)
    refine ⟨∏ t ∈ ({c, c'} : Finset X.Tet)ᶜ, κ t, Finset.prod_ne_zero_iff.2 fun t _ => hκ t,
      fun y => ?_⟩
    have h1 : ∀ t, signedWeight b (X.sign t) (β' ξ t 0 / π) (β' ξ t 2 / π)
        (difference X t (L (0, y))) = κ t * exp (2 * π * l * (δ ξ t / π) *
          difference X t (L (0, y)) : ℝ) * signedWeight b (X.sign t) (β t 0 / π) (β t 2 / π)
        (difference X t (L (0, y))) := fun t => by
      rw [← hκs]
      simp [hβ', add_div]
    rw [remainder, remainder, Finset.prod_congr rfl fun t _ => h1 t, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, ← exp_sum, ← ofReal_sum, hinner]
    ring
  obtain ⟨K, κ, hK, hκ, hle⟩ := exists_norm_mul_remainder_le hP h.ne hβ one_pos
    (L ∘ₗ LinearMap.inr ℝ ℝ _) fun y hy => congrArg Prod.snd (h0 (0, y) hy)
  have hz := eq_zero_of_laplace_eq_zero (f := fun y => remainder b c c' β (L (0, y))) (K := K)
    (κ := κ) ?_ hκ (fun y => ?_) hρ fun ξ hξ => ?_
  · refine remainder_ne_zero (X := X) hP (fun t h1 h2 => ?_) _ (congrFun hz 0)
    have := hβ t h1 h2
    exact ⟨this.1.1, by linarith [this.1.2]⟩
  · refine (continuous_remainder (X := X) hP fun t h1 h2 => ?_).comp
      (L.continuous_of_finiteDimensional.comp (by fun_prop))
    have := hβ t h1 h2
    exact ⟨this.1.1, by linarith [this.1.2]⟩
  · have := hle y
    simp only [LinearMap.comp_apply, LinearMap.inr_apply, hd, hd', abs_zero, mul_zero,
      Real.exp_zero, one_mul] at this
    exact this
  · obtain ⟨κ, hκ, h1⟩ := hrem ξ
    have h2 := hall (β' ξ) (hball (by simpa using hξ)) (fun t => by simp [hβ']) fun t => by
      simp only [hβ', Fin.sum_univ_three, Matrix.cons_val]
      ring
    simp only [h1] at h2
    rw [integral_const_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left hκ

/-- **Unbounded partition values**: let only the first angles at `c` and `c'` of the angles `β`
vanish.  Then in each neighbourhood of `β` there is a shape with a partition value of a modulus as
large as we please, for every `b > 0`. -/
theorem IsPinched.exists_lt_norm (h : IsPinched X c c' w) {β : X.Tet → Fin 3 → ℝ}
    (hβ : ∀ t, ∑ j, β t j = π) (hc : β c 0 = 0) (hc' : β c' 0 = 0)
    (hpos : ∀ t j, t ≠ c ∧ t ≠ c' ∨ j ≠ 0 → 0 < β t j) {U : Set (X.Tet → Fin 3 → ℝ)}
    (hU : U ∈ 𝓝 β) (M : ℝ) :
    ∃ α : X.Shape, α.angle ∈ U ∧ ∀ z, α.HasPartitionValue b z → M < ‖z‖ := by
  classical
  have hπ := Real.pi_pos
  obtain ⟨r, L, C, hC, hF, hd, h0, hZ⟩ := h.exists_hasPartitionValue
  have hV : interior U ∩ {β' : X.Tet → Fin 3 → ℝ | ∀ t, 0 < β' t 1 ∧ 0 < β' t 2} ∈ 𝓝 β := by
    refine Filter.inter_mem (interior_mem_nhds.2 hU) (IsOpen.mem_nhds ?_ fun t =>
      ⟨hpos t 1 (.inr (by decide)), hpos t 2 (.inr (by decide))⟩)
    simp only [Set.ofPred_forall, Set.ofPred_and]
    exact isOpen_iInter_of_finite fun t => (isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (by fun_prop) (by fun_prop))
  obtain ⟨β', ⟨hβU, hβ'⟩, h1, h2, h3⟩ := h.exists_integral_remainder_ne_zero hb hF hd h0 (β := β)
    (fun t h1 h2 => ⟨⟨hpos t 0 (.inl ⟨h1, h2⟩), hpos t 2 (.inl ⟨h1, h2⟩)⟩, by
      have := hβ t
      rw [Fin.sum_univ_three] at this
      linarith [hpos t 1 (.inl ⟨h1, h2⟩)]⟩) hV
  have hsum : ∀ t, β' t 0 + β' t 1 + β' t 2 = π := fun t => by
    rw [← hβ t, ← h2 t, Fin.sum_univ_three]
  have hlt : ∀ t, β' t 0 = 0 → 0 < β' t 2 ∧ β' t 2 < π := fun t ht =>
    ⟨(hβ' t).2, by linarith [hsum t, (hβ' t).1]⟩
  have h1c : β' c 0 = 0 := (h1 c).trans hc
  have h1c' : β' c' 0 = 0 := (h1 c').trans hc'
  have h10 : ∀ t, t ≠ c → t ≠ c' → 0 < β' t 0 := fun t ht ht' =>
    (hpos t 0 (.inl ⟨ht, ht'⟩)).trans_eq (h1 t).symm
  obtain ⟨C', hC', hlim⟩ := h.exists_tendsto_mul_integral hb hF hd h0 (β := β')
    (fun t ht ht' => ⟨⟨h10 t ht ht', (hβ' t).2⟩, by linarith [hsum t, (hβ' t).1]⟩) (hlt c h1c)
    (hlt c' h1c')
  -- the shapes
  set γ : ℝ → X.Tet → Fin 3 → ℝ := fun a t => if t = c ∨ t = c' then
    ![π * a, β' t 1 - π * a, β' t 2] else β' t with hγ
  have hγc : Continuous γ := by
    refine continuous_pi fun t => ?_
    simp only [hγ]
    split_ifs
    · refine continuous_pi fun j => ?_
      fin_cases j
      · exact continuous_const.mul continuous_id
      · exact continuous_const.sub (continuous_const.mul continuous_id)
      · exact continuous_const
    · exact continuous_const
  have hγ0 : γ 0 = β' := by
    funext t j
    simp only [hγ]
    split_ifs with ht
    · have : β' t 0 = 0 := by rcases ht with rfl | rfl <;> assumption
      fin_cases j <;> simp [this]
    · rfl
  have hγU : ∀ᶠ a in 𝓝[>] (0 : ℝ), γ a ∈ interior U :=
    ((hγc.tendsto' 0 β' hγ0).eventually (isOpen_interior.mem_nhds hβU)).filter_mono
      nhdsWithin_le_nhds
  have hγ1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ t, 0 < γ a t 1 :=
    (eventually_all.2 fun t => ((by fun_prop : Continuous fun a => γ a t 1).tendsto' 0 (β' t 1)
      (by rw [hγ0])).eventually (lt_mem_nhds (hβ' t).1)).filter_mono nhdsWithin_le_nhds
  -- the growth
  set J : ℝ → ℂ := fun a => ∫ q, signedWeight b (X.sign c) a (β' c 2 / π) (difference X c (L q)) *
    signedWeight b (X.sign c') a (β' c' 2 / π) (difference X c' (L q)) * remainder b c c' β' (L q)
    with hJ
  have hgrow : Tendsto (fun a => C * ‖J a‖) (𝓝[>] 0) atTop := by
    refine Tendsto.const_mul_atTop hC ((hlim.norm.pos_mul_atTop
      (norm_pos_iff.2 (mul_ne_zero hC' h3)) tendsto_inv_nhdsGT_zero).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha : 0 < a := ha
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, mul_comm,
      inv_mul_cancel_left₀ ha.ne']
  obtain ⟨a, ⟨⟨haU, ha1⟩, haM⟩, ha0⟩ := (((hγU.and hγ1).and (hgrow.eventually_gt_atTop M)).and
    self_mem_nhdsWithin).exists
  have ha0 : 0 < a := ha0
  have hγs : ∀ t, γ a t 0 + γ a t 1 + γ a t 2 = π := fun t => by
    rw [← hsum t]
    simp only [hγ]
    split_ifs with ht
    · have : β' t 0 = 0 := by rcases ht with rfl | rfl <;> assumption
      simp only [Matrix.cons_val, this]
      ring
    · rfl
  set α : X.Shape := ⟨γ a, fun t j => by
      fin_cases j
      · simp only [hγ]
        split_ifs with ht
        · exact mul_pos hπ ha0
        · rw [not_or] at ht
          exact h10 t ht.1 ht.2
      · exact ha1 t
      · simp only [hγ]
        split_ifs
        · exact (hβ' t).2
        · exact (hβ' t).2, fun t => by rw [Fin.sum_univ_three, hγs]⟩ with hα
  have hαc : ∀ t, t = c ∨ t = c' → α.angle t 0 / π = a ∧ α.angle t 2 / π = β' t 2 / π :=
    fun t ht => by
      simp only [hα, hγ, if_pos ht, Matrix.cons_val]
      exact ⟨mul_div_cancel_left₀ a hπ.ne', trivial⟩
  have hint : ∀ q, α.integrand b (L q) =
      signedWeight b (X.sign c) a (β' c 2 / π) (difference X c (L q)) *
        signedWeight b (X.sign c') a (β' c' 2 / π) (difference X c' (L q)) *
          remainder b c c' β' (L q) := fun q => by
    rw [integrand_eq_mul_remainder (isParameter_ofReal hb) h.ne, (hαc c (.inl rfl)).1,
      (hαc c (.inl rfl)).2, (hαc c' (.inr rfl)).1, (hαc c' (.inr rfl)).2]
    congr 1
    refine congrArg _ (Finset.prod_congr rfl fun t ht => ?_)
    have ht' : ¬ (t = c ∨ t = c') := by simpa using ht
    simp only [hα, hγ, if_neg ht']
  refine ⟨α, interior_subset haU, fun z hz => ?_⟩
  have h5 := hZ (isParameter_ofReal hb) α
  rw [tendsto_nhds_unique hz.2.2.2.1 h5.2.2.2.1, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hC.le]
  simpa only [hint] using haM

end FurtherProofs.HTriangulationLimit

end
