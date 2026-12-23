import Canon.Lemmas.LieSuper.Duflo.ConvExp
import Canon.Lemmas.LieSuper.Duflo.Coderivation

/-!
# The exponential of a coderivation that lowers the degree

Let `s` be a Lie superalgebra with zero bracket, so that `U(s)` is graded by the degree.  A
linear map `D` of `U(s)` that lowers the degree is locally nilpotent, and its exponential
`expOf s hs D = ∑ D ^ j / j!` is a well defined linear map.  If `D` is a coderivation, the
exponential is a map of coalgebras.
-/

/-- A function that vanishes on the pairs of total `> n` has the same sum on triangle and square. -/
theorem Finset.Nat.sum_range_succ_sum_antidiagonal {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) (n : ℕ) (hf : ∀ a b, n < a + b → f a b = 0) :
    ∑ j ∈ Finset.range (n + 1), ∑ q ∈ Finset.antidiagonal j, f q.1 q.2 =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), f a b := by
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ f, Nat.succ_eq_add_one]
  rw [Finset.sum_range_diag_flip]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_subset (fun b hb => ?_) fun b hb hb' => ?_
  · exact Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hb) (Nat.sub_le _ _))
  · exact hf a b (by simp only [Finset.mem_range] at hb hb'; omega)

namespace LieSuper

namespace UniversalEnveloping

open scoped TensorProduct

variable {k : Type*} [Field k] {W : Type*} [AddCommGroup W] [Module k W]
  (s : LieSuperalgebraB k W) (hs : s.bracket = 0)

/-- A linear map of `U(s)`, for a zero bracket, lowers the degree: the image of an element that
is homogeneous of degree `n` has no components in the degrees `m ≥ n`. -/
def LowersDegree (D : UniversalEnveloping s →ₗ[k] UniversalEnveloping s) : Prop :=
  ∀ (n m : ℕ), n ≤ m → ∀ c, degreeComp s hs m (D (degreeComp s hs n c)) = 0

/-- The exponential `∑ D ^ j / j!` of a linear map `D` of `U(s)` that lowers the degree: on
the component of degree `n` only the terms with `j ≤ n` are kept, the others vanish there. -/
noncomputable def expOf (D : Module.End k (UniversalEnveloping s)) :
    Module.End k (UniversalEnveloping s) :=
  byDegree s hs fun n => ∑ j ∈ Finset.Iic n, (j.factorial : k)⁻¹ • D ^ j

variable {s hs} {D : UniversalEnveloping s →ₗ[k] UniversalEnveloping s}

/-- A homogeneous component of degree `n` has no components in the degrees above `n`. -/
theorem degreeComp_degreeComp_of_lt (c : UniversalEnveloping s) {n : ℕ} (m : ℕ) (h : n < m) :
    degreeComp s hs m (degreeComp s hs n c) = 0 := by
  rw [degreeComp_degreeComp, if_neg h.ne']

/-- A map that lowers the degree sends an element with components in the degrees `≤ N` only to
an element with components in the degrees `< N` only. -/
theorem LowersDegree.degreeComp_apply (hD : LowersDegree s hs D) {c : UniversalEnveloping s}
    {N : ℕ} (hc : ∀ n, N < n → degreeComp s hs n c = 0) {m : ℕ} (hm : N ≤ m) :
    degreeComp s hs m (D c) = 0 := by
  rw [← sum_degreeComp s hs c hc, map_sum, map_sum]
  exact Finset.sum_eq_zero fun n hn => hD n m ((Finset.mem_range_succ_iff.1 hn).trans hm) c

/-- The `j`-th power of a map that lowers the degree lowers the degree by at least `j`. -/
theorem LowersDegree.degreeComp_pow_apply (hD : LowersDegree s hs D) {c : UniversalEnveloping s}
    {N : ℕ} (hc : ∀ n, N < n → degreeComp s hs n c = 0) (j m : ℕ) (h : N < m + j) :
    degreeComp s hs m ((D ^ j) c) = 0 := by
  induction j generalizing m with
  | zero => exact hc m (by simpa using h)
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact hD.degreeComp_apply (N := m) (fun n hn => ih n (by omega)) le_rfl

/-- A map that lowers the degree is locally nilpotent. -/
theorem LowersDegree.pow_apply_eq_zero (hD : LowersDegree s hs D) {c : UniversalEnveloping s}
    {N : ℕ} (hc : ∀ n, N < n → degreeComp s hs n c = 0) {j : ℕ} (hj : N < j) :
    (D ^ j) c = 0 := by
  have h0 : ∀ m, degreeComp s hs m ((D ^ j) c) = 0 := fun m =>
    hD.degreeComp_pow_apply hc j m (by omega)
  rw [← sum_degreeComp s hs ((D ^ j) c) (N := 0) fun n _ => h0 n]
  exact Finset.sum_eq_zero fun n _ => h0 n

/-- The exponential of a map that lowers the degree, on an element with components in the
degrees `≤ N` only, is the finite sum of the terms `D ^ j / j!` with `j ≤ N`. -/
theorem expOf_apply (hD : LowersDegree s hs D) {c : UniversalEnveloping s} {N : ℕ}
    (hc : ∀ n, N < n → degreeComp s hs n c = 0) :
    expOf s hs D c = ∑ j ∈ Finset.range (N + 1), (j.factorial : k)⁻¹ • (D ^ j) c := by
  rw [expOf, byDegree_eq_sum s hs _ c hc]
  conv_rhs => rw [← sum_degreeComp s hs c hc]
  simp only [map_sum, Finset.smul_sum, LinearMap.sum_apply, LinearMap.smul_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => Finset.sum_subset (fun j hj => ?_) fun j _ hj => ?_
  · exact Finset.mem_range_succ_iff.2
      ((Finset.mem_Iic.1 hj).trans (Finset.mem_range_succ_iff.1 hn))
  · rw [hD.pow_apply_eq_zero (degreeComp_degreeComp_of_lt c) (not_le.1 fun h => hj
      (Finset.mem_Iic.2 h)), smul_zero]

/-- The exponential of a map that lowers the degree fixes the unit. -/
theorem expOf_one (hD : LowersDegree s hs D) : expOf s hs D 1 = 1 := by
  rw [expOf_apply hD (N := 0) fun n hn => by rw [degreeComp_one, if_neg hn.ne']]
  simp

/-- The exponential of a map that lowers the degree does not raise the degree. -/
theorem degreeComp_expOf (hD : LowersDegree s hs D) {c : UniversalEnveloping s}
    {N : ℕ} (hc : ∀ n, N < n → degreeComp s hs n c = 0) {m : ℕ} (hm : N < m) :
    degreeComp s hs m (expOf s hs D c) = 0 := by
  rw [expOf_apply hD hc, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul, hD.degreeComp_pow_apply hc j m (by omega), smul_zero]

/-- The coproduct of the powers of a coderivation: the Leibniz rule. -/
theorem comul_pow_apply
    (hΔ : ∀ c, comul s (D c) =
      TensorProduct.map D LinearMap.id (comul s c) + TensorProduct.map LinearMap.id D (comul s c))
    (j : ℕ) (c : UniversalEnveloping s) :
    comul s ((D ^ j) c) = ∑ p ∈ Finset.antidiagonal j,
      (j.choose p.1) • TensorProduct.map (D ^ p.1) (D ^ p.2) (comul s c) := by
  have hcomm : Commute (TensorProduct.map D (1 : Module.End k (UniversalEnveloping s)))
      (TensorProduct.map (1 : Module.End k (UniversalEnveloping s)) D) := by
    rw [commute_iff_eq, ← TensorProduct.map_mul, ← TensorProduct.map_mul, mul_one, one_mul]
  have hpow : ∀ (j : ℕ) (c : UniversalEnveloping s), comul s ((D ^ j) c) =
      ((TensorProduct.map D (1 : Module.End k (UniversalEnveloping s)) +
        TensorProduct.map (1 : Module.End k (UniversalEnveloping s)) D) ^ j) (comul s c) := by
    intro j
    induction j with
    | zero => intro c; simp
    | succ j ih =>
      intro c
      rw [pow_succ', Module.End.mul_apply, hΔ, ih, pow_succ', Module.End.mul_apply]
      rfl
  rw [hpow, hcomm.add_pow', LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [LinearMap.smul_apply, TensorProduct.map_pow, TensorProduct.map_pow, one_pow, one_pow,
    ← TensorProduct.map_mul, mul_one, one_mul]

/-- The coproduct of an element of degree `≤ N` is the sum of its parts of total degree `≤ N`. -/
theorem comul_eq_sum_map_degreeComp {c : UniversalEnveloping s} {N : ℕ}
    (hc : ∀ n, N < n → degreeComp s hs n c = 0) :
    comul s c = ∑ n ∈ Finset.range (N + 1), ∑ p ∈ Finset.antidiagonal n,
      TensorProduct.map (degreeComp s hs p.1) (degreeComp s hs p.2) (comul s c) := by
  conv_lhs => rw [← sum_degreeComp s hs c hc, map_sum]
  exact Finset.sum_congr rfl fun n _ => comul_degreeComp s hs n c

/-- Maps that agree in the bidegrees of total `≤ N` agree on a coproduct of degree `≤ N`. -/
theorem map_comul_congr {P Q : Type*} [AddCommGroup P] [Module k P] [AddCommGroup Q]
    [Module k Q] {c : UniversalEnveloping s} {N : ℕ}
    (hc : ∀ n, N < n → degreeComp s hs n c = 0)
    {φ φ' : UniversalEnveloping s →ₗ[k] P} {ψ ψ' : UniversalEnveloping s →ₗ[k] Q}
    (h : ∀ p : ℕ × ℕ, p.1 + p.2 ≤ N →
      TensorProduct.map (φ ∘ₗ degreeComp s hs p.1) (ψ ∘ₗ degreeComp s hs p.2) =
        TensorProduct.map (φ' ∘ₗ degreeComp s hs p.1) (ψ' ∘ₗ degreeComp s hs p.2)) :
    TensorProduct.map φ ψ (comul s c) = TensorProduct.map φ' ψ' (comul s c) := by
  rw [comul_eq_sum_map_degreeComp hc]
  simp only [map_sum, TensorProduct.map_map]
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun p hp => ?_
  rw [h p (by rw [Finset.mem_antidiagonal.1 hp]; exact Finset.mem_range_succ_iff.1 hn)]

/-- `D ^ a ⊗ D ^ b` kills the coproduct of an element of degree `≤ N` when `N < a + b`. -/
theorem LowersDegree.map_pow_comul_eq_zero (hD : LowersDegree s hs D)
    {c : UniversalEnveloping s} {N : ℕ} (hc : ∀ n, N < n → degreeComp s hs n c = 0) {a b : ℕ}
    (h : N < a + b) : TensorProduct.map (D ^ a) (D ^ b) (comul s c) = 0 := by
  rw [map_comul_congr hc (φ' := 0) (ψ' := 0), TensorProduct.map_zero_left, LinearMap.zero_apply]
  intro p hp
  rcases lt_or_ge p.1 a with h1 | h1
  · have h0 : (D ^ a) ∘ₗ degreeComp s hs p.1 = 0 := LinearMap.ext fun u =>
      hD.pow_apply_eq_zero (degreeComp_degreeComp_of_lt u) h1
    rw [h0, LinearMap.zero_comp, TensorProduct.map_zero_left, TensorProduct.map_zero_left]
  · have h0 : (D ^ b) ∘ₗ degreeComp s hs p.2 = 0 := LinearMap.ext fun u =>
      hD.pow_apply_eq_zero (degreeComp_degreeComp_of_lt u) (show p.2 < b by omega)
    rw [h0, TensorProduct.map_zero_right, LinearMap.zero_comp, TensorProduct.map_zero_left]

/-- The exponential of a coderivation that lowers the degree is compatible with the
coproduct. -/
theorem comul_expOf [CharZero k] (hD : LowersDegree s hs D)
    (hΔ : ∀ c, comul s (D c) =
      TensorProduct.map D LinearMap.id (comul s c) + TensorProduct.map LinearMap.id D (comul s c))
    (c : UniversalEnveloping s) :
    comul s (expOf s hs D c) = TensorProduct.map (expOf s hs D) (expOf s hs D) (comul s c) := by
  obtain ⟨N, hc⟩ := exists_degreeComp_eq_zero s hs c
  -- on the components of degree `≤ N` the exponential is the sum `E` of its first terms
  have hE : ∀ i, i ≤ N → expOf s hs D ∘ₗ degreeComp s hs i =
      (∑ j ∈ Finset.range (N + 1), (j.factorial : k)⁻¹ • D ^ j) ∘ₗ degreeComp s hs i := by
    refine fun i hi => LinearMap.ext fun u => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, expOf_apply hD (N := N) fun n hn =>
      degreeComp_degreeComp_of_lt u n (lt_of_le_of_lt hi hn)]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  -- the right-hand side is a sum over the square of side `N`
  have hR : TensorProduct.map (expOf s hs D) (expOf s hs D) (comul s c) =
      ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
        ((a.factorial : k)⁻¹ * (b.factorial : k)⁻¹) •
          TensorProduct.map (D ^ a) (D ^ b) (comul s c) := by
    rw [map_comul_congr hc (φ' := ∑ j ∈ Finset.range (N + 1), (j.factorial : k)⁻¹ • D ^ j)
      (ψ' := ∑ j ∈ Finset.range (N + 1), (j.factorial : k)⁻¹ • D ^ j)
      fun p hp => by rw [hE p.1 (by omega), hE p.2 (by omega)]]
    simp only [← TensorProduct.mapBilinear_apply, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
  -- the left-hand side is the same sum over the antidiagonals
  rw [hR, ← Finset.Nat.sum_range_succ_sum_antidiagonal (fun a b =>
      ((a.factorial : k)⁻¹ * (b.factorial : k)⁻¹) •
        TensorProduct.map (D ^ a) (D ^ b) (comul s c)) N
      (fun a b h => by rw [hD.map_pow_comul_eq_zero hc h, smul_zero]),
    expOf_apply hD hc, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, comul_pow_apply hΔ, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [← Nat.cast_smul_eq_nsmul k, smul_smul]
  congr 1
  obtain rfl := Finset.mem_antidiagonal.1 hq
  have h : ((q.1 + q.2).factorial : k) =
      ((q.1 + q.2).choose q.1 : k) * q.1.factorial * q.2.factorial := by
    rw [Nat.choose_symm_add]
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial q.1 q.2).symm
  have h1 : (q.1.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : (q.2.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h3 : ((q.1 + q.2).choose q.1 : k) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  rw [h]
  field_simp

/-- The exponential of a coderivation that lowers the degree is compatible with the counit. -/
theorem counit_expOf (hD : LowersDegree s hs D) (hε : ∀ c, counit s (D c) = 0)
    (c : UniversalEnveloping s) : counit s (expOf s hs D c) = counit s c := by
  obtain ⟨N, hc⟩ := exists_degreeComp_eq_zero s hs c
  rw [expOf_apply hD hc, map_sum, Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
  · simp
  · intro j _
    rw [map_smul, pow_succ', Module.End.mul_apply, hε, smul_zero]

/-- Precomposition with the exponential of a coderivation that lowers the degree is
multiplicative for the convolution product. -/
theorem convolve_comp_expOf [CharZero k] {A : Type*} [Ring A] [Algebra k A]
    (hD : LowersDegree s hs D)
    (hΔ : ∀ c, comul s (D c) =
      TensorProduct.map D LinearMap.id (comul s c) + TensorProduct.map LinearMap.id D (comul s c))
    (f f' : UniversalEnveloping s →ₗ[k] A) :
    convolve s f f' ∘ₗ expOf s hs D =
      convolve s (f ∘ₗ expOf s hs D) (f' ∘ₗ expOf s hs D) := by
  refine LinearMap.ext fun c => ?_
  rw [LinearMap.comp_apply, convolve_apply, convolve_apply, comul_expOf hD hΔ,
    TensorProduct.map_map]

/-- A coderivation of `U(s)` is compatible with the counit: `ε ∘ D = 0`. -/
theorem counit_apply_of_comul
    (hΔ : ∀ c, comul s (D c) =
      TensorProduct.map D LinearMap.id (comul s c) + TensorProduct.map LinearMap.id D (comul s c))
    (c : UniversalEnveloping s) : counit s (D c) = 0 := by
  obtain ⟨e, he⟩ : ∃ e : WithConv (UniversalEnveloping s →ₗ[k] k),
      e = WithConv.toConv ((1 : WithConv (UniversalEnveloping s →ₗ[k] k)).ofConv ∘ₗ D) := ⟨_, rfl⟩
  have h2 : e = e * 1 + 1 * e := by
    apply WithConv.ofConv_injective
    refine LinearMap.ext fun u => ?_
    have h3 : e.ofConv u = ((1 : WithConv (UniversalEnveloping s →ₗ[k] k)) * 1).ofConv (D u) := by
      rw [mul_one, he]
      rfl
    rw [WithConv.ofConv_add, LinearMap.add_apply, mul_ofConv_apply, mul_ofConv_apply, h3,
      mul_ofConv_apply, hΔ, map_add, map_add, TensorProduct.map_map, TensorProduct.map_map, he]
    rfl
  rw [mul_one, one_mul] at h2
  have h4 : e.ofConv c = 0 := by
    rw [left_eq_add.1 h2]
    rfl
  rw [he] at h4
  exact h4

variable {A : Type*} [Ring A] [Algebra k A]

/-- The `m`-th convolution power of a map without constant term vanishes on the components of
degree less than `m`. -/
theorem pow_ofConv_degreeComp_of_lt {f : WithConv (UniversalEnveloping s →ₗ[k] A)}
    (hf : f.ofConv 1 = 0) {n m : ℕ} (h : n < m) (u : UniversalEnveloping s) :
    (f ^ m).ofConv (degreeComp s hs n u) = 0 := by
  induction m generalizing n u with
  | zero => exact absurd h (Nat.not_lt_zero n)
  | succ m ih =>
    rw [pow_succ', mul_ofConv_degreeComp]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rcases Nat.eq_zero_or_pos p.1 with h0 | h0
    · have hz : WithConv.toConv (f.ofConv ∘ₗ degreeComp s hs p.1) = 0 := by
        apply WithConv.ofConv_injective
        refine LinearMap.ext fun v => ?_
        change f.ofConv (degreeComp s hs p.1 v) = 0
        rw [h0, degreeComp_zero, Algebra.algebraMap_eq_smul_one, map_smul, hf, smul_zero]
      rw [hz, zero_mul]
      rfl
    · have hz : WithConv.toConv ((f ^ m).ofConv ∘ₗ degreeComp s hs p.2) = 0 := by
        apply WithConv.ofConv_injective
        refine LinearMap.ext fun v => ?_
        exact ih (by omega) v
      rw [hz, mul_zero]
      rfl

/-- The convolution exponential of a map without constant term, on an element with components
in the degrees `≤ N` only, is the finite sum of the terms `f ^ n / n!` with `n ≤ N`. -/
theorem cexp_ofConv_apply [CharZero k] {f : WithConv (UniversalEnveloping s →ₗ[k] A)}
    (hf : f.ofConv 1 = 0) {c : UniversalEnveloping s} {N : ℕ}
    (hc : ∀ n, N < n → degreeComp s hs n c = 0) :
    (cexp s hs f).ofConv c =
      ∑ n ∈ Finset.range (N + 1), (n.factorial : k)⁻¹ • (f ^ n).ofConv c := by
  rw [ofConv_cexp, byDegree_eq_sum s hs _ c hc]
  conv_rhs => rw [← sum_degreeComp s hs c hc]
  simp only [map_sum, Finset.smul_sum, LinearMap.sum_apply, LinearMap.smul_apply,
    convPow_eq_pow, WithConv.toConv_ofConv]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => Finset.sum_subset (fun j hj => ?_) fun j _ hj => ?_
  · exact Finset.mem_range_succ_iff.2
      ((Finset.mem_Iic.1 hj).trans (Finset.mem_range_succ_iff.1 hn))
  · rw [pow_ofConv_degreeComp_of_lt hf (not_le.1 fun h => hj (Finset.mem_Iic.2 h)), smul_zero]

variable (s hs D)

/-- Precomposition with the exponential of a coderivation that lowers the degree is
multiplicative for the convolution product, in the convolution algebra. -/
theorem mul_comp_expOf [CharZero k]
    (hD : ∀ c, comul s (D c) =
      TensorProduct.map D LinearMap.id (comul s c) + TensorProduct.map LinearMap.id D (comul s c))
    (hlow : LowersDegree s hs D) (f f' : WithConv (UniversalEnveloping s →ₗ[k] A)) :
    (f * f').ofConv ∘ₗ expOf s hs D =
      (WithConv.toConv (f.ofConv ∘ₗ expOf s hs D) *
        WithConv.toConv (f'.ofConv ∘ₗ expOf s hs D)).ofConv :=
  convolve_comp_expOf hlow hD f.ofConv f'.ofConv

/-- Precomposition with the exponential of a coderivation that lowers the degree commutes with
the convolution powers. -/
theorem pow_comp_expOf [CharZero k]
    (hD : ∀ c, comul s (D c) =
      TensorProduct.map D LinearMap.id (comul s c) + TensorProduct.map LinearMap.id D (comul s c))
    (hlow : LowersDegree s hs D) (f : WithConv (UniversalEnveloping s →ₗ[k] A)) (m : ℕ) :
    (f ^ m).ofConv ∘ₗ expOf s hs D =
      (WithConv.toConv (f.ofConv ∘ₗ expOf s hs D) ^ m).ofConv := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    refine LinearMap.ext fun c => ?_
    rw [LinearMap.comp_apply, one_ofConv_apply, one_ofConv_apply,
      counit_expOf hlow (counit_apply_of_comul hD)]
  | succ m ih =>
    have ih' : WithConv.toConv ((f ^ m).ofConv ∘ₗ expOf s hs D) =
        WithConv.toConv (f.ofConv ∘ₗ expOf s hs D) ^ m := by
      rw [ih, WithConv.toConv_ofConv]
    rw [pow_succ', pow_succ', mul_comp_expOf s hs D hD hlow, ih']

/-- Precomposition with the exponential of a coderivation that lowers the degree commutes with
the convolution exponential of a map without constant term. -/
theorem cexp_comp_expOf [CharZero k]
    (hD : ∀ c, comul s (D c) =
      TensorProduct.map D LinearMap.id (comul s c) + TensorProduct.map LinearMap.id D (comul s c))
    (hlow : LowersDegree s hs D) (f : WithConv (UniversalEnveloping s →ₗ[k] A))
    (hf : f.ofConv 1 = 0) :
    (cexp s hs f).ofConv ∘ₗ expOf s hs D =
      (cexp s hs (WithConv.toConv (f.ofConv ∘ₗ expOf s hs D))).ofConv := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨N, hc⟩ := exists_degreeComp_eq_zero s hs c
  have hg : (WithConv.toConv (f.ofConv ∘ₗ expOf s hs D)).ofConv 1 = 0 := by
    change f.ofConv (expOf s hs D 1) = 0
    rw [expOf_one hlow, hf]
  rw [LinearMap.comp_apply, cexp_ofConv_apply hf fun n hn => degreeComp_expOf hlow hc hn,
    cexp_ofConv_apply hg hc]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← pow_comp_expOf s hs D hD hlow, LinearMap.comp_apply]

end UniversalEnveloping

end LieSuper
