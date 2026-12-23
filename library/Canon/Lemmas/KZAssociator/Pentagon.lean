import Canon.Lemmas.KZAssociator.Parameter
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# The pentagon relation for the associator of a graded algebra

Let `a0, …, a4` be elements of degree one of a graded algebra, in cyclic order, such that
neighbours commute and the cyclic sum of the commutators `[a_i, a_{i+2}]` vanishes.  The
Knizhnik–Zamolodchikov system in two variables

`∂W/∂p = (a0 / p + a2 / (p - 1) + q (a3 - a2 - a4) / (p q - 1)) W`,
`∂W/∂q = (a1 / q + a4 / (q - 1) + p (a3 - a2 - a4) / (p q - 1)) W`

is then compatible.  Its solution normalised at the corner `p = q = 0` of the unit square is
`corner a0 a1 a2 a3 a4 p q`: a power series in `q` whose coefficients are polynomials in `p`,
times `q ^ a1`, times the solution in `p` of the reduced equation with residues `a0`, `a2`.
The first equation is proved for it by differentiating the power series with respect to the
parameter `p` (`dHasDerivAt_solP_cornerRho`).  The substitution `(p, q) ↦ (q, (1 - p) / (1 - p q))`
has order five and turns the system for `a0, …, a4` into the system for `a1, …, a4, a0`; the
solutions normalised at two consecutive corners differ by the associator of `a0` and `a2`
(`corner_edge`).  Going once around the five corners gives the pentagon relation in the cyclic
form `kzPhi_five_cycle`.
-/

namespace KZAssociator

open Finset Filter Topology

section Helpers

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]

/-- Two elements of degree one that commute in the algebra commute in the completion. -/
theorem commute_ofHomogeneous_ofHomogeneous (a b : 𝒜 1) (h : (a : A) * b = b * a) :
    Commute (GradedCompletion.ofHomogeneous 𝒜 1 a) (GradedCompletion.ofHomogeneous 𝒜 1 b) :=
  commute_ofHomogeneous_one b fun d => by
    rw [GradedCompletion.component_ofHomogeneous]
    split_ifs
    · exact h
    · exact Commute.zero_left _

/-- Limits subtract. -/
theorem DTendsto.sub {ι : Type*} {l : Filter ι} {S T : ι → GradedCompletion 𝒜}
    {S₀ T₀ : GradedCompletion 𝒜} (hS : DTendsto 𝒜 S l S₀) (hT : DTendsto 𝒜 T l T₀) :
    DTendsto 𝒜 (fun i => S i - T i) l (S₀ - T₀) := fun d => by
  simp only [map_sub]
  exact (hS d).sub (hT d)

/-- The limit of a convergent scalar family times a fixed series. -/
theorem DTendsto.smul_const {ι : Type*} {l : Filter ι} {c : ι → ℂ} {c₀ : ℂ}
    (hc : Tendsto c l (𝓝 c₀)) (T : GradedCompletion 𝒜) :
    DTendsto 𝒜 (fun i => c i • T) l (c₀ • T) := fun d => by
  simp only [map_smul]
  exact WTendsto.smul_const hc _

end Helpers

section Flat

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- The two coefficients of the Knizhnik–Zamolodchikov system in two variables commute, after
the denominators are cleared. -/
theorem corner_flat_aux (α β γ η ε : R)
    (h1 : α * β = β * α) (h2 : α * η = η * α) (h3 : β * γ = γ * β)
    (h4 : γ * ε - ε * γ + (γ * η - η * γ) = 0) (h5 : ε * η - η * ε + (γ * η - η * γ) = 0)
    (h6 : ε * (α - β) - (α - β) * ε + (γ * η - η * γ) = 0) (p q : ℂ) :
    (((p - 1) * (p * q - 1)) • α + (p * (p * q - 1)) • γ + (p * (p - 1) * q) • ε) *
      (((q - 1) * (p * q - 1)) • β + (q * (p * q - 1)) • η + (q * (q - 1) * p) • ε) =
    (((q - 1) * (p * q - 1)) • β + (q * (p * q - 1)) • η + (q * (q - 1) * p) • ε) *
      (((p - 1) * (p * q - 1)) • α + (p * (p * q - 1)) • γ + (p * (p - 1) * q) • ε) := by
  simp only [mul_sub, sub_mul] at h6
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  linear_combination (norm := module)
    (((p - 1) * (p * q - 1)) * ((q - 1) * (p * q - 1))) • h1 +
    (((p - 1) * (p * q - 1)) * (q * (p * q - 1))) • h2 -
    ((p * (p * q - 1)) * ((q - 1) * (p * q - 1))) • h3 +
    ((p * (p * q - 1)) * (q * (q - 1) * p)) • h4 +
    ((p * (p - 1) * q) * (q * (p * q - 1))) • h5 -
    (p * q * (p - 1) * (q - 1) * (p * q - 1)) • h6

/-- The algebra behind the differential equation of the defect `D = Ṗ - (ω P - P ω₀)`. -/
theorem corner_defect_aux (b r w w0 e P Q : R) (x : ℂ)
    (hflat : w * (x • b + r) = (x • b + r) * w) (hb0 : b * w0 = w0 * b) :
    (x • (b * Q - Q * b) + r * Q + e * P) -
        (e * P + w * (x • (b * P - P * b) + r * P) - (x • (b * P - P * b) + r * P) * w0) =
      (x • b + r) * (Q - (w * P - P * w0)) - x • ((Q - (w * P - P * w0)) * b) := by
  have h1 : w * (x • b + r) * P = (x • b + r) * w * P := by rw [hflat]
  have h2 : x • (P * (b * w0)) = x • (P * (w0 * b)) := by rw [hb0]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub,
    mul_assoc] at h1 h2 ⊢
  linear_combination (norm := module) -h1 - h2

/-- The change of variable `s = (1 - t) / (1 - t q)` in the coefficient of the
Knizhnik–Zamolodchikov system in two variables. -/
theorem edge_coefficient_aux {M : Type*} [AddCommGroup M] [Module ℂ M] (x0 x2 x3 x4 : M)
    {t q : ℂ} (ht0 : t ≠ 0) (ht1 : t - 1 ≠ 0) (hq1 : q - 1 ≠ 0) (htq : t * q - 1 ≠ 0) :
    ((q - 1) / (1 - t * q) ^ 2) • (((1 - t) / (1 - t * q))⁻¹ • x2 +
      ((1 - t) / (1 - t * q) - 1)⁻¹ • x0 +
      (q * (q * ((1 - t) / (1 - t * q)) - 1)⁻¹) • (x4 - x3 - x0)) =
    t⁻¹ • x0 + (t - 1)⁻¹ • x2 + (q * (t * q - 1)⁻¹) • (x3 - x2 - x4) := by
  have h1 : 1 - t * q ≠ 0 := fun h => htq (by rw [← neg_sub, h, neg_zero])
  have h2 : 1 - t ≠ 0 := fun h => ht1 (by rw [← neg_sub, h, neg_zero])
  have h1' : 1 - q * t ≠ 0 := by rwa [mul_comm]
  have htq' : q * t - 1 ≠ 0 := by rwa [mul_comm]
  have hs1 : (1 - t) / (1 - t * q) - 1 = t * (q - 1) / (1 - t * q) := by
    field_simp
    ring
  have hs2 : q * ((1 - t) / (1 - t * q)) - 1 = (q - 1) / (1 - t * q) := by
    field_simp
    ring
  rw [hs1, hs2]
  have e0 : ((q - 1) / (1 - t * q) ^ 2) * ((t * (q - 1) / (1 - t * q))⁻¹ -
      q * ((q - 1) / (1 - t * q))⁻¹) = t⁻¹ := by
    field_simp
  have e2 : ((q - 1) / (1 - t * q) ^ 2) * ((1 - t) / (1 - t * q))⁻¹ =
      (t - 1)⁻¹ - q * (t * q - 1)⁻¹ := by
    field_simp
    ring
  have e3 : ((q - 1) / (1 - t * q) ^ 2) * (q * ((q - 1) / (1 - t * q))⁻¹) =
      -(q * (t * q - 1)⁻¹) := by
    field_simp
    ring
  linear_combination (norm := module) e0 • x0 + e2 • x2 + e3 • (x4 - x3)

end Flat

section Corner

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  [∀ d, FiniteDimensional ℂ (𝒜 d)]

/-- The coefficients of the power series `η / (z - 1) + p ε / (p z - 1)` in `z`. -/
def cornerRho (η ε : 𝒜 1) (p : ℂ) (k : ℕ) : 𝒜 1 :=
  -η - p ^ (k + 1) • ε

/-- The derivatives with respect to `p` of the coefficients `cornerRho`. -/
def cornerRho' (ε : 𝒜 1) (p : ℂ) (k : ℕ) : 𝒜 1 :=
  -((((k : ℂ) + 1) * p ^ k) • ε)

omit [SetLike.GradedMonoid 𝒜] [∀ d, FiniteDimensional ℂ (𝒜 d)] in
theorem coe_cornerRho (η ε : 𝒜 1) (p : ℂ) (k : ℕ) :
    (cornerRho η ε p k : A) = -(η : A) + (-(p ^ (k + 1))) • (ε : A) := by
  simp [cornerRho, sub_eq_add_neg]

omit [SetLike.GradedMonoid 𝒜] [∀ d, FiniteDimensional ℂ (𝒜 d)] in
theorem coe_cornerRho' (ε : 𝒜 1) (p : ℂ) (k : ℕ) :
    (cornerRho' ε p k : A) = (-(((k : ℂ) + 1) * p ^ k)) • (ε : A) := by
  simp [cornerRho']

omit [SetLike.GradedMonoid 𝒜] [∀ d, FiniteDimensional ℂ (𝒜 d)] in
/-- The coefficients `cornerRho` are uniformly convergent for `p` in the closed unit disc. -/
theorem uwConv_cornerRho (η ε : 𝒜 1) :
    UWConv (Metric.closedBall (0 : ℂ) 1) fun p k => (cornerRho η ε p k : A) := by
  refine UWConv.of_bounded fun ℓ => ⟨‖ℓ η‖ + ‖ℓ ε‖, fun p hp k => ?_⟩
  have hp' : ‖p‖ ≤ 1 := by simpa using hp
  rw [coe_cornerRho, map_add, map_neg, map_smul, smul_eq_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_mul, norm_neg, norm_pow]
  exact add_le_add_right
    (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hp')) _

omit [SetLike.GradedMonoid 𝒜] [∀ d, FiniteDimensional ℂ (𝒜 d)] in
theorem wConv_cornerRho (η ε : 𝒜 1) {p : ℂ} (hp : ‖p‖ ≤ 1) :
    WConv fun k => (cornerRho η ε p k : A) :=
  (uwConv_cornerRho η ε).wConv (by simpa using hp)

omit [SetLike.GradedMonoid 𝒜] in
/-- The sum of the power series with coefficients `cornerRho`. -/
theorem res_cornerRho (η ε : 𝒜 1) {p q : ℂ} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ < 1) :
    res (cornerRho η ε p) q = (q - 1)⁻¹ • η + (p * (p * q - 1)⁻¹) • ε := by
  apply Subtype.ext
  have e : (fun k => (cornerRho η ε p k : A)) =
      fun k => -(η : A) + p ^ (k + 1) • -(ε : A) := by
    funext k
    rw [coe_cornerRho, smul_neg, neg_smul]
  rw [coe_res, e, psum_add (𝒜 1) (fun _ => (𝒜 1).neg_mem η.2) (WConv.const _)
    (fun k => (𝒜 1).smul_mem _ ((𝒜 1).neg_mem ε.2)) (wConv_geometric _ hp) hq,
    psum_const _ hq, psum_geometric _ hp hq, Submodule.coe_add, Submodule.coe_smul,
    Submodule.coe_smul, smul_neg, smul_neg, ← neg_smul, ← neg_smul, ← inv_neg, neg_sub,
    ← mul_neg, ← inv_neg, neg_sub]

omit [SetLike.GradedMonoid 𝒜] [∀ d, FiniteDimensional ℂ (𝒜 d)] in
/-- The coefficients `cornerRho` are differentiable in `p`. -/
theorem wHasDerivAt_cornerRho (η ε : 𝒜 1) (p : ℂ) (k : ℕ) :
    WHasDerivAt (fun p => (cornerRho η ε p k : A)) (cornerRho' ε p k) p := by
  have h : HasDerivAt (fun p : ℂ => -(p ^ (k + 1))) (-(((k : ℂ) + 1) * p ^ k)) p := by
    have h0 := (hasDerivAt_pow (k + 1) p).fun_neg
    simpa using h0
  have h2 := (WHasDerivAt.const (-(η : A)) p).add (WHasDerivAt.smul_const h (ε : A))
  rw [zero_add] at h2
  rw [coe_cornerRho']
  simpa only [coe_cornerRho] using h2

omit [SetLike.GradedMonoid 𝒜] [∀ d, FiniteDimensional ℂ (𝒜 d)] in
/-- The sum of the power series with coefficients `cornerRho'`. -/
theorem res_cornerRho' (ε : 𝒜 1) {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    res (cornerRho' ε p) q = (-((p * q - 1)⁻¹ ^ 2)) • ε := by
  apply Subtype.ext
  rw [coe_res]
  refine WHasSum.wsum_eq fun ℓ => ?_
  have hpq : ‖p * q‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hp.le).trans_lt hq
  have hne : 1 - p * q ≠ 0 := fun h0 => by
    have : p * q = 1 := (sub_eq_zero.1 h0).symm
    rw [this, norm_one] at hpq
    exact lt_irrefl _ hpq
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hpq
  have h2 := hasSum_geometric_of_norm_lt_one hpq
  have h3 := ((h1.add h2).neg).mul_right (ℓ ε)
  have e1 : (fun i : ℕ => ℓ (q ^ i • (cornerRho' ε p i : A))) =
      fun i : ℕ => -((i : ℂ) * (p * q) ^ i + (p * q) ^ i) * ℓ ε := by
    funext i
    rw [coe_cornerRho', map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_pow]
    ring
  have e2 : ℓ (((-((p * q - 1)⁻¹ ^ 2)) • ε : 𝒜 1) : A) =
      -(p * q / (1 - p * q) ^ 2 + (1 - p * q)⁻¹) * ℓ ε := by
    rw [Submodule.coe_smul, map_smul, smul_eq_mul]
    congr 1
    have hne' : p * q - 1 ≠ 0 := fun h0 => hne (by rw [← neg_sub, h0, neg_zero])
    field_simp
    ring
  rw [e1, e2]
  exact h3

/-- The derivative with respect to the parameter `p` of the formal solution `P` in the
variable `q` of the Knizhnik–Zamolodchikov system in two variables
`∂W/∂q = (β / q + η / (q - 1) + p ε / (p q - 1)) W`,
`∂W/∂p = (α / p + γ / (p - 1) + q ε / (p q - 1)) W`, whose coefficients commute:
`∂P/∂p = (α / p + γ / (p - 1) + q ε / (p q - 1)) P - P (α / p + γ / (p - 1))`. -/
theorem dHasDerivAt_solP_cornerRho (α β γ η ε : 𝒜 1)
    (h1 : (α : A) * β = β * α) (h2 : (α : A) * η = η * α) (h3 : (β : A) * γ = γ * β)
    (h4 : (γ : A) * ε - ε * γ + (γ * η - η * γ) = 0)
    (h5 : (ε : A) * η - η * ε + (γ * η - η * γ) = 0)
    (h6 : (ε : A) * (α - β) - (α - β) * ε + (γ * η - η * γ) = 0)
    {p q : ℂ} (hp0 : p ≠ 0) (hp : ‖p‖ < 1) (hq : q ∈ lens) :
    DHasDerivAt 𝒜 (fun p => solP β (cornerRho η ε p) q)
      ((kzOmega α γ p + (q * (p * q - 1)⁻¹) • GradedCompletion.ofHomogeneous 𝒜 1 ε) *
          solP β (cornerRho η ε p) q - solP β (cornerRho η ε p) q * kzOmega α γ p) p := by
  have hpb : p ∈ Metric.ball (0 : ℂ) 1 := by simpa using hp
  have huw : UWConv (Metric.ball (0 : ℂ) 1) fun p k => (cornerRho η ε p k : A) :=
    (uwConv_cornerRho η ε).mono Metric.ball_subset_closedBall
  have hρ : WConv fun k => (cornerRho η ε p k : A) := wConv_cornerRho η ε hp.le
  have hρ' : WConv fun k => (cornerRho' ε p k : A) :=
    wConv_deriv_param Metric.isOpen_ball huw (fun t _ k => wHasDerivAt_cornerRho η ε t k) hpb
  have hparam := dHasDerivAt_solP_param β Metric.isOpen_ball huw
    (fun t _ k => wHasDerivAt_cornerRho η ε t k) hpb hq.1
  suffices hkey : ∀ z ∈ lens, dsolP β (cornerRho η ε p) (cornerRho' ε p) z =
      (kzOmega α γ p + (z * (p * z - 1)⁻¹) • GradedCompletion.ofHomogeneous 𝒜 1 ε) *
        solP β (cornerRho η ε p) z - solP β (cornerRho η ε p) z * kzOmega α γ p by
    rw [← hkey q hq]
    exact hparam
  have hp1 : p - 1 ≠ 0 := fun h => by
    have : p = 1 := sub_eq_zero.1 h
    rw [this, norm_one] at hp
    exact lt_irrefl _ hp
  obtain ⟨b, hb⟩ : ∃ b, b = GradedCompletion.ofHomogeneous 𝒜 1 β := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = GradedCompletion.ofHomogeneous 𝒜 1 ε := ⟨_, rfl⟩
  obtain ⟨w0, hw0⟩ : ∃ w0, w0 = kzOmega α γ p := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = solP β (cornerRho η ε p) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = dsolP β (cornerRho η ε p) (cornerRho' ε p) := ⟨_, rfl⟩
  rw [← he, ← hw0, ← hP, ← hQ]
  have hbw0 : b * w0 = w0 * b := by
    rw [hb, hw0, kzOmega, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
      smul_mul_assoc, (commute_ofHomogeneous_ofHomogeneous β α h1.symm).eq,
      (commute_ofHomogeneous_ofHomogeneous β γ h3).eq]
  obtain ⟨D, hDdef⟩ : ∃ D : ℂ → GradedCompletion 𝒜, D = fun z =>
      Q z - ((w0 + (z * (p * z - 1)⁻¹) • e) * P z - P z * w0) := ⟨_, rfl⟩
  have hD : ∀ z ∈ lens, DHasDerivAt 𝒜 D
      ((z⁻¹ • b + GradedCompletion.ofHomogeneous 𝒜 1 (res (cornerRho η ε p) z)) * D z -
        z⁻¹ • (D z * b)) z := by
    intro z hz
    have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero (mem_slitPlane_of_mem_lens hz)
    have hz1 : z - 1 ≠ 0 := fun h => by
      have h' : z = 1 := sub_eq_zero.1 h
      have := hz.1
      rw [h', norm_one] at this
      exact lt_irrefl _ this
    have hpz : p * z - 1 ≠ 0 := fun h => by
      have h' : p * z = 1 := sub_eq_zero.1 h
      have h'' : ‖p * z‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hp.le).trans_lt hz.1
      rw [h', norm_one] at h''
      exact lt_irrefl _ h''
    have hpz' : z * p - 1 ≠ 0 := by rwa [mul_comm]
    have hPz := dHasDerivAt_solP β hρ hz0 hz.1
    have hQz := dHasDerivAt_dsolP β hρ hρ' hz0 hz.1
    have hsc : HasDerivAt (fun z : ℂ => z * (p * z - 1)⁻¹) (-((p * z - 1)⁻¹ ^ 2)) z := by
      have h1 : HasDerivAt (fun z : ℂ => p * z - 1) p z := by
        simpa using ((hasDerivAt_id z).const_mul p).sub_const 1
      have h2 := (hasDerivAt_id' z).fun_mul (h1.fun_inv hpz)
      have e0 : 1 * (p * z - 1)⁻¹ + z * (-p / (p * z - 1) ^ 2) = -((p * z - 1)⁻¹ ^ 2) := by
        field_simp
        ring
      rw [e0] at h2
      exact h2
    have hw : DHasDerivAt 𝒜 (fun z => w0 + (z * (p * z - 1)⁻¹) • e)
        ((-((p * z - 1)⁻¹ ^ 2)) • e) z := by
      have h := (DHasDerivAt.const w0 z).add (DHasDerivAt.smul_const hsc e)
      rwa [zero_add] at h
    rw [← hP] at hPz
    rw [← hP, ← hQ, ← hb] at hQz
    rw [← hb] at hPz
    have hres' : GradedCompletion.ofHomogeneous 𝒜 1 (res (cornerRho' ε p) z) =
        (-((p * z - 1)⁻¹ ^ 2)) • e := by
      rw [res_cornerRho' ε hp hz.1, map_smul, he]
    rw [hres'] at hQz
    have hDz := hQz.sub ((hw.mul hPz).sub (hPz.mul_const w0))
    have hflat : (w0 + (z * (p * z - 1)⁻¹) • e) *
        (z⁻¹ • b + GradedCompletion.ofHomogeneous 𝒜 1 (res (cornerRho η ε p) z)) =
        (z⁻¹ • b + GradedCompletion.ofHomogeneous 𝒜 1 (res (cornerRho η ε p) z)) *
          (w0 + (z * (p * z - 1)⁻¹) • e) := by
      obtain ⟨wp, hwp⟩ : ∃ wp : 𝒜 1, wp = ((p - 1) * (p * z - 1)) • α + (p * (p * z - 1)) • γ +
        (p * (p - 1) * z) • ε := ⟨_, rfl⟩
      obtain ⟨wq, hwq⟩ : ∃ wq : 𝒜 1, wq = ((z - 1) * (p * z - 1)) • β + (z * (p * z - 1)) • η +
        (z * (z - 1) * p) • ε := ⟨_, rfl⟩
      have hA : (wp : A) * wq = wq * wp := by
        rw [hwp, hwq]
        simp only [Submodule.coe_add, Submodule.coe_smul]
        exact corner_flat_aux (α : A) β γ η ε h1 h2 h3 h4 h5 h6 p z
      have hcomm := commute_ofHomogeneous_ofHomogeneous wp wq hA
      have hw_eq : w0 + (z * (p * z - 1)⁻¹) • e =
          (p * (p - 1) * (p * z - 1))⁻¹ • GradedCompletion.ofHomogeneous 𝒜 1 wp := by
        have e1 : (p * (p - 1) * (p * z - 1))⁻¹ * ((p - 1) * (p * z - 1)) = p⁻¹ := by
          field_simp
        have e2 : (p * (p - 1) * (p * z - 1))⁻¹ * (p * (p * z - 1)) = (p - 1)⁻¹ := by
          field_simp
        have e3 : (p * (p - 1) * (p * z - 1))⁻¹ * (p * (p - 1) * z) = z * (p * z - 1)⁻¹ := by
          field_simp
        rw [hwp, map_add, map_add, map_smul, map_smul, map_smul, smul_add, smul_add, smul_smul,
          smul_smul, smul_smul, e1, e2, e3, hw0, kzOmega, he]
      have hΩ_eq : z⁻¹ • b + GradedCompletion.ofHomogeneous 𝒜 1 (res (cornerRho η ε p) z) =
          (z * (z - 1) * (p * z - 1))⁻¹ • GradedCompletion.ofHomogeneous 𝒜 1 wq := by
        have e1 : (z * (z - 1) * (p * z - 1))⁻¹ * ((z - 1) * (p * z - 1)) = z⁻¹ := by
          field_simp
        have e2 : (z * (z - 1) * (p * z - 1))⁻¹ * (z * (p * z - 1)) = (z - 1)⁻¹ := by
          field_simp
        have e3 : (z * (z - 1) * (p * z - 1))⁻¹ * (z * (z - 1) * p) = p * (p * z - 1)⁻¹ := by
          field_simp
        rw [hwq, map_add, map_add, map_smul, map_smul, map_smul, smul_add, smul_add, smul_smul,
          smul_smul, smul_smul, e1, e2, e3, res_cornerRho η ε hp.le hz.1, map_add, map_smul,
          map_smul, hb, add_assoc]
      rw [hw_eq, hΩ_eq]
      exact ((hcomm.smul_left _).smul_right _).eq
    have halg := corner_defect_aux b
      (GradedCompletion.ofHomogeneous 𝒜 1 (res (cornerRho η ε p) z))
      (w0 + (z * (p * z - 1)⁻¹) • e) w0 ((-((p * z - 1)⁻¹ ^ 2)) • e) (P z) (Q z) z⁻¹ hflat hbw0
    rw [hDdef]
    rw [← halg]
    exact hDz
  obtain ⟨E, hEdef⟩ : ∃ E : ℂ → GradedCompletion 𝒜, E = fun z =>
      D z * expS β (Complex.log z) := ⟨_, rfl⟩
  have hE : ∀ z ∈ lens, DHasDerivAt 𝒜 E
      ((z⁻¹ • b + GradedCompletion.ofHomogeneous 𝒜 1 (res (cornerRho η ε p) z)) * E z) z := by
    intro z hz
    have h := (hD z hz).mul (dHasDerivAt_expS (𝒜 := 𝒜) β
      (Complex.hasDerivAt_log (mem_slitPlane_of_mem_lens hz)))
    have e0 : (z⁻¹ • b + GradedCompletion.ofHomogeneous 𝒜 1 (res (cornerRho η ε p) z)) * E z =
        ((z⁻¹ • b + GradedCompletion.ofHomogeneous 𝒜 1 (res (cornerRho η ε p) z)) * D z -
          z⁻¹ • (D z * b)) * expS β (Complex.log z) +
        D z * (z⁻¹ • (GradedCompletion.ofHomogeneous 𝒜 1 β * expS β (Complex.log z))) := by
      rw [hEdef, ← hb]
      simp only [sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
      abel
    rw [e0, hEdef]
    exact h
  have hG : ∀ z ∈ lens, DHasDerivAt 𝒜 (solG β (cornerRho η ε p))
      ((z⁻¹ • b + GradedCompletion.ofHomogeneous 𝒜 1 (res (cornerRho η ε p) z)) *
        solG β (cornerRho η ε p) z) z := fun z hz => by
    rw [hb]
    exact dHasDerivAt_solG β hρ (mem_slitPlane_of_mem_lens hz) hz.1
  obtain ⟨c, hc⟩ : ∃ c, ∀ z ∈ lens, E z = solG β (cornerRho η ε p) z * c :=
    ⟨Ring.inverse (solG β (cornerRho η ε p) 2⁻¹) * E 2⁻¹,
      eq_mul_const_of_linear_ode isOpen_lens convex_lens.isPreconnected
        (fun x _ => by
          rw [hb, map_add, map_smul, GradedCompletion.component_ofHomogeneous,
            GradedCompletion.component_ofHomogeneous, if_neg (by norm_num),
            if_neg (by norm_num), smul_zero, add_zero])
        hG hE half_mem_lens
        (by rw [← mul_assoc, mul_inverse (component_zero_solG _ _ _), one_mul])⟩
  have hDE : ∀ z, D z = E z * expS β (-Complex.log z) := fun z => by
    rw [hEdef, mul_assoc, expS_mul_neg, mul_one]
  have hc1 : 1 + c = 1 := by
    have := nhdsWithin_lens_zero_neBot
    refine eq_one_of_conj_tendsto β (P := P) (Q := fun z => P z + D z) (t := Complex.log)
      (l := 𝓝[lens] 0) ?_ ?_ ?_
    · refine eventually_nhdsWithin_of_forall fun z hz => ?_
      have e1 : P z * expS β (Complex.log z) * (1 + c) * expS β (-Complex.log z) =
          P z * (expS β (Complex.log z) * expS β (-Complex.log z)) +
            P z * expS β (Complex.log z) * c * expS β (-Complex.log z) := by
        simp only [mul_add, add_mul, mul_one, mul_assoc]
      rw [e1, expS_mul_neg, mul_one, hDE z, hc z hz, solG, ← hP]
    · rw [hP]
      exact (dTendsto_solP_zero β hρ).mono_left nhdsWithin_le_nhds
    · have hPlim : DTendsto 𝒜 P (𝓝[lens] 0) 1 := by
        rw [hP]
        exact (dTendsto_solP_zero β hρ).mono_left nhdsWithin_le_nhds
      have hQlim : DTendsto 𝒜 Q (𝓝[lens] 0) 0 := by
        rw [hQ]
        exact (dTendsto_dsolP_zero β hρ hρ').mono_left nhdsWithin_le_nhds
      have hsc : Tendsto (fun z : ℂ => z * (p * z - 1)⁻¹) (𝓝[lens] 0) (𝓝 0) := by
        have hcont : ContinuousAt (fun z : ℂ => z * (p * z - 1)⁻¹) 0 :=
          continuousAt_id.mul (ContinuousAt.inv₀ (by fun_prop) (by simp))
        have h := hcont.tendsto
        simp only [zero_mul] at h
        exact h.mono_left nhdsWithin_le_nhds
      have hwlim := (DTendsto.const w0 (𝓝[lens] (0 : ℂ))).add (DTendsto.smul_const hsc e)
      have hDlim := hQlim.sub ((hwlim.mul hPlim).sub (hPlim.mul_const w0))
      have hsum := hPlim.add hDlim
      have e0 : (1 : GradedCompletion 𝒜) + (0 - ((w0 + (0 : ℂ) • e) * 1 - 1 * w0)) = 1 := by
        simp
      rw [e0] at hsum
      rw [hDdef]
      exact hsum
  have hc0 : c = 0 := by simpa using hc1
  intro z hz
  have h2 : D z = 0 := by rw [hDE z, hc z hz, hc0, mul_zero, zero_mul]
  rw [hDdef] at h2
  exact sub_eq_zero.1 h2

end Corner

section Edge

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  [∀ d, FiniteDimensional ℂ (𝒜 d)]

/-- Five elements of degree one in cyclic order such that neighbours commute and the cyclic
sum of the commutators of the elements two steps apart vanishes. -/
structure FiveCycle (a0 a1 a2 a3 a4 : 𝒜 1) : Prop where
  comm01 : (a0 : A) * a1 = a1 * a0
  comm12 : (a1 : A) * a2 = a2 * a1
  comm23 : (a2 : A) * a3 = a3 * a2
  comm34 : (a3 : A) * a4 = a4 * a3
  comm40 : (a4 : A) * a0 = a0 * a4
  flat : ((a0 : A) * a2 - a2 * a0) + (a1 * a3 - a3 * a1) + (a2 * a4 - a4 * a2) +
    (a3 * a0 - a0 * a3) + (a4 * a1 - a1 * a4) = 0

omit [SetLike.GradedMonoid 𝒜] [∀ d, FiniteDimensional ℂ (𝒜 d)] in
/-- The relations of a cycle of five elements are invariant under rotation. -/
theorem FiveCycle.rotate {a0 a1 a2 a3 a4 : 𝒜 1} (h : FiveCycle a0 a1 a2 a3 a4) :
    FiveCycle a1 a2 a3 a4 a0 :=
  ⟨h.comm12, h.comm23, h.comm34, h.comm40, h.comm01, by
    rw [← h.flat]
    abel⟩

/-- The solution of the Knizhnik–Zamolodchikov system in two variables `p`, `q` attached to a
cycle of five elements that is normalised at the corner `p = q = 0`: a power series in `q`
with coefficients depending on `p`, times `q ^ a1`, times the solution in `p` normalised at
`0` of the reduced equation with residues `a0` and `a2`. -/
noncomputable def corner (a0 a1 a2 a3 a4 : 𝒜 1) (p q : ℂ) : GradedCompletion 𝒜 :=
  solP a1 (cornerRho a4 (a3 - a2 - a4) p) q * expS a1 (Complex.log q) * kzG0 a0 a2 p

omit [∀ d, FiniteDimensional ℂ (𝒜 d)] in
theorem component_zero_corner (a0 a1 a2 a3 a4 : 𝒜 1) (p q : ℂ) :
    GradedCompletion.component 𝒜 0 (corner a0 a1 a2 a3 a4 p q) = 1 := by
  rw [corner, GradedCompletion.component_zero_mul, GradedCompletion.component_zero_mul,
    component_zero_solP, component_zero_expS, component_zero_kzG0, mul_one, mul_one]

/-- The differential equation of the corner solution in its second variable. -/
theorem dHasDerivAt_corner_right (a0 a1 a2 a3 a4 : 𝒜 1) {p q : ℂ} (hp : ‖p‖ ≤ 1)
    (hq : q ∈ Complex.slitPlane) (hq1 : ‖q‖ < 1) :
    DHasDerivAt 𝒜 (fun q => corner a0 a1 a2 a3 a4 p q)
      ((q⁻¹ • GradedCompletion.ofHomogeneous 𝒜 1 a1 +
        (q - 1)⁻¹ • GradedCompletion.ofHomogeneous 𝒜 1 a4 +
        (p * (p * q - 1)⁻¹) • GradedCompletion.ofHomogeneous 𝒜 1 (a3 - a2 - a4)) *
        corner a0 a1 a2 a3 a4 p q) q := by
  have h := (dHasDerivAt_solG a1 (wConv_cornerRho a4 (a3 - a2 - a4) hp) hq hq1).mul_const
    (kzG0 a0 a2 p)
  rw [res_cornerRho a4 (a3 - a2 - a4) hp hq1, map_add, map_smul, map_smul, ← add_assoc,
    mul_assoc] at h
  exact h

/-- The differential equation of the corner solution in its first variable. -/
theorem dHasDerivAt_corner_left {a0 a1 a2 a3 a4 : 𝒜 1} (h : FiveCycle a0 a1 a2 a3 a4)
    {p q : ℂ} (hp : p ∈ lens) (hq : q ∈ lens) :
    DHasDerivAt 𝒜 (fun p => corner a0 a1 a2 a3 a4 p q)
      ((kzOmega a0 a2 p +
        (q * (p * q - 1)⁻¹) • GradedCompletion.ofHomogeneous 𝒜 1 (a3 - a2 - a4)) *
        corner a0 a1 a2 a3 a4 p q) p := by
  have h4 : (a2 : A) * (a3 - a2 - a4 : 𝒜 1) - (a3 - a2 - a4 : 𝒜 1) * a2 +
      (a2 * a4 - a4 * a2) = 0 := by
    simp only [Submodule.coe_sub, mul_sub, sub_mul]
    linear_combination (norm := module) h.comm23
  have h5 : ((a3 - a2 - a4 : 𝒜 1) : A) * a4 - a4 * (a3 - a2 - a4 : 𝒜 1) +
      (a2 * a4 - a4 * a2) = 0 := by
    simp only [Submodule.coe_sub, mul_sub, sub_mul]
    linear_combination (norm := module) h.comm34
  have h6 : ((a3 - a2 - a4 : 𝒜 1) : A) * (a0 - a1) - (a0 - a1) * (a3 - a2 - a4 : 𝒜 1) +
      (a2 * a4 - a4 * a2) = 0 := by
    simp only [Submodule.coe_sub, mul_sub, sub_mul]
    linear_combination (norm := module) h.flat - h.comm12 - h.comm40
  have hkey := dHasDerivAt_solP_cornerRho a0 a1 a2 a4 (a3 - a2 - a4) h.comm01 h.comm40.symm
    h.comm12 h4 h5 h6 (Complex.slitPlane_ne_zero (mem_slitPlane_of_mem_lens hp)) hp.1 hq
  have hL := (hkey.mul_const (expS a1 (Complex.log q))).mul
    (dHasDerivAt_kzG0_of_mem_lens a0 a2 hp)
  have hcomm : Commute (expS a1 (Complex.log q)) (kzOmega a0 a2 p) := by
    rw [kzOmega]
    exact ((commute_expS_ofHomogeneous a1 a0 h.comm01.symm _).smul_right _).add_right
      ((commute_expS_ofHomogeneous a1 a2 h.comm12 _).smul_right _)
  have e : (kzOmega a0 a2 p +
        (q * (p * q - 1)⁻¹) • GradedCompletion.ofHomogeneous 𝒜 1 (a3 - a2 - a4)) *
        corner a0 a1 a2 a3 a4 p q =
      ((kzOmega a0 a2 p +
        (q * (p * q - 1)⁻¹) • GradedCompletion.ofHomogeneous 𝒜 1 (a3 - a2 - a4)) *
          solP a1 (cornerRho a4 (a3 - a2 - a4) p) q -
        solP a1 (cornerRho a4 (a3 - a2 - a4) p) q * kzOmega a0 a2 p) *
          expS a1 (Complex.log q) * kzG0 a0 a2 p +
      solP a1 (cornerRho a4 (a3 - a2 - a4) p) q * expS a1 (Complex.log q) *
        (kzOmega a0 a2 p * kzG0 a0 a2 p) := by
    rw [corner, sub_mul, sub_mul, mul_assoc (solP a1 (cornerRho a4 (a3 - a2 - a4) p) q)
      (kzOmega a0 a2 p), ← hcomm.eq]
    simp only [mul_assoc]
    rw [sub_add_cancel]
  rw [e]
  exact hL

/-- The connection formula along an edge of the pentagon: the solution normalised at the
corner `p = q = 0` is the solution normalised at the next corner, in the coordinates `q` and
`(1 - p) / (1 - p q)`, times the associator of `a0` and `a2`. -/
theorem corner_edge {a0 a1 a2 a3 a4 : 𝒜 1} (h : FiveCycle a0 a1 a2 a3 a4) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    corner a0 a1 a2 a3 a4 p q =
      corner a1 a2 a3 a4 a0 q (((1 - p) / (1 - p * q) : ℝ) : ℂ) * kzPhi a0 a2 := by
  have hqL : (q : ℂ) ∈ lens := ofReal_mem_lens hq0 hq1
  have hqn : ‖(q : ℂ)‖ ≤ 1 := hqL.1.le
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ → GradedCompletion 𝒜,
      L = fun t : ℝ => corner a0 a1 a2 a3 a4 (t : ℂ) (q : ℂ) := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ → GradedCompletion 𝒜,
      R = fun t : ℝ => corner a1 a2 a3 a4 a0 (q : ℂ) (((1 - t) / (1 - t * q) : ℝ) : ℂ) :=
    ⟨_, rfl⟩
  obtain ⟨Ω, hΩdef⟩ : ∃ Ω : ℝ → GradedCompletion 𝒜, Ω = fun t : ℝ => kzOmega a0 a2 (t : ℂ) +
      ((q : ℂ) * ((t : ℂ) * (q : ℂ) - 1)⁻¹) •
        GradedCompletion.ofHomogeneous 𝒜 1 (a3 - a2 - a4) := ⟨_, rfl⟩
  have hΩ0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, GradedCompletion.component 𝒜 0 (Ω t) = 0 := by
    intro t _
    have e : Ω t = kzOmega a0 a2 (t : ℂ) + ((q : ℂ) * ((t : ℂ) * (q : ℂ) - 1)⁻¹) •
        GradedCompletion.ofHomogeneous 𝒜 1 (a3 - a2 - a4) := by rw [hΩdef]
    rw [e, map_add, map_smul, component_zero_kzOmega, GradedCompletion.component_ofHomogeneous,
      if_neg (by norm_num), smul_zero, add_zero]
  have hs : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < 1 - t * q ∧ 0 < (1 - t) / (1 - t * q) ∧
      (1 - t) / (1 - t * q) < 1 := by
    intro t ht
    have htq : 0 < 1 - t * q := by nlinarith [ht.1, ht.2, hq0, hq1]
    refine ⟨htq, div_pos (sub_pos.2 ht.2) htq, ?_⟩
    rw [div_lt_one htq]
    nlinarith [ht.1, ht.2, hq0, hq1]
  have hL : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DHasDerivAt 𝒜 L (Ω t * L t) t := by
    intro t ht
    have h1 := (dHasDerivAt_corner_left h (ofReal_mem_lens ht.1 ht.2) hqL).scomp
      (h := fun y : ℝ => (y : ℂ)) (h' := 1) (x := t) (by
        simpa using (hasDerivAt_id t).ofReal_comp)
    rw [one_smul] at h1
    rw [hLdef, hΩdef]
    exact h1
  have hR : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DHasDerivAt 𝒜 R (Ω t * R t) t := by
    intro t ht
    obtain ⟨htq, hs0, hs1⟩ := hs t ht
    have hsL := ofReal_mem_lens hs0 hs1
    have hF := dHasDerivAt_corner_right a1 a2 a3 a4 a0 (p := (q : ℂ)) hqn
      (mem_slitPlane_of_mem_lens hsL) hsL.1
    have hh : HasDerivAt (fun y : ℝ => (((1 - y) / (1 - y * q) : ℝ) : ℂ))
        ((((q - 1) / (1 - t * q) ^ 2 : ℝ)) : ℂ) t := by
      have h0 : HasDerivAt (fun y : ℝ => (1 - y) / (1 - y * q))
          ((q - 1) / (1 - t * q) ^ 2) t := by
        have hn : HasDerivAt (fun y : ℝ => 1 - y) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub 1
        have hd : HasDerivAt (fun y : ℝ => 1 - y * q) (-q) t := by
          simpa using ((hasDerivAt_id t).mul_const q).const_sub 1
        have h2 := hn.fun_div hd htq.ne'
        have e0 : (-1 * (1 - t * q) - (1 - t) * -q) / (1 - t * q) ^ 2 =
            (q - 1) / (1 - t * q) ^ 2 := by
          congr 1
          ring
        rw [e0] at h2
        exact h2
      exact h0.ofReal_comp
    have h1 := DHasDerivAt.scomp (h := fun y : ℝ => (((1 - y) / (1 - y * q) : ℝ) : ℂ)) (x := t)
      hF hh
    have hcoef : (((q - 1) / (1 - t * q) ^ 2 : ℝ) : ℂ) •
        (((((1 - t) / (1 - t * q) : ℝ) : ℂ))⁻¹ • GradedCompletion.ofHomogeneous 𝒜 1 a2 +
          ((((1 - t) / (1 - t * q) : ℝ) : ℂ) - 1)⁻¹ • GradedCompletion.ofHomogeneous 𝒜 1 a0 +
          ((q : ℂ) * ((q : ℂ) * (((1 - t) / (1 - t * q) : ℝ) : ℂ) - 1)⁻¹) •
            GradedCompletion.ofHomogeneous 𝒜 1 (a4 - a3 - a0)) = Ω t := by
      rw [hΩdef]
      simp only [map_sub, kzOmega]
      push_cast
      refine edge_coefficient_aux _ _ _ _ (Complex.ofReal_ne_zero.2 ht.1.ne') ?_ ?_ ?_
      · exact sub_ne_zero.2 (by exact_mod_cast ht.2.ne)
      · exact sub_ne_zero.2 (by exact_mod_cast hq1.ne)
      · refine sub_ne_zero.2 ?_
        have : t * q ≠ 1 := by linarith
        exact_mod_cast this
    rw [hRdef, ← hcoef, smul_mul_assoc]
    exact h1
  have ht₀ : (2⁻¹ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨c, hc⟩ : ∃ c, ∀ t ∈ Set.Ioo (0 : ℝ) 1, L t = R t * c :=
    ⟨Ring.inverse (R 2⁻¹) * L 2⁻¹, eq_mul_const_of_linear_ode isOpen_Ioo isPreconnected_Ioo
      hΩ0 hR hL ht₀ (by
        rw [← mul_assoc, mul_inverse (by rw [hRdef]; exact component_zero_corner _ _ _ _ _ _ _),
          one_mul])⟩
  have hc1 : c * kzPhi a2 a0 = 1 := by
    have hga : (a2 : A) * a1 = a1 * a2 := h.comm12.symm
    have hgb : (a2 : A) * (a3 - a2 : 𝒜 1) = (a3 - a2 : 𝒜 1) * a2 := by
      rw [Submodule.coe_sub, mul_sub, sub_mul, h.comm23]
    obtain ⟨K', hK'⟩ : ∃ K', K' = kzG0 a1 (a3 - a2) (q : ℂ) := ⟨_, rfl⟩
    obtain ⟨K, hK⟩ : ∃ K, K = kzG0 a1 a3 (q : ℂ) := ⟨_, rfl⟩
    have hKK' : K = K' * expS a2 (Complex.log (1 - (q : ℂ))) := by
      have h0 := kzG0_add_right a1 (a3 - a2) a2 hga hgb hqL
      rwa [sub_add_cancel, ← hK, ← hK'] at h0
    have hK'comm : ∀ c, Commute K' (expS a2 c) := fun c => by
      rw [hK']
      exact commute_expS_of_commute a2 (commute_kzG0 a1 (a3 - a2) a2 hga hgb hqL.1) c
    have hKcomm : ∀ c, Commute K (expS a2 c) := fun c => by
      rw [hK]
      exact commute_expS_of_commute a2 (commute_kzG0 a1 a3 a2 hga h.comm23 hqL.1) c
    have hK'0 : GradedCompletion.component 𝒜 0 K' = 1 := by
      rw [hK']
      exact component_zero_kzG0 _ _ _
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    refine eq_one_of_conj_tendsto a2 (l := 𝓝[<] (1 : ℝ))
      (P := fun t : ℝ => Ring.inverse K' *
        (solP a2 (cornerRho a0 (a4 - a3 - a0) (q : ℂ)) (((1 - t) / (1 - t * q) : ℝ) : ℂ) *
          expS a2 (-Complex.log (1 - (t : ℂ) * (q : ℂ))) * K))
      (Q := fun t : ℝ => Ring.inverse K' *
        (solP a1 (cornerRho a4 (a3 - a2 - a4) (t : ℂ)) (q : ℂ) * expS a1 (Complex.log (q : ℂ)) *
          solP a2 (fun _ => -a0) (1 - (t : ℂ))))
      (t := fun t : ℝ => Complex.log (1 - (t : ℂ))) ?_ ?_ ?_
    · filter_upwards [hmem] with t ht
      obtain ⟨htq, hs0, hs1⟩ := hs t ht
      have hLt := hc t ht
      have e1 : L t = solP a1 (cornerRho a4 (a3 - a2 - a4) (t : ℂ)) (q : ℂ) *
          expS a1 (Complex.log (q : ℂ)) * solP a2 (fun _ => -a0) (1 - (t : ℂ)) *
          expS a2 (Complex.log (1 - (t : ℂ))) * kzPhi a0 a2 := by
        have e0 : L t = corner a0 a1 a2 a3 a4 (t : ℂ) (q : ℂ) := by rw [hLdef]
        rw [e0, corner, kzG0_eq_kzG1_mul_kzPhi a0 a2 (ofReal_mem_lens ht.1 ht.2)]
        simp only [kzG1, kzG0, solG, mul_assoc]
      have hlog : Complex.log ((((1 - t) / (1 - t * q) : ℝ)) : ℂ) =
          Complex.log (1 - (t : ℂ)) + -Complex.log (1 - (t : ℂ) * (q : ℂ)) := by
        rw [← Complex.ofReal_log hs0.le, Real.log_div (sub_pos.2 ht.2).ne' htq.ne',
          Complex.ofReal_sub, Complex.ofReal_log (sub_pos.2 ht.2).le, Complex.ofReal_log htq.le]
        push_cast
        ring
      have e2 : R t = solP a2 (cornerRho a0 (a4 - a3 - a0) (q : ℂ))
          (((1 - t) / (1 - t * q) : ℝ) : ℂ) * (expS a2 (Complex.log (1 - (t : ℂ))) *
            expS a2 (-Complex.log (1 - (t : ℂ) * (q : ℂ)))) * K := by
        have e0 : R t = corner a1 a2 a3 a4 a0 (q : ℂ) (((1 - t) / (1 - t * q) : ℝ) : ℂ) := by
          rw [hRdef]
        rw [e0, hK, corner, hlog, expS_add]
      rw [e1, e2] at hLt
      have hXK : expS a2 (Complex.log (1 - (t : ℂ))) * K =
          K * expS a2 (Complex.log (1 - (t : ℂ))) := (hKcomm _).eq.symm
      have hU : solP a1 (cornerRho a4 (a3 - a2 - a4) (t : ℂ)) (q : ℂ) *
          expS a1 (Complex.log (q : ℂ)) * solP a2 (fun _ => -a0) (1 - (t : ℂ)) =
          solP a2 (cornerRho a0 (a4 - a3 - a0) (q : ℂ)) (((1 - t) / (1 - t * q) : ℝ) : ℂ) *
            expS a2 (-Complex.log (1 - (t : ℂ) * (q : ℂ))) * K *
            expS a2 (Complex.log (1 - (t : ℂ))) * (c * kzPhi a2 a0) *
            expS a2 (-Complex.log (1 - (t : ℂ))) := by
        calc solP a1 (cornerRho a4 (a3 - a2 - a4) (t : ℂ)) (q : ℂ) *
              expS a1 (Complex.log (q : ℂ)) * solP a2 (fun _ => -a0) (1 - (t : ℂ))
            = solP a1 (cornerRho a4 (a3 - a2 - a4) (t : ℂ)) (q : ℂ) *
              expS a1 (Complex.log (q : ℂ)) * solP a2 (fun _ => -a0) (1 - (t : ℂ)) *
              expS a2 (Complex.log (1 - (t : ℂ))) * kzPhi a0 a2 * kzPhi a2 a0 *
              expS a2 (-Complex.log (1 - (t : ℂ))) := by
              rw [mul_assoc _ (kzPhi a0 a2) (kzPhi a2 a0), kzPhi_swap_mul a2 a0, mul_one,
                mul_assoc _ (expS a2 (Complex.log (1 - (t : ℂ)))), expS_mul_neg, mul_one]
          _ = solP a2 (cornerRho a0 (a4 - a3 - a0) (q : ℂ))
              (((1 - t) / (1 - t * q) : ℝ) : ℂ) * (expS a2 (Complex.log (1 - (t : ℂ))) *
              expS a2 (-Complex.log (1 - (t : ℂ) * (q : ℂ)))) * K * c * kzPhi a2 a0 *
              expS a2 (-Complex.log (1 - (t : ℂ))) := by rw [hLt]
          _ = _ := by
              rw [(commute_expS_expS a2 a2 rfl (Complex.log (1 - (t : ℂ)))
                (-Complex.log (1 - (t : ℂ) * (q : ℂ)))).eq]
              simp only [mul_assoc]
              rw [← mul_assoc (expS a2 (Complex.log (1 - (t : ℂ)))) K, hXK]
              simp only [mul_assoc]
      rw [hU]
      simp only [mul_assoc]
    · have hs_lim : Tendsto (fun t : ℝ => (((1 - t) / (1 - t * q) : ℝ) : ℂ)) (𝓝[<] 1) (𝓝 0) := by
        have hcont : ContinuousAt (fun t : ℝ => (((1 - t) / (1 - t * q) : ℝ) : ℂ)) 1 :=
          Complex.continuous_ofReal.continuousAt.comp (ContinuousAt.div (by fun_prop)
            (by fun_prop) (by rw [one_mul]; exact (sub_pos.2 hq1).ne'))
        have h0 := hcont.tendsto
        simp only [sub_self, zero_div, Complex.ofReal_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      have hY_lim : Tendsto (fun t : ℝ => -Complex.log (1 - (t : ℂ) * (q : ℂ))) (𝓝[<] 1)
          (𝓝 (-Complex.log (1 - (q : ℂ)))) := by
        have hcont : ContinuousAt (fun t : ℝ => -Complex.log (1 - (t : ℂ) * (q : ℂ))) 1 := by
          refine ContinuousAt.neg (ContinuousAt.clog ?_ ?_)
          · exact (continuous_const.sub
              (Complex.continuous_ofReal.mul continuous_const)).continuousAt
          · rw [Complex.ofReal_one, one_mul]
            exact mem_slitPlane_of_mem_lens (one_sub_mem_lens hqL)
        have h0 := hcont.tendsto
        simp only [Complex.ofReal_one, one_mul] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      have h1 := (dTendsto_solP_zero a2 (wConv_cornerRho a0 (a4 - a3 - a0) hqn)).comp hs_lim
      have h2 := ((h1.mul (dTendsto_expS (𝒜 := 𝒜) a2 hY_lim)).mul_const K).const_mul
        (Ring.inverse K')
      have e0 : Ring.inverse K' * (1 * expS a2 (-Complex.log (1 - (q : ℂ))) * K) = 1 := by
        rw [one_mul, hKK', ← mul_assoc (expS a2 (-Complex.log (1 - (q : ℂ)))),
          ← (hK'comm _).eq, mul_assoc K', expS_neg_mul, mul_one, inverse_mul hK'0]
      rw [e0] at h2
      exact h2
    · have hofReal : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[<] 1) (𝓝 1) := by
        have h0 := (Complex.continuous_ofReal.tendsto 1).mono_left
          (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
        rwa [Complex.ofReal_one] at h0
      have h1mt : Tendsto (fun t : ℝ => 1 - (t : ℂ)) (𝓝[<] 1) (𝓝 0) := by
        have h0 := hofReal.const_sub 1
        rwa [sub_self] at h0
      have hPlim := dTendsto_solP_param a1 (l := 𝓝[<] (1 : ℝ)) (s := Set.Icc (0 : ℝ) 1)
        (ρ := fun t : ℝ => cornerRho a4 (a3 - a2 - a4) (t : ℂ))
        (ρ₀ := cornerRho a4 (a3 - a2 - a4) 1)
        ((uwConv_cornerRho a4 (a3 - a2 - a4)).comp (fun t : ℝ => (t : ℂ)) fun t ht => by
          rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [ht.1], ht.2⟩)
        (wConv_cornerRho a4 (a3 - a2 - a4) (by simp))
        (by filter_upwards [hmem] with t ht using ⟨ht.1.le, ht.2.le⟩)
        (fun k => ((wHasDerivAt_cornerRho a4 (a3 - a2 - a4) 1 k).wTendsto).comp hofReal)
        hqL.1
      have hSlim := (dTendsto_solP_zero a2 (wConv_const_neg a0)).comp h1mt
      have h2 := ((hPlim.mul_const (expS a1 (Complex.log (q : ℂ)))).mul hSlim).const_mul
        (Ring.inverse K')
      have hρ1 : cornerRho a4 (a3 - a2 - a4) 1 = fun _ => -(a3 - a2) := by
        funext k
        simp only [cornerRho, one_pow, one_smul]
        abel
      have e0 : Ring.inverse K' * (solP a1 (cornerRho a4 (a3 - a2 - a4) 1) (q : ℂ) *
          expS a1 (Complex.log (q : ℂ)) * 1) = 1 := by
        rw [mul_one, hρ1]
        have e1 : solP a1 (fun _ => -(a3 - a2)) (q : ℂ) * expS a1 (Complex.log (q : ℂ)) = K' := by
          rw [hK']
          rfl
        rw [e1, inverse_mul hK'0]
      rw [e0] at h2
      exact h2
  have hcΦ : c = kzPhi a0 a2 := by
    calc c = c * (kzPhi a2 a0 * kzPhi a0 a2) := by rw [kzPhi_swap_mul, mul_one]
      _ = kzPhi a0 a2 := by rw [← mul_assoc, hc1, one_mul]
  have h1 := hc p ⟨hp0, hp1⟩
  rw [hLdef, hRdef, hcΦ] at h1
  exact h1

/-- The pentagon relation for the associator of a graded algebra, in cyclic form: for five
elements of degree one in cyclic order such that neighbours commute and the cyclic sum of the
commutators of the elements two steps apart vanishes, the product of the five associators of
the pairs of elements two steps apart is `1`. -/
theorem kzPhi_five_cycle (a0 a1 a2 a3 a4 : 𝒜 1) (h01 : (a0 : A) * a1 = a1 * a0)
    (h12 : (a1 : A) * a2 = a2 * a1) (h23 : (a2 : A) * a3 = a3 * a2)
    (h34 : (a3 : A) * a4 = a4 * a3) (h40 : (a4 : A) * a0 = a0 * a4)
    (hflat : ((a0 : A) * a2 - a2 * a0) + (a1 * a3 - a3 * a1) + (a2 * a4 - a4 * a2) +
      (a3 * a0 - a0 * a3) + (a4 * a1 - a1 * a4) = 0) :
    kzPhi a4 a1 * kzPhi a3 a0 * kzPhi a2 a4 * kzPhi a1 a3 * kzPhi a0 a2 = 1 := by
  have h : FiveCycle a0 a1 a2 a3 a4 := ⟨h01, h12, h23, h34, h40, hflat⟩
  obtain ⟨φ, hφ0, hφ1, hφ⟩ : ∃ φ : ℝ, 0 < φ ∧ φ < 1 ∧ (1 - φ) / (1 - φ * φ) = φ := by
    have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    have h5' : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    have hlo : 2 < Real.sqrt 5 := by nlinarith
    have hhi : Real.sqrt 5 < 3 := by nlinarith
    refine ⟨(Real.sqrt 5 - 1) / 2, by linarith, by linarith, ?_⟩
    have h2 : (Real.sqrt 5 - 1) / 2 * ((Real.sqrt 5 - 1) / 2) = 1 - (Real.sqrt 5 - 1) / 2 := by
      nlinarith
    have h3 : 1 - (Real.sqrt 5 - 1) / 2 * ((Real.sqrt 5 - 1) / 2) = (Real.sqrt 5 - 1) / 2 := by
      linarith
    rw [h3, div_eq_iff (by linarith)]
    linarith
  have e0 := corner_edge h hφ0 hφ1 hφ0 hφ1
  have e1 := corner_edge h.rotate hφ0 hφ1 hφ0 hφ1
  have e2 := corner_edge h.rotate.rotate hφ0 hφ1 hφ0 hφ1
  have e3 := corner_edge h.rotate.rotate.rotate hφ0 hφ1 hφ0 hφ1
  have e4 := corner_edge h.rotate.rotate.rotate.rotate hφ0 hφ1 hφ0 hφ1
  rw [hφ] at e0 e1 e2 e3 e4
  rw [e1, e2, e3, e4] at e0
  refine mul_left_cancel_of_component_zero
    (component_zero_corner a0 a1 a2 a3 a4 (φ : ℂ) (φ : ℂ)) ?_
  rw [mul_one]
  simp only [mul_assoc] at e0 ⊢
  exact e0.symm

end Edge

end KZAssociator
