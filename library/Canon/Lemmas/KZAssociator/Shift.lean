import Canon.Lemmas.KZAssociator.Solutions

/-!
# Shifting the residues of the reduced Knizhnik–Zamolodchikov equation

For elements `a`, `b` of degree one of a graded algebra and an element `g` of degree one that
commutes with both, the normalised solutions of `G' = (a / z + b / (z - 1)) G` for the pairs
`(a + g, b)` and `(a, b + g)` are those for `(a, b)` times a power of `z` or of `1 - z` with
exponent `g`, and the associator `Φ(a, b)` does not change.  The file also proves that the
solutions and the associator commute with `g`, and the uniqueness of the normalised solution on
any connected part of the cut unit disc that reaches the singular point, and sums the
geometric series of vectors that give the coefficient `m / (z - s)` with `s` outside the open
unit disc.
-/

namespace KZAssociator

open Finset Filter Topology

section CommuteLemmas

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]

/-- A series commutes with an element of degree one as soon as all its components do. -/
theorem commute_ofHomogeneous_one {S : GradedCompletion 𝒜} (g : 𝒜 1)
    (h : ∀ d, Commute (GradedCompletion.component 𝒜 d S) (g : A)) :
    Commute S (GradedCompletion.ofHomogeneous 𝒜 1 g) := by
  refine GradedCompletion.ext fun n => ?_
  rcases n with _ | n
  · rw [component_zero_mul_ofHomogeneous_one, component_zero_ofHomogeneous_one_mul]
  · rw [component_mul_ofHomogeneous_one, component_ofHomogeneous_one_mul]
    exact (h n).eq

/-- The components of a series that commutes with an element of degree one commute with it. -/
theorem commute_component {S : GradedCompletion 𝒜} (g : 𝒜 1)
    (h : Commute S (GradedCompletion.ofHomogeneous 𝒜 1 g)) (d : ℕ) :
    Commute (GradedCompletion.component 𝒜 d S) (g : A) := by
  have h1 := congr(GradedCompletion.component 𝒜 (d + 1) $(h.eq))
  rwa [component_mul_ofHomogeneous_one, component_ofHomogeneous_one_mul] at h1

/-- The inverse of a series with constant term `1` commutes with what the series commutes
with. -/
theorem commute_inverse {S T : GradedCompletion 𝒜}
    (hS : GradedCompletion.component 𝒜 0 S = 1) (h : Commute S T) :
    Commute (Ring.inverse S) T := by
  have h1 : Ring.inverse S * T = Ring.inverse S * T * (S * Ring.inverse S) := by
    rw [mul_inverse hS, mul_one]
  have h2 : Ring.inverse S * T * (S * Ring.inverse S) = T * Ring.inverse S := by
    rw [mul_assoc, ← mul_assoc T, ← h.eq, mul_assoc, ← mul_assoc, ← mul_assoc, inverse_mul hS,
      one_mul]
  exact h1.trans h2

/-- The exponential series of `a` commutes with an element of degree one that commutes with
`a`. -/
theorem commute_expS_ofHomogeneous (a g : 𝒜 1) (h : (a : A) * g = g * a) (c : ℂ) :
    Commute (expS a c) (GradedCompletion.ofHomogeneous 𝒜 1 g) :=
  commute_ofHomogeneous_one g fun d => by
    rw [component_expS]
    exact (Commute.pow_left (show Commute (a : A) g from h) d).smul_left _

/-- The exponential series of two commuting elements of degree one commute. -/
theorem commute_expS_expS (a b : 𝒜 1) (h : (a : A) * b = b * a) (c c' : ℂ) :
    Commute (expS a c) (expS b c') :=
  commute_expS b c' fun d => by
    rw [component_expS]
    exact (Commute.pow_left (show Commute (a : A) b from h) d).smul_left _

/-- The exponential series of a sum of two commuting elements of degree one. -/
theorem expS_add_of_commute (a b : 𝒜 1) (h : (a : A) * b = b * a) (c : ℂ) :
    expS (a + b) c = expS a c * expS b c := by
  rw [expS_eq_exp, expS_eq_exp, expS_eq_exp, map_add, smul_add]
  refine GradedCompletion.exp_add ?_ ?_ ?_
  · rw [map_smul, GradedCompletion.component_ofHomogeneous, if_neg (by norm_num), smul_zero]
  · rw [map_smul, GradedCompletion.component_ofHomogeneous, if_neg (by norm_num), smul_zero]
  · refine (Commute.smul_left ?_ c).smul_right c
    refine commute_ofHomogeneous_one b fun d => ?_
    rw [GradedCompletion.component_ofHomogeneous]
    split_ifs
    · exact h
    · exact Commute.zero_left _

/-- Rescaling the element of degree one rescales the parameter of the exponential series. -/
theorem expS_smul (s : ℂ) (a : 𝒜 1) (c : ℂ) : expS (s • a) c = expS a (s * c) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_expS, component_expS, Submodule.coe_smul, smul_pow, smul_smul]
  congr 1
  ring

theorem expS_neg_left (a : 𝒜 1) (c : ℂ) : expS (-a) c = expS a (-c) := by
  have h : -a = (-1 : ℂ) • a := Subtype.ext (by simp)
  rw [h, expS_smul, neg_one_mul]

omit [SetLike.GradedMonoid 𝒜] in
/-- An element that commutes with `a` and with the coefficients `ρ k` commutes with the
coefficients of the formal solution. -/
theorem mul_coef_comm (a : 𝒜 1) (ρ : ℕ → 𝒜 1) (g : A) (hga : g * a = a * g)
    (hgρ : ∀ k, g * ρ k = ρ k * g) (d i : ℕ) : g * coef a ρ d i = coef a ρ d i * g := by
  induction d generalizing i with
  | zero =>
    rcases i with _ | i
    · rw [coef_zero_zero, mul_one, one_mul]
    · rw [coef_zero_succ, mul_zero, zero_mul]
  | succ d ih =>
    rcases i with _ | i
    · rw [coef_succ_zero, mul_zero, zero_mul]
    · rw [coef_succ_succ, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul,
        Finset.mul_sum, Finset.sum_mul]
      congr 2
      · rw [← mul_assoc, hga, mul_assoc, ih, mul_assoc, mul_assoc, ← mul_assoc g, ih, mul_assoc,
          hga]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [← mul_assoc, hgρ, mul_assoc, ih, mul_assoc]

variable [∀ d, FiniteDimensional ℂ (𝒜 d)]

/-- The formal solution commutes with an element of degree one that commutes with `a` and the
coefficients `ρ k`. -/
theorem commute_solP (a : 𝒜 1) {ρ : ℕ → 𝒜 1} (hρ : WConv fun k => (ρ k : A)) (g : 𝒜 1)
    (hga : (g : A) * a = a * g) (hgρ : ∀ k, (g : A) * ρ k = ρ k * g) {z : ℂ} (hz : ‖z‖ < 1) :
    Commute (solP a ρ z) (GradedCompletion.ofHomogeneous 𝒜 1 g) :=
  commute_ofHomogeneous_one g fun d => by
    rw [component_solP]
    have h1 := psum_linear (𝒜 d) (coef_mem a ρ d) (wConv_coef a hρ d) hz
      (LinearMap.mulLeft ℂ (g : A))
    have h2 := psum_linear (𝒜 d) (coef_mem a ρ d) (wConv_coef a hρ d) hz
      (LinearMap.mulRight ℂ (g : A))
    simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at h1 h2
    show psum (coef a ρ d) z * g = g * psum (coef a ρ d) z
    rw [← h1, ← h2]
    congr 1
    funext i
    exact (mul_coef_comm a ρ g hga hgρ d i).symm

/-- The solution `G = P exp (log z a)` commutes with an element of degree one that commutes
with `a` and the coefficients `ρ k`. -/
theorem commute_solG (a : 𝒜 1) {ρ : ℕ → 𝒜 1} (hρ : WConv fun k => (ρ k : A)) (g : 𝒜 1)
    (hga : (g : A) * a = a * g) (hgρ : ∀ k, (g : A) * ρ k = ρ k * g) {z : ℂ} (hz : ‖z‖ < 1) :
    Commute (solG a ρ z) (GradedCompletion.ofHomogeneous 𝒜 1 g) :=
  (commute_solP a hρ g hga hgρ hz).mul_left (commute_expS_ofHomogeneous a g hga.symm _)

/-- The solution normalised at `0` commutes with an element of degree one that commutes with
`a` and `b`. -/
theorem commute_kzG0 (a b g : 𝒜 1) (hga : (g : A) * a = a * g) (hgb : (g : A) * b = b * g)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Commute (kzG0 a b z) (GradedCompletion.ofHomogeneous 𝒜 1 g) :=
  commute_solG a (wConv_const_neg b) g hga (fun _ => by
    rw [Submodule.coe_neg, mul_neg, neg_mul, hgb]) hz

/-- The solution normalised at `1` commutes with an element of degree one that commutes with
`a` and `b`. -/
theorem commute_kzG1 (a b g : 𝒜 1) (hga : (g : A) * a = a * g) (hgb : (g : A) * b = b * g)
    {z : ℂ} (hz : ‖1 - z‖ < 1) :
    Commute (kzG1 a b z) (GradedCompletion.ofHomogeneous 𝒜 1 g) :=
  commute_kzG0 b a g hgb hga hz

/-- The associator `Φ(a, b)` commutes with an element of degree one that commutes with `a`
and `b`. -/
theorem commute_kzPhi (a b g : 𝒜 1) (hga : (g : A) * a = a * g) (hgb : (g : A) * b = b * g) :
    Commute (kzPhi a b) (GradedCompletion.ofHomogeneous 𝒜 1 g) :=
  (commute_inverse (component_zero_kzG1 a b _)
    (commute_kzG1 a b g hga hgb (one_sub_mem_lens half_mem_lens).1)).mul_left
    (commute_kzG0 a b g hga hgb half_mem_lens.1)

omit [∀ d, FiniteDimensional ℂ (𝒜 d)] in
/-- A series that commutes with an element `g` of degree one commutes with the exponential
series of `g`. -/
theorem commute_expS_of_commute {S : GradedCompletion 𝒜} (g : 𝒜 1)
    (h : Commute S (GradedCompletion.ofHomogeneous 𝒜 1 g)) (c : ℂ) : Commute S (expS g c) :=
  commute_expS g c (commute_component g h)

end CommuteLemmas

section Shift

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  [∀ d, FiniteDimensional ℂ (𝒜 d)]

/-- Uniqueness of the solution `G = P exp (log z a)` of `G' = (a / z + r(z)) G` on an open
connected part `s` of the unit disc cut along the negative real axis that has `0` in its
closure: a solution on `s` of the form `F(z) exp (log z a)` with `F(z) → 1` as `z → 0` in `s`
is `solG`. -/
theorem eq_solG_of_asymptotics (a : 𝒜 1) {ρ : ℕ → 𝒜 1} (hρ : WConv fun k => (ρ k : A))
    {s : Set ℂ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (hsub : ∀ z ∈ s, z ∈ Complex.slitPlane ∧ ‖z‖ < 1) {G F : ℂ → GradedCompletion 𝒜}
    (hG : ∀ z ∈ s, DHasDerivAt 𝒜 G ((z⁻¹ • GradedCompletion.ofHomogeneous 𝒜 1 a +
      GradedCompletion.ofHomogeneous 𝒜 1 (res ρ z)) * G z) z)
    [hne : (𝓝[s] (0 : ℂ)).NeBot] (hF : DTendsto 𝒜 F (𝓝[s] 0) 1)
    (hGF : ∀ z ∈ s, G z = F z * expS a (Complex.log z)) :
    ∀ z ∈ s, G z = solG a ρ z := by
  obtain ⟨x₀, hx₀⟩ := hne.nonempty_of_mem self_mem_nhdsWithin
  have hc := eq_mul_const_of_linear_ode hs hs'
    (Ω := fun z => z⁻¹ • GradedCompletion.ofHomogeneous 𝒜 1 a +
      GradedCompletion.ofHomogeneous 𝒜 1 (res ρ z))
    (fun x _ => by
      rw [map_add, map_smul, GradedCompletion.component_ofHomogeneous,
        GradedCompletion.component_ofHomogeneous, if_neg (by norm_num), if_neg (by norm_num),
        smul_zero, add_zero])
    (fun x hx => dHasDerivAt_solG a hρ (hsub x hx).1 (hsub x hx).2) hG hx₀
    (c := Ring.inverse (solG a ρ x₀) * G x₀)
    (by rw [← mul_assoc, mul_inverse (component_zero_solG a ρ _), one_mul])
  have hone : Ring.inverse (solG a ρ x₀) * G x₀ = 1 := by
    refine eq_one_of_conj_tendsto a (P := solP a ρ) (Q := F) (t := Complex.log)
      (l := 𝓝[s] 0) ?_ ((dTendsto_solP_zero a hρ).mono_left nhdsWithin_le_nhds) hF
    refine eventually_nhdsWithin_of_forall fun z hz => ?_
    have h1 := hc z hz
    rw [hGF z hz, solG] at h1
    calc F z = F z * expS a (Complex.log z) * expS a (-Complex.log z) := by
          rw [mul_assoc, expS_mul_neg, mul_one]
      _ = _ := by rw [h1]
  intro z hz
  rw [hc z hz, hone, mul_one]

/-- The solution normalised at `0` for `(a, b + g)`, where `g` commutes with `a` and `b`. -/
theorem kzG0_add_right (a b g : 𝒜 1) (hga : (g : A) * a = a * g) (hgb : (g : A) * b = b * g)
    {z : ℂ} (hz : z ∈ lens) :
    kzG0 a (b + g) z = kzG0 a b z * expS g (Complex.log (1 - z)) := by
  refine (eq_kzG0_of_asymptotics a (b + g)
    (G := fun z => kzG0 a b z * expS g (Complex.log (1 - z)))
    (F := fun z => solP a (fun _ => -b) z * expS g (Complex.log (1 - z))) ?_ ?_ ?_ z hz).symm
  · intro w hw
    have hl : HasDerivAt (fun y : ℂ => Complex.log (1 - y)) ((w - 1)⁻¹) w := by
      have h3 := (Complex.hasDerivAt_log (mem_slitPlane_of_mem_lens (one_sub_mem_lens hw))).comp w
        ((hasDerivAt_id w).const_sub 1)
      have e : (1 - w)⁻¹ * -1 = (w - 1)⁻¹ := by rw [mul_neg_one, ← inv_neg, neg_sub]
      rw [← e]
      exact h3
    have h := (dHasDerivAt_kzG0_of_mem_lens a b hw).mul (dHasDerivAt_expS (𝒜 := 𝒜) g hl)
    have e : kzOmega a (b + g) w * (kzG0 a b w * expS g (Complex.log (1 - w))) =
        kzOmega a b w * kzG0 a b w * expS g (Complex.log (1 - w)) + kzG0 a b w *
          ((w - 1)⁻¹ • (GradedCompletion.ofHomogeneous 𝒜 1 g * expS g (Complex.log (1 - w)))) := by
      rw [mul_smul_comm, ← mul_assoc (kzG0 a b w), (commute_kzG0 a b g hga hgb hw.1).eq,
        kzOmega, kzOmega, map_add, smul_add, ← add_assoc, add_mul _ ((w - 1)⁻¹ • _),
        smul_mul_assoc, mul_assoc, mul_assoc]
    rw [e]
    exact h
  · have hlog : Tendsto (fun w : ℂ => Complex.log (1 - w)) (𝓝[lens] 0) (𝓝 0) := by
      have h1 : ContinuousAt (fun w : ℂ => Complex.log (1 - w)) 0 :=
        ContinuousAt.clog (continuousAt_const.sub continuousAt_id) (by simp)
      have h2 := h1.tendsto
      simp only [sub_zero, Complex.log_one] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have h1 := ((dTendsto_solP_zero a (wConv_const_neg b)).mono_left
      (nhdsWithin_le_nhds (s := lens))).mul (dTendsto_expS (𝒜 := 𝒜) g hlog)
    rwa [expS_zero, mul_one] at h1
  · intro w _
    rw [kzG0, solG, mul_assoc, mul_assoc, (commute_expS_expS a g hga.symm _ _).eq]

/-- The solution normalised at `0` for `(a + g, b)`, where `g` commutes with `a` and `b`. -/
theorem kzG0_add_left (a b g : 𝒜 1) (hga : (g : A) * a = a * g) (hgb : (g : A) * b = b * g)
    {z : ℂ} (hz : z ∈ lens) :
    kzG0 (a + g) b z = kzG0 a b z * expS g (Complex.log z) := by
  refine (eq_kzG0_of_asymptotics (a + g) b
    (G := fun z => kzG0 a b z * expS g (Complex.log z))
    (F := solP a (fun _ => -b)) ?_ ?_ ?_ z hz).symm
  · intro w hw
    have h := (dHasDerivAt_kzG0_of_mem_lens a b hw).mul
      (dHasDerivAt_expS (𝒜 := 𝒜) g (Complex.hasDerivAt_log (mem_slitPlane_of_mem_lens hw)))
    have e : kzOmega (a + g) b w * (kzG0 a b w * expS g (Complex.log w)) =
        kzOmega a b w * kzG0 a b w * expS g (Complex.log w) + kzG0 a b w *
          (w⁻¹ • (GradedCompletion.ofHomogeneous 𝒜 1 g * expS g (Complex.log w))) := by
      rw [mul_smul_comm, ← mul_assoc (kzG0 a b w), (commute_kzG0 a b g hga hgb hw.1).eq,
        kzOmega, kzOmega, map_add, smul_add, add_right_comm, add_mul _ (w⁻¹ • _),
        smul_mul_assoc, mul_assoc, mul_assoc]
    rw [e]
    exact h
  · exact (dTendsto_solP_zero a (wConv_const_neg b)).mono_left nhdsWithin_le_nhds
  · intro w _
    rw [kzG0, solG, mul_assoc, ← expS_add_of_commute a g hga.symm]

/-- The solution normalised at `1` for `(a + g, b)`, where `g` commutes with `a` and `b`. -/
theorem kzG1_add_left (a b g : 𝒜 1) (hga : (g : A) * a = a * g) (hgb : (g : A) * b = b * g)
    {z : ℂ} (hz : z ∈ lens) :
    kzG1 (a + g) b z = kzG1 a b z * expS g (Complex.log z) := by
  have h := kzG0_add_right b a g hgb hga (one_sub_mem_lens hz)
  rwa [sub_sub_cancel] at h

/-- The solution normalised at `1` for `(a, b + g)`, where `g` commutes with `a` and `b`. -/
theorem kzG1_add_right (a b g : 𝒜 1) (hga : (g : A) * a = a * g) (hgb : (g : A) * b = b * g)
    {z : ℂ} (hz : z ∈ lens) :
    kzG1 a (b + g) z = kzG1 a b z * expS g (Complex.log (1 - z)) :=
  kzG0_add_left b a g hgb hga (one_sub_mem_lens hz)

omit [∀ d, FiniteDimensional ℂ (𝒜 d)] in
/-- Left cancellation of a series with constant term `1`. -/
theorem mul_left_cancel_of_component_zero {S X Y : GradedCompletion 𝒜}
    (hS : GradedCompletion.component 𝒜 0 S = 1) (h : S * X = S * Y) : X = Y := by
  have h1 := congrArg (fun T => Ring.inverse S * T) h
  simpa only [← mul_assoc, inverse_mul hS, one_mul] using h1

/-- The associator does not change when an element of degree one that commutes with `a` and
`b` is added to `a`. -/
theorem kzPhi_add_left (a b g : 𝒜 1) (hga : (g : A) * a = a * g) (hgb : (g : A) * b = b * g) :
    kzPhi (a + g) b = kzPhi a b := by
  have h0 := kzG0_eq_kzG1_mul_kzPhi (a + g) b half_mem_lens
  rw [kzG0_add_left a b g hga hgb half_mem_lens, kzG1_add_left a b g hga hgb half_mem_lens,
    kzG0_eq_kzG1_mul_kzPhi a b half_mem_lens, mul_assoc, mul_assoc] at h0
  have h1 := mul_left_cancel_of_component_zero (component_zero_kzG1 a b _) h0
  rw [(commute_expS_of_commute g (commute_kzPhi a b g hga hgb) _).eq] at h1
  exact (mul_left_cancel_of_component_zero (component_zero_expS g _) h1).symm

/-- The associator does not change when an element of degree one that commutes with `a` and
`b` is added to `b`. -/
theorem kzPhi_add_right (a b g : 𝒜 1) (hga : (g : A) * a = a * g) (hgb : (g : A) * b = b * g) :
    kzPhi a (b + g) = kzPhi a b := by
  have h0 := kzG0_eq_kzG1_mul_kzPhi a (b + g) half_mem_lens
  rw [kzG0_add_right a b g hga hgb half_mem_lens, kzG1_add_right a b g hga hgb half_mem_lens,
    kzG0_eq_kzG1_mul_kzPhi a b half_mem_lens, mul_assoc, mul_assoc] at h0
  have h1 := mul_left_cancel_of_component_zero (component_zero_kzG1 a b _) h0
  rw [(commute_expS_of_commute g (commute_kzPhi a b g hga hgb) _).eq] at h1
  exact (mul_left_cancel_of_component_zero (component_zero_expS g _) h1).symm

end Shift

section Geometric

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- A geometric sequence of vectors with ratio of norm at most one has radius of convergence
at least one. -/
theorem wConv_geometric (m : M) {w : ℂ} (hw : ‖w‖ ≤ 1) : WConv fun k : ℕ => w ^ (k + 1) • m :=
  fun ℓ => SConv.of_bounded (C := ‖ℓ m‖) fun i => by
    rw [map_smul, smul_eq_mul, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)

/-- The sum of a geometric series of vectors: `∑ w ^ (k + 1) z ^ k m = (w / (1 - w z)) m`. -/
theorem psum_geometric (m : M) {w z : ℂ} (hw : ‖w‖ ≤ 1) (hz : ‖z‖ < 1) :
    psum (fun k : ℕ => w ^ (k + 1) • m) z = (w * (1 - w * z)⁻¹) • m := by
  refine WHasSum.wsum_eq fun ℓ => ?_
  have h1 : ‖w * z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans_lt hz
  have h2 := ((hasSum_geometric_of_norm_lt_one h1).mul_left w).mul_right (ℓ m)
  have h3 : (fun i : ℕ => ℓ (z ^ i • w ^ (i + 1) • m)) = fun i => w * (w * z) ^ i * ℓ m := by
    funext i
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_pow]
    ring
  rw [h3, map_smul, smul_eq_mul]
  exact h2

end Geometric

end KZAssociator
