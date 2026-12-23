/-
An embedding of a closed upper half plane into the upper half plane which commutes with the
unit translation and goes to infinity with the height is undone, on its image, by the end of
a family of homeomorphisms of the plane which commute with the translation and fix a lower
half plane.
-/
import Canon.Lemmas.Jordan.HalfPlaneNormal
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Jordan.CurveIsotopy
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Periodic embeddings of a half plane

The map `w ↦ exp (2πi w)` presents the upper half plane as the universal cover of the punctured
unit disc, the unit translation generating the deck group.  An embedding of a closed half plane
`R₀ ≤ im` into the upper half plane which commutes with the translation and is proper towards
`im → +∞` descends to an embedding of a closed disc around the puncture.  Its boundary circle
is ambient isotopic to a round circle, and the isotopy lifts to the half plane.

## Main results

* `Jordan.exists_lift_exp_two_pi`: a continuous family of homeomorphisms of the plane starting
  at the identity and fixing the origin lifts through `w ↦ exp (2πi w)` to a continuous family
  of homeomorphisms which commute with the unit translation.
* `Jordan.exists_homeomorph_round_of_periodic`: a homeomorphism of the plane commuting with the
  translation which carries the image of the half plane under a periodic proper embedding onto
  a half plane.
* `Jordan.exists_isotopy_halfPlane_of_periodic`: the family of homeomorphisms of the plane,
  commuting with the translation and fixing a lower half plane, whose end undoes a periodic
  proper embedding of a half plane.
-/

open Set Metric Topology Complex

namespace Jordan

/-! ### The exponential covering of the punctured plane -/

/-- The norm of `exp (2πi w)`. -/
theorem norm_exp_two_pi_I_mul (w : ℂ) :
    ‖Complex.exp (2 * Real.pi * I * w)‖ = Real.exp (-(2 * Real.pi * w.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [mul_re]

/-- Two points have the same image under `w ↦ exp (2πi w)` exactly when they differ by an
integer. -/
theorem exp_two_pi_I_mul_eq_iff {w w' : ℂ} :
    Complex.exp (2 * Real.pi * I * w) = Complex.exp (2 * Real.pi * I * w') ↔
      ∃ n : ℤ, w = w' + n := by
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, mul_left_cancel₀ h2 ?_⟩
    rw [hn]
    ring
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring⟩

/-- The value of `exp (2πi w)` at the logarithm of a nonzero number, divided by `2πi`. -/
theorem exp_two_pi_I_mul_log_div {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (2 * Real.pi * I * (Complex.log z / (2 * Real.pi * I))) = z := by
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  rw [mul_div_cancel₀ _ h2, Complex.exp_log hz]

/-- A continuous function on a preconnected space with integer values is constant. -/
theorem eq_of_continuous_of_forall_exists_int {T : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] {d : T → ℂ} (hd : Continuous d) (hint : ∀ t, ∃ n : ℤ, d t = n)
    (t₀ t : T) : d t = d t₀ := by
  have hclopen : IsClopen {t | d t = d t₀} := by
    refine ⟨isClosed_eq hd continuous_const, ?_⟩
    have hpre : {t | d t = d t₀} = d ⁻¹' ball (d t₀) 1 := by
      ext s
      simp only [mem_ofPred_eq, mem_preimage, mem_ball, dist_eq_norm]
      constructor
      · intro h
        rw [h]
        simp
      · intro h
        obtain ⟨n, hn⟩ := hint s
        obtain ⟨n₀, hn₀⟩ := hint t₀
        rw [hn, hn₀] at h ⊢
        rw [← Int.cast_sub, Complex.norm_intCast] at h
        have h1 : |n - n₀| < 1 := by exact_mod_cast h
        rw [sub_eq_zero.1 (Int.abs_lt_one_iff.1 h1)]
    rw [hpre]
    exact isOpen_ball.preimage hd
  have huniv := hclopen.eq_univ ⟨t₀, rfl⟩
  exact (huniv ▸ mem_univ t : t ∈ {t | d t = d t₀})

/-- A map which commutes with the unit translation on a set invariant under it commutes there
with every integer translation. -/
theorem apply_add_intCast_of_apply_add_one {f : ℂ → ℂ} {T : Set ℂ}
    (hT : ∀ w, w + 1 ∈ T ↔ w ∈ T) (hf : ∀ w ∈ T, f (w + 1) = f w + 1) (n : ℤ) :
    ∀ w ∈ T, w + n ∈ T ∧ f (w + n) = f w + n := by
  induction n using Int.induction_on with
  | zero =>
    intro w hw
    simp [hw]
  | succ k ih =>
    intro w hw
    obtain ⟨h1, h2⟩ := ih w hw
    have e : w + ((k + 1 : ℕ) : ℤ) = (w + (k : ℤ)) + 1 := by
      push_cast
      ring
    have e' : (((k : ℤ) + 1 : ℤ) : ℂ) = (k : ℤ) + 1 := by push_cast; ring
    refine ⟨?_, ?_⟩
    · rw [e', ← add_assoc]
      exact (hT _).2 h1
    · rw [e', ← add_assoc, hf _ h1, h2]
      ring
  | pred k ih =>
    intro w hw
    obtain ⟨h1, h2⟩ := ih w hw
    have e : w + ((-(k : ℤ) : ℤ) : ℂ) = (w + ((-(k : ℤ) - 1 : ℤ) : ℂ)) + 1 := by
      push_cast
      ring
    have hmem : w + ((-(k : ℤ) - 1 : ℤ) : ℂ) ∈ T := by
      rw [← hT, ← e]
      exact h1
    refine ⟨hmem, ?_⟩
    have h3 := hf _ hmem
    rw [← e, h2] at h3
    have : f (w + ((-(k : ℤ) - 1 : ℤ) : ℂ)) = f w + ((-(k : ℤ) : ℤ) : ℂ) - 1 := by
      rw [h3]
      ring
    rw [this]
    push_cast
    ring

/-- **Lifting an isotopy of the plane through the exponential.**  A continuous family `K t`,
`0 ≤ t ≤ 1`, of homeomorphisms of the plane which starts at the identity and fixes the origin
lifts through `w ↦ exp (2πi w)` to a continuous family `L t` of homeomorphisms of the plane
starting at the identity.  The lifts commute with the unit translation, and they fix every point
over a point that the family `K` does not move. -/
theorem exists_lift_exp_two_pi (K : unitInterval → ℂ ≃ₜ ℂ)
    (hK : Continuous fun p : unitInterval × ℂ => K p.1 p.2) (hK0 : K 0 = Homeomorph.refl ℂ)
    (h0 : ∀ t, K t 0 = 0) :
    ∃ L : unitInterval → ℂ ≃ₜ ℂ, Continuous (fun p : unitInterval × ℂ => L p.1 p.2) ∧
      L 0 = Homeomorph.refl ℂ ∧
      (∀ t w, Complex.exp (2 * Real.pi * I * L t w) =
        K t (Complex.exp (2 * Real.pi * I * w))) ∧
      (∀ t w, L t (w + 1) = L t w + 1) ∧
      ∀ w, (∀ t, K t (Complex.exp (2 * Real.pi * I * w)) = Complex.exp (2 * Real.pi * I * w)) →
        ∀ t, L t w = w := by
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have hne : ∀ p : unitInterval × ℂ, K p.1 (Complex.exp (2 * Real.pi * I * p.2)) ≠ 0 :=
    fun p h => Complex.exp_ne_zero _ ((K p.1).injective (h.trans (h0 p.1).symm))
  have hexp : Continuous fun p : unitInterval × ℂ => Complex.exp (2 * Real.pi * I * p.2) :=
    Complex.continuous_exp.comp (continuous_const.mul continuous_snd)
  let H : C(unitInterval × ℂ, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨K p.1 (Complex.exp (2 * Real.pi * I * p.2)), hne p⟩,
      (hK.comp (continuous_fst.prodMk hexp)).subtype_mk _⟩
  let f : C(ℂ, ℂ) := ⟨fun w => 2 * Real.pi * I * w, by fun_prop⟩
  have H0 : ∀ a, H (0, a) = (⟨Complex.exp (f a), Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) :=
    fun a => Subtype.ext (by
      show K 0 (Complex.exp (2 * Real.pi * I * a)) = Complex.exp (2 * Real.pi * I * a)
      rw [hK0]
      rfl)
  set Λ : C(unitInterval × ℂ, ℂ) := Complex.isCoveringMap_exp.liftHomotopy H f H0 with hΛ_def
  have hΛ : ∀ p : unitInterval × ℂ,
      Complex.exp (Λ p) = K p.1 (Complex.exp (2 * Real.pi * I * p.2)) := fun p =>
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H f H0) p)
  have hΛ0 : ∀ a, Λ (0, a) = 2 * Real.pi * I * a :=
    Complex.isCoveringMap_exp.liftHomotopy_zero H f H0
  set ℓ : unitInterval × ℂ → ℂ := fun p => Λ p / (2 * Real.pi * I) with hℓ_def
  have hℓc : Continuous ℓ := Λ.continuous.div_const _
  have hℓ : ∀ t w, Complex.exp (2 * Real.pi * I * ℓ (t, w)) =
      K t (Complex.exp (2 * Real.pi * I * w)) := fun t w => by
    rw [hℓ_def]
    simp only
    rw [mul_div_cancel₀ _ h2]
    exact hΛ (t, w)
  have hℓ0 : ∀ w, ℓ (0, w) = w := fun w => by
    rw [hℓ_def]
    simp only
    rw [hΛ0, mul_div_cancel_left₀ _ h2]
  have hper : ∀ t w, ℓ (t, w + 1) = ℓ (t, w) + 1 := by
    intro t w
    have hd : Continuous fun s : unitInterval => ℓ (s, w + 1) - ℓ (s, w) :=
      (hℓc.comp (continuous_id.prodMk continuous_const)).sub
        (hℓc.comp (continuous_id.prodMk continuous_const))
    have hint : ∀ s : unitInterval, ∃ n : ℤ, ℓ (s, w + 1) - ℓ (s, w) = n := by
      intro s
      have h1 : Complex.exp (2 * Real.pi * I * ℓ (s, w + 1)) =
          Complex.exp (2 * Real.pi * I * ℓ (s, w)) := by
        rw [hℓ, hℓ]
        congr 1
        exact exp_two_pi_I_mul_eq_iff.2 ⟨1, by push_cast; ring⟩
      obtain ⟨n, hn⟩ := exp_two_pi_I_mul_eq_iff.1 h1
      exact ⟨n, by rw [hn]; ring⟩
    have h1 := eq_of_continuous_of_forall_exists_int hd hint 0 t
    simp only [hℓ0] at h1
    rw [sub_eq_iff_eq_add] at h1
    rw [h1]
    ring
  have hfix : ∀ w, (∀ t, K t (Complex.exp (2 * Real.pi * I * w)) =
      Complex.exp (2 * Real.pi * I * w)) → ∀ t, ℓ (t, w) = w := by
    intro w hw t
    have hd : Continuous fun s : unitInterval => ℓ (s, w) - w :=
      (hℓc.comp (continuous_id.prodMk continuous_const)).sub continuous_const
    have hint : ∀ s : unitInterval, ∃ n : ℤ, ℓ (s, w) - w = n := by
      intro s
      have h1 : Complex.exp (2 * Real.pi * I * ℓ (s, w)) =
          Complex.exp (2 * Real.pi * I * w) := by
        rw [hℓ, hw s]
      obtain ⟨n, hn⟩ := exp_two_pi_I_mul_eq_iff.1 h1
      exact ⟨n, by rw [hn]; ring⟩
    have h1 := eq_of_continuous_of_forall_exists_int hd hint 0 t
    simp only [hℓ0, sub_self] at h1
    exact sub_eq_zero.1 h1
  have hperZ : ∀ t (n : ℤ) w, ℓ (t, w + n) = ℓ (t, w) + n := fun t n w =>
    (apply_add_intCast_of_apply_add_one (f := fun w => ℓ (t, w)) (T := univ)
      (fun _ => Iff.rfl) (fun w _ => hper t w) n w (mem_univ w)).2
  have hbij : ∀ t, Function.Bijective fun w => ℓ (t, w) := by
    intro t
    constructor
    · intro w w' hww
      have hww' : ℓ (t, w) = ℓ (t, w') := hww
      have h1 : Complex.exp (2 * Real.pi * I * w) = Complex.exp (2 * Real.pi * I * w') := by
        apply (K t).injective
        rw [← hℓ, ← hℓ, hww']
      obtain ⟨n, hn⟩ := exp_two_pi_I_mul_eq_iff.1 h1
      rw [hn, hperZ] at hww'
      have hn0 : ((n : ℤ) : ℂ) = 0 := by
        have := sub_eq_zero.2 hww'
        simpa using this
      rw [hn, hn0, add_zero]
    · intro v
      have hz : (K t).symm (Complex.exp (2 * Real.pi * I * v)) ≠ 0 := by
        intro h
        have h1 := (K t).apply_symm_apply (Complex.exp (2 * Real.pi * I * v))
        rw [h, h0 t] at h1
        exact Complex.exp_ne_zero _ h1.symm
      set w₁ : ℂ := Complex.log ((K t).symm (Complex.exp (2 * Real.pi * I * v))) /
        (2 * Real.pi * I) with hw₁
      have h1 : Complex.exp (2 * Real.pi * I * v) =
          Complex.exp (2 * Real.pi * I * ℓ (t, w₁)) := by
        rw [hℓ, hw₁, exp_two_pi_I_mul_log_div hz, (K t).apply_symm_apply]
      obtain ⟨n, hn⟩ := exp_two_pi_I_mul_eq_iff.1 h1
      exact ⟨w₁ + n, by
        show ℓ (t, w₁ + n) = v
        rw [hperZ, hn]⟩
  choose L hL using fun t =>
    exists_homeomorph_of_bijective (hℓc.comp (continuous_const.prodMk continuous_id)) (hbij t)
  have hL' : ∀ t w, L t w = ℓ (t, w) := hL
  refine ⟨L, ?_, ?_, fun t w => ?_, fun t w => ?_, fun w hw t => ?_⟩
  · have : (fun p : unitInterval × ℂ => L p.1 p.2) = ℓ := funext fun p => hL' p.1 p.2
    rw [this]
    exact hℓc
  · ext w
    rw [hL', hℓ0]
    rfl
  · rw [hL', hℓ]
  · rw [hL', hL', hper]
  · rw [hL', hfix w hw]

/-! ### Rounding a periodic embedding -/

section Periodic

variable {m : ℂ → ℂ} {R₀ : ℝ}

/-- **Rounding a periodic embedding of a half plane.**  Let `m` map the closed half plane
`R₀ ≤ im` continuously and injectively into the upper half plane, commute with the unit
translation, and go to infinity with the height.  Then there are a homeomorphism `K` of the
plane, commuting with the translation and fixing a half plane `im ≤ ε` with `0 < ε`, and a
height `ρ` above `ε` such that `K ∘ m` maps the half plane `R₀ ≤ im` onto the half plane
`ρ ≤ im`, the boundary line going to the boundary line. -/
theorem exists_homeomorph_round_of_periodic
    (hc : ContinuousOn m {w | R₀ ≤ w.im}) (hinj : InjOn m {w | R₀ ≤ w.im})
    (hper : ∀ w : ℂ, R₀ ≤ w.im → m (w + 1) = m w + 1)
    (hpos : ∀ w : ℂ, R₀ ≤ w.im → 0 < (m w).im)
    (hprop : ∀ M : ℝ, ∃ R : ℝ, ∀ w : ℂ, R₀ ≤ w.im → R ≤ w.im → M ≤ (m w).im) :
    ∃ (K : ℂ ≃ₜ ℂ) (ε ρ : ℝ), 0 < ε ∧ ε < ρ ∧ (∀ w, K (w + 1) = K w + 1) ∧
      (∀ w : ℂ, w.im ≤ ε → K w = w) ∧
      (fun w => K (m w)) '' {w | R₀ ≤ w.im} = {w | ρ ≤ w.im} ∧
      ∀ w : ℂ, R₀ ≤ w.im → ((K (m w)).im = ρ ↔ w.im = R₀) := by
  classical
  have hpi : 0 < 2 * Real.pi := by positivity
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  set E : ℂ → ℂ := fun w => Complex.exp (2 * Real.pi * I * w) with hE_def
  have hEn : ∀ w, ‖E w‖ = Real.exp (-(2 * Real.pi * w.im)) := norm_exp_two_pi_I_mul
  have hE0 : ∀ w, E w ≠ 0 := fun w => Complex.exp_ne_zero _
  have hEeq : ∀ w w', E w = E w' ↔ ∃ n : ℤ, w = w' + n := fun w w' => exp_two_pi_I_mul_eq_iff
  have hEn_le : ∀ (w : ℂ) (c : ℝ), ‖E w‖ ≤ Real.exp (-(2 * Real.pi * c)) ↔ c ≤ w.im := by
    intro w c
    rw [hEn, Real.exp_le_exp, neg_le_neg_iff]
    exact ⟨fun h => le_of_mul_le_mul_left h hpi, fun h => mul_le_mul_of_nonneg_left h hpi.le⟩
  have hEn_eq : ∀ (w : ℂ) (c : ℝ), ‖E w‖ = Real.exp (-(2 * Real.pi * c)) ↔ w.im = c := by
    intro w c
    rw [hEn, Real.exp_eq_exp, neg_inj]
    exact ⟨fun h => mul_left_cancel₀ hpi.ne' h, fun h => by rw [h]⟩
  set σ : ℂ → ℂ := fun z => Complex.log z / (2 * Real.pi * I) with hσ_def
  have hEσ : ∀ z, z ≠ 0 → E (σ z) = z := fun z hz => exp_two_pi_I_mul_log_div hz
  set T : Set ℂ := {w | R₀ ≤ w.im} with hT_def
  have hTadd : ∀ w, w + 1 ∈ T ↔ w ∈ T := fun w => by
    simp [hT_def]
  have hperZ : ∀ (n : ℤ) w, w ∈ T → w + n ∈ T ∧ m (w + n) = m w + n := fun n =>
    apply_add_intCast_of_apply_add_one hTadd hper n
  set r₀ : ℝ := Real.exp (-(2 * Real.pi * R₀)) with hr₀_def
  have hr₀ : 0 < r₀ := Real.exp_pos _
  have hr₀' : (r₀ : ℂ) ≠ 0 := ofReal_ne_zero.2 hr₀.ne'
  -- the embedded disc around the puncture
  set e : ℂ → ℂ := fun ζ => if ζ = 0 then 0 else E (m (σ (r₀ * ζ))) with he_def
  have he0 : e 0 = 0 := if_pos rfl
  have hene : ∀ ζ, ζ ≠ 0 → e ζ = E (m (σ (r₀ * ζ))) := fun ζ hζ => if_neg hζ
  have hnorm_mul : ∀ ζ : ℂ, ‖(r₀ : ℂ) * ζ‖ = r₀ * ‖ζ‖ := fun ζ => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀.le]
  have hσT : ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ 1 → σ (r₀ * ζ) ∈ T := by
    intro ζ hζ hζ1
    show R₀ ≤ (σ (r₀ * ζ)).im
    rw [← hEn_le, hEσ _ (mul_ne_zero hr₀' hζ), hnorm_mul]
    exact mul_le_of_le_one_right hr₀.le hζ1
  have hstar : ∀ w ∈ T, e (E w / r₀) = E (m w) := by
    intro w hw
    have hne : E w / r₀ ≠ 0 := div_ne_zero (hE0 w) hr₀'
    rw [hene _ hne, mul_div_cancel₀ _ hr₀']
    obtain ⟨n, hn⟩ := (hEeq _ _).1 (hEσ (E w) (hE0 w))
    rw [hn, (hperZ n w hw).2]
    exact (hEeq _ _).2 ⟨n, rfl⟩
  have hcont : ContinuousOn e (closedBall 0 1) := by
    intro ζ₀ hζ₀
    rw [mem_closedBall_zero_iff] at hζ₀
    by_cases h0 : ζ₀ = 0
    · subst h0
      rw [Metric.continuousWithinAt_iff]
      intro δ hδ
      obtain ⟨R, hR⟩ := hprop (-Real.log δ / (2 * Real.pi) + 1)
      refine ⟨Real.exp (-(2 * Real.pi * R)) / r₀, div_pos (Real.exp_pos _) hr₀,
        fun ζ hζ hdist => ?_⟩
      rw [he0, dist_zero_right]
      rw [dist_zero_right] at hdist
      by_cases hζ0 : ζ = 0
      · rw [hζ0, he0, norm_zero]
        exact hδ
      · have hζ1 : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.1 hζ
        have hwT := hσT ζ hζ0 hζ1
        have hRw : R ≤ (σ (r₀ * ζ)).im := by
          rw [← hEn_le, hEσ _ (mul_ne_zero hr₀' hζ0), hnorm_mul, mul_comm]
          exact ((lt_div_iff₀ hr₀).1 hdist).le
        have hM := hR _ hwT hRw
        rw [hene ζ hζ0, hEn]
        have e1 : -(2 * Real.pi * (-Real.log δ / (2 * Real.pi) + 1)) =
            Real.log δ + -(2 * Real.pi) := by
          field_simp
          ring
        have e2 : Real.exp (-(2 * Real.pi)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
        calc Real.exp (-(2 * Real.pi * (m (σ (r₀ * ζ))).im))
            ≤ Real.exp (-(2 * Real.pi * (-Real.log δ / (2 * Real.pi) + 1))) :=
              Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hM hpi.le))
          _ = δ * Real.exp (-(2 * Real.pi)) := by
              rw [e1, Real.exp_add, Real.exp_log hδ]
          _ < δ := by nlinarith
    · set w₀ : ℂ := σ (r₀ * ζ₀) with hw₀
      set s : ℂ → ℂ := fun ζ => w₀ + Complex.log (ζ / ζ₀) / (2 * Real.pi * I) with hs_def
      have hsc : ContinuousAt s ζ₀ := by
        refine continuousAt_const.add (ContinuousAt.div_const ?_ _)
        have h1 : ζ₀ / ζ₀ ∈ slitPlane := by
          rw [div_self h0]
          exact one_mem_slitPlane
        have hdiv : ContinuousAt (fun ζ : ℂ => ζ / ζ₀) ζ₀ := continuousAt_id.div_const _
        exact ContinuousAt.comp (g := Complex.log) (f := fun ζ : ℂ => ζ / ζ₀)
          (continuousAt_clog h1) hdiv
      have hEs : ∀ ζ : ℂ, ζ ≠ 0 → E (s ζ) = r₀ * ζ := by
        intro ζ hζ
        have h1 : E (s ζ) = E w₀ * Complex.exp (Complex.log (ζ / ζ₀)) := by
          show Complex.exp (2 * Real.pi * I * (w₀ + Complex.log (ζ / ζ₀) / (2 * Real.pi * I))) =
            Complex.exp (2 * Real.pi * I * w₀) * Complex.exp (Complex.log (ζ / ζ₀))
          rw [mul_add, Complex.exp_add]
          congr 2
          exact mul_div_cancel₀ _ h2
        rw [h1, Complex.exp_log (div_ne_zero hζ h0), hw₀, hEσ _ (mul_ne_zero hr₀' h0)]
        field_simp
      set U : Set ℂ := closedBall 0 1 ∩ {0}ᶜ with hU
      have hsU : MapsTo s U T := by
        intro ζ hζ
        show R₀ ≤ (s ζ).im
        rw [← hEn_le, hEs ζ hζ.2, hnorm_mul]
        exact mul_le_of_le_one_right hr₀.le (mem_closedBall_zero_iff.1 hζ.1)
      have heU : ∀ ζ ∈ U, e ζ = E (m (s ζ)) := by
        intro ζ hζ
        have h1 := hstar (s ζ) (hsU hζ)
        rw [hEs ζ hζ.2, mul_div_cancel_left₀ _ hr₀'] at h1
        exact h1
      have hζ₀U : ζ₀ ∈ U := ⟨mem_closedBall_zero_iff.2 hζ₀, h0⟩
      have hcw : ContinuousWithinAt (fun ζ => E (m (s ζ))) U ζ₀ := by
        have hm : ContinuousWithinAt m T (s ζ₀) := hc (s ζ₀) (hsU hζ₀U)
        have hms := hm.comp hsc.continuousWithinAt hsU
        exact (Complex.continuous_exp.comp
          (continuous_const.mul continuous_id)).continuousAt.comp_continuousWithinAt hms
      have hcw' : ContinuousWithinAt e U ζ₀ := hcw.congr heU (heU ζ₀ hζ₀U)
      exact hcw'.mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds h0))
  have hinjD : InjOn e (closedBall 0 1) := by
    intro ζ hζ ζ' hζ' heq
    rw [mem_closedBall_zero_iff] at hζ hζ'
    by_cases h0 : ζ = 0
    · by_cases h0' : ζ' = 0
      · rw [h0, h0']
      · rw [h0, he0, hene ζ' h0'] at heq
        exact absurd heq.symm (hE0 _)
    · by_cases h0' : ζ' = 0
      · rw [h0', he0, hene ζ h0] at heq
        exact absurd heq (hE0 _)
      · rw [hene ζ h0, hene ζ' h0'] at heq
        have hw := hσT ζ h0 hζ
        have hw' := hσT ζ' h0' hζ'
        obtain ⟨n, hn⟩ := (hEeq _ _).1 heq
        rw [← (hperZ n _ hw').2] at hn
        have h1 := hinj hw (hperZ n _ hw').1 hn
        have h3 : E (σ (r₀ * ζ)) = E (σ (r₀ * ζ')) := (hEeq _ _).2 ⟨n, h1⟩
        rw [hEσ _ (mul_ne_zero hr₀' h0), hEσ _ (mul_ne_zero hr₀' h0')] at h3
        exact mul_left_cancel₀ hr₀' h3
  -- its boundary curve
  set γ : Circle → ℂ := fun ζ => e ζ with hγ_def
  have hγ : Continuous γ := hcont.comp_continuous continuous_subtype_val fun ζ =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le
  have hγinj : Function.Injective γ := fun ζ ζ' h =>
    Circle.coe_injective (hinjD (mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le)
      (mem_closedBall_zero_iff.2 (Circle.norm_coe ζ').le) h)
  have hrange : range γ = e '' sphere 0 1 := by
    rw [← range_coe_circle, ← range_comp]
    rfl
  have hin : inside (range γ) = e '' ball 0 1 := by
    rw [hrange]
    exact inside_image_sphere hcont hinjD
  have h0in : (0 : ℂ) ∈ inside (range γ) := by
    rw [hin]
    exact ⟨0, mem_ball_self one_pos, he0⟩
  have hclosed : IsClosed (range γ) := (isCompact_range hγ).isClosed
  obtain ⟨a₀, ha₀, hball₀⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 ((isOpen_inside hclosed).mem_nhds h0in)
  have hlt1 : ∀ z ∈ range γ, ‖z‖ < 1 := by
    rintro _ ⟨ζ, rfl⟩
    have hζ0 : (ζ : ℂ) ≠ 0 := Circle.coe_ne_zero ζ
    have hζ1 : ‖(ζ : ℂ)‖ ≤ 1 := (Circle.norm_coe ζ).le
    show ‖e ζ‖ < 1
    rw [hene _ hζ0, hEn]
    have h1 := hpos _ (hσT _ hζ0 hζ1)
    exact Real.exp_lt_one_iff.2 (by nlinarith)
  obtain ⟨z₁, hz₁, hmax⟩ := (isCompact_range hγ).exists_isMaxOn (range_nonempty γ)
    continuous_norm.continuousOn
  set b : ℝ := (‖z₁‖ + 1) / 2 with hb_def
  have hb1 : b < 1 := by
    have h1 := hlt1 z₁ hz₁
    rw [hb_def]
    linarith
  have hb0 : 0 < b := by
    rw [hb_def]
    positivity
  have hb : range γ ⊆ ball 0 b := by
    intro z hz
    rw [mem_ball_zero_iff]
    have h1 : ‖z‖ ≤ ‖z₁‖ := hmax hz
    have h3 := hlt1 z₁ hz₁
    rw [hb_def]
    linarith
  set a : ℝ := min a₀ (b / 2) with ha_def
  have ha : 0 < a := lt_min ha₀ (by positivity)
  have hball : closedBall (0 : ℂ) a ⊆ inside (range γ) :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans hball₀
  have hab : a < b := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨K, hKc, hK0, hK1, hKid⟩ := exists_isotopy_sphere hγ hγinj ha hball hb
  have hK00 : ∀ t, K t 0 = 0 := fun t =>
    hKid t 0 fun h => h.2 (mem_ball_self (by positivity))
  obtain ⟨L, -, -, hLE, hLper, hLfix⟩ := exists_lift_exp_two_pi K hKc hK0 hK00
  set r₁ : ℝ := 17 * a / 18 with hr₁_def
  have hr₁ : 0 < r₁ := by positivity
  set ε : ℝ := -Real.log ((b + 1) / 2) / (2 * Real.pi) with hε_def
  set ρ : ℝ := -Real.log r₁ / (2 * Real.pi) with hρ_def
  have hεexp : Real.exp (-(2 * Real.pi * ε)) = (b + 1) / 2 := by
    have e1 : -(2 * Real.pi * ε) = Real.log ((b + 1) / 2) := by
      rw [hε_def]
      field_simp
    rw [e1, Real.exp_log (by positivity)]
  have hρexp : Real.exp (-(2 * Real.pi * ρ)) = r₁ := by
    have e1 : -(2 * Real.pi * ρ) = Real.log r₁ := by
      rw [hρ_def]
      field_simp
    rw [e1, Real.exp_log hr₁]
  have hε : 0 < ε := by
    have h1 : Real.log ((b + 1) / 2) < 0 := Real.log_neg (by positivity) (by linarith)
    rw [hε_def]
    exact div_pos (by linarith) hpi
  have hερ : ε < ρ := by
    have h1 : Real.log r₁ < Real.log ((b + 1) / 2) :=
      Real.log_lt_log hr₁ (by rw [hr₁_def]; linarith)
    rw [hε_def, hρ_def]
    exact div_lt_div_of_pos_right (by linarith) hpi
  have hsph : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖K 1 (e ζ)‖ = r₁ := by
    intro ζ hζ
    have h1 : K 1 (e ζ) ∈ K 1 '' range γ := mem_image_of_mem _ (by
      rw [hrange]
      exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hζ))
    rw [hK1] at h1
    exact mem_sphere_zero_iff_norm.1 h1
  have hKin : K 1 '' inside (range γ) = ball 0 r₁ := by
    rw [← inside_image, hK1, inside_sphere hr₁]
  have hbl : ∀ ζ : ℂ, ‖ζ‖ < 1 → ‖K 1 (e ζ)‖ < r₁ := by
    intro ζ hζ
    have h1 : K 1 (e ζ) ∈ K 1 '' inside (range γ) := mem_image_of_mem _ (by
      rw [hin]
      exact mem_image_of_mem _ (mem_ball_zero_iff.2 hζ))
    rw [hKin] at h1
    exact mem_ball_zero_iff.1 h1
  have hsurjD : ∀ z : ℂ, ‖z‖ ≤ r₁ → ∃ ζ : ℂ, ‖ζ‖ ≤ 1 ∧ K 1 (e ζ) = z := by
    intro z hz
    rcases hz.lt_or_eq with hlt | heq
    · have h1 : z ∈ K 1 '' inside (range γ) := by
        rw [hKin]
        exact mem_ball_zero_iff.2 hlt
      obtain ⟨u, hu, rfl⟩ := h1
      rw [hin] at hu
      obtain ⟨ζ, hζ, rfl⟩ := hu
      exact ⟨ζ, (mem_ball_zero_iff.1 hζ).le, rfl⟩
    · have h1 : z ∈ K 1 '' range γ := by
        rw [hK1]
        exact mem_sphere_zero_iff_norm.2 heq
      obtain ⟨u, hu, rfl⟩ := h1
      rw [hrange] at hu
      obtain ⟨ζ, hζ, rfl⟩ := hu
      exact ⟨ζ, (mem_sphere_zero_iff_norm.1 hζ).le, rfl⟩
  have hζw : ∀ w ∈ T, ‖E w / r₀‖ ≤ 1 ∧ (‖E w / r₀‖ = 1 ↔ w.im = R₀) := by
    intro w hw
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr₀.le, div_le_one hr₀,
      div_eq_one_iff_eq hr₀.ne']
    exact ⟨(hEn_le w R₀).2 hw, hEn_eq w R₀⟩
  have hm₁E : ∀ w ∈ T, E (L 1 (m w)) = K 1 (e (E w / r₀)) := fun w hw => by
    rw [hstar w hw]
    exact hLE 1 (m w)
  have hLperZ : ∀ (n : ℤ) w, L 1 (w + n) = L 1 w + n := fun n w =>
    (apply_add_intCast_of_apply_add_one (f := L 1) (T := univ) (fun _ => Iff.rfl)
      (fun w _ => hLper 1 w) n w (mem_univ w)).2
  refine ⟨L 1, ε, ρ, hε, hερ, hLper 1, fun w hw => ?_, ?_, fun w hw => ?_⟩
  · refine hLfix w (fun t => hKid t _ fun h => ?_) 1
    have h1 : ‖E w‖ ≤ b := mem_closedBall_zero_iff.1 h.1
    have h3 : (b + 1) / 2 ≤ ‖E w‖ := by
      rw [← hεexp, hEn]
      exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hw hpi.le))
    linarith
  · apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      show ρ ≤ (L 1 (m w)).im
      rw [← hEn_le, hρexp, hm₁E w hw]
      rcases (hζw w hw).1.lt_or_eq with hlt | heq
      · exact (hbl _ hlt).le
      · exact (hsph _ heq).le
    · intro v hv
      have hv' : ‖E v‖ ≤ r₁ := by
        rw [← hρexp]
        exact (hEn_le v ρ).2 hv
      obtain ⟨ζ, hζ1, hζ⟩ := hsurjD (E v) hv'
      have hζ0 : ζ ≠ 0 := by
        rintro rfl
        rw [he0, hK00] at hζ
        exact hE0 v hζ.symm
      set w : ℂ := σ (r₀ * ζ) with hw_def
      have hwT : w ∈ T := hσT ζ hζ0 hζ1
      have hEw : E w / r₀ = ζ := by
        rw [hw_def, hEσ _ (mul_ne_zero hr₀' hζ0), mul_div_cancel_left₀ _ hr₀']
      have h1 : E v = E (L 1 (m w)) := by
        rw [hm₁E w hwT, hEw, hζ]
      obtain ⟨n, hn⟩ := (hEeq _ _).1 h1
      refine ⟨w + n, (hperZ n w hwT).1, ?_⟩
      show L 1 (m (w + n)) = v
      rw [(hperZ n w hwT).2, hLperZ, hn]
  · rw [← hEn_eq, hρexp, hm₁E w hw, ← (hζw w hw).2]
    constructor
    · intro h
      by_contra hne
      exact (hbl _ (lt_of_le_of_ne (hζw w hw).1 hne)).ne h
    · exact hsph _

/-- **Normal form of a periodic embedding of a half plane.**  Let `m` map the closed half plane
`R₀ ≤ im`, `0 < R₀`, continuously and injectively into the upper half plane, commute with the
unit translation, and go to infinity with the height.  Then there is a continuous family
`F t`, `0 ≤ t ≤ 1`, of homeomorphisms of the plane, starting at the identity, commuting with
the translation and fixing a half plane `im ≤ ε` with `0 < ε`, such that `F 1 (m w) = w` for
every `w` with `R₀ ≤ im w`. -/
theorem exists_isotopy_halfPlane_of_periodic (hR₀ : 0 < R₀)
    (hc : ContinuousOn m {w | R₀ ≤ w.im}) (hinj : InjOn m {w | R₀ ≤ w.im})
    (hper : ∀ w : ℂ, R₀ ≤ w.im → m (w + 1) = m w + 1)
    (hpos : ∀ w : ℂ, R₀ ≤ w.im → 0 < (m w).im)
    (hprop : ∀ M : ℝ, ∃ R : ℝ, ∀ w : ℂ, R₀ ≤ w.im → R ≤ w.im → M ≤ (m w).im) :
    ∃ (ε : ℝ) (F : C(unitInterval × ℂ, ℂ)), 0 < ε ∧ (∀ w, F (0, w) = w) ∧
      (∀ t, IsHomeomorph fun w => F (t, w)) ∧ (∀ t (w : ℂ), w.im ≤ ε → F (t, w) = w) ∧
      (∀ t w, F (t, w + 1) = F (t, w) + 1) ∧ ∀ w : ℂ, R₀ ≤ w.im → F (1, m w) = w := by
  obtain ⟨K, ε₀, ρ, hε₀, hε₀ρ, hKper, hKε, himg, hline⟩ :=
    exists_homeomorph_round_of_periodic hc hinj hper hpos hprop
  set ε : ℝ := min ε₀ (R₀ / 2) with hε_def
  have hε : 0 < ε := lt_min hε₀ (by positivity)
  have hεR : ε < R₀ := (min_le_right _ _).trans_lt (by linarith)
  have hερ : ε < ρ := (min_le_left _ _).trans_lt hε₀ρ
  have hc₁ : ContinuousOn (fun w => K (m w)) {w | R₀ ≤ w.im} :=
    K.continuous.comp_continuousOn hc
  have hinj₁ : InjOn (fun w => K (m w)) {w | R₀ ≤ w.im} := fun w hw w' hw' h =>
    hinj hw hw' (K.injective h)
  have hper₁ : ∀ w : ℂ, R₀ ≤ w.im → K (m (w + 1)) = K (m w) + 1 := fun w hw => by
    rw [hper w hw, hKper]
  set h : ℝ → ℝ := fun x => (K (m (x + R₀ * I))).re with hh_def
  have hmem : ∀ x : ℝ, R₀ ≤ ((x : ℂ) + R₀ * I).im := fun x => by
    simp
  have hh : Continuous h := continuous_re.comp (hc₁.comp_continuous (by fun_prop) hmem)
  have hhinj : Function.Injective h := by
    intro x x' hxx
    have h1 : K (m (x + R₀ * I)) = K (m (x' + R₀ * I)) := by
      apply Complex.ext hxx
      rw [(hline _ (hmem x)).2 (by simp), (hline _ (hmem x')).2 (by simp)]
    have h3 := congrArg Complex.re (hinj₁ (hmem x) (hmem x') h1)
    simpa using h3
  have hhper : ∀ x : ℝ, h (x + 1) = h x + 1 := by
    intro x
    show (K (m (((x + 1 : ℝ) : ℂ) + R₀ * I))).re = (K (m ((x : ℂ) + R₀ * I))).re + 1
    have e : ((x + 1 : ℝ) : ℂ) + R₀ * I = (x : ℂ) + R₀ * I + 1 := by
      push_cast
      ring
    rw [e, hper₁ _ (hmem x)]
    simp
  have hmono : StrictMono h := by
    rcases hh.strictMono_of_inj hhinj with hm | ha
    · exact hm
    · have h1 := ha (zero_lt_one' ℝ)
      have h3 := hhper 0
      rw [zero_add] at h3
      linarith
  obtain ⟨C, hC1, hC3, hC2⟩ :=
    exists_homeomorph_of_halfPlane hεR hερ hc₁ hinj₁ himg hline hmono
  have hC2' : ∀ w : ℂ, ε ≤ w.im → w.im ≤ R₀ → C w =
      (((1 - (w.im - ε) / (R₀ - ε)) * w.re + (w.im - ε) / (R₀ - ε) * h w.re : ℝ) : ℂ) +
        ((ε + (w.im - ε) / (R₀ - ε) * (ρ - ε) : ℝ) : ℂ) * I := hC2
  have hCper : ∀ w, C (w + 1) = C w + 1 := by
    intro w
    have e1 : (w + 1).im = w.im := by simp
    have e2 : (w + 1).re = w.re + 1 := by simp
    rcases le_or_gt R₀ w.im with h1 | h1
    · rw [hC1 _ (by rw [e1]; exact h1), hC1 _ h1]
      exact hper₁ w h1
    · rcases le_or_gt w.im ε with h3 | h3
      · rw [hC3 _ (by rw [e1]; exact h3), hC3 _ h3]
      · rw [hC2' _ (by rw [e1]; exact h3.le) (by rw [e1]; exact h1.le), hC2' _ h3.le h1.le, e1,
          e2, hhper]
        push_cast
        ring
  set B : ℂ ≃ₜ ℂ := K.trans C.symm with hB_def
  have hBapp : ∀ w, B w = C.symm (K w) := fun w => rfl
  have hB : ∀ w : ℂ, w.im ≤ ε → B w = w := by
    intro w hw
    rw [hBapp, hKε w (hw.trans (min_le_left _ _)), C.symm_apply_eq, hC3 w hw]
  have hBper : ∀ w, B (w + 1) = B w + 1 := by
    intro w
    rw [hBapp, hBapp, hKper, C.symm_apply_eq, hCper, C.apply_symm_apply]
  have hBm : ∀ w : ℂ, R₀ ≤ w.im → B (m w) = w := by
    intro w hw
    rw [hBapp, C.symm_apply_eq, hC1 w hw]
  obtain ⟨F, hF0, hF1, hF⟩ := exists_isotopy_of_forall_im_le B hB
  refine ⟨ε, F, hε, hF0, fun t => ?_, fun t w hw => ?_, fun t w => ?_, fun w hw => by
    rw [hF1, hBm w hw]⟩
  · rcases hF t with h1 | ⟨c, -, h1⟩
    · have e : (fun w => F (t, w)) = Homeomorph.refl ℂ := funext h1
      rw [e]
      exact Homeomorph.isHomeomorph _
    · have e : (fun w => F (t, w)) =
          (Homeomorph.addRight (-(c * I))).trans (B.trans (Homeomorph.addRight (c * I))) :=
        funext fun w => by
          rw [h1]
          simp [sub_eq_add_neg]
      rw [e]
      exact Homeomorph.isHomeomorph _
  · rcases hF t with h1 | ⟨c, hc0, h1⟩
    · exact h1 w
    · have him : (w - c * I).im ≤ ε := by
        simp only [sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
        linarith
      rw [h1, hB _ him]
      ring
  · rcases hF t with h1 | ⟨c, -, h1⟩
    · rw [h1, h1]
    · rw [h1, h1, show w + 1 - c * I = (w - c * I) + 1 by ring, hBper]
      ring

end Periodic

end Jordan

