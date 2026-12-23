/-
Seifert normal fields exist, and two of them differ by a periodic angle.
-/
import Canon.Lemmas.Knot.FramingRealisation
import Canon.Lemmas.Knot.GaussFormula
import Canon.Lemmas.KnotContact.TorusCoordinates

/-!
# Seifert normal fields

Some framing of a knot has self-linking number `0`, and its direction is a Seifert normal field.
Two Seifert normal fields differ by an angle that advances by full turns over a period, as many as
the difference of their self-linking numbers, so this angle is periodic.

## Main statements

* `KnotContact.exists_isSeifertNormal`: every knot has a Seifert normal field.
* `KnotContact.IsSeifertNormal.exists_periodic_angle`: two such fields differ by a periodic angle.
-/

open Set
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {N N' : ℝ → Space}

/-- The linking number of two curves whose linking integral is `4π` times an integer. -/
theorem lk_eq_of_linkingIntegral_eq {A B : ℝ → Space} {m : ℤ}
    (h : Knot.linkingIntegral A B = 4 * Real.pi * m) : Knot.lk A B = m := by
  rw [Knot.lk, Knot.integral_det_eq_linkingIntegral, h,
    mul_div_cancel_left₀ _ (by positivity), round_intCast]

/-- A unit vector normal to the knot is not tangent to it. -/
theorem ne_smul_deriv {s : ℝ} {v : Space} (hn : ‖v‖ = 1) (h : ⟪v, deriv (K 0) s⟫ = 0) (c : ℝ) :
    v ≠ c • deriv (K 0) s := by
  rintro rfl
  have : ⟪c • deriv (K 0) s, c • deriv (K 0) s⟫ = 0 := by rw [real_inner_smul_right, h, mul_zero]
  rw [inner_self_eq_zero.1 this, norm_zero] at hn
  exact zero_ne_one hn

/-- The framed knot of a Seifert normal field. -/
def IsSeifertNormal.framed (h : IsSeifertNormal K N) : Knot.FramedLink Space 1 :=
  Knot.FramedLink.withFraming K (fun _ => N) (fun _ => h.contDiff) (fun _ => h.periodic)
    fun i t c => by
      obtain rfl := Subsingleton.elim 0 i
      exact ne_smul_deriv (h.norm_eq_one t) (h.inner_deriv t) c

/-- Small push-offs along a Seifert normal field have linking integral `0` with the knot. -/
theorem IsSeifertNormal.exists_linkingIntegral_eq_zero (h : IsSeifertNormal K N) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      Knot.linkingIntegral (K 0) (h.framed.pushoff 0 ε) = 0 := by
  obtain ⟨k, ε₁, hε₁, hk⟩ := h.framed.exists_int_forall_linkingIntegral_pushoff
  obtain ⟨ε₂, hε₂, hlk⟩ := h.lk_eq_zero
  refine ⟨min ε₁ (ε₂ / 2), lt_min hε₁ (half_pos hε₂), fun ε hε hle => ?_⟩
  have h1 := (hk ε hε (hle.trans (min_le_left _ _)) 0).1
  have h2 := hlk ε ⟨hε, (hle.trans (min_le_right _ _)).trans_lt (half_lt_self hε₂)⟩
  have h3 : k 0 = 0 := (lk_eq_of_linkingIntegral_eq h1).symm.trans h2
  refine h1.trans ?_
  rw [h3, Int.cast_zero, mul_zero]

/-- Every knot has a Seifert normal field. -/
theorem exists_isSeifertNormal (K : SpaceKnot) : ∃ N, IsSeifertNormal K N := by
  obtain ⟨G, rfl, hn, hG⟩ := Knot.FramedLink.exists_toLink_eq_isSelfLinkingNumber K fun _ => 0
  have hne : ∀ s, G.framing 0 s ≠ 0 := fun s h0 =>
    G.not_tangent 0 s 0 (by rw [h0, zero_smul])
  have hc : ContDiff ℝ ∞ fun s => ‖G.framing 0 s‖⁻¹ • G.framing 0 s :=
    (((G.contDiff_framing 0).norm ℝ hne).inv fun s => norm_ne_zero_iff.2 (hne s)).smul
      (G.contDiff_framing 0)
  have hp : Function.Periodic (fun s => ‖G.framing 0 s‖⁻¹ • G.framing 0 s) (2 * Real.pi) :=
    fun s => by simp only [G.periodic_framing 0 s]
  have h1 : ∀ s, ‖‖G.framing 0 s‖⁻¹ • G.framing 0 s‖ = 1 := fun s => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne s))]
  have h0 : ∀ s, ⟪‖G.framing 0 s‖⁻¹ • G.framing 0 s, deriv (G.toLink 0) s⟫ = 0 := fun s => by
    rw [real_inner_smul_left, hn, mul_zero]
  let G' : Knot.FramedLink Space 1 := Knot.FramedLink.withFraming G.toLink
    (fun _ s => ‖G.framing 0 s‖⁻¹ • G.framing 0 s) (fun _ => hc) (fun _ => hp) fun i t c => by
      obtain rfl := Subsingleton.elim 0 i
      exact ne_smul_deriv (h1 t) (h0 t) c
  have hiso : G'.IsotopicB G := by
    refine Knot.FramedLink.isotopic_of_framing_segment G' G (fun _ _ => rfl) fun u hu i t c => ?_
    obtain rfl := Subsingleton.elim 0 i
    intro hcon
    have hpos : 0 < (1 - u) * ‖G.framing 0 t‖⁻¹ + u := by
      have := inv_pos.2 (norm_pos_iff.2 (hne t))
      rcases hu.1.eq_or_lt with h | h
      · rw [← h, sub_zero, one_mul, add_zero]
        exact this
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu.2) this.le) h
    refine G.not_tangent 0 t (((1 - u) * ‖G.framing 0 t‖⁻¹ + u)⁻¹ * c) ?_
    rw [mul_smul, eq_inv_smul_iff₀ hpos.ne']
    refine Eq.trans ?_ hcon
    rw [add_smul, mul_smul]
    rfl
  obtain ⟨ε₁, hε₁, he⟩ := hiso.exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨ε₂, hε₂, hs⟩ := hG 0
  refine ⟨fun s => ‖G.framing 0 s‖⁻¹ • G.framing 0 s, hc, hp, h1, h0, min ε₁ ε₂,
    lt_min hε₁ hε₂, fun ε hε => lk_eq_of_linkingIntegral_eq ?_⟩
  obtain ⟨P, hP0, hP1, hlk⟩ := hs ε hε.1 (hε.2.le.trans (min_le_right _ _))
  refine (he ε hε.1 (hε.2.le.trans (min_le_left _ _)) 0).trans ?_
  have h2 := P.linkingIntegral_eq_four_pi_mul_linkingNumber (i := 0) (j := 1) (by decide)
  rw [hlk] at h2
  refine Eq.trans ?_ h2
  exact congrArg₂ Knot.linkingIntegral hP0.symm hP1.symm

/-- The quarter turn about the knot. -/
theorem cross_unitTangent (s : ℝ) (v : Space) :
    cross (unitTangent K s) v = Knot.normalQuarter (deriv (K 0) s) v := by
  rw [Knot.normalQuarter, Knot.cross_eq_crossProduct, cross, unitTangent]
  simp

/-- Two Seifert normal fields differ by a smooth angle that advances by full turns. -/
theorem IsSeifertNormal.exists_angle (hN : IsSeifertNormal K N) (hN' : IsSeifertNormal K N') :
    ∃ (φ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ φ ∧
      (∀ s, φ (s + 2 * Real.pi) = φ s + k * (2 * Real.pi)) ∧
      ∀ s, N' s = Knot.normalRot (deriv (K 0) s) (N s) (φ s) := by
  have hd : ContDiff ℝ ∞ (deriv (K 0)) := hN.framed.contDiff_deriv_toFun 0
  have hdp : Function.Periodic (deriv (K 0)) (2 * Real.pi) := hN.framed.periodic_deriv_toFun 0
  have hsum : ∀ s, ⟪N' s, N s⟫ ^ 2 + ⟪N' s, Knot.normalQuarter (deriv (K 0) s) (N s)⟫ ^ 2 = 1 :=
    fun s => by
      have key := inner_cross_sq (unitTangent K s) (N' s) (N s)
      obtain ⟨pp, ee, pe⟩ := (isUnitPair_unitTangent hN s).inner_self
      rw [pp, ee, pe, (isUnitPair_unitTangent hN' s).2.2,
        (isUnitPair_unitTangent hN' s).inner_self.2.1, cross_unitTangent] at key
      linarith
  obtain ⟨φ, k, hφ, hφp, hpol⟩ := Knot.Link.AngularForm.exists_polar_angle
    (hN'.contDiff.inner ℝ hN.contDiff)
    (hN'.contDiff.inner ℝ (Knot.contDiff_normalQuarter hd hN.contDiff (K.deriv_ne_zero 0)))
    (fun s => by simp only [hN.periodic s, hN'.periodic s])
    (fun s => by simp only [hN.periodic s, hN'.periodic s, hdp s])
    fun s => by rw [hsum]; exact one_pos
  refine ⟨φ, k, hφ, hφp, fun s => ?_⟩
  have h := hpol s
  simp only [hsum, Real.sqrt_one, one_mul] at h
  rw [Knot.normalRot, ← h.1, ← h.2, ← cross_unitTangent]
  exact eq_smul_add_smul_of_inner_eq_zero (isUnitPair_unitTangent hN s)
    (isUnitPair_unitTangent hN' s).2.2

/-- Two Seifert normal fields differ by a periodic angle. -/
theorem IsSeifertNormal.exists_periodic_angle (hN : IsSeifertNormal K N)
    (hN' : IsSeifertNormal K N') :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ Function.Periodic φ (2 * Real.pi) ∧
      ∀ s θ, torusPoint K N' s θ = torusPoint K N s (θ + φ s) := by
  obtain ⟨φ, k, hφ, hφp, hrot⟩ := hN.exists_angle hN'
  have hfield : ∀ s, hN.framed.turnedField (fun _ => φ) 0 s = N' s := fun s =>
    (congrArg (fun v => Knot.normalRot (deriv (K 0) s) v (φ s))
      (Knot.normalPart_of_inner_eq_zero (hN.inner_deriv s))).trans (hrot s).symm
  have hiso : hN'.framed.IsotopicB (hN.framed.twist fun _ => k) :=
    (hN.framed.isotopic_turn_of_inner_pos hN'.framed (fun _ _ => rfl) (fun _ => hφ)
      (fun _ => ⟨k, hφp⟩) fun i s => by
        obtain rfl := Subsingleton.elim 0 i
        rw [hfield]
        exact real_inner_self_pos.2 fun h => by
          simpa [show N' s = 0 from h] using hN'.norm_eq_one s).trans
      (hN.framed.isotopic_turn_turn (fun _ => hφ) _ _ _ (fun _ => k) (fun _ => hφp)
        fun i t => by ring)
  have hk : k = 0 := by
    obtain ⟨ε₁, hε₁, h1⟩ := hiso.exists_pos_forall_linkingIntegral_pushoff_eq
    obtain ⟨ε₂, hε₂, h2⟩ :=
      hN.framed.exists_pos_forall_linkingIntegral_pushoff_twist fun _ => k
    obtain ⟨ε₃, hε₃, h3⟩ := hN.exists_linkingIntegral_eq_zero
    obtain ⟨ε₄, hε₄, h4⟩ := hN'.exists_linkingIntegral_eq_zero
    obtain ⟨ε, hε, hle⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧ ε ≤ ε₄ :=
      ⟨min (min ε₁ ε₂) (min ε₃ ε₄), by positivity, by simp, by simp, by simp, by simp⟩
    have e : 0 = 0 + 4 * Real.pi * k :=
      ((h4 ε hε hle.2.2.2).symm.trans (h1 ε hε hle.1 0)).trans
        ((h2 ε hε hle.2.1 0).trans (congrArg (· + 4 * Real.pi * k) (h3 ε hε hle.2.2.1)))
    rw [zero_add] at e
    exact_mod_cast (mul_eq_zero.1 e.symm).resolve_left (by positivity)
  subst hk
  refine ⟨φ, hφ, fun s => by simpa using hφp s, fun s θ => Prod.ext rfl ?_⟩
  simp only [torusPoint, cross_unitTangent]
  rw [hrot s, add_comm θ]
  exact Knot.normalRot_normalRot (K.deriv_ne_zero 0 s) (hN.inner_deriv s) _ _

end KnotContact

end
