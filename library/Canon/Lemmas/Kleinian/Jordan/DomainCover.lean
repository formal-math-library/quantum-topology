/-
A compact set and finitely many cusp half-planes cover an invariant open set up to the group.
-/
import Canon.Lemmas.Kleinian.GeometricallyFinite.CuspFinite

/-!
# Covering an invariant open set

Let a discrete group keep an open set whose frontier consists of radial and bounded parabolic
points. Every point of the open set has a shallow translate, and the shallow points come near the
frontier only at finitely many bounded parabolic points. In coordinates with such a point at
infinity and a parabolic element acting as the unit translation, either a second translation
bounds the shallow points, or the frontier lies in a horizontal strip and the shallow points far
away lie in the two half-planes beside it. So a compact part of the open set and finitely many
half-planes meet every orbit in it.

## Main results

* `Kleinian.Jordan.exists_pos_le_pairing_of_notMem`: orbit horospheres are not deep off the set.
* `Kleinian.Jordan.exists_halfPlanes_nhds`: shallow points near a bounded parabolic point.
* `Kleinian.Jordan.exists_isCompact_halfPlanes_cover`: the cover.
-/

noncomputable section

open Set Filter Topology Matrix Kleinian.Uniformisation
open scoped MatrixGroups
open UpperHalfSpace (minkowskiPairing)
open Hyperbolic Hyperbolic.UpperHalfSpace

namespace Kleinian.Jordan

variable {Γ : Subgroup SL(2, ℂ)}

/-- The horospheres through orbit points of the base point are not deep at a point off a closed
invariant set with two points. -/
theorem exists_pos_le_pairing_of_notMem {Λ : Set (OnePoint ℂ)} (hΛ : IsClosed Λ)
    (hinv : ∀ γ ∈ Γ, ∀ x ∈ Λ, moebiusAtInfinity γ x ∈ Λ) (htwo : Λ.Nontrivial) {u : OnePoint ℂ}
    (hu : u ∉ Λ) :
    ∃ c, 0 < c ∧ ∀ δ ∈ Γ,
      c ≤ minkowskiPairing (sphereNullVector (toIdealSphere u)) (sheetVector (δ • basePoint)) := by
  obtain ⟨G, rfl⟩ := exists_moebiusAtInfinity_infty_eq u
  change moebiusAtInfinity G OnePoint.infty ∉ Λ at hu
  obtain ⟨κ, hκ, hB⟩ := exists_pairing_sphereNullVector_eq G
  obtain ⟨x, hx, y, hy, hxy⟩ := htwo
  obtain ⟨q₀, hq₀, -⟩ := exists_mem_chords_sheetVector_eq hx hy hxy one_pos one_pos
  set L : Set (OnePoint ℂ) := moebiusAtInfinity G ⁻¹' Λ
  obtain ⟨R, hR⟩ := ((OnePoint.isClosed_iff_of_notMem (s := L) hu).1
    (hΛ.preimage (OnePoint.continuous_gl_smul _))).2.isBounded.exists_norm_le
  refine ⟨κ / (max R 1 * Real.exp (dist basePoint q₀)), by positivity, fun δ hδ => ?_⟩
  rw [hB]
  refine div_le_div_of_nonneg_left hκ.le (G⁻¹ • δ • basePoint).t_pos ?_
  have hq : G⁻¹ • δ • q₀ ∈ chords L := by
    refine smul_mem_chords (J := Λ) (smul_mem_chords hq₀ fun z hz => hinv δ hδ z hz) fun z hz => ?_
    show moebiusAtInfinity G (moebiusAtInfinity G⁻¹ z) ∈ Λ
    rwa [moebiusAtInfinity_apply_inv]
  have h2 : Complex.normSq (G⁻¹ • δ • q₀).z + (G⁻¹ • δ • q₀).t ^ 2 ≤ R ^ 2 := by
    refine normSq_add_sq_le_of_mem_chords (fun z hz => ?_) hq
    induction z using OnePoint.rec with
    | infty => exact absurd hz hu
    | coe w => exact ⟨w, rfl, hR w hz⟩
  have h3 : (G⁻¹ • δ • q₀).t ≤ max R 1 := by
    have h4 : (G⁻¹ • δ • q₀).t ^ 2 ≤ R ^ 2 := by
      linarith [Complex.normSq_nonneg (G⁻¹ • δ • q₀).z]
    have h5 := sq_le_sq.1 h4
    rw [abs_of_pos (G⁻¹ • δ • q₀).t_pos] at h5
    rcases le_total 0 R with hR0 | hR0
    · exact h5.trans ((abs_of_nonneg hR0).le.trans (le_max_left _ _))
    · -- a bound on norms is negative only when there is nothing to bound
      obtain ⟨w, hw⟩ : ∃ w : ℂ, (w : OnePoint ℂ) ∈ L := by
        obtain ⟨v, hv⟩ : ∃ v, v ∈ L :=
          ⟨moebiusAtInfinity G⁻¹ x, by
            show moebiusAtInfinity G _ ∈ Λ
            rwa [moebiusAtInfinity_apply_inv]⟩
        induction v using OnePoint.rec with
        | infty => exact absurd hv hu
        | coe w => exact ⟨w, hv⟩
      have : R = 0 := le_antisymm hR0 ((norm_nonneg w).trans (hR w hw))
      rw [this, abs_zero] at h5
      linarith [(G⁻¹ • δ • q₀).t_pos]
  refine (t_le_mul_exp_dist (G⁻¹ • δ • basePoint) (G⁻¹ • δ • q₀)).trans ?_
  rw [dist_smul, dist_smul]
  exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

/-- The pairing with the null vector of a point of the plane in coordinates. -/
theorem pairing_sphereNullVector_coe (w : ℂ) (r : Hyperbolic.UpperHalfSpace) :
    minkowskiPairing (sphereNullVector (toIdealSphere (w : OnePoint ℂ))) (sheetVector r) =
      (Complex.normSq (w - r.z) + r.t ^ 2) / ((1 + Complex.normSq w) * r.t) := by
  have := r.t_pos
  have hw : 0 < 1 + Complex.normSq w := by linarith [Complex.normSq_nonneg w]
  rw [← toHyperboloid_eq_sheetVector]
  simp [minkowskiPairing, sphereNullVector, toHyperboloid, coe_toIdealSphere, extendedBallPoint_coe,
    Complex.normSq_apply]
  simp [Complex.normSq_apply] at hw
  field_simp
  ring

/-- The translations of the stabiliser, in coordinates with its point at infinity. -/
def translationGroup (Γ : Subgroup SL(2, ℂ)) (G : SL(2, ℂ)) : AddSubgroup ℂ where
  carrier := {a | ∃ δ ∈ Γ, ∀ z : ℂ, moebiusAtInfinity δ (moebiusAtInfinity G (z : OnePoint ℂ)) =
    moebiusAtInfinity G ((z + a : ℂ) : OnePoint ℂ)}
  zero_mem' := ⟨1, one_mem Γ, fun z => by simp [moebiusAtInfinity]⟩
  add_mem' := by
    rintro a b ⟨δ, hδ, hδa⟩ ⟨γ, hγ, hγb⟩
    exact ⟨γ * δ, mul_mem hγ hδ, fun z => by
      rw [moebiusAtInfinity_mul, hδa, hγb, add_assoc]⟩
  neg_mem' := by
    rintro a ⟨δ, hδ, hδa⟩
    refine ⟨δ⁻¹, inv_mem hδ, fun z => ?_⟩
    rw [← moebiusAtInfinity_inv_apply δ (moebiusAtInfinity G ((z + -a : ℂ) : OnePoint ℂ)), hδa,
      neg_add_cancel_right]

/-- A shallow point is at most twice as near in coordinates to a translate of the base point as
to the base point. -/
theorem le_of_mem_shallowPoints {G : SL(2, ℂ)} {w a : ℂ}
    (hw : moebiusAtInfinity G (w : OnePoint ℂ) ∈ shallowPoints Γ)
    (ha : a ∈ translationGroup Γ G) :
    Complex.normSq (w - (G⁻¹ • basePoint).z) + (G⁻¹ • basePoint).t ^ 2 ≤
      2 * (Complex.normSq (w - (G⁻¹ • basePoint).z - a) + (G⁻¹ • basePoint).t ^ 2) := by
  obtain ⟨δ, hδ, hact⟩ := ha
  set d := G⁻¹ * δ * G with hd
  have hd' : ∀ z : ℂ, moebiusAtInfinity d (z : OnePoint ℂ) =
      ((z + a : ℂ) : OnePoint ℂ) := fun z => by
    rw [hd, moebiusAtInfinity_mul, moebiusAtInfinity_mul, hact, moebiusAtInfinity_inv_apply]
  have hd0 : d 1 0 = 0 := by
    rw [← moebiusAtInfinity_infty_iff]
    obtain ⟨y, hy⟩ := MulAction.surjective (SpecialLinearGroup.toGL d) (OnePoint.infty : OnePoint ℂ)
    induction y using OnePoint.rec with
    | infty => exact hy
    | coe z => exact absurd ((hd' z).symm.trans hy) (OnePoint.coe_ne_infty _)
  have h0 := hd' 0
  have h1 := hd' 1
  rw [moebiusAtInfinity_coe_of_upper hd0, OnePoint.coe_eq_coe] at h0 h1
  have hω : d 0 0 ^ 2 = 1 := by linear_combination h1 - h0
  have ha' : d 0 0 * d 0 1 = a := by linear_combination h0
  set b := G⁻¹ • basePoint
  have hb : G⁻¹ • δ • basePoint = d • b := by simp [b, hd, mul_smul]
  obtain ⟨ι, hι, he⟩ := exists_pairing_smul_eq G⁻¹ (moebiusAtInfinity G (w : OnePoint ℂ))
  rw [moebiusAtInfinity_inv_apply] at he
  have hs := hw δ hδ
  have hb1 := he basePoint
  rw [pairing_sphereNullVector_basePoint, pairing_sphereNullVector_coe] at hb1
  rw [he, hb, pairing_sphereNullVector_coe, smul_z_of_lower_left_eq_zero d hd0,
    smul_t_of_lower_left_eq_zero d hd0, hω, ha', one_mul] at hs
  have hn : Complex.normSq (d 0 0) = 1 := by
    have := congrArg Complex.normSq hω
    rw [map_pow, map_one] at this
    exact (sq_eq_one_iff.1 this).resolve_right (by linarith [Complex.normSq_nonneg (d 0 0)])
  rw [hn, one_mul, ← sub_sub] at hs
  have hden : 0 < (1 + Complex.normSq w) * b.t :=
    mul_pos (by linarith [Complex.normSq_nonneg w]) b.t_pos
  rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hden, one_mul] at hs
  rw [← mul_div_assoc, eq_div_iff hden.ne', one_mul] at hb1
  exact le_of_mul_le_mul_left (by linarith) hι

/-- A fixed point of a parabolic element has coordinates in which it is the unit translation. -/
theorem exists_unit_translation {τ : SL(2, ℂ)} {x : OnePoint ℂ}
    (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) (hfix : moebiusAtInfinity τ x = x) :
    ∃ G, moebiusAtInfinity G OnePoint.infty = x ∧ ∀ z : ℂ,
      moebiusAtInfinity τ (moebiusAtInfinity G (z : OnePoint ℂ)) =
        moebiusAtInfinity G ((z + 1 : ℂ) : OnePoint ℂ) := by
  obtain ⟨G, rfl⟩ := exists_moebiusAtInfinity_infty_eq x
  change moebiusAtInfinity τ (moebiusAtInfinity G OnePoint.infty) =
    moebiusAtInfinity G OnePoint.infty at hfix
  obtain ⟨h0, h1, hv⟩ := parabolic_coordinates hpar hfix
  set v := (G⁻¹ * τ * G) 0 0 * (G⁻¹ * τ * G) 0 1 with hvdef
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq v two_pos
  have hs0 : s ≠ 0 := fun e => hv (by rw [← hs, e, zero_pow two_ne_zero])
  let A : SL(2, ℂ) := ⟨!![s, 0; 0, s⁻¹], by rw [det_fin_two_of]; field_simp; ring⟩
  have hA : A 1 0 = 0 ∧ A 0 0 = s ∧ A 0 1 = 0 := ⟨rfl, rfl, rfl⟩
  refine ⟨G * A, ?_, fun z => ?_⟩
  · show moebiusAtInfinity (G * A) OnePoint.infty = moebiusAtInfinity G OnePoint.infty
    rw [moebiusAtInfinity_mul, (moebiusAtInfinity_infty_iff A).2 hA.1]
  · have hAz : ∀ z : ℂ, moebiusAtInfinity A (z : OnePoint ℂ) =
        ((v * z : ℂ) : OnePoint ℂ) := fun z => by
      rw [moebiusAtInfinity_coe_of_upper hA.1, hA.2.1, hA.2.2, hs, mul_zero, add_zero]
    have h := moebiusAtInfinity_coe_of_upper h0 (v * z)
    rw [h1, one_mul, ← hvdef, moebiusAtInfinity_mul, moebiusAtInfinity_mul] at h
    rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, hAz, hAz,
      show v * (z + 1) = v * z + v by ring, ← h, moebiusAtInfinity_apply_inv]

/-- A frame `p.1` in which a parabolic element `p.2` of the group acts as the unit translation and
whose upper half-plane lies in `U`. -/
def IsCuspHalfPlane (Γ : Subgroup SL(2, ℂ)) (U : Set (OnePoint ℂ))
    (p : SL(2, ℂ) × SL(2, ℂ)) : Prop :=
  (p.2 ∈ Γ ∧ (p.2 : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧
    moebiusAtInfinity p.2 (moebiusAtInfinity p.1 OnePoint.infty) =
      moebiusAtInfinity p.1 OnePoint.infty ∧
    ∀ z : ℂ, moebiusAtInfinity p.2 (moebiusAtInfinity p.1 (z : OnePoint ℂ)) =
      moebiusAtInfinity p.1 ((z + 1 : ℂ) : OnePoint ℂ)) ∧
  ∀ z : ℂ, 0 < z.im → moebiusAtInfinity p.1 (z : OnePoint ℂ) ∈ U

/-- **Shallow points near a bounded parabolic point** lie in finitely many cusp half-planes. -/
theorem exists_halfPlanes_nhds [DiscreteTopology Γ] {U : Set (OnePoint ℂ)} (hU : IsOpen U)
    {x : OnePoint ℂ} (hxU : x ∉ U) (hbp : IsBoundedParabolicPoint Γ (frontier U) x) :
    ∃ S : Set (SL(2, ℂ) × SL(2, ℂ)), S.Finite ∧ (∀ p ∈ S, IsCuspHalfPlane Γ U p) ∧
      ∀ᶠ y in 𝓝 x, y ∈ U → y ∈ shallowPoints Γ →
        ∃ p ∈ S, ∃ z : ℂ, 1 ≤ z.im ∧ y = moebiusAtInfinity p.1 (z : OnePoint ℂ) := by
  obtain ⟨⟨τ, hτ, hpar, hfix⟩, K, hK, hxK, hcov⟩ := hbp
  obtain ⟨G, rfl, hτG⟩ := exists_unit_translation hpar hfix
  set b := G⁻¹ • basePoint
  set L := translationGroup Γ G
  have h1L : (1 : ℂ) ∈ L := ⟨τ, hτ, hτG⟩
  have hGc : Continuous (moebiusAtInfinity G) := OnePoint.continuous_gl_smul _
  have hG'c : Continuous (moebiusAtInfinity G⁻¹) := OnePoint.continuous_gl_smul _
  have hint : ∀ (n : ℤ) {a : ℂ}, a ∈ L → (n : ℂ) * a ∈ L := fun n a ha => by
    simpa [zsmul_eq_mul] using L.zsmul_mem ha n
  -- points of large norm in coordinates
  have hlarge : ∀ R : ℝ, ∀ᶠ y in 𝓝 (moebiusAtInfinity G OnePoint.infty),
      ∀ w : ℂ, y = moebiusAtInfinity G (w : OnePoint ℂ) → R < ‖w‖ := fun R => by
    have hc : IsClosed (moebiusAtInfinity G '' ((↑) '' Metric.closedBall (0 : ℂ) R)) :=
      (((isCompact_closedBall _ _).image OnePoint.continuous_coe).image hGc).isClosed
    refine (hc.isOpen_compl.eventually_mem ?_).mono fun y hy w hyw => not_le.1 fun hwR =>
      hy ⟨w, ⟨w, mem_closedBall_zero_iff.2 hwR, rfl⟩, hyw.symm⟩
    rintro ⟨_, ⟨w, -, rfl⟩, e⟩
    exact OnePoint.coe_ne_infty w (MulAction.injective (SpecialLinearGroup.toGL G) e)
  have hcoord : ∀ y ∈ U, ∃ w : ℂ, y = moebiusAtInfinity G (w : OnePoint ℂ) := fun y hy => by
    obtain ⟨v, hv⟩ : ∃ v, moebiusAtInfinity G v = y :=
      ⟨moebiusAtInfinity G⁻¹ y, moebiusAtInfinity_apply_inv G y⟩
    induction v using OnePoint.rec with
    | infty => exact absurd (hv ▸ hy) hxU
    | coe w => exact ⟨w, hv.symm⟩
  by_cases hrank : ∃ a ∈ L, a.im ≠ 0
  · -- a second translation bounds the shallow points
    obtain ⟨a₀, ha₀, him⟩ := hrank
    refine ⟨∅, finite_empty, by simp, ?_⟩
    filter_upwards [hlarge (‖b.z‖ + (2 * (1 + ‖a₀‖) + 2 * b.t))] with y hy hyU hys
    obtain ⟨w, rfl⟩ := hcoord y hyU
    set w' := w - b.z
    set m := round (w'.im / a₀.im)
    set n := round (w'.re - m * a₀.re)
    have h := le_of_mem_shallowPoints hys (add_mem (hint n h1L) (hint m ha₀))
    have hr : ‖w' - ((n : ℂ) * 1 + m * a₀)‖ ≤ 1 + ‖a₀‖ := by
      have e : w' - ((n : ℂ) * 1 + m * a₀) = ((w'.re - m * a₀.re - n : ℝ) : ℂ) +
          ((w'.im / a₀.im - m : ℝ) : ℂ) * (a₀.im * Complex.I) := by
        apply Complex.ext <;> simp <;> field_simp; all_goals ring
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact (abs_sub_round _).trans (by norm_num)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
          Complex.norm_I, mul_one, Real.norm_eq_abs]
        calc _ ≤ 1 * ‖a₀‖ := mul_le_mul ((abs_sub_round _).trans (by norm_num))
              (Complex.abs_im_le_norm _) (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
    exfalso
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
    have h2 : ‖w'‖ ^ 2 ≤ (2 * (1 + ‖a₀‖) + 2 * b.t) ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hr 2
      nlinarith [b.t_pos, norm_nonneg a₀]
    have h3 := abs_le_of_sq_le_sq h2 (by have := b.t_pos; positivity)
    rw [abs_norm] at h3
    have h4 := hy w rfl
    linarith [norm_sub_norm_le w b.z]
  push Not at hrank
  -- the stabiliser keeps horizontal lines up to a reflection
  obtain ⟨M, hM⟩ := ((OnePoint.isClosed_iff_of_notMem (s := moebiusAtInfinity G ⁻¹' K) hxK).1
    (hK.isClosed.preimage hGc)).2.isBounded.exists_norm_le
  have hstab : ∀ δ ∈ Γ, moebiusAtInfinity δ (moebiusAtInfinity G OnePoint.infty) =
      moebiusAtInfinity G OnePoint.infty → ∃ ω a : ℂ, (ω = 1 ∨ ω = -1) ∧ ∀ z : ℂ,
        moebiusAtInfinity δ (moebiusAtInfinity G (z : OnePoint ℂ)) =
          moebiusAtInfinity G ((ω * z + a : ℂ) : OnePoint ℂ) := by
    intro δ hδ hfx
    set d := G⁻¹ * δ * G with hd
    have hd0 : d 1 0 = 0 := by
      rw [← moebiusAtInfinity_infty_iff, hd, moebiusAtInfinity_mul, moebiusAtInfinity_mul, hfx,
        moebiusAtInfinity_inv_apply]
    have hn := norm_apply_zero_zero_eq_one hτ hδ hpar hfix hfx
    have hact : ∀ z : ℂ, moebiusAtInfinity δ (moebiusAtInfinity G (z : OnePoint ℂ)) =
        moebiusAtInfinity G ((d 0 0 ^ 2 * z + d 0 0 * d 0 1 : ℂ) : OnePoint ℂ) := fun z => by
      rw [← moebiusAtInfinity_coe_of_upper hd0, hd, moebiusAtInfinity_mul, moebiusAtInfinity_mul,
        moebiusAtInfinity_apply_inv]
    refine ⟨_, _, ?_, hact⟩
    set ω := d 0 0 ^ 2
    have hω0 : ω ≠ 0 := pow_ne_zero 2 fun e => by
      rw [← hd, e, norm_zero] at hn
      exact zero_ne_one hn
    have hmem : ω ∈ L := by
      refine ⟨δ * τ * δ⁻¹, mul_mem (mul_mem hδ hτ) (inv_mem hδ), fun z => ?_⟩
      set u := ω⁻¹ * (z - d 0 0 * d 0 1)
      have e : ω * u + d 0 0 * d 0 1 = z := by
        simp only [u, mul_inv_cancel_left₀ hω0, sub_add_cancel]
      rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, ← e, ← hact,
        moebiusAtInfinity_inv_apply, hτG, hact]
      rw [mul_add, mul_one, add_right_comm]
    have hre : ω = (ω.re : ℂ) := Complex.ext rfl (by simp [hrank ω hmem])
    have hnorm : |ω.re| = 1 := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hre, norm_pow, hn, one_pow]
    rcases eq_or_eq_neg_of_abs_eq hnorm with e | e
    · exact Or.inl (by rw [hre, e]; simp)
    · exact Or.inr (by rw [hre, e]; simp)
  obtain ⟨I₀, hI₀⟩ : ∃ I₀ : ℝ, ∀ δ ∈ Γ, ∀ ω a : ℂ, (ω = 1 ∨ ω = -1) →
      (∀ z : ℂ, moebiusAtInfinity δ (moebiusAtInfinity G (z : OnePoint ℂ)) =
        moebiusAtInfinity G ((ω * z + a : ℂ) : OnePoint ℂ)) → |a.im| ≤ |I₀| := by
    have hone : ∀ δ ∈ Γ, ∀ a : ℂ, (∀ z : ℂ, moebiusAtInfinity δ
        (moebiusAtInfinity G (z : OnePoint ℂ)) =
          moebiusAtInfinity G ((1 * z + a : ℂ) : OnePoint ℂ)) → a.im = 0 := fun δ hδ a h =>
      hrank a ⟨δ, hδ, fun z => by rw [h z, one_mul]⟩
    by_cases hrefl : ∃ δ ∈ Γ, ∃ a : ℂ, ∀ z : ℂ, moebiusAtInfinity δ
        (moebiusAtInfinity G (z : OnePoint ℂ)) =
          moebiusAtInfinity G ((-1 * z + a : ℂ) : OnePoint ℂ)
    · obtain ⟨δ₁, hδ₁, a₁, h₁⟩ := hrefl
      refine ⟨a₁.im, fun δ hδ ω a hω h => ?_⟩
      rcases hω with rfl | rfl
      · simp [hone δ hδ a h]
      · have := hone (δ * δ₁) (mul_mem hδ hδ₁) (a - a₁) fun z => by
          rw [moebiusAtInfinity_mul, h₁, h]
          ring_nf
        rw [Complex.sub_im, sub_eq_zero] at this
        rw [this]
    · push Not at hrefl
      refine ⟨0, fun δ hδ ω a hω h => ?_⟩
      rcases hω with rfl | rfl
      · simp [hone δ hδ a h]
      · obtain ⟨z, hz⟩ := hrefl δ hδ a
        exact absurd (h z) hz
  set N := max M 0 + |I₀|
  have hN0 : 0 ≤ N := by positivity
  have hstrip : ∀ w : ℂ, N < |w.im| → moebiusAtInfinity G (w : OnePoint ℂ) ∉ frontier U := by
    intro w hw hmem
    obtain ⟨δ, hδ, hfx, hδK⟩ := hcov _ hmem fun e =>
      OnePoint.coe_ne_infty w (MulAction.injective (SpecialLinearGroup.toGL G) e)
    obtain ⟨ω, a, hω, hact⟩ := hstab δ hδ hfx
    rw [hact] at hδK
    have h1 : |(ω * w + a).im| ≤ M := (Complex.abs_im_le_norm _).trans (hM _ hδK)
    have h2 := hI₀ δ hδ ω a hω hact
    have h3 : |w.im| ≤ |(ω * w + a).im| + |a.im| := by
      rcases hω with rfl | rfl <;> simp only [one_mul, neg_mul, Complex.add_im, Complex.neg_im]
      · simpa using abs_sub (w.im + a.im) a.im
      · simpa [abs_neg] using abs_sub (-w.im + a.im) a.im
    linarith [le_max_left M 0]
  -- the half-planes on the two sides of the strip
  let Ap : SL(2, ℂ) := ⟨!![1, Complex.I * N; 0, 1], by simp⟩
  let An : SL(2, ℂ) := ⟨!![Complex.I, -(N : ℂ); 0, -Complex.I], by simp⟩
  have hAp : Ap 1 0 = 0 ∧ Ap 0 0 = 1 ∧ Ap 0 1 = Complex.I * N := ⟨rfl, rfl, rfl⟩
  have hAn : An 1 0 = 0 ∧ An 0 0 = Complex.I ∧ An 0 1 = -(N : ℂ) := ⟨rfl, rfl, rfl⟩
  let Mp : SL(2, ℂ) := G * Ap
  let Mn : SL(2, ℂ) := G * An
  have hMp : moebiusAtInfinity Mp OnePoint.infty = moebiusAtInfinity G OnePoint.infty ∧ ∀ z : ℂ,
      moebiusAtInfinity Mp (z : OnePoint ℂ) =
        moebiusAtInfinity G ((z + Complex.I * N : ℂ) : OnePoint ℂ) := by
    refine ⟨?_, fun z => ?_⟩
    · show moebiusAtInfinity (G * Ap) OnePoint.infty = _
      rw [moebiusAtInfinity_mul, (moebiusAtInfinity_infty_iff _).2 hAp.1]
    · show moebiusAtInfinity (G * Ap) _ = _
      rw [moebiusAtInfinity_mul, moebiusAtInfinity_coe_of_upper hAp.1, hAp.2.1, hAp.2.2]
      simp
  have hMn : moebiusAtInfinity Mn OnePoint.infty = moebiusAtInfinity G OnePoint.infty ∧ ∀ z : ℂ,
      moebiusAtInfinity Mn (z : OnePoint ℂ) =
        moebiusAtInfinity G ((-z - Complex.I * N : ℂ) : OnePoint ℂ) := by
    refine ⟨?_, fun z => ?_⟩
    · show moebiusAtInfinity (G * An) OnePoint.infty = _
      rw [moebiusAtInfinity_mul, (moebiusAtInfinity_infty_iff _).2 hAn.1]
    · show moebiusAtInfinity (G * An) _ = _
      rw [moebiusAtInfinity_mul, moebiusAtInfinity_coe_of_upper hAn.1, hAn.2.1, hAn.2.2]
      simp [sub_eq_add_neg]
  have hpar' : ((τ⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧
      moebiusAtInfinity τ⁻¹ (moebiusAtInfinity G OnePoint.infty) =
        moebiusAtInfinity G OnePoint.infty := by
    obtain ⟨⟨y, hy⟩, hiff⟩ := (isParabolic_and_fixed_iff τ _).1 ⟨hpar, hfix⟩
    refine (isParabolic_and_fixed_iff _ _).2
      ⟨⟨y, fun e => hy ?_⟩, fun y => ⟨fun e => ?_, fun e => ?_⟩⟩
    · nth_rewrite 1 [← e]
      rw [moebiusAtInfinity_apply_inv]
    · refine (hiff y).1 ?_
      nth_rewrite 1 [← e]
      rw [moebiusAtInfinity_apply_inv]
    · subst e
      nth_rewrite 1 [← hfix]
      rw [moebiusAtInfinity_inv_apply]
  set S : Set (SL(2, ℂ) × SL(2, ℂ)) :=
    {p ∈ ({(Mp, τ), (Mn, τ⁻¹)} : Set (SL(2, ℂ) × SL(2, ℂ))) | IsCuspHalfPlane Γ U p}
  refine ⟨S, ((finite_singleton _).insert _).subset (sep_subset _ _), fun p hp => hp.2, ?_⟩
  -- a half-plane that meets `U` lies in it
  have hinside : ∀ {m : SL(2, ℂ)} (f : ℂ → ℂ), (∀ z : ℂ, moebiusAtInfinity m (z : OnePoint ℂ) =
      moebiusAtInfinity G (f z : OnePoint ℂ)) → (∀ z : ℂ, 0 < z.im → N < |(f z).im|) →
      ∀ z₀ : ℂ, 0 < z₀.im → moebiusAtInfinity m (z₀ : OnePoint ℂ) ∈ U →
      ∀ z : ℂ, 0 < z.im → moebiusAtInfinity m (z : OnePoint ℂ) ∈ U := by
    intro m f hf hout z₀ hz₀ hmem z hz
    set T := (fun z : ℂ => moebiusAtInfinity m (z : OnePoint ℂ)) '' {z | 0 < z.im}
    have hT : IsPreconnected T := ((convex_halfSpace_im_gt 0).isPreconnected).image _
      ((OnePoint.continuous_gl_smul _).comp OnePoint.continuous_coe).continuousOn
    have hTf : T ∩ frontier U = ∅ := by
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro _ ⟨⟨u, hu, rfl⟩, hu'⟩
      exact hstrip _ (hout u hu) (hf u ▸ hu')
    refine hT.subset_left_of_subset_union hU isClosed_closure.isOpen_compl
      (disjoint_left.2 fun u hu hu' => hu' (subset_closure hu)) (fun u hu => ?_)
      ⟨_, (⟨z₀, hz₀, rfl⟩ : moebiusAtInfinity m (z₀ : OnePoint ℂ) ∈ T), hmem⟩
      (⟨z, hz, rfl⟩ : moebiusAtInfinity m (z : OnePoint ℂ) ∈ T)
    by_cases hcl : u ∈ closure U
    · exact Or.inl (by_contra fun hu' => eq_empty_iff_forall_notMem.1 hTf u
        ⟨hu, by rw [hU.frontier_eq]; exact ⟨hcl, hu'⟩⟩)
    · exact Or.inr hcl
  filter_upwards [hlarge (‖b.z‖ + (3 * (N + 1 + ‖b.z‖ + 1 + b.t)))] with y hy hyU hys
  obtain ⟨w, rfl⟩ := hcoord y hyU
  have hbig := hy w rfl
  by_cases hwim : |w.im| ≤ N + 1
  · exfalso
    set w' := w - b.z
    have h := le_of_mem_shallowPoints hys (hint (round w'.re) h1L)
    rw [mul_one] at h
    change Complex.normSq w' + b.t ^ 2 ≤ 2 * (Complex.normSq (w' - round w'.re) + b.t ^ 2) at h
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.intCast_re,
      Complex.intCast_im, sub_zero] at h
    have hsq : (w'.re - round w'.re) * (w'.re - round w'.re) ≤ 1 := by
      have := abs_sub_round w'.re
      nlinarith [abs_le.1 (this.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))]
    have him' : |w'.im| ≤ N + 1 + ‖b.z‖ := by
      refine le_trans ?_ (add_le_add hwim (Complex.abs_im_le_norm b.z))
      simp only [w', Complex.sub_im]
      exact abs_sub _ _
    have hA : 0 ≤ N + 1 + ‖b.z‖ + 1 + b.t := by linarith [norm_nonneg b.z, b.t_pos]
    have h2 : ‖w'‖ ^ 2 ≤ (3 * (N + 1 + ‖b.z‖ + 1 + b.t)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [sq_abs w'.im, pow_le_pow_left₀ (abs_nonneg _) him' 2, b.t_pos, norm_nonneg b.z]
    have h3 := abs_le_of_sq_le_sq h2 (by linarith)
    rw [abs_norm] at h3
    linarith [norm_sub_norm_le w b.z]
  rw [not_le] at hwim
  rcases lt_abs.1 hwim with hup | hdown
  · have he : moebiusAtInfinity Mp ((w - Complex.I * N : ℂ) : OnePoint ℂ) =
        moebiusAtInfinity G (w : OnePoint ℂ) := by rw [hMp.2, sub_add_cancel]
    have him : (w - Complex.I * N).im = w.im - N := by simp
    refine ⟨(Mp, τ), ⟨mem_insert _ _, ⟨hτ, hpar, by rw [hMp.1]; exact hfix, fun z => ?_⟩,
      hinside _ hMp.2 (fun z hz => ?_) _ (by rw [him]; linarith) (he ▸ hyU)⟩,
      w - Complex.I * N, by rw [him]; linarith, he.symm⟩
    · rw [hMp.2, hτG, hMp.2]
      ring_nf
    · rw [lt_abs]
      left
      simp
      linarith
  · have he : moebiusAtInfinity Mn ((-w - Complex.I * N : ℂ) : OnePoint ℂ) =
        moebiusAtInfinity G (w : OnePoint ℂ) := by rw [hMn.2]; ring_nf
    have him : (-w - Complex.I * N).im = -w.im - N := by simp
    refine ⟨(Mn, τ⁻¹), ⟨mem_insert_of_mem _ (mem_singleton _),
      ⟨inv_mem hτ, hpar'.1, by rw [hMn.1]; exact hpar'.2, fun z => ?_⟩,
      hinside _ hMn.2 (fun z hz => ?_) _ (by rw [him]; linarith) (he ▸ hyU)⟩,
      -w - Complex.I * N, by rw [him]; linarith, he.symm⟩
    · rw [hMn.2, hMn.2, ← moebiusAtInfinity_inv_apply τ
        (moebiusAtInfinity G ((-(z + 1) - Complex.I * N : ℂ) : OnePoint ℂ)), hτG]
      ring_nf
    · rw [lt_abs]
      right
      simp
      linarith

/-- **The cover.** If every point of the frontier of an invariant open set is radial or bounded
parabolic, then a compact part of the set and finitely many cusp half-planes in it meet every
orbit of it. -/
theorem exists_isCompact_halfPlanes_cover [DiscreteTopology Γ] {U : Set (OnePoint ℂ)}
    (hU : IsOpen U) (hinv : ∀ γ ∈ Γ, ∀ x ∈ U, moebiusAtInfinity γ x ∈ U)
    (htwo : (frontier U).Nontrivial)
    (h : ∀ x ∈ frontier U, IsRadialPoint Γ x ∨ IsBoundedParabolicPoint Γ (frontier U) x) :
    ∃ K, IsCompact K ∧ K ⊆ U ∧ ∃ (n : ℕ) (M τ : Fin n → SL(2, ℂ)),
      (∀ j, τ j ∈ Γ ∧ (τ j : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧
        moebiusAtInfinity (τ j) (moebiusAtInfinity (M j) OnePoint.infty) =
          moebiusAtInfinity (M j) OnePoint.infty ∧
        ∀ z : ℂ, moebiusAtInfinity (τ j) (moebiusAtInfinity (M j) (z : OnePoint ℂ)) =
          moebiusAtInfinity (M j) ((z + 1 : ℂ) : OnePoint ℂ)) ∧
      (∀ j, ∀ z : ℂ, 0 < z.im → moebiusAtInfinity (M j) (z : OnePoint ℂ) ∈ U) ∧
      ∀ u ∈ U, ∃ γ ∈ Γ, moebiusAtInfinity γ u ∈ K ∨ ∃ j, ∃ z : ℂ,
        1 ≤ z.im ∧ moebiusAtInfinity γ u = moebiusAtInfinity (M j) (z : OnePoint ℂ) := by
  have hcl : IsClosed (frontier U) := isClosed_frontier
  have hnot : ∀ x ∈ frontier U, x ∉ U := fun x hx => (hU.frontier_eq ▸ hx).2
  have hinvF : ∀ γ ∈ Γ, ∀ x ∈ frontier U, moebiusAtInfinity γ x ∈ frontier U := by
    intro γ hγ x hx
    rw [hU.frontier_eq] at hx ⊢
    refine ⟨map_mem_closure (OnePoint.continuous_gl_smul _) hx.1 fun y hy => hinv γ hγ y hy,
      fun hmem => hx.2 ?_⟩
    simpa [moebiusAtInfinity_inv_apply] using hinv _ (inv_mem hγ) _ hmem
  have hloc : ∀ x ∈ frontier U ∩ shallowPoints Γ, ∃ S : Set (SL(2, ℂ) × SL(2, ℂ)), S.Finite ∧
      (∀ p ∈ S, IsCuspHalfPlane Γ U p) ∧ ∀ᶠ y in 𝓝 x, y ∈ U → y ∈ shallowPoints Γ →
        ∃ p ∈ S, ∃ z : ℂ, 1 ≤ z.im ∧ y = moebiusAtInfinity p.1 (z : OnePoint ℂ) := fun x hx =>
    exists_halfPlanes_nhds hU (hnot x hx.1)
      ((h x hx.1).resolve_left fun hr => hr.notMem_shallowPoints hx.2)
  choose S hSfin hS hev using hloc
  set P := ⋃ x, ⋃ hx : x ∈ frontier U ∩ shallowPoints Γ, S x hx
  obtain ⟨n, f, hf⟩ := ((finite_inter_shallowPoints hcl h).biUnion' hSfin :
    P.Finite).fin_embedding
  set R := {y | y ∈ U ∧ y ∈ shallowPoints Γ ∧ ¬ ∃ p ∈ P, ∃ z : ℂ,
    1 ≤ z.im ∧ y = moebiusAtInfinity p.1 (z : OnePoint ℂ)}
  have hfP : ∀ j, IsCuspHalfPlane Γ U (f j) := fun j => by
    have hmem : f j ∈ P := (Set.ext_iff.1 hf _).1 (mem_range_self j)
    simp only [P, mem_iUnion] at hmem
    obtain ⟨x, hx, hmem⟩ := hmem
    exact hS x hx _ hmem
  refine ⟨closure R, isClosed_closure.isCompact, fun x hx => ?_, n, fun j => (f j).1,
    fun j => (f j).2, fun j => (hfP j).1, fun j => (hfP j).2, fun u hu => ?_⟩
  · by_contra hxU
    have hxF : x ∈ frontier U ∩ shallowPoints Γ := by
      refine ⟨?_, (isClosed_shallowPoints Γ).closure_subset (closure_mono (fun _ h => h.2.1) hx)⟩
      rw [hU.frontier_eq]
      exact ⟨closure_mono (fun _ h => h.1) hx, hxU⟩
    obtain ⟨y, hyR, hy⟩ := ((mem_closure_iff_frequently.1 hx).and_eventually (hev x hxF)).exists
    obtain ⟨p, hp, hz⟩ := hy hyR.1 hyR.2.1
    exact hyR.2.2 ⟨p, mem_iUnion₂.2 ⟨x, hxF, hp⟩, hz⟩
  · obtain ⟨c, hc, hlow⟩ := exists_pos_le_pairing_of_notMem hcl hinvF htwo
      fun hmem => hnot u hmem hu
    obtain ⟨γ, hγ, hsh⟩ := exists_mem_shallowPoints_of_le u hc hlow
    refine ⟨γ, hγ, ?_⟩
    by_cases hcov : ∃ p ∈ P, ∃ z : ℂ,
        1 ≤ z.im ∧ moebiusAtInfinity γ u = moebiusAtInfinity p.1 (z : OnePoint ℂ)
    · obtain ⟨p, hp, hz⟩ := hcov
      obtain ⟨j, rfl⟩ : p ∈ range f := (Set.ext_iff.1 hf _).2 hp
      exact Or.inr ⟨j, hz⟩
    · exact Or.inl (subset_closure ⟨hinv γ hγ u hu, hsh, hcov⟩)

end Kleinian.Jordan
