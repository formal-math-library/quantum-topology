/-
Loxodromic elements of discrete groups and the elements that share their axes.
-/
import Canon.Lemmas.Hyperbolic.CommutingPair
import Canon.Lemmas.Kleinian.Gluing.Data
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-!
# The axis of a loxodromic element

A loxodromic isometry is, in suitable coordinates, `z ↦ exp u * z` with `re u > 0`.  In a discrete
torsion-free group of orientation-preserving isometries the elements that commute with it are of
the same shape and form an infinite cyclic group.

## Main results

* `Kleinian.Gluing.IsLoxodromic.exists_eq_dilationHom`: the normal form;
* `Kleinian.Gluing.IsLoxodromic.exists_generator_commute`: the centraliser is infinite cyclic;
* `Kleinian.Gluing.IsLoxodromic.commute_of_commute_zpow`: a power has the same centraliser.
-/

open Set Hyperbolic Hyperbolic.UpperHalfSpace Complex
open scoped MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- A square is a real number in `[0, 4]` exactly when the number is real with modulus at most
two. -/
theorem sq_mem_iff (t : ℂ) :
    ((t ^ 2).im = 0 ∧ 0 ≤ (t ^ 2).re ∧ (t ^ 2).re ≤ 4) ↔ t.im = 0 ∧ |t.re| ≤ 2 := by
  simp only [sq, Complex.mul_im, Complex.mul_re]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have him : t.im = 0 := by
      rcases mul_eq_zero.1 (show t.re * t.im = 0 by linarith) with h | h
      · rw [h] at h2
        nlinarith
      · exact h
    rw [him] at h3
    exact ⟨him, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩
  · rintro ⟨h1, h2⟩
    rw [h1]
    have := abs_le.1 h2
    exact ⟨by ring, by nlinarith, by nlinarith⟩

/-- A loxodromic isometry is conjugate to `z ↦ exp u * z` with `re u > 0`. -/
theorem IsLoxodromic.exists_eq_dilationHom {r : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hr : IsLoxodromic r) :
    ∃ (P : SL(2, ℂ)) (u : ℂ), 0 < u.re ∧ r = dilationHom (moebius P) (Multiplicative.ofAdd u) := by
  obtain ⟨A, rfl, hA⟩ := hr
  obtain ⟨u, hu, P, hP⟩ := (exists_moebius_eq_conj_dilation_iff A).2
    fun h => hA ((sq_mem_iff _).2 h)
  exact ⟨P, u, hu, by rw [dilationHom_ofAdd, hP]⟩

/-- A conjugate of `z ↦ exp u * z` with `re u > 0` is loxodromic. -/
theorem isLoxodromic_dilationHom (P : SL(2, ℂ)) {u : ℂ} (hu : 0 < u.re) :
    IsLoxodromic (dilationHom (moebius P) (Multiplicative.ofAdd u)) := by
  refine ⟨P * affineMatrix u 0 * P⁻¹, ?_, fun h => ?_⟩
  · rw [dilationHom_ofAdd, map_mul, map_mul, map_inv]
  · exact (exists_moebius_eq_conj_dilation_iff (P * affineMatrix u 0 * P⁻¹)).1
      ⟨u, hu, P, by rw [map_mul, map_mul, map_inv]⟩ ((sq_mem_iff _).1 h)

/-- A loxodromic isometry preserves the orientation. -/
theorem IsLoxodromic.mem_orientationPreserving {r : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hr : IsLoxodromic r) : r ∈ orientationPreserving :=
  let ⟨A, hA, _⟩ := hr; ⟨A, hA⟩

/-- Integral powers in the coordinates of an axis. -/
theorem dilationHom_zpow (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) (u : ℂ) (n : ℤ) :
    dilationHom h (Multiplicative.ofAdd u) ^ n =
      dilationHom h (Multiplicative.ofAdd ((n : ℂ) * u)) := by
  rw [← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul]

/-- Two motions along one axis that agree have translation lengths that agree. -/
theorem re_eq_of_dilationHom_eq {h : UpperHalfSpace ≃ᵢ UpperHalfSpace} {u v : ℂ}
    (he : dilationHom h (Multiplicative.ofAdd u) = dilationHom h (Multiplicative.ofAdd v)) :
    u.re = v.re := by
  have h1 : dilationHom h (Multiplicative.ofAdd (u - v)) = 1 := by
    rw [ofAdd_sub, map_div, he, div_self']
  have h2 := dist_dilationHom_apply h (u - v)
  rw [h1, IsometryEquiv.coe_one, id_eq, dist_self, eq_comm, abs_eq_zero, Complex.sub_re,
    sub_eq_zero] at h2
  exact h2

/-- A nonzero power of a loxodromic isometry is not the identity. -/
theorem IsLoxodromic.zpow_ne_one {r : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hr : IsLoxodromic r)
    {n : ℤ} (hn : n ≠ 0) : r ^ n ≠ 1 := by
  obtain ⟨P, u, hu, rfl⟩ := hr.exists_eq_dilationHom
  intro h
  rw [dilationHom_zpow] at h
  have h0 : (dilationHom (moebius P) (Multiplicative.ofAdd ((n : ℂ) * u))) =
      dilationHom (moebius P) (Multiplicative.ofAdd 0) := by rw [h, ofAdd_zero, map_one]
  have := re_eq_of_dilationHom_eq h0
  rw [← Complex.ofReal_intCast, Complex.re_ofReal_mul, Complex.zero_re] at this
  exact mul_ne_zero (Int.cast_ne_zero.2 hn) hu.ne' this

/-- The inverse of a loxodromic isometry is loxodromic. -/
theorem IsLoxodromic.inv {r : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hr : IsLoxodromic r) :
    IsLoxodromic r⁻¹ := by
  obtain ⟨A, rfl, hA⟩ := hr
  refine ⟨A⁻¹, map_inv _ _, fun h => hA ?_⟩
  rwa [show (A⁻¹).val.trace = A.val.trace by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two,
      add_comm]] at h

/-- A nonzero power of a loxodromic isometry is loxodromic. -/
theorem IsLoxodromic.zpow {r : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hr : IsLoxodromic r) {n : ℤ}
    (hn : n ≠ 0) : IsLoxodromic (r ^ n) := by
  obtain ⟨P, u, hu, rfl⟩ := hr.exists_eq_dilationHom
  have hpos : ∀ m : ℤ, 0 < m →
      IsLoxodromic (dilationHom (moebius P) (Multiplicative.ofAdd u) ^ m) := fun m hm => by
    rw [dilationHom_zpow]
    refine isLoxodromic_dilationHom P ?_
    rw [← Complex.ofReal_intCast, Complex.re_ofReal_mul]
    exact mul_pos (Int.cast_pos.2 hm) hu
  rcases lt_or_gt_of_ne hn with h | h
  · simpa only [zpow_neg, inv_inv] using (hpos (-n) (neg_pos.2 h)).inv
  · exact hpos n h

/-- An orientation-preserving isometry that commutes with a motion along an axis moves along that
axis. -/
theorem exists_eq_dilationHom_of_commute (P : SL(2, ℂ)) {u : ℂ} (hu : 0 < u.re)
    {y : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hy : y ∈ orientationPreserving)
    (hc : Commute y (dilationHom (moebius P) (Multiplicative.ofAdd u))) :
    ∃ v : ℂ, y = dilationHom (moebius P) (Multiplicative.ofAdd v) := by
  obtain ⟨B, rfl⟩ := hy
  obtain ⟨v, hv⟩ := exists_eq_affineMatrix_of_commute hu (P⁻¹ * B * P) (by
    have h := hc.eq
    rw [dilationHom_ofAdd] at h
    rw [map_mul, map_mul, map_inv]
    calc moebius (affineMatrix u 0) * ((moebius P)⁻¹ * moebius B * moebius P)
        = (moebius P)⁻¹ *
          (moebius P * moebius (affineMatrix u 0) * (moebius P)⁻¹ * moebius B) * moebius P := by
          group
      _ = (moebius P)⁻¹ *
          (moebius B * (moebius P * moebius (affineMatrix u 0) * (moebius P)⁻¹)) * moebius P := by
          rw [h]
      _ = (moebius P)⁻¹ * moebius B * moebius P * moebius (affineMatrix u 0) := by group)
  refine ⟨v, ?_⟩
  rw [dilationHom_ofAdd, ← hv, map_mul, map_mul, map_inv]
  group

/-- What commutes with a nonzero power of a loxodromic isometry and preserves the orientation
commutes with the isometry. -/
theorem IsLoxodromic.commute_of_commute_zpow {r y : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hr : IsLoxodromic r) (hy : y ∈ orientationPreserving) {n : ℤ} (hn : n ≠ 0)
    (hc : Commute y (r ^ n)) : Commute y r := by
  obtain ⟨P, u, hu, rfl⟩ := hr.exists_eq_dilationHom
  obtain ⟨m, hm, hcm⟩ : ∃ m : ℤ, 0 < m ∧
      Commute y (dilationHom (moebius P) (Multiplicative.ofAdd u) ^ m) := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨-n, neg_pos.2 h, by rw [zpow_neg]; exact hc.inv_right⟩
    · exact ⟨n, h, hc⟩
  rw [dilationHom_zpow] at hcm
  obtain ⟨v, rfl⟩ := exists_eq_dilationHom_of_commute P (u := (m : ℂ) * u) (by
    rw [← Complex.ofReal_intCast, Complex.re_ofReal_mul]
    exact mul_pos (Int.cast_pos.2 hm) hu) hy hcm
  exact (Commute.all _ _).map _

/-- In a discrete group only finitely many motions along one axis move it by a bounded amount. -/
theorem finite_setOf_dilationHom_mem {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hΓ : DiscreteTopology (Γ.comap moebius)) (P : SL(2, ℂ)) (R : ℝ) :
    {g | g ∈ Γ ∧ ∃ v : ℂ, |v.re| ≤ R ∧
      g = dilationHom (moebius P) (Multiplicative.ofAdd v)}.Finite := by
  let F : ℂ → SL(2, ℂ) := fun v => P * affineMatrix v 0 * P⁻¹
  have haff : Continuous fun v : ℂ => affineMatrix v 0 := by
    refine continuous_induced_rng.2 (continuous_pi fun i => continuous_pi fun j => ?_)
    fin_cases i <;> fin_cases j <;>
      simp [affineMatrix] <;> fun_prop
  let S : Set ℂ := (fun p : ℝ × ℝ => ((p.1 : ℂ) + p.2 * I)) '' (Icc (-R) R ×ˢ
    Icc (0 : ℝ) (4 * Real.pi))
  have hScpt : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have : DiscreteTopology (Γ.comap moebius) := hΓ
  have hcl : IsClosed ((Γ.comap moebius : Subgroup SL(2, ℂ)) : Set SL(2, ℂ)) :=
    Subgroup.isClosed_of_discrete
  have hfin : ((F '' S) ∩ ((Γ.comap moebius : Subgroup SL(2, ℂ)) : Set SL(2, ℂ))).Finite := by
    have hcpt : IsCompact (Subtype.val ⁻¹' (F '' S) : Set (Γ.comap moebius)) :=
      hcl.isClosedEmbedding_subtypeVal.isCompact_preimage (hScpt.image (by fun_prop))
    refine ((hcpt.finite_of_discrete).image Subtype.val).subset ?_
    rintro a ⟨ha, haΓ⟩
    exact ⟨⟨a, haΓ⟩, ha, rfl⟩
  refine (hfin.image moebius).subset ?_
  rintro g ⟨hg, v, hv, rfl⟩
  let k : ℤ := ⌊v.im / (4 * Real.pi)⌋
  let w : ℂ := v - k * (4 * Real.pi * I)
  have hπ : (0 : ℝ) < 4 * Real.pi := by positivity
  have hwre : w.re = v.re := by simp [w]
  have hwim : w.im = v.im - k * (4 * Real.pi) := by simp [w]
  have haw : affineMatrix w 0 = affineMatrix v 0 := by
    have he : Complex.exp (w / 2) = Complex.exp (v / 2) := by
      rw [show w / 2 = v / 2 + ((-k : ℤ) : ℂ) * (2 * Real.pi * I) by simp [w]; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    refine Subtype.ext ?_
    simp only [affineMatrix, Complex.exp_neg, he]
  have hF : moebius (F w) = dilationHom (moebius P) (Multiplicative.ofAdd v) := by
    rw [dilationHom_ofAdd, map_mul, map_mul, map_inv, haw]
  refine ⟨F w, ⟨⟨w, ⟨(v.re, w.im), ⟨abs_le.1 hv, ?_⟩, ?_⟩, rfl⟩, ?_⟩, hF⟩
  · have h1 := Int.floor_le (v.im / (4 * Real.pi))
    have h2 := Int.lt_floor_add_one (v.im / (4 * Real.pi))
    rw [le_div_iff₀ hπ] at h1
    rw [div_lt_iff₀ hπ] at h2
    simp only [hwim]
    exact ⟨by simp only [k]; linarith, by simp only [k]; linarith⟩
  · exact Complex.ext (by simp [hwre]) (by simp)
  · show moebius (F w) ∈ Γ
    exact hF ▸ hg

/-- **The centraliser of a loxodromic element is infinite cyclic.**  In a discrete torsion-free
group of orientation-preserving isometries the elements that commute with a loxodromic element
are the powers of a loxodromic element. -/
theorem IsLoxodromic.exists_generator_commute
    {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hΓ : DiscreteTopology (Γ.comap moebius))
    (hN : ∀ g ∈ Γ, g ∈ orientationPreserving ∧ (IsOfFinOrder g → g = 1))
    {r : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hr : IsLoxodromic r) (hrΓ : r ∈ Γ) :
    ∃ s ∈ Γ, IsLoxodromic s ∧ Commute s r ∧ ∀ y ∈ Γ, Commute y r → ∃ n : ℤ, y = s ^ n := by
  obtain ⟨P, u, hu, rfl⟩ := hr.exists_eq_dilationHom
  set φ : ℂ → UpperHalfSpace ≃ᵢ UpperHalfSpace :=
    fun v => dilationHom (moebius P) (Multiplicative.ofAdd v) with hφ
  have hzero : ∀ v : ℂ, φ v ∈ Γ → v.re = 0 → φ v = 1 := by
    intro v hv h0
    refine (hN _ hv).2 ?_
    obtain ⟨m, -, n, -, hne, heq⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
      (f := fun m : ℤ => φ v ^ m) (t := {g | g ∈ Γ ∧ ∃ w : ℂ, |w.re| ≤ 0 ∧ g = φ w})
      (fun m _ => ⟨Γ.zpow_mem hv m, (m : ℂ) * v, by simp [h0], dilationHom_zpow _ _ _⟩)
      (finite_setOf_dilationHom_mem hΓ P 0)
    rcases lt_or_gt_of_ne hne with h | h
    · refine isOfFinOrder_iff_zpow_eq_one.2 ⟨n - m, sub_ne_zero.2 hne.symm, ?_⟩
      rw [zpow_sub, ← show φ v ^ m = φ v ^ n from heq, mul_inv_cancel]
    · refine isOfFinOrder_iff_zpow_eq_one.2 ⟨m - n, sub_ne_zero.2 hne, ?_⟩
      rw [zpow_sub, show φ v ^ m = φ v ^ n from heq, mul_inv_cancel]
  have hS := finite_setOf_dilationHom_mem hΓ P u.re
  let T : Set ℝ := {x | ∃ v : ℂ, φ v ∈ Γ ∧ v.re = x ∧ 0 < x ∧ x ≤ u.re}
  have hT : T.Finite := by
    let len : (UpperHalfSpace ≃ᵢ UpperHalfSpace) → ℝ :=
      fun g => dist (g (moebius P basePoint)) (moebius P basePoint)
    refine (hS.image len).subset ?_
    rintro x ⟨v, hv, rfl, hpos, hle⟩
    refine ⟨φ v, ⟨hv, v, by rwa [abs_of_pos hpos], rfl⟩, ?_⟩
    show dist (φ v (moebius P basePoint)) (moebius P basePoint) = v.re
    rw [hφ, dist_dilationHom_apply, abs_of_pos hpos]
  obtain ⟨x, ⟨v, hv, rfl, hpos, hle⟩, hmin⟩ :=
    Set.exists_min_image T id hT ⟨u.re, u, hrΓ, rfl, hu, le_rfl⟩
  refine ⟨φ v, hv, isLoxodromic_dilationHom P hpos, (Commute.all _ _).map _, fun y hy hc => ?_⟩
  obtain ⟨w, rfl⟩ := exists_eq_dilationHom_of_commute P hu (hN y hy).1 hc
  refine ⟨⌊w.re / v.re⌋, ?_⟩
  set n := ⌊w.re / v.re⌋
  have hd : φ (w - n * v) = φ w * (φ v ^ n)⁻¹ := by
    rw [dilationHom_zpow, hφ, ← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add, sub_eq_add_neg]
  have hmem : φ (w - n * v) ∈ Γ := hd ▸ Γ.mul_mem hy (Γ.inv_mem (Γ.zpow_mem hv n))
  have hre : (w - n * v).re = w.re - n * v.re := by simp
  have h1 := Int.floor_le (w.re / v.re)
  have h2 := Int.lt_floor_add_one (w.re / v.re)
  rw [le_div_iff₀ hpos] at h1
  rw [div_lt_iff₀ hpos] at h2
  have hlo : 0 ≤ (w - n * v).re := by rw [hre]; linarith
  rcases hlo.eq_or_lt with h0 | h0
  · exact mul_inv_eq_one.1 (hd ▸ hzero _ hmem h0.symm)
  · have hlt : (w - n * v).re < v.re := by rw [hre]; linarith
    exact absurd (hmin _ ⟨_, hmem, rfl, h0, hlt.le.trans hle⟩) (not_le.2 hlt)

end Kleinian.Gluing
