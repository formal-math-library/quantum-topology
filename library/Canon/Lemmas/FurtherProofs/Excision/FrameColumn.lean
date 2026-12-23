import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.SphereCollapse
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.UnitPair
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Columns of frames over the torus

A vector field on the torus with values in three-space that is the first column of a frame can be
moved to a constant one without zeros.  For the frame is conjugation with a function with values in
the unit quaternions, which up to a turn about the column is periodic, and the values of a periodic
function do not fill the three-sphere.

## Main results

* `FurtherProofs.exists_homotopy_of_linearIndependent`
-/

open scoped ContDiff Quaternion RealInnerProductSpace
open Set FarTopology.InstantonClosed InstantonFloer.Closed FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs

attribute [local instance] starModule_quaternion

/-- The imaginary part of an imaginary quaternion. -/
theorem imPart_imVector (x : EuclideanSpace ℝ (Fin 3)) : imPart (imVector x) = x := by
  obtain ⟨h0, h1, h2, h3⟩ := imVector_apply x
  ext c
  fin_cases c <;> simp [imPart_apply, Quaternion.inner_def, imUnit_re, imUnit_imI, imUnit_imJ,
    imUnit_imK, h0, h1, h2, h3]

/-- Imaginary quaternions anticommute up to their inner product. -/
theorem imVector_mul_add (x y : EuclideanSpace ℝ (Fin 3)) :
    imVector x * imVector y + imVector y * imVector x = (-2 * ⟪x, y⟫) • (1 : ℍ[ℝ]) := by
  obtain ⟨h0, h1, h2, h3⟩ := imVector_apply x
  obtain ⟨k0, k1, k2, k3⟩ := imVector_apply y
  ext <;> simp [h0, h1, h2, h3, k0, k1, k2, k3, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

/-- The part of `y` orthogonal to `x`, times the square of the length of `x`. -/
def orthoPart (x y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖x‖ ^ 2 • y - ⟪x, y⟫ • x

/-- Two vectors made orthogonal and of length one, as imaginary quaternions. -/
def orthoPair (x y : EuclideanSpace ℝ (Fin 3)) : Fin 2 → ℍ[ℝ] :=
  ![‖x‖⁻¹ • imVector x, ‖orthoPart x y‖⁻¹ • imVector (orthoPart x y)]

/-- The first vector, from its unit. -/
theorem norm_smul_imPart_orthoPair {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (y : EuclideanSpace ℝ (Fin 3)) : ‖x‖ • imPart (orthoPair x y 0) = x := by
  change ‖x‖ • imPart (‖x‖⁻¹ • imVector x) = x
  rw [map_smul, imPart_imVector, smul_inv_smul₀ (norm_ne_zero_iff.2 hx)]

section

variable {x y : EuclideanSpace ℝ (Fin 3)} (h : LinearIndependent ℝ ![x, y])

include h

theorem orthoPart_ne_zero : orthoPart x y ≠ 0 := by
  have hx : x ≠ 0 := h.ne_zero 0
  intro h0
  exact (LinearIndependent.pair_iff' hx).1 h ((‖x‖ ^ 2)⁻¹ * ⟪x, y⟫) (by
    rw [mul_smul, ← sub_eq_zero.1 h0, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hx)), one_smul])

/-- The orthogonal vectors are anticommuting units. -/
theorem isUnitPair_orthoPair : IsUnitPair (orthoPair x y) := by
  have hu {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) :
      (‖z‖⁻¹ • imVector z) * (‖z‖⁻¹ • imVector z) = -1 := by
    have h1 := imVector_mul_add z z
    rw [real_inner_self_eq_norm_sq] at h1
    have h2 : imVector z * imVector z = (-‖z‖ ^ 2) • (1 : ℍ[ℝ]) := by
      linear_combination (norm := module) (1 / 2 : ℝ) • h1
    have h3 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    rw [smul_mul_smul_comm, h2, smul_smul, show ‖z‖⁻¹ * ‖z‖⁻¹ * -‖z‖ ^ 2 = -1 by field_simp,
      neg_one_smul]
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · exact hu (h.ne_zero 0)
    · exact hu (orthoPart_ne_zero h)
  · have h0 : ⟪x, orthoPart x y⟫ = 0 := by
      rw [orthoPart, inner_sub_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    have h1 := imVector_mul_add x (orthoPart x y)
    rw [h0, mul_zero, zero_smul] at h1
    change (_ • _) * (_ • _) = -((_ • _) * (_ • _))
    rw [smul_mul_smul_comm, smul_mul_smul_comm, eq_neg_of_add_eq_zero_left h1, mul_comm ‖x‖⁻¹,
      smul_neg]

end

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The units depend smoothly on the vectors. -/
theorem contDiff_orthoPair {v w : P → EuclideanSpace ℝ (Fin 3)} (hv : ContDiff ℝ ∞ v)
    (hw : ContDiff ℝ ∞ w) (h : ∀ z, LinearIndependent ℝ ![v z, w z]) (k : Fin 2) :
    ContDiff ℝ ∞ fun z => orthoPair (v z) (w z) k := by
  have hu {y : P → EuclideanSpace ℝ (Fin 3)} (hy : ContDiff ℝ ∞ y) (h0 : ∀ z, y z ≠ 0) :
      ContDiff ℝ ∞ fun z => ‖y z‖⁻¹ • imVector (y z) :=
    ((hy.norm ℝ h0).inv fun z => norm_ne_zero_iff.2 (h0 z)).smul (imVector.contDiff.comp hy)
  have ho : ContDiff ℝ ∞ fun z => orthoPart (v z) (w z) :=
    ((hv.norm_sq ℝ).smul hw).sub ((hv.inner ℝ hw).smul hv)
  fin_cases k
  · exact hu hv fun z => (h z).ne_zero 0
  · exact hu ho fun z => orthoPart_ne_zero (h z)

/-- **Periods of conjugations**: a function whose conjugation of two units is periodic changes by a
sign, which a half turn about the first unit takes away. -/
theorem exists_period_turn {g : P → ℍ[ℝ]} (hg : Continuous g) (hg1 : ∀ z, ‖g z‖ = 1)
    {d : Fin 2 → ℍ[ℝ]} (hd : IsUnitPair d) {e : Fin 2 → P → ℍ[ℝ]}
    (he : ∀ z k, e k z * g z = g z * d k) {τ : P} (hτ : ∀ k, Function.Periodic (e k) τ) :
    ∃ m : ℝ, ∀ z s, g (z + τ) * (Real.cos (s + m) • 1 + Real.sin (s + m) • d 0) =
      g z * (Real.cos s • 1 + Real.sin s • d 0) := by
  have hs (z : P) : g z * star (g z) = 1 ∧ star (g z) * g z = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
      hg1, mul_one]
    exact ⟨rfl, rfl⟩
  have he' (z : P) (k : Fin 2) : star (g z) * e k z = d k * star (g z) := by
    rw [← mul_one (star (g z) * e k z), ← (hs z).1, ← mul_assoc, mul_assoc (star (g z)), he,
      ← mul_assoc, (hs z).2, one_mul]
  let f : P → ℍ[ℝ] := fun z => star (g z) * g (z + τ)
  have hf : Continuous f := hg.star.mul (hg.comp (continuous_id.add continuous_const))
  have hf1 (z : P) : f z = 1 ∨ f z = -1 := hd.eq_one_or_of_commute
    (by rw [norm_mul, norm_star, hg1, hg1, mul_one]) fun k => by
      rw [mul_assoc, ← he, hτ k z, ← mul_assoc, he', mul_assoc]
  have hgf (z : P) : g (z + τ) = g z * f z := by rw [← mul_assoc, (hs z).1, one_mul]
  rcases isPreconnected_univ.eq_one_or_eq_neg_one_of_sq_eq hf.continuousOn fun z _ => by
    rcases hf1 z with h | h <;> simp [h] with h | h
  · exact ⟨0, fun z s => by rw [hgf, h (mem_univ z), Pi.one_apply, mul_one, add_zero]⟩
  · refine ⟨Real.pi, fun z s => ?_⟩
    rw [hgf, h (mem_univ z), Real.cos_add_pi, Real.sin_add_pi]
    simp [mul_add]

/-- **Periodic conjugations**: the first of two units on the torus comes from a constant one by
conjugation with a function on the torus. -/
theorem exists_periodic_conj {e : Fin 2 → ℝ × ℝ → ℍ[ℝ]} (he : ∀ k, ContDiff ℝ ∞ (e k))
    (he1 : ∀ z, IsUnitPair fun k => e k z) {d : Fin 2 → ℍ[ℝ]} (hd : IsUnitPair d) {c : ℝ}
    (hc : 0 < c) (h1 : ∀ k, Function.Periodic (e k) (c, 0))
    (h2 : ∀ k, Function.Periodic (e k) (0, c)) :
    ∃ g : ℝ × ℝ → ℍ[ℝ], ContDiff ℝ ∞ g ∧ (∀ z, g z ≠ 0) ∧
      (∀ z, g z * d 0 * star (g z) = e 0 z) ∧ Function.Periodic g (c, 0) ∧
        Function.Periodic g (0, c) := by
  obtain ⟨g, hg, hg1, hgd⟩ := exists_conj_eq_of_isUnitPair isOpen_univ convex_univ
    (fun k => (he k).contDiffOn) (fun z _ => he1 z) hd
  rw [contDiffOn_univ] at hg
  obtain ⟨m, hm⟩ := exists_period_turn hg.continuous (fun z => hg1 z (mem_univ z)) hd
    (fun z k => hgd z (mem_univ z) k) h1
  obtain ⟨m', hm'⟩ := exists_period_turn hg.continuous (fun z => hg1 z (mem_univ z)) hd
    (fun z k => hgd z (mem_univ z) k) h2
  let α : ℝ × ℝ → ℝ := fun z => (m * z.1 + m' * z.2) / c
  let turn : ℝ → ℍ[ℝ] := fun s => Real.cos s • 1 + Real.sin s • d 0
  have hturn (s : ℝ) : turn s * d 0 * star (turn s) = d 0 := by
    have h1 : star (d 0) = -d 0 := Quaternion.star_eq_neg.2 (hd.re_eq_zero 0)
    have h2 := hd.mul_self 0
    simp only [turn, star_add, star_smul, star_one, h1, star_trivial, add_mul, mul_add,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_neg, h2, neg_mul, smul_neg]
    linear_combination (norm := module) Real.sin_sq_add_cos_sq s • d 0
  have hturn0 (s : ℝ) : turn s ≠ 0 := fun h0 => by
    have h1 := hturn s
    rw [h0, zero_mul, zero_mul] at h1
    simpa [← h1] using hd.norm_eq_one 0
  have hα : ContDiff ℝ ∞ α :=
    ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).div_const c
  have hs (z : ℝ × ℝ) : g z * star (g z) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hg1 z (mem_univ z), mul_one]
    rfl
  refine ⟨fun z => g z * turn (α z),
    hg.mul ((hα.cos.smul contDiff_const).add (hα.sin.smul contDiff_const)),
    fun z => mul_ne_zero (left_ne_zero_of_mul_eq_one (hs z)) (hturn0 _), fun z => ?_, fun z => ?_,
    fun z => ?_⟩
  · rw [star_mul, ← mul_assoc, mul_assoc (g z), mul_assoc (g z), hturn, ← hgd z (mem_univ z),
      mul_assoc, hs, mul_one]
  · have h3 : α (z + (c, 0)) = α z + m := by
      simp only [α, Prod.fst_add, Prod.snd_add]
      field_simp
      ring
    simpa only [h3] using hm z (α z)
  · have h3 : α (z + (0, c)) = α z + m' := by
      simp only [α, Prod.fst_add, Prod.snd_add]
      field_simp
      ring
    simpa only [h3] using hm' z (α z)

/-- A smooth function without zeros on the plane with values in the quaternions can be moved to the
constant one. -/
theorem exists_homotopy_to_one {g : ℝ × ℝ → ℍ[ℝ]} (hg : ContDiff ℝ ∞ g) (hg0 : ∀ z, g z ≠ 0) :
    ∃ q : ℍ[ℝ], ∀ t : ℝ, ∀ z, (1 - Real.smoothTransition (2 * t)) • g z +
      Real.smoothTransition (2 * t) • ((1 - Real.smoothTransition (2 * t - 1)) • q +
        Real.smoothTransition (2 * t - 1) • 1) ≠ 0 := by
  let f : ℝ × (ℝ × ℝ) → ℍ[ℝ] := fun p => p.1 • g p.2
  have hf : ContDiff ℝ 1 f := (contDiff_fst.smul (hg.comp contDiff_snd)).of_le (by simp)
  obtain ⟨q, hq⟩ := (ContDiff.dense_compl_range_of_finrank_lt_finrank hf
    (by simp [Quaternion.finrank_eq_four])).nonempty
  obtain ⟨q, hq, hre⟩ : ∃ q ∉ range f, 0 ≤ q.re := by
    rcases le_total 0 q.re with h | h
    · exact ⟨q, hq, h⟩
    · refine ⟨-q, fun ⟨p, hp⟩ => hq ⟨(-p.1, p.2), ?_⟩, by simpa using h⟩
      rw [← neg_neg q, ← hp]
      exact neg_smul _ _
  refine ⟨q, fun t z h0 => ?_⟩
  set r := Real.smoothTransition (2 * t)
  set r' := Real.smoothTransition (2 * t - 1)
  have hr' : 0 ≤ r' ∧ r' ≤ 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  rcases le_total (2 * t) 1 with h | h
  · have h1 : r' = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [h1, sub_zero, one_smul, zero_smul, add_zero] at h0
    rcases eq_or_ne r 0 with h2 | h2
    · exact hg0 z (by simpa [h2] using h0)
    · refine hq ⟨(-(r⁻¹ * (1 - r)), z), ?_⟩
      change -(r⁻¹ * (1 - r)) • g z = q
      rw [neg_smul, mul_smul, eq_neg_of_add_eq_zero_left h0, smul_neg, neg_neg, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
  · have h1 : r = 1 := Real.smoothTransition.one_of_one_le h
    rw [h1, sub_self, zero_smul, zero_add, one_smul] at h0
    have h2 := congrArg (fun q : ℍ[ℝ] => q.re) h0
    simp only [Quaternion.re_add, Quaternion.re_smul, Quaternion.re_one, Quaternion.re_zero,
      smul_eq_mul, mul_one] at h2
    have h3 : r' = 0 := by nlinarith [mul_nonneg (sub_nonneg.2 hr'.2) hre]
    rw [h3, sub_zero, one_smul, zero_smul, add_zero] at h0
    exact hq ⟨(0, 0), by simp [f, h0]⟩

/-- Conjugation keeps imaginary quaternions away from zero. -/
theorem imPart_conj_ne_zero {p q : ℍ[ℝ]} (hp : p ≠ 0) (hq : q ≠ 0) (h : q.re = 0) :
    imPart (p * q * star p) ≠ 0 := fun h0 => by
  have h1 := imVector_imPart (p * q * star p)
  have h2 : (p * q * star p).re = 0 := Quaternion.star_eq_neg.1 (by
    rw [star_mul, star_mul, star_star, Quaternion.star_eq_neg.2 h, neg_mul, mul_neg, mul_assoc])
  rw [h0, map_zero, ← sub_eq_zero.2 (Quaternion.re_add_im (p * q * star p)), h2] at h1
  simp [hp, hq] at h1

/-- **A field without zeros over the torus that is part of a frame** can be moved to a constant
vector without zeros. -/
theorem exists_homotopy_of_linearIndependent {v w : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) {c : ℝ} (hc : 0 < c)
    (hv1 : Function.Periodic v (c, 0)) (hv2 : Function.Periodic v (0, c))
    (hw1 : Function.Periodic w (c, 0)) (hw2 : Function.Periodic w (0, c))
    (h : ∀ z, LinearIndependent ℝ ![v z, w z]) {a : EuclideanSpace ℝ (Fin 3)} (ha : a ≠ 0) :
    ∃ u : ℝ × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ u ∧
      Function.Periodic u (0, (c, 0)) ∧ Function.Periodic u (0, (0, c)) ∧ (∀ p, u p ≠ 0) ∧
      (∀ t ≤ 0, ∀ z, u (t, z) = v z) ∧ ∀ t ≥ 1, ∀ z, u (t, z) = a := by
  obtain ⟨b, hb⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℝ)
    (by simp : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) ha
  let d := orthoPair a b
  have hd : IsUnitPair d := isUnitPair_orthoPair hb
  let e : Fin 2 → ℝ × ℝ → ℍ[ℝ] := fun k z => orthoPair (v z) (w z) k
  have he (z : ℝ × ℝ) : IsUnitPair fun k => e k z := isUnitPair_orthoPair (h z)
  have hper {τ : ℝ × ℝ} (h1 : Function.Periodic v τ) (h2 : Function.Periodic w τ) (k : Fin 2) :
      Function.Periodic (e k) τ := fun z => by simp only [e, h1 z, h2 z]
  obtain ⟨g, hg, hg0, hge, hp1, hp2⟩ := exists_periodic_conj
    (contDiff_orthoPair hv hw h) he hd hc (hper hv1 hw1) (hper hv2 hw2)
  obtain ⟨q, hq⟩ := exists_homotopy_to_one hg hg0
  let r : ℝ → ℝ := fun t => Real.smoothTransition (2 * t)
  let r' : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1)
  have hr : ContDiff ℝ ∞ r := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hr' : ContDiff ℝ ∞ r' := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  let H : ℝ × (ℝ × ℝ) → ℍ[ℝ] := fun p =>
    (1 - r p.1) • g p.2 + r p.1 • ((1 - r' p.1) • q + r' p.1 • 1)
  let l : ℝ × (ℝ × ℝ) → ℝ := fun p => (1 - r p.1) * ‖v p.2‖ + r p.1 * ‖a‖
  have hr1 : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => r p.1 := hr.comp contDiff_fst
  have hr2 : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => r' p.1 := hr'.comp contDiff_fst
  have hH : ContDiff ℝ ∞ H := ((contDiff_const.sub hr1).smul (hg.comp contDiff_snd)).add
    (hr1.smul (((contDiff_const.sub hr2).smul contDiff_const).add (hr2.smul contDiff_const)))
  have hl : ContDiff ℝ ∞ l := ((contDiff_const.sub hr1).mul
    ((hv.norm ℝ fun z => (h z).ne_zero 0).comp contDiff_snd)).add (hr1.mul contDiff_const)
  have hstar : ContDiff ℝ ∞ fun p => star (H p) :=
    (starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.comp hH
  refine ⟨fun p => l p • imPart (H p * d 0 * star (H p)),
    hl.smul (imPart.contDiff.comp ((hH.mul contDiff_const).mul hstar)), fun p => ?_, fun p => ?_,
    fun p => smul_ne_zero ?_ (imPart_conj_ne_zero (hq p.1 p.2) (norm_ne_zero_iff.1 ?_)
      (hd.re_eq_zero 0)), fun t ht z => ?_, fun t ht z => ?_⟩
  · simp only [l, H, Prod.fst_add, Prod.snd_add, add_zero, hv1 p.2, hp1 p.2]
  · simp only [l, H, Prod.fst_add, Prod.snd_add, add_zero, hv2 p.2, hp2 p.2]
  · exact ((convex_Ioi (0 : ℝ)) (norm_pos_iff.2 ((h p.2).ne_zero 0)) (norm_pos_iff.2 ha)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
      (sub_add_cancel _ _)).ne'
  · rw [hd.norm_eq_one]
    exact one_ne_zero
  · have h1 : r t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [l, H, h1, sub_zero, one_mul, one_smul, zero_mul, zero_smul, add_zero, hge]
    exact norm_smul_imPart_orthoPair ((h z).ne_zero 0) _
  · have h1 : r t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have h2 : r' t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [l, H, h1, h2, sub_self, one_mul, one_smul, zero_mul, zero_smul, zero_add,
      star_one, mul_one]
    exact norm_smul_imPart_orthoPair ha b

end FurtherProofs
