/-
The canonical gauge of a twisted connection with small curvature on a flat cylinder over a torus.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Defect
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.UnitPair

/-!
# The canonical gauge of a twisted connection

The holonomies of a twisted connection along two translations with anticommuting twists nearly
anticommute where the curvature is small.  Made orthonormal, they are nearly parallel, and in the
gauge in which they are constant the connection form is bounded by its curvature on the slice.

## Main definitions

* `FurtherProofs.PropertyP.firstUnit c`, `FurtherProofs.PropertyP.secondUnit e c`: two unit
  quaternions made imaginary and orthogonal.

## Main results

* `FurtherProofs.PropertyP.IsTwistedPair.exists_gauge`: the canonical gauge.
-/

open scoped ContDiff Quaternion RealInnerProductSpace Topology
open Set Gauge.RadialGauge Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP

attribute [local instance] starModule_quaternion

/-- The imaginary part of the first quaternion, made a unit. -/
def firstUnit (c : ℍ[ℝ]) : ℍ[ℝ] :=
  ‖c - star c‖⁻¹ • (c - star c)

/-- The part of the quaternion `c` which anticommutes with the unit `e`, made a unit. -/
def secondUnit (e c : ℍ[ℝ]) : ℍ[ℝ] :=
  ‖c + e * c * e‖⁻¹ • (c + e * c * e)

/-- Imaginary quaternions, made units, are square roots of minus one. -/
theorem normalize_mul_self {v : ℍ[ℝ]} (hv : v.re = 0) (h0 : v ≠ 0) :
    ‖v‖⁻¹ • v * ‖v‖⁻¹ • v = -1 := by
  have h1 : star v = -v := Quaternion.star_eq_neg.2 hv
  have h2 := Quaternion.self_mul_star v
  have h3 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 h0
  rw [h1, mul_neg, neg_eq_iff_eq_neg, Quaternion.normSq_eq_norm_mul_self] at h2
  rw [smul_mul_smul_comm, h2]
  ext <;> simp
  field_simp

/-- The first unit is a square root of minus one. -/
theorem firstUnit_mul_self {c : ℍ[ℝ]} (h : c - star c ≠ 0) : firstUnit c * firstUnit c = -1 :=
  normalize_mul_self (by simp) h

/-- The second unit anticommutes with the first. -/
theorem isUnitPair_cons {e d : ℍ[ℝ]} (he : e * e = -1) (h : d + e * d * e ≠ 0) :
    IsUnitPair ![e, secondUnit e d] := by
  have h1 : e * (d + e * d * e) = -((d + e * d * e) * e) := by
    rw [mul_add, add_mul, ← mul_assoc, ← mul_assoc, he, mul_assoc (e * d), he]
    simp
  have h2 : (d + e * d * e).re = 0 := by
    have h3 : (e * d * e).re = (e * e * d).re := by
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
      ring
    rw [Quaternion.re_add, h3, he]
    simp
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · exact he
    · exact normalize_mul_self h2 h
  · show e * secondUnit e d = -(secondUnit e d * e)
    rw [secondUnit, mul_smul_comm, h1, smul_neg, smul_mul_assoc]

/-- The anticommutator with a unit quaternion sees the real part. -/
theorem inner_anticommutator (c : ℍ[ℝ]) {d : ℍ[ℝ]} (hd : ‖d‖ = 1) :
    ⟪c * d + d * c, d⟫ = 2 * c.re := by
  have h2 := Quaternion.normSq_def' d
  rw [Quaternion.normSq_eq_norm_mul_self, hd] at h2
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_add, Quaternion.imI_add,
    Quaternion.imJ_add, Quaternion.imK_add, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  linear_combination -(2 * c.re) * h2

/-- **Nearly anticommuting unit quaternions** are near anticommuting units. -/
theorem one_le_norm {c d : ℍ[ℝ]} (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (h : ‖c * d + d * c‖ ≤ 1 / 3) :
    1 ≤ ‖c - star c‖ ∧ 1 ≤ ‖d + firstUnit c * d * firstUnit c‖ := by
  have hr : |c.re| ≤ 1 / 6 := by
    have h2 := abs_real_inner_le_norm (c * d + d * c) d
    rw [inner_anticommutator c hd, hd, mul_one, abs_mul, abs_two] at h2
    linarith
  set f := c - star c with hf
  have hcf : c = (c.re : ℍ[ℝ]) + (1 / 2 : ℝ) • f := by
    ext <;> simp [hf]
    all_goals ring
  have hf1 : 5 / 3 ≤ ‖f‖ := by
    have h1 : (2 : ℝ) • c = f + ((2 * c.re : ℝ) : ℍ[ℝ]) := by
      ext <;> simp [hf]
      all_goals ring
    have h2 := norm_add_le f ((2 * c.re : ℝ) : ℍ[ℝ])
    rw [← h1, norm_smul, hc, Quaternion.norm_coe, Real.norm_ofNat, Real.norm_eq_abs, abs_mul,
      abs_two] at h2
    linarith
  have hf2 : ‖f‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_star, hc]
    norm_num
  have hf0 : ‖f‖ ≠ 0 := by positivity
  set e := firstUnit c with he
  have he1 : ‖e‖ = 1 := by rw [he, firstUnit, ← hf, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ hf0]
  have hce : ‖c - e‖ ≤ 1 / 3 := by
    have h1 : c - e = (c.re : ℍ[ℝ]) + (1 / 2 - ‖f‖⁻¹) • f := by
      rw [sub_smul, ← add_sub_assoc, ← hcf]
      rfl
    have h2 : ‖(1 / 2 - ‖f‖⁻¹) • f‖ ≤ 1 / 6 := by
      rw [norm_smul, ← norm_norm f, ← norm_mul, norm_norm, sub_mul, inv_mul_cancel₀ hf0,
        Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [Quaternion.norm_coe, Real.norm_eq_abs]
    linarith
  refine ⟨by linarith, ?_⟩
  have h1 : ‖e * d + d * e‖ ≤ 1 := by
    have h2 : e * d + d * e = (c * d + d * c) - ((c - e) * d + d * (c - e)) := by noncomm_ring
    have h3 := norm_add_le ((c - e) * d) (d * (c - e))
    rw [norm_mul, norm_mul, hd] at h3
    rw [h2]
    linarith [norm_sub_le (c * d + d * c) ((c - e) * d + d * (c - e))]
  have h2 : (2 : ℝ) • d = (d + e * d * e) - e * (e * d + d * e) := by
    have h3 : e * (e * d) = -d := by
      rw [← mul_assoc, firstUnit_mul_self (norm_ne_zero_iff.1 hf0), neg_one_mul]
    rw [mul_add, h3, ← mul_assoc]
    module
  have h3 := norm_sub_le (d + e * d * e) (e * (e * d + d * e))
  rw [← h2, norm_smul, hd, Real.norm_ofNat, norm_mul, he1] at h3
  linarith

variable {a : Fin 4 → Space 4 → ℍ[ℝ]} {f g : Space 4 → ℍ[ℝ]} {x : Space 4} {i : Fin 4}

/-- **The covariant derivative of a product.** -/
theorem covD_fun_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    covD quaternionBracket a i (fun y => f y * g y) x =
      covD quaternionBracket a i f x * g x + f x * covD quaternionBracket a i g x := by
  simp only [covD, pd, fderiv_mul_apply hf hg, quaternionBracket_apply]
  noncomm_ring

/-- The covariant derivative of the conjugate. -/
theorem covD_fun_star (ha : (a i x).re = 0) :
    covD quaternionBracket a i (fun y => star (f y)) x = star (covD quaternionBracket a i f x) := by
  have h1 : star (a i x) = -a i x := Quaternion.star_eq_neg.2 ha
  have h2 : pd i (fun y => star (f y)) x = star (pd i f x) := by
    simp [pd, fderiv_star]
  rw [covD, h2, covD, quaternionBracket_apply, quaternionBracket_apply, star_add, star_sub,
    star_mul, star_mul, h1]
  noncomm_ring

/-- **Division by the norm** does not increase the covariant derivative where the norm is at least
one. -/
theorem norm_covD_normalize_le (hf : DifferentiableAt ℝ f x) (h1x : 1 ≤ ‖f x‖) :
    ‖covD quaternionBracket a i (fun y => ‖f y‖⁻¹ • f y) x‖ ≤
      ‖covD quaternionBracket a i f x‖ := by
  have h0 : f x ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h1x)
  set D := covD quaternionBracket a i f x with hD
  have h1 : ⟪f x, D⟫ = ⟪f x, pd i f x⟫ := by
    have h2 := quaternionBracket.invariant (a i x) (f x) (f x)
    rw [real_inner_comm, ← sub_eq_zero, sub_neg_eq_add] at h2
    rw [hD, covD, inner_add_right, add_eq_left]
    linarith
  have h2 : covD quaternionBracket a i (fun y => ‖f y‖⁻¹ • f y) x =
      ‖f x‖⁻¹ • (D - ((‖f x‖ ^ 2)⁻¹ * ⟪f x, D⟫) • f x) := by
    have h3 := DFunLike.congr_fun ((hasFDerivAt_inv_norm_smul h0).comp x hf.hasFDerivAt).fderiv
      (basisVec i)
    have h4 : pd i (fun y => ‖f y‖⁻¹ • f y) x =
        ‖f x‖⁻¹ • (pd i f x - ((‖f x‖ ^ 2)⁻¹ * ⟪f x, D⟫) • f x) := by
      rw [h1]
      refine h3.trans ?_
      simp [pd, smul_smul]
    rw [covD, h4, hD, covD, map_smul]
    module
  have h3 : ‖D - ((‖f x‖ ^ 2)⁻¹ * ⟪f x, D⟫) • f x‖ ≤ ‖D‖ := by
    have h4 : ‖f x‖ ≠ 0 := norm_ne_zero_iff.2 h0
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    have h5 : ‖D - ((‖f x‖ ^ 2)⁻¹ * ⟪f x, D⟫) • f x‖ ^ 2 =
        ‖D‖ ^ 2 - (‖f x‖ ^ 2)⁻¹ * ⟪f x, D⟫ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, inner_smul_right, real_inner_comm, mul_pow, Real.norm_eq_abs,
        sq_abs]
      field_simp
      ring
    rw [h5]
    exact sub_le_self _ (by positivity)
  rw [h2, norm_smul, norm_inv, norm_norm]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1x)).trans h3

variable {J : Set ℝ} {s : Fin 2 → Space 4} {q : Fin 2 → ℍ[ℝ]} {L m : ℝ} {u : Space 4 → ℍ[ℝ]}

/-- The components of an imaginary form in a gauge of unit quaternions are imaginary. -/
theorem re_transformed {S : Set (Space 4)} (hS : IsOpen S) (hu : ContDiffOn ℝ ∞ u S)
    (hu1 : ∀ x ∈ S, ‖u x‖ = 1) {A : Space 4 → ℍ[ℝ]} (hx : x ∈ S) (hA : (A x).re = 0)
    (v : Space 4) : (transformed u A v x).re = 0 := by
  have hd := differentiableAt_of_contDiffOn hS hu hx
  have h1 : ⟪fderiv ℝ u x v, u x⟫ = 0 := by
    have h2 : (fun y => ‖u y‖ ^ 2) =ᶠ[𝓝 x] fun _ => 1 :=
      Filter.eventuallyEq_of_mem (hS.mem_nhds hx) fun y hy => by simp [hu1 y hy]
    have h3 := DFunLike.congr_fun ((hd.hasFDerivAt.norm_sq).unique
      ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq h2)) v
    simp at h3
    rw [real_inner_comm]
    linarith
  have h2 : u x * star (u x) = 1 := (Unitary.mem_iff.1 (mem_unitary_of_norm (hu1 x hx))).2
  rw [transformed, Quaternion.re_add, mul_assoc, re_mul_comm, mul_assoc, h2, mul_one, hA,
    re_mul_comm, ← Quaternion.inner_def, h1, add_zero]

/-- The twists of a twisted pair are anticommuting units. -/
theorem IsTwistedPair.isUnitPair (h : IsTwistedPair J a s q) : IsUnitPair q := by
  have h1 : ∀ k, ‖q k‖ = 1 := fun k => (h.isTwistedTranslation k).norm_eq_one
  have h2 : ∀ {c d : ℍ[ℝ]}, ‖c‖ = 1 → ‖d‖ = 1 → c * d + d * c = 0 → c * c = -1 :=
    fun {c d} hc hd hcd => by
      have h3 := inner_anticommutator c hd
      rw [hcd, inner_zero_left] at h3
      simpa [hc] using normalize_mul_self (v := c) (by linarith) (norm_ne_zero_iff.1 (by simp [hc]))
  have h3 : q 0 * q 1 + q 1 * q 0 = 0 := by rw [h.anticommute, neg_add_cancel]
  refine ⟨fun k => ?_, h.anticommute⟩
  fin_cases k
  · exact h2 (h1 0) (h1 1) h3
  · exact h2 (h1 1) (h1 0) ((add_comm _ _).trans h3)

/-- Slabs over intervals are convex. -/
theorem convex_slab (hJ : J.OrdConnected) : Convex ℝ (slab J) :=
  hJ.convex.linear_preimage (EuclideanSpace.proj 0 : Space 4 →L[ℝ] ℝ).toLinearMap

/-- Division by the norm of a smooth function without zeros. -/
theorem contDiffOn_normalize {S : Set (Space 4)} (hf : ContDiffOn ℝ ∞ f S)
    (h0 : ∀ x ∈ S, f x ≠ 0) : ContDiffOn ℝ ∞ (fun x => ‖f x‖⁻¹ • f x) S :=
  ((hf.norm ℝ h0).inv fun x hx => norm_ne_zero_iff.2 (h0 x hx)).smul hf

/-- The first unit of a conjugate. -/
theorem firstUnit_conj {p : ℍ[ℝ]} (hp : ‖p‖ = 1) {ε : ℝ} (hε : |ε| = 1) (c : ℍ[ℝ]) :
    firstUnit (ε • (p * c * p⁻¹)) = ε • (p * firstUnit c * p⁻¹) := by
  have h1 : ε • (p * c * p⁻¹) - star (ε • (p * c * p⁻¹)) = ε • (p * (c - star c) * p⁻¹) := by
    rw [← star_eq_inv_of_norm hp, Quaternion.star_smul, star_mul, star_mul, star_star, mul_sub,
      sub_mul, smul_sub, mul_assoc p (star c)]
  rw [firstUnit, h1, firstUnit, norm_smul, norm_mul, norm_mul, norm_inv, hp, Real.norm_eq_abs, hε]
  simp only [inv_one, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, smul_comm ε]

/-- The second unit of a conjugate. -/
theorem secondUnit_conj {p : ℍ[ℝ]} (hp : ‖p‖ = 1) {ε δ : ℝ} (hε : |ε| = 1) (hδ : |δ| = 1)
    (e c : ℍ[ℝ]) :
    secondUnit (δ • (p * e * p⁻¹)) (ε • (p * c * p⁻¹)) = ε • (p * secondUnit e c * p⁻¹) := by
  have h0 : p ≠ 0 := norm_ne_zero_iff.1 (by simp [hp])
  have hδ2 : δ * δ = 1 := by rw [← abs_mul_abs_self, hδ, one_mul]
  have h1 : ε • (p * c * p⁻¹) + δ • (p * e * p⁻¹) * ε • (p * c * p⁻¹) * δ • (p * e * p⁻¹) =
      ε • (p * (c + e * c * e) * p⁻¹) := by
    have h2 : δ • (p * e * p⁻¹) * ε • (p * c * p⁻¹) * δ • (p * e * p⁻¹) =
        (δ * δ * ε) • (p * (e * c * e) * p⁻¹) := by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, inv_mul_cancel_left₀ h0]
      congr 1
      ring
    rw [h2, hδ2, one_mul, mul_add, add_mul, smul_add]
  rw [secondUnit, h1, secondUnit, norm_smul, norm_mul, norm_mul, norm_inv, hp, Real.norm_eq_abs, hε]
  simp only [inv_one, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, smul_comm ε]

/-- Functions which agree up to sign on a connected set. -/
theorem forall_eq_or_forall_eq_neg {S : Set (Space 4)} (hS : IsPreconnected S)
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) (hg0 : ∀ x ∈ S, g x ≠ 0)
    (h : ∀ x ∈ S, f x = g x ∨ f x = -g x) : (∀ x ∈ S, f x = g x) ∨ ∀ x ∈ S, f x = -g x := by
  by_cases h1 : ∀ x ∈ S, f x = g x
  · exact Or.inl h1
  push Not at h1
  obtain ⟨y, hy, hfy⟩ := h1
  refine Or.inr fun x hx => ?_
  have h2 : ∀ x ∈ S, (g x)⁻¹ * f x = 1 ∨ (g x)⁻¹ * f x = -1 := fun x hx => by
    rcases h x hx with h3 | h3 <;> simp [h3, hg0 x hx]
  have h3 := hS.constant_of_mapsTo (T := {1, -1}) (f := fun x => (g x)⁻¹ * f x)
    (Set.toFinite _).isDiscrete ((hg.inv₀ hg0).mul hf) h2 hx hy
  have h4 : (g y)⁻¹ * f y = -1 := by
    rw [(h y hy).resolve_left hfy, mul_neg, inv_mul_cancel₀ (hg0 y hy)]
  rw [h4, inv_mul_eq_iff_eq_mul₀ (hg0 x hx)] at h3
  simpa using h3

/-- **The canonical gauge.**  In a gauge which is unique up to sign, the form of a twisted
connection with small curvature is bounded by its curvature on the slice. -/
theorem IsTwistedPair.exists_gauge (h : IsTwistedPair J a s q) (hJ : IsOpen J)
    (hJc : J.OrdConnected) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) (slab J))
    (hre : ∀ i, ∀ x ∈ slab J, (a i x).re = 0) (hs : ∀ k, s k ≠ 0) (hL : ∀ k, ∑ j, |s k j| ≤ L)
    (hm0 : 0 ≤ m) (hm : L * (L * m) ≤ 1 / 3)
    (hF : ∀ x ∈ slab J, ∀ i j, ‖curv quaternionBracket a i j x‖ ≤ m) :
    ∃ u : Space 4 → ℍ[ℝ], ContDiffOn ℝ ∞ u (slab J) ∧ (∀ x ∈ slab J, ‖u x‖ = 1) ∧
      (∀ (s' : Space 4) (q' : ℍ[ℝ]), IsTwistedTranslation J a s' q' →
        (∀ k, q' * q k = q k * q' ∨ q' * q k = -(q k * q')) →
        (∀ x ∈ slab J, u (x + s') = q' * u x * q'⁻¹) ∨
          ∀ x ∈ slab J, u (x + s') = -(q' * u x * q'⁻¹)) ∧
      ∀ x ∈ slab J, ∀ (i : Fin 4) (m' : ℝ),
        (∀ y : Space 4, y 0 = x 0 → ∀ i j, ‖curv quaternionBracket a i j y‖ ≤ m') →
        ‖transformed u (a i) (basisVec i) x‖ ≤ 8 * (L * m') := by
  have hS := isOpen_slab hJ
  choose c hc using fun k => (h.isTwistedTranslation k).exists_isHolonomy hJ ha hre (hs k)
  have hac : ∀ x ∈ slab J, ‖c 0 x * c 1 x + c 1 x * c 0 x‖ ≤ 1 / 3 := fun x hx =>
    (h.norm_anticommutator_le hc hL hm0 hx fun y hy i j => hF y (show y 0 ∈ J from hy ▸ hx)
      i j).trans hm
  have hc1 : ∀ x ∈ slab J, 1 ≤ ‖c 0 x - star (c 0 x)‖ ∧
      1 ≤ ‖c 1 x + firstUnit (c 0 x) * c 1 x * firstUnit (c 0 x)‖ := fun x hx =>
    one_le_norm ((hc 0).norm_eq_one x hx) ((hc 1).norm_eq_one x hx) (hac x hx)
  set e : Fin 2 → Space 4 → ℍ[ℝ] := ![fun x => firstUnit (c 0 x),
    fun x => secondUnit (firstUnit (c 0 x)) (c 1 x)] with he
  have h0 : ∀ {v : ℍ[ℝ]}, 1 ≤ ‖v‖ → v ≠ 0 := fun hv => norm_pos_iff.1 (one_pos.trans_le hv)
  have heU : ∀ x ∈ slab J, IsUnitPair fun k => e k x := fun x hx => by
    have h1 := isUnitPair_cons (firstUnit_mul_self (h0 (hc1 x hx).1)) (h0 (hc1 x hx).2)
    convert h1 using 2 with k
    fin_cases k <;> rfl
  have he0 : ContDiffOn ℝ ∞ (e 0) (slab J) :=
    contDiffOn_normalize ((hc 0).contDiffOn.sub (contDiffOn_star (hc 0).contDiffOn))
      fun x hx => h0 (hc1 x hx).1
  have he1 : ContDiffOn ℝ ∞ (e 1) (slab J) :=
    contDiffOn_normalize ((hc 1).contDiffOn.add ((he0.mul (hc 1).contDiffOn).mul he0))
      fun x hx => h0 (hc1 x hx).2
  have hes : ∀ k, ContDiffOn ℝ ∞ (e k) (slab J) := fun k => by
    fin_cases k
    · exact he0
    · exact he1
  obtain ⟨u, hu, hu1, hue⟩ := exists_conj_eq_of_isUnitPair hS (convex_slab hJc) hes heU h.isUnitPair
  have hu0 : ∀ x ∈ slab J, u x ≠ 0 := fun x hx => norm_ne_zero_iff.1 (by simp [hu1 x hx])
  refine ⟨u, hu, hu1, fun s' q' h' hq' => ?_, fun x hx i m' hm' => ?_⟩
  · have hmem : ∀ x ∈ slab J, x + s' ∈ slab J := fun x hx => by
      simpa using add_smul_mem_slab h'.apply_zero hx 1
    have hn : ‖q'‖ = 1 := h'.norm_eq_one
    have hq0 : q' ≠ 0 := norm_ne_zero_iff.1 (by simp [hn])
    have hk0 : ∀ k, q k ≠ 0 := fun k =>
      norm_ne_zero_iff.1 (by simp [(h.isTwistedTranslation k).norm_eq_one])
    choose ε hε hεq using fun k => show ∃ ε : ℝ, |ε| = 1 ∧ q' * q k = ε • (q k * q') by
      rcases hq' k with h1 | h1
      · exact ⟨1, abs_one, by rw [h1, one_smul]⟩
      · exact ⟨-1, by simp, by rw [h1, neg_one_smul]⟩
    have hcε : ∀ k, ∀ x ∈ slab J, c k (x + s') = ε k • (q' * c k x * q'⁻¹) := fun k x hx => by
      rw [(hc k).apply_add h' x hx, mul_assoc (q k)⁻¹, hεq, mul_smul_comm, inv_mul_cancel_left₀
        (hk0 k), smul_mul_assoc, smul_mul_assoc]
    have heε : ∀ k, ∀ x ∈ slab J, e k (x + s') = ε k • (q' * e k x * q'⁻¹) := fun k x hx => by
      fin_cases k
      · exact (congrArg firstUnit (hcε 0 x hx)).trans (firstUnit_conj hn (hε 0) _)
      · show secondUnit (firstUnit (c 0 (x + s'))) (c 1 (x + s')) = _
        rw [hcε 0 x hx, hcε 1 x hx, firstUnit_conj hn (hε 0), secondUnit_conj hn (hε 1) (hε 0)]
        rfl
    refine forall_eq_or_forall_eq_neg (convex_slab hJc).isPreconnected
      (hu.continuousOn.comp (continuous_add_const s').continuousOn hmem)
      ((hu.continuousOn.const_mul q').mul_const _) (fun x hx => ?_) fun x hx => ?_
    · exact mul_ne_zero (mul_ne_zero hq0 (hu0 x hx)) (inv_ne_zero hq0)
    · set w := q' * u x * q'⁻¹ with hw
      have hw0 : w ≠ 0 := mul_ne_zero (mul_ne_zero hq0 (hu0 x hx)) (inv_ne_zero hq0)
      have hε2 : ∀ k, ε k * ε k = 1 := fun k => by rw [← abs_mul_abs_self, hε, one_mul]
      have h1 : ∀ k, q k * q'⁻¹ = ε k • (q'⁻¹ * q k) := fun k => by
        rw [← inv_mul_cancel_left₀ hq0 (q k * q'⁻¹), ← mul_assoc q', hεq, smul_mul_assoc,
          mul_assoc (q k), mul_inv_cancel₀ hq0, mul_one, mul_smul_comm]
      have h2 : ∀ k, e k (x + s') * w = w * q k := fun k => by
        calc e k (x + s') * w = ε k • (q' * (e k x * u x) * q'⁻¹) := by
              rw [heε k x hx, hw]
              simp only [smul_mul_assoc, mul_assoc, inv_mul_cancel_left₀ hq0]
          _ = w * q k := by
              rw [hue x hx k, hw, mul_assoc, mul_assoc (u x), h1, mul_smul_comm, mul_smul_comm,
                smul_smul, hε2, one_smul]
              simp only [mul_assoc]
      have h3 : ∀ k, w⁻¹ * u (x + s') * q k = q k * (w⁻¹ * u (x + s')) := fun k => by
        rw [mul_assoc, ← hue _ (hmem x hx) k, ← mul_assoc, ← mul_assoc]
        congr 1
        rw [inv_mul_eq_iff_eq_mul₀ hw0, ← mul_assoc, ← h2, mul_assoc, mul_inv_cancel₀ hw0, mul_one]
      have h4 : ‖w⁻¹ * u (x + s')‖ = 1 := by
        simp [hw, hn, hu1 x hx, hu1 _ (hmem x hx)]
      rcases h.isUnitPair.eq_one_or_of_commute h4 h3 with h5 | h5
      · exact Or.inl ((inv_mul_eq_iff_eq_mul₀ hw0).1 h5 |>.trans (mul_one w))
      · exact Or.inr ((inv_mul_eq_iff_eq_mul₀ hw0).1 h5 |>.trans (mul_neg_one w))
  · have hslice : ∀ (y : Space 4) (τ : ℝ) k, y 0 = x 0 → (y + τ • s k) 0 = x 0 := fun y τ k hy => by
      simp [(h.isTwistedTranslation k).apply_zero, hy]
    have hm'0 : 0 ≤ m' := (norm_nonneg _).trans (hm' x rfl 0 0)
    have hD : ∀ k, ‖covD quaternionBracket a i (c k) x‖ ≤ L * m' := fun k =>
      (hc k).norm_covD_le i x hx fun τ _ =>
        norm_sum_smul_le (hL k) hm'0 fun j => hm' _ (hslice x τ k rfl) j i
    have hd : ∀ {f : Space 4 → ℍ[ℝ]}, ContDiffOn ℝ ∞ f (slab J) → DifferentiableAt ℝ f x :=
      fun hf => differentiableAt_of_contDiffOn hS hf hx
    have hd0 := hd (hc 0).contDiffOn
    have hd1 := hd (hc 1).contDiffOn
    have hD0 : ‖covD quaternionBracket a i (e 0) x‖ ≤ 2 * (L * m') := by
      refine (norm_covD_normalize_le (hd0.fun_sub hd0.star) (hc1 x hx).1).trans ?_
      simp only [sub_eq_add_neg]
      rw [covD_add hd0 hd0.star.fun_neg, covD_neg, covD_fun_star (hre i x hx)]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_star]
      linarith [hD 0]
    have hD1 : ‖covD quaternionBracket a i (e 1) x‖ ≤ 6 * (L * m') := by
      have he0d := hd he0
      have he0n : ‖e 0 x‖ = 1 := (heU x hx).norm_eq_one 0
      refine (norm_covD_normalize_le (hd1.fun_add ((he0d.fun_mul hd1).fun_mul he0d))
        (hc1 x hx).2).trans ?_
      rw [covD_add hd1 ((he0d.fun_mul hd1).fun_mul he0d), covD_fun_mul (he0d.fun_mul hd1) he0d,
        covD_fun_mul he0d hd1]
      refine (norm_add_le _ _).trans ?_
      have h1 := norm_add_le ((covD quaternionBracket a i (e 0) x * c 1 x +
        e 0 x * covD quaternionBracket a i (c 1) x) * e 0 x)
        (e 0 x * c 1 x * covD quaternionBracket a i (e 0) x)
      have h2 := norm_add_le (covD quaternionBracket a i (e 0) x * c 1 x)
        (e 0 x * covD quaternionBracket a i (c 1) x)
      simp only [norm_mul, he0n, (hc 1).norm_eq_one x hx, one_mul, mul_one] at h1 h2
      linarith [hD 1]
    have hcomm : ∀ k, ‖transformed u (a i) (basisVec i) x * q k -
        q k * transformed u (a i) (basisVec i) x‖ = ‖covD quaternionBracket a i (e k) x‖ := by
      intro k
      have huU : ∀ y ∈ slab J, u y ∈ unitary ℍ[ℝ] := fun y hy => mem_unitary_of_norm (hu1 y hy)
      have h1 : ∀ y ∈ slab J, conj u (e k) y = q k := fun y hy => by
        rw [conj, mul_assoc, hue y hy, ← mul_assoc, (Unitary.mem_iff.1 (huU y hy)).1, one_mul]
      have h2 := fderiv_conj_add_bracket (A := a i) hS (hd hu) (hd (hes k)) huU hx (basisVec i)
      rw [(Filter.eventuallyEq_of_mem (hS.mem_nhds hx) h1).fderiv_eq, fderiv_fun_const, h1 x hx]
        at h2
      simp only [Pi.zero_apply, zero_apply, zero_add] at h2
      rw [h2, conj, norm_mul, norm_mul, norm_star, hu1 x hx, one_mul, mul_one]
      rfl
    refine (norm_le_of_norm_anticommutator_le (re_transformed hS hu hu1 hx (hre i x hx) _)
      (h.isUnitPair.norm_eq_one 0) (h.isUnitPair.norm_eq_one 1) ?_).trans ?_
    · rw [h.anticommute, neg_add_cancel, norm_zero]
      exact zero_le_one
    · rw [hcomm, hcomm]
      linarith

end FurtherProofs.PropertyP
