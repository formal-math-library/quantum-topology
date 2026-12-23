/-
The two ends of a cylinder in a piece have the same translations.
-/
import Canon.Lemmas.Kleinian.Gluing.DomainPeriod
import Canon.Lemmas.Kleinian.Gluing.LoxodromicAxis
import Mathlib.Analysis.Complex.Convex
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Cylinders in a piece of gluing data

A loxodromic element of a piece that has nonzero powers in the stabilisers of two discs has the
same powers in both.  The fixed points lie outside the discs, a Jordan disc being no punctured
sphere, and translates of discs are equal or disjoint, so the statement is that on permuted
domains.

## Main results

* `Kleinian.Gluing.IsLoxodromic.zpow_image_eq_iff`: two permuted Jordan discs with periods have
  the same periods;
* `Kleinian.Gluing.GluingData.IsValid.conj_mem_stab_iff`: the statement in a piece.
-/

open Set Topology Hyperbolic
open scoped MatrixGroups OnePoint Pointwise

noncomputable section

namespace Kleinian.Gluing

/-- The extension of a dilation is the multiplication of the plane. -/
theorem sphereMap_affineMatrix (u z : ℂ) :
    sphereMap (moebius (affineMatrix u 0)) (z : OnePoint ℂ) =
      ((Complex.exp u * z : ℂ) : OnePoint ℂ) := by
  have h : Complex.exp u = Complex.exp (u / 2) * Complex.exp (u / 2) := by
    rw [← Complex.exp_add, add_halves]
  have h0 : Complex.exp (-(u / 2)) ≠ 0 := Complex.exp_ne_zero _
  rw [sphereMap_moebius, moebiusAtInfinity, OnePoint.smul_some_eq_ite]
  obtain ⟨h00, h01, h10, h11⟩ := affineMatrix_apply u 0
  simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, h00, h01, h10, h11, zero_mul, zero_add,
    add_zero, if_neg h0, OnePoint.coe_eq_coe]
  rw [h, Complex.exp_neg]
  field_simp

/-- The extension of an isometry as a homeomorphism of the sphere. -/
def sphereHomeomorph (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := sphereMap g
  invFun := sphereMap g⁻¹
  left_inv := sphereMap_inv_apply g
  right_inv := sphereMap_apply_inv g
  continuous_toFun := continuous_sphereMap g
  continuous_invFun := continuous_sphereMap g⁻¹

/-- A Jordan disc is open. -/
theorem IsJordanDisc.isOpen {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U) : IsOpen U := by
  obtain ⟨ψ, rfl⟩ := hU
  exact ψ.isOpenMap _ (OnePoint.isOpenEmbedding_coe.isOpenMap _
    (isOpen_lt continuous_const Complex.continuous_im))

/-- A Jordan disc is connected. -/
theorem IsJordanDisc.isConnected {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U) : IsConnected U := by
  obtain ⟨ψ, rfl⟩ := hU
  exact (((convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp⟩).image _
    OnePoint.continuous_coe.continuousOn).image _ ψ.continuous.continuousOn

/-- A Jordan disc misses two points. -/
theorem IsJordanDisc.exists_ne_notMem {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U) :
    ∃ p q, p ≠ q ∧ p ∉ U ∧ q ∉ U := by
  obtain ⟨ψ, rfl⟩ := hU
  refine ⟨ψ ∞, ψ ((0 : ℂ) : OnePoint ℂ), fun h => OnePoint.infty_ne_coe _ (ψ.injective h), ?_, ?_⟩
  all_goals rw [ψ.injective.mem_set_image]
  · rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty _ hz
  · rintro ⟨z, hz, hz'⟩
    obtain rfl := OnePoint.coe_injective hz'
    simp at hz

/-- An open set of the sphere that some nonzero power of a multiplication by a number of modulus
other than one maps onto itself and that misses two points contains neither fixed point. -/
theorem zero_infty_notMem {W : Set (OnePoint ℂ)} (hW : IsOpen W) {c : ℂ} (hc0 : c ≠ 0)
    (hc : ‖c‖ ≠ 1) (hper : ∀ (m : ℤ) (z : ℂ), ((c ^ m * z : ℂ) : OnePoint ℂ) ∈ W → (z : OnePoint ℂ) ∈ W)
    (htwo : ∃ p q, p ≠ q ∧ p ∉ W ∧ q ∉ W) :
    ((0 : ℂ) : OnePoint ℂ) ∉ W ∧ (∞ : OnePoint ℂ) ∉ W := by
  obtain ⟨p, q, hpq, hp, hq⟩ := htwo
  obtain ⟨d, hd1, hdper⟩ : ∃ d : ℂ, 1 < ‖d‖ ∧
      ∀ (m : ℤ) (z : ℂ), ((d ^ m * z : ℂ) : OnePoint ℂ) ∈ W → (z : OnePoint ℂ) ∈ W := by
    rcases lt_or_gt_of_ne hc with h | h
    · refine ⟨c⁻¹, by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 hc0)).2 h,
        fun m z hm => hper (-m) z ?_⟩
      rwa [zpow_neg, ← inv_zpow]
    · exact ⟨c, h, hper⟩
  constructor
  · intro h0
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hW.preimage OnePoint.continuous_coe) 0 h0
    have hall : ∀ z : ℂ, (z : OnePoint ℂ) ∈ W := fun z => by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖z‖ / ε) hd1
      refine hdper (-n) z (hball ?_)
      rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_zpow, zpow_neg, zpow_natCast,
        inv_mul_eq_div, div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hn
      linarith
    refine hpq ((of_not_not fun h => ?_ : p = ∞).trans (of_not_not fun h => ?_ : q = ∞).symm)
    · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
      exact hp (hall z)
    · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
      exact hq (hall z)
  · intro hinf
    obtain ⟨R, hR⟩ := ((OnePoint.isOpen_iff_of_mem' hinf).1 hW).1.isBounded.exists_norm_le
    have hall : ∀ z : ℂ, z ≠ 0 → (z : OnePoint ℂ) ∈ W := fun z hz => by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max R 0 / ‖z‖) hd1
      refine hdper n z (of_not_not fun h => ?_)
      have h2 := hR _ h
      rw [norm_mul, zpow_natCast, norm_pow] at h2
      rw [div_lt_iff₀ (norm_pos_iff.2 hz)] at hn
      linarith [le_max_left R 0]
    have key : ∀ x, x ∉ W → x = ((0 : ℂ) : OnePoint ℂ) := fun x hx => by
      obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 fun h : x = ∞ => hx (h ▸ hinf)
      exact congrArg _ (of_not_not fun h => hx (hall z h))
    exact hpq ((key p hp).trans (key q hq).symm)

/-- **Permuted Jordan discs have one period.**  If a loxodromic isometry permutes the translates
of two Jordan discs and nonzero powers of it preserve both, the same powers do. -/
theorem IsLoxodromic.zpow_image_eq_iff {r : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hr : IsLoxodromic r)
    {U V : Set (OnePoint ℂ)} (hU : IsJordanDisc U) (hVo : IsOpen V) (hVc : IsConnected V)
    (hV2 : ∃ p q, p ≠ q ∧ p ∉ V ∧ q ∉ V)
    (hUU : ∀ i : ℤ, sphereMap (r ^ i) '' U = U ∨ Disjoint (sphereMap (r ^ i) '' U) U)
    (hVV : ∀ i : ℤ, sphereMap (r ^ i) '' V = V ∨ Disjoint (sphereMap (r ^ i) '' V) V)
    (hVU : ∀ i : ℤ, sphereMap (r ^ i) '' V = U ∨ Disjoint (sphereMap (r ^ i) '' V) U)
    (hkU : ∃ k : ℤ, k ≠ 0 ∧ r ^ k ∈ setStabiliser U)
    (hkV : ∃ k : ℤ, k ≠ 0 ∧ r ^ k ∈ setStabiliser V) (n : ℤ) :
    r ^ n ∈ setStabiliser U ↔ r ^ n ∈ setStabiliser V := by
  let _ := sphereAction
  obtain ⟨P, u, hu, rfl⟩ := hr.exists_eq_dilationHom
  set r := dilationHom (moebius P) (Multiplicative.ofAdd u) with hrdef
  set φ := sphereHomeomorph (moebius P) with hφdef
  have hc : ‖Complex.exp u‖ ≠ 1 := by
    rw [Complex.norm_exp]
    exact (Real.one_lt_exp_iff.2 hu).ne'
  have hiter : ∀ (i : ℤ) (z : ℂ), sphereMap (r ^ i) (φ z) =
      φ ((Complex.exp u ^ i * z : ℂ) : OnePoint ℂ) := fun i z => by
    rw [hrdef, dilationHom_zpow, dilationHom_ofAdd, sphereMap_mul, sphereMap_mul]
    show sphereMap (moebius P) (sphereMap (moebius (affineMatrix _ 0))
      (sphereMap (moebius P)⁻¹ (sphereMap (moebius P) z))) = _
    rw [sphereMap_inv_apply, sphereMap_affineMatrix, Complex.exp_int_mul]
    rfl
  have hfix : ∀ A : Set (OnePoint ℂ), IsOpen A → (∃ p q, p ≠ q ∧ p ∉ A ∧ q ∉ A) →
      (∃ k : ℤ, k ≠ 0 ∧ r ^ k ∈ setStabiliser A) → φ ((0 : ℂ) : OnePoint ℂ) ∉ A ∧ φ ∞ ∉ A := by
    rintro A hA ⟨p, q, hpq, hp, hq⟩ ⟨k, hk, hkA⟩
    refine zero_infty_notMem (W := φ ⁻¹' A) (hA.preimage φ.continuous)
      (c := Complex.exp u ^ k) (zpow_ne_zero _ (Complex.exp_ne_zero _)) ?_ ?_
      ⟨φ.symm p, φ.symm q, fun h => hpq (φ.symm.injective h), by simpa using hp, by simpa using hq⟩
    · rw [norm_zpow]
      exact fun h => hk ((zpow_eq_one_iff_right₀ (norm_nonneg _) hc).1 h)
    · intro m z hz
      have hm : r ^ (k * m) ∈ setStabiliser A := by
        rw [zpow_mul]; exact zpow_mem hkA m
      have hz' : sphereMap (r ^ (k * m)) (φ z) ∈ A := by
        rw [hiter, zpow_mul]; exact hz
      obtain ⟨a, ha, hae⟩ := (mem_setStabiliser.1 hm).symm.subset hz'
      show φ z ∈ A
      rwa [← Function.LeftInverse.injective (sphereMap_inv_apply _) hae]
  have hU0 := hfix U hU.isOpen hU.exists_ne_notMem hkU
  have hV0 := hfix V hVo hV2 hkV
  exact zpow_smul_eq_self_iff_of_domains_sphere (r := r) φ (Complex.exp_ne_zero u) hc
    (fun z => by have h := hiter 1 z; rw [zpow_one, zpow_one] at h; exact h) hU.isOpen hVo
    hU.isConnected hVc hU0.1 hV0.1 hU0.2 hV0.2 hUU hVV hVU hkU hkV n

namespace GluingData

variable {I J : Type*} {𝒢 : GluingData I J}

/-- Translates by elements of one piece of its discs are equal or disjoint. -/
theorem IsValid.image_eq_or_disjoint (hv : 𝒢.IsValid) {i : I} {j k : J} (hj : 𝒢.piece j = i)
    (hk : 𝒢.piece k = i) {f g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hf : f ∈ 𝒢.G i)
    (hg : g ∈ 𝒢.G i) :
    sphereMap f '' 𝒢.U j = sphereMap g '' 𝒢.U k ∨
      Disjoint (sphereMap f '' 𝒢.U j) (sphereMap g '' 𝒢.U k) := by
  refine or_iff_not_imp_right.2 fun h => ?_
  obtain ⟨x, ⟨a, ha, hax⟩, b, hb, hbx⟩ := not_disjoint_iff.1 h
  subst hj
  obtain ⟨rfl, hst⟩ := hv.precise j k hk.symm (g⁻¹ * f) (mul_mem (inv_mem hg) hf)
    ⟨b, ⟨a, ha, by rw [sphereMap_mul, hax, ← hbx, sphereMap_inv_apply]⟩, hb⟩
  conv_rhs => rw [← mem_setStabiliser.1 hst.2, image_image]
  exact image_congr fun y _ => by rw [← sphereMap_mul, mul_inv_cancel_left]

/-- **Both ends of a cylinder have the same translations.**  A loxodromic element of a piece with
nonzero powers in the stabiliser of a disc and in a conjugate of that of another disc lies in the
one exactly when it lies in the other. -/
theorem IsValid.conj_mem_stab_iff (hv : 𝒢.IsValid) {j k : J} (hk : 𝒢.piece k = 𝒢.piece j)
    {g y : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ 𝒢.G (𝒢.piece j)) (hy : IsLoxodromic y)
    (hyG : y ∈ 𝒢.G (𝒢.piece j)) {p q : ℤ} (hp : p ≠ 0) (hpy : y ^ p ∈ 𝒢.stab j) (hq : q ≠ 0)
    (hqy : g⁻¹ * y ^ q * g ∈ 𝒢.stab k) :
    y ∈ 𝒢.stab j ↔ g⁻¹ * y * g ∈ 𝒢.stab k := by
  have hconj : ∀ z : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      g⁻¹ * z * g ∈ setStabiliser (𝒢.U k) ↔ z ∈ setStabiliser (sphereMap g '' 𝒢.U k) := fun z => by
    have hi : Function.Injective (sphereMap g) :=
      Function.LeftInverse.injective (sphereMap_inv_apply g)
    rw [mem_setStabiliser, mem_setStabiliser, ← hi.image_injective.eq_iff, image_image,
      image_image]
    refine Eq.congr ?_ rfl
    exact image_congr fun x _ => by
      simp only [← sphereMap_mul, mul_assoc, mul_inv_cancel_left]
  have hVo : IsOpen (sphereMap g '' 𝒢.U k) :=
    (sphereHomeomorph g).isOpenMap _ (hv.isJordanDisc k).isOpen
  have hV2 : ∃ a b, a ≠ b ∧ a ∉ sphereMap g '' 𝒢.U k ∧ b ∉ sphereMap g '' 𝒢.U k := by
    obtain ⟨a, b, hab, ha, hb⟩ := (hv.isJordanDisc k).exists_ne_notMem
    have hi : Function.Injective (sphereMap g) :=
      Function.LeftInverse.injective (sphereMap_inv_apply g)
    exact ⟨_, _, hi.ne hab, mt hi.mem_set_image.1 ha, mt hi.mem_set_image.1 hb⟩
  have hone : ∀ S : Set (OnePoint ℂ), sphereMap 1 '' S = S := fun S => by
    rw [show sphereMap 1 = id from funext sphereMap_one, image_id]
  have htr : ∀ i : ℤ, sphereMap (y ^ i) '' (sphereMap g '' 𝒢.U k) =
      sphereMap (y ^ i * g) '' 𝒢.U k := fun i => by
    rw [image_image]
    exact image_congr fun x _ => (sphereMap_mul _ _ x).symm
  have key := hy.zpow_image_eq_iff (hv.isJordanDisc j) hVo
    ((hv.isJordanDisc k).isConnected.image _ (continuous_sphereMap g).continuousOn) hV2
    (fun i => by
      simpa [hone] using hv.image_eq_or_disjoint rfl rfl (zpow_mem hyG i) (one_mem _))
    (fun i => by rw [htr]; exact hv.image_eq_or_disjoint hk hk (mul_mem (zpow_mem hyG i) hg) hg)
    (fun i => by
      rw [htr]
      simpa [hone] using hv.image_eq_or_disjoint hk rfl (mul_mem (zpow_mem hyG i) hg) (one_mem _))
    ⟨p, hp, hpy.2⟩ ⟨q, hq, (hconj _).1 hqy.2⟩ 1
  rw [zpow_one] at key
  refine ⟨fun h => ⟨?_, (hconj y).2 (key.1 h.2)⟩, fun h => ⟨hyG, key.2 ((hconj y).1 h.2)⟩⟩
  show g⁻¹ * y * g ∈ 𝒢.G (𝒢.piece k)
  rw [hk]
  exact mul_mem (mul_mem (inv_mem hg) hyG) hg

end GluingData

end Kleinian.Gluing
