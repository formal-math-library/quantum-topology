/-
Lemmas only: every cut moves through cuts to one in general position with the axes.
-/
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Families.Cut
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# General position with the axes

Adding a multiple of the height to the sign makes the two gradients orthogonal on the suture and
moves no zero there.  A rotation then keeps them orthogonal.  The suture is covered by finitely
many differentiable arcs, so the unit quaternions, or their multiples, that turn an axis to one of
the two gradients at a point of it fill a set of dimension three in the four-dimensional space of
quaternions, and the segment from one to a quaternion off this set turns the cut to a generic one.

## Main results

* `FloerLinks.Detection.exists_isGenericCut`
-/

noncomputable section

open Set Metric Function Filter
open scoped ContDiff Quaternion RealInnerProductSpace Topology

namespace FloerLinks.Detection

/-- A vector of space as an imaginary quaternion. -/
def spaceToQuaternion : EuclideanSpace ℝ (Fin 3) →L[ℝ] Quaternion ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (QuaternionAlgebra.mk 0 (v 0) (v 1) (v 2) : Quaternion ℝ)
      map_add' := fun _ _ => Quaternion.ext _ _ (add_zero _).symm rfl rfl rfl
      map_smul' := fun c _ => Quaternion.ext _ _ (mul_zero c).symm rfl rfl rfl }

/-- The imaginary part of a quaternion as a vector of space. -/
def quaternionToSpace : Quaternion ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => !₂[q.imI, q.imJ, q.imK]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }

/-- The quaternion of a vector is imaginary. -/
@[simp]
theorem re_spaceToQuaternion (v : EuclideanSpace ℝ (Fin 3)) : (spaceToQuaternion v).re = 0 :=
  rfl

/-- The first component of the quaternion of a vector. -/
@[simp]
theorem imI_spaceToQuaternion (v : EuclideanSpace ℝ (Fin 3)) : (spaceToQuaternion v).imI = v 0 :=
  rfl

/-- The second component of the quaternion of a vector. -/
@[simp]
theorem imJ_spaceToQuaternion (v : EuclideanSpace ℝ (Fin 3)) : (spaceToQuaternion v).imJ = v 1 :=
  rfl

/-- The third component of the quaternion of a vector. -/
@[simp]
theorem imK_spaceToQuaternion (v : EuclideanSpace ℝ (Fin 3)) : (spaceToQuaternion v).imK = v 2 :=
  rfl

/-- The components of the vector of a quaternion. -/
theorem quaternionToSpace_apply (q : Quaternion ℝ) :
    quaternionToSpace q = !₂[q.imI, q.imJ, q.imK] :=
  rfl

/-- An imaginary quaternion comes from its vector. -/
theorem spaceToQuaternion_quaternionToSpace {q : Quaternion ℝ} (h : q.re = 0) :
    spaceToQuaternion (quaternionToSpace q) = q := by
  ext <;> simp [quaternionToSpace_apply, h]

/-- The length is kept. -/
theorem norm_spaceToQuaternion (v : EuclideanSpace ℝ (Fin 3)) :
    ‖spaceToQuaternion v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, sq, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def', Fin.sum_univ_three]
  simp

/-- An imaginary quaternion squares to minus its squared length. -/
theorem spaceToQuaternion_mul_self (v : EuclideanSpace ℝ (Fin 3)) (hv : ‖v‖ = 1) :
    spaceToQuaternion v * spaceToQuaternion v = -1 := by
  have h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq v
    rw [hv, Fin.sum_univ_three] at this
    simpa using this.symm
  ext <;> simp <;> first | ring1 | linear_combination -h

/-- Conjugation by a quaternion keeps the real part. -/
theorem re_quaternion_conj {q : Quaternion ℝ} (hq : q ≠ 0) (a : Quaternion ℝ) :
    (q * a * q⁻¹).re = a.re := by
  have hc : ∀ x y : Quaternion ℝ, (x * y).re = (y * x).re := fun x y => by simp; ring
  rw [mul_assoc, hc, mul_assoc, inv_mul_cancel₀ hq, mul_one]

/-- The turn of space by a quaternion. -/
def quaternionTurn (q : Quaternion ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => quaternionToSpace (q * spaceToQuaternion v * q⁻¹)
      map_add' := fun v w => by simp [mul_add, add_mul]
      map_smul' := fun c v => by simp }

/-- The quaternion of a turned vector. -/
theorem spaceToQuaternion_quaternionTurn {q : Quaternion ℝ} (hq : q ≠ 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    spaceToQuaternion (quaternionTurn q v) = q * spaceToQuaternion v * q⁻¹ :=
  spaceToQuaternion_quaternionToSpace (by rw [re_quaternion_conj hq, re_spaceToQuaternion])

/-- A turn is an isometry of space. -/
theorem exists_isometry_quaternionTurn {q : Quaternion ℝ} (hq : q ≠ 0) :
    ∃ R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3), ⇑R = quaternionTurn q :=
  ⟨LinearIsometry.toLinearIsometryEquiv ⟨(quaternionTurn q).toLinearMap, fun v => by
    rw [ContinuousLinearMap.coe_coe, ← norm_spaceToQuaternion, spaceToQuaternion_quaternionTurn hq,
      norm_mul, norm_mul, norm_inv, norm_spaceToQuaternion, mul_right_comm,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hq), one_mul]⟩ rfl, rfl⟩

/-- The gradient, by its components along the axes. -/
def gradientVec (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[fderiv ℝ f x (EuclideanSpace.single 0 1), fderiv ℝ f x (EuclideanSpace.single 1 1),
    fderiv ℝ f x (EuclideanSpace.single 2 1)]

/-- The gradient represents the differential. -/
theorem inner_gradientVec (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x w : EuclideanSpace ℝ (Fin 3)) :
    ⟪gradientVec f x, w⟫ = fderiv ℝ f x w := by
  have e : w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 +
      w 2 • EuclideanSpace.single 2 1 := by
    ext i; fin_cases i <;> simp
  conv_rhs => rw [e]
  simp [gradientVec, PiLp.inner_apply, Fin.sum_univ_three]

/-- The gradient of a smooth function is smooth. -/
theorem contDiff_gradientVec {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (gradientVec f) := by
  have h : ∀ w, ContDiff ℝ ∞ fun x => fderiv ℝ f x w := fun w =>
    (hf.fderiv_right le_rfl).clm_apply contDiff_const
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [gradientVec] <;> exact h _

variable {f s : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}

/-- Near a transversal common zero the common zeros lie on a differentiable arc. -/
theorem exists_zero_arc (hf : ContDiff ℝ ∞ f) (hs : ContDiff ℝ ∞ s) (hfx : f x = 0)
    (hsx : s x = 0) (htr : Surjective (fderiv ℝ (fun y => (f y, s y)) x))
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : U ∈ 𝓝 x) :
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (c r : ℝ), ContDiffOn ℝ 1 γ (ball c r) ∧
      MapsTo γ (ball c r) U ∧ ∀ᶠ y in 𝓝 x, f y = 0 → s y = 0 → y ∈ γ '' ball c r := by
  set A := fderiv ℝ (fun y => (f y, s y)) x
  have hker : Module.finrank ℝ (LinearMap.ker A.toLinearMap) = 1 := by
    have h := A.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 htr, finrank_top, finrank_euclideanSpace_fin,
      Module.finrank_prod, Module.finrank_self] at h
    omega
  obtain ⟨k, hk, hspan⟩ := finrank_eq_one_iff'.1 hker
  have hk' : (k : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h => hk (Subtype.ext h)
  let ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ (k : EuclideanSpace ℝ (Fin 3))
  let F : EuclideanSpace ℝ (Fin 3) → (ℝ × ℝ) × ℝ := fun y => ((f y, s y), ℓ y)
  have hinj : Injective (A.prod ℓ) := by
    refine (injective_iff_map_eq_zero (A.prod ℓ)).2 fun w hw => ?_
    simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hw
    obtain ⟨c, hc⟩ := hspan ⟨w, LinearMap.mem_ker.2 hw.1⟩
    have hw' : c • (k : EuclideanSpace ℝ (Fin 3)) = w := congrArg Subtype.val hc
    have h0 := hw.2
    rw [← hw'] at h0 ⊢
    simp [ℓ] at h0
    rcases h0 with h0 | h0
    · simp [h0]
    · exact absurd h0 hk
  let B := (LinearMap.linearEquivOfInjective (A.prod ℓ).toLinearMap hinj
    (by simp [Module.finrank_prod])).toContinuousLinearEquiv
  have hB : (B : EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℝ × ℝ) × ℝ) = A.prod ℓ :=
    ContinuousLinearMap.ext fun w => rfl
  have hFc : ContDiffAt ℝ 1 F x :=
    (((hf.prodMk hs).prodMk ℓ.contDiff).of_le (by simp)).contDiffAt
  have hpair : DifferentiableAt ℝ (fun y => (f y, s y)) x :=
    (hf.prodMk hs).differentiable (by simp) x
  have hFd : HasFDerivAt F (B : EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℝ × ℝ) × ℝ) x := by
    rw [hB]
    exact hpair.hasFDerivAt.prodMk ℓ.hasFDerivAt
  set E := hFc.toOpenPartialHomeomorph F hFd (by simp)
  set L := hFc.localInverse hFd (by simp)
  have hL : ContDiffAt ℝ 1 L (F x) := hFc.to_localInverse hFd (by simp)
  have hLx : L (F x) = x := hFc.localInverse_apply_image hFd (by simp)
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => L ((0, 0), t)
  have hnhds : ∀ᶠ t in 𝓝 (ℓ x), ContDiffAt ℝ 1 γ t ∧ γ t ∈ U := by
    have hxF : F x = ((0, 0), ℓ x) := by simp [F, hfx, hsx]
    have hline : Tendsto (fun t : ℝ => ((((0 : ℝ), (0 : ℝ)), t) : (ℝ × ℝ) × ℝ)) (𝓝 (ℓ x))
        (𝓝 (F x)) := hxF ▸ (continuous_const.prodMk continuous_id).tendsto _
    refine (hline.eventually ((hL.eventually (by simp)).and
      (hL.continuousAt.preimage_mem_nhds (hLx.symm ▸ hU)))).mono fun t ht => ⟨?_, ht.2⟩
    exact ht.1.comp t (contDiff_const.prodMk contDiff_id).contDiffAt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnhds
  refine ⟨γ, ℓ x, r, fun t ht => (hball t ht).1.contDiffWithinAt, fun t ht => (hball t ht).2, ?_⟩
  filter_upwards [E.open_source.mem_nhds (hFc.mem_toOpenPartialHomeomorph_source hFd (by simp)),
    ℓ.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (ℓ x) hr)] with y hy hyr hfy hsy
  refine ⟨ℓ y, hyr, ?_⟩
  have e : F y = ((0, 0), ℓ y) := by simp [F, hfy, hsy]
  show L ((0, 0), ℓ y) = y
  rw [← e]
  exact E.left_inv hy

/-- The quaternions that turn an axis to a unit field on a suture fill at most three dimensions. -/
theorem dimH_setOf_turn_le (hf : ContDiff ℝ ∞ f) (hs : ContDiff ℝ ∞ s)
    {Γ : Set (EuclideanSpace ℝ (Fin 3))} (hΓ : IsCompact Γ)
    (hzero : ∀ x ∈ Γ, f x = 0 ∧ s x = 0)
    (htr : ∀ x ∈ Γ, Surjective (fderiv ℝ (fun y => (f y, s y)) x)) (p : Fin 3)
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ∀ x ∈ Γ, ContDiffAt ℝ 1 u x) (hunit : ∀ x ∈ Γ, ‖u x‖ = 1) :
    dimH {q : Quaternion ℝ | q ≠ 0 ∧ ∃ x ∈ Γ,
      q * spaceToQuaternion (EuclideanSpace.single p 1) = spaceToQuaternion (u x) * q} ≤ 3 := by
  set e := spaceToQuaternion (EuclideanSpace.single p (1 : ℝ)) with he
  have hee : e * e = -1 := spaceToQuaternion_mul_self _ (by simp)
  let β : Fin 4 → Quaternion ℝ :=
    Fin.cons 1 fun i => spaceToQuaternion (EuclideanSpace.single i 1)
  have harc : ∀ x ∈ Γ, ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (c r : ℝ),
      ContDiffOn ℝ 1 (fun t => u (γ t)) (ball c r) ∧
        ∀ᶠ y in 𝓝 x, y ∈ Γ → y ∈ γ '' ball c r := by
    intro x hx
    obtain ⟨γ, c, r, hγ, hmaps, hev⟩ := exists_zero_arc hf hs (hzero x hx).1 (hzero x hx).2
      (htr x hx) ((hu x hx).eventually (by simp))
    exact ⟨γ, c, r, fun t ht => ContDiffAt.comp_contDiffWithinAt t (hmaps ht : ContDiffAt ℝ 1 u _)
      (hγ t ht),
      hev.mono fun y hy hyΓ => hy (hzero y hyΓ).1 (hzero y hyΓ).2⟩
  choose! γ c r hc hev using harc
  obtain ⟨T, hT, hcover⟩ := hΓ.elim_nhds_subcover
    (fun x => {y | y ∈ Γ → y ∈ γ x '' ball (c x) (r x)}) hev
  let Φ : EuclideanSpace ℝ (Fin 3) → Fin 4 → ℝ × ℝ × ℝ → Quaternion ℝ := fun x i z =>
    (spaceToQuaternion (u (γ x z.1)) * β i + β i * e) * (z.2.1 • 1 + z.2.2 • e)
  have hsub : {q : Quaternion ℝ | q ≠ 0 ∧ ∃ x ∈ Γ, q * e = spaceToQuaternion (u x) * q} ⊆
      ⋃ x ∈ T, ⋃ i, Φ x i '' (ball (c x) (r x) ×ˢ univ) := by
    rintro q ⟨hq, y, hy, hqy⟩
    obtain ⟨x, hxT, hyx⟩ := mem_iUnion₂.1 (hcover hy)
    obtain ⟨t, ht, rfl⟩ := hyx hy
    set w := spaceToQuaternion (u (γ x t))
    have hww : w * w = -1 := spaceToQuaternion_mul_self _ (hunit _ hy)
    obtain ⟨i, hi⟩ : ∃ i, w * β i + β i * e ≠ 0 := by
      by_contra! h0
      refine hq ?_
      have hlin : ∀ z : Quaternion ℝ, w * z + z * e = 0 := fun z => by
        have hz : z = z.re • β 0 + z.imI • β (0 : Fin 3).succ + z.imJ • β (1 : Fin 3).succ +
            z.imK • β (2 : Fin 3).succ := by
          simp only [β, Fin.cons_zero, Fin.cons_succ]
          ext <;> simp
        rw [hz]
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
        linear_combination (norm := module) z.re • h0 0 + z.imI • h0 (0 : Fin 3).succ +
          z.imJ • h0 (1 : Fin 3).succ + z.imK • h0 (2 : Fin 3).succ
      have h1 := hlin (q * e)
      rw [← mul_assoc, ← hqy, mul_assoc, hee, mul_neg, mul_one, ← two_smul ℝ, smul_neg, neg_eq_zero,
        smul_eq_zero] at h1
      simpa using h1
    set q₀ := w * β i + β i * e
    have hq₀ : q₀ * e = w * q₀ := by
      simp only [q₀, add_mul, mul_add, ← mul_assoc, hww]
      rw [mul_assoc (β i) e e, hee]
      simp [add_comm]
    set a := q₀⁻¹ * q with ha
    have hcomm : a * e = e * a := by
      have h' : q₀⁻¹ * w = e * q₀⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul₀ hi, ← mul_assoc, hq₀, mul_assoc, mul_inv_cancel₀ hi, mul_one]
      rw [ha, mul_assoc, hqy, ← mul_assoc, h', mul_assoc]
    have hspanned : ∃ m n : ℝ, a = m • 1 + n • e := by
      refine ⟨a.re, quaternionToSpace a p, ?_⟩
      simp only [he, Quaternion.ext_iff] at hcomm
      obtain ⟨-, h₁, h₂, h₃⟩ := hcomm
      fin_cases p <;> simp at h₁ h₂ h₃ <;>
        ext <;> simp [he, quaternionToSpace_apply] <;> linarith
    obtain ⟨m, n, hmn⟩ := hspanned
    refine mem_iUnion₂.2 ⟨x, hxT, mem_iUnion.2 ⟨i, (t, m, n), ⟨ht, mem_univ _⟩, ?_⟩⟩
    show q₀ * (m • 1 + n • e) = q
    rw [← hmn, ha, ← mul_assoc, mul_inv_cancel₀ hi, one_mul]
  refine ((dimH_mono hsub).trans_eq (dimH_bUnion T.countable_toSet _)).trans ?_
  refine iSup₂_le fun x hx => ?_
  rw [dimH_iUnion]
  refine iSup_le fun i => ?_
  have hΦ : ContDiffOn ℝ 1 (Φ x i) (ball (c x) (r x) ×ˢ univ) := by
    have h₁ : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × ℝ => spaceToQuaternion (u (γ x z.1)))
        (ball (c x) (r x) ×ˢ univ) :=
      spaceToQuaternion.contDiff.comp_contDiffOn
        ((hc x (hT x hx)).comp contDiff_fst.contDiffOn fun z hz => hz.1)
    exact ((h₁.mul contDiffOn_const).add contDiffOn_const).mul
      (((contDiff_fst.comp contDiff_snd).smul contDiff_const).add
        ((contDiff_snd.comp contDiff_snd).smul contDiff_const)).contDiffOn
  calc dimH (Φ x i '' (ball (c x) (r x) ×ˢ univ))
      ≤ dimH (ball (c x) (r x) ×ˢ (univ : Set (ℝ × ℝ))) :=
        hΦ.dimH_image_le ((convex_ball _ _).prod convex_univ) Subset.rfl
    _ ≤ dimH (univ : Set (ℝ × ℝ × ℝ)) := dimH_mono (subset_univ _)
    _ = 3 := by rw [Real.dimH_univ_eq_finrank]; simp [Module.finrank_prod]

/-- An isometry turns the axes off the direction of a vector that it turns to none of them. -/
theorem exists_inner_ne_zero
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {g : EuclideanSpace ℝ (Fin 3)} (hg : g ≠ 0) {p : Fin 3}
    (h : ∀ σ : ℝ, σ ^ 2 = 1 → R (EuclideanSpace.single p 1) ≠ σ • (‖g‖⁻¹ • g)) :
    ∃ q, q ≠ p ∧ ⟪g, R (EuclideanSpace.single q 1)⟫ ≠ 0 := by
  by_contra! h0
  set w := R.symm g
  have hw : w = w p • EuclideanSpace.single p 1 := by
    ext q
    rcases eq_or_ne q p with rfl | hq
    · simp
    · have := h0 q hq
      rw [← R.apply_symm_apply g, R.inner_map_map] at this
      simpa [w, hq, EuclideanSpace.inner_single_right] using this
  have hg' : g = w p • R (EuclideanSpace.single p 1) := by
    rw [← map_smul, ← hw, R.apply_symm_apply]
  have hn : ‖g‖ = |w p| := by simp [hg', norm_smul]
  have hne : w p ≠ 0 := fun h' => hg (by rw [hg', h', zero_smul])
  refine h (|w p| / w p) (by rw [div_pow, sq_abs, div_self (pow_ne_zero 2 hne)]) ?_
  rw [hn, smul_smul, hg', smul_smul]
  have hab : |w p| ≠ 0 := abs_ne_zero.2 hne
  rw [show |w p| / w p * |w p|⁻¹ * w p = 1 by field_simp, one_smul]

/-- The sign made orthogonal to the height on the suture. -/
def orthogonalSign (f s : EuclideanSpace ℝ (Fin 3) → ℝ) (k : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  s y + k * (-(⟪gradientVec f y, gradientVec s y⟫ / (‖gradientVec f y‖ ^ 2 + f y ^ 2))) * f y

/-- **Every cut moves through cuts to a generic one.** -/
theorem exists_isGenericCut (hf : ContDiff ℝ ∞ f) (hs : ContDiff ℝ ∞ s)
    (hc : IsCompact {x | f x ≤ 0}) (hreg : ∀ x, f x = 0 → fderiv ℝ f x ≠ 0)
    (htr : ∀ x, f x = 0 → s x = 0 → Surjective (fderiv ℝ (fun y => (f y, s y)) x)) :
    ∃ H S, IsCutFamily H S ∧ H 0 = f ∧ S 0 = s ∧ IsGenericCut (H 1) (S 1) := by
  have hgrad : ∀ x, f x = 0 → gradientVec f x ≠ 0 := fun x hx h =>
    hreg x hx (ContinuousLinearMap.ext fun w => by rw [← inner_gradientVec, h]; simp)
  have hden : ∀ y, ‖gradientVec f y‖ ^ 2 + f y ^ 2 ≠ 0 := fun y h => by
    have h₁ : f y = 0 := by nlinarith [sq_nonneg ‖gradientVec f y‖, sq_nonneg (f y)]
    exact hgrad y h₁ (norm_eq_zero.1 (by nlinarith [norm_nonneg (gradientVec f y)]))
  let c : EuclideanSpace ℝ (Fin 3) → ℝ := fun y =>
    -(⟪gradientVec f y, gradientVec s y⟫ / (‖gradientVec f y‖ ^ 2 + f y ^ 2))
  have hcs : ContDiff ℝ ∞ c :=
    ((contDiff_gradientVec hf).inner ℝ (contDiff_gradientVec hs)).div
      (((contDiff_gradientVec hf).norm_sq ℝ).add (hf.pow 2)) hden |>.neg
  have hσ : ∀ k, ContDiff ℝ ∞ (orthogonalSign f s k) := fun k =>
    hs.add ((contDiff_const.mul hcs).mul hf)
  have hσd : ∀ k y, f y = 0 → ∀ w, fderiv ℝ (orthogonalSign f s k) y w =
      fderiv ℝ s y w + k * c y * fderiv ℝ f y w := fun k y hy w => by
    have h₁ := ((hs.differentiable (by simp) y).hasFDerivAt.add
      ((((hcs.differentiable (by simp) y).hasFDerivAt.const_mul k)).mul
        (hf.differentiable (by simp) y).hasFDerivAt))
    change fderiv ℝ (s + (fun y => k * c y) * f) y w = _
    rw [h₁.fderiv]
    simp [hy, mul_assoc]
  -- the suture and the two directions on it
  set Γ := {x | f x = 0 ∧ s x = 0}
  have hΓ : IsCompact Γ := hc.of_isClosed_subset
    ((isClosed_eq hf.continuous continuous_const).inter
      (isClosed_eq hs.continuous continuous_const))
    fun x hx => hx.1.le
  set σ := orthogonalSign f s 1
  have horth : ∀ x, f x = 0 → ⟪gradientVec f x, gradientVec σ x⟫ = 0 := fun x hx => by
    rw [real_inner_comm, inner_gradientVec, hσd 1 x hx, ← inner_gradientVec s,
      ← inner_gradientVec f, real_inner_self_eq_norm_sq, real_inner_comm (gradientVec f x)]
    simp only [c, hx, one_mul]
    have : ‖gradientVec f x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hgrad x hx))
    field_simp
    ring
  have hpair : ∀ k x, f x = 0 → s x = 0 → ∀ a b : ℝ, ∃ w, fderiv ℝ f x w = a ∧
      fderiv ℝ (orthogonalSign f s k) x w = b := fun k x hx hsx a b => by
    obtain ⟨w, hw⟩ := htr x hx hsx (a, b - k * c x * a)
    have h := ((hf.differentiable (by simp) x).hasFDerivAt.prodMk
      (hs.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [h, ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hw
    exact ⟨w, hw.1, by rw [hσd k x hx, hw.1, hw.2]; ring⟩
  have hgradσ : ∀ x ∈ Γ, gradientVec σ x ≠ 0 := fun x hx h => by
    obtain ⟨w, -, hw⟩ := hpair 1 x hx.1 hx.2 0 1
    rw [← inner_gradientVec, h] at hw
    simp at hw
  -- a quaternion that turns no axis to either
  let bad : (EuclideanSpace ℝ (Fin 3) → ℝ) → Fin 3 → Bool → Set (Quaternion ℝ) := fun φ p b =>
    {q | q ≠ 0 ∧ ∃ x ∈ Γ, q * spaceToQuaternion (EuclideanSpace.single p 1) =
      spaceToQuaternion ((if b then 1 else -1 : ℝ) • (‖gradientVec φ x‖⁻¹ • gradientVec φ x)) * q}
  have hbad : ∀ φ, ContDiff ℝ ∞ φ → (∀ x ∈ Γ, gradientVec φ x ≠ 0) → ∀ p b,
      dimH (bad φ p b) ≤ 3 := fun φ hφ hne p b =>
    dimH_setOf_turn_le hf hs hΓ (fun x hx => hx) (fun x hx => htr x hx.1 hx.2) p
      (fun x hx => ((((contDiff_gradientVec hφ).contDiffAt.norm ℝ (hne x hx)).inv
        (norm_ne_zero_iff.2 (hne x hx))).smul (contDiff_gradientVec hφ).contDiffAt |>.const_smul
          (if b then 1 else -1 : ℝ)).of_le (by simp))
      fun x hx => by
        have := norm_ne_zero_iff.2 (hne x hx)
        cases b <;> simp [norm_smul, this]
  have hdense : Dense (⋃ (p : Fin 3) (b : Bool), bad f p b ∪ bad σ p b)ᶜ := by
    refine dense_compl_of_dimH_lt_finrank (lt_of_le_of_lt ?_
      (show (3 : ENNReal) < Module.finrank ℝ (Quaternion ℝ) by
        rw [Quaternion.finrank_eq_four]; norm_num))
    simp only [dimH_iUnion, dimH_union]
    exact iSup_le fun p => iSup_le fun b =>
      max_le (hbad f hf (fun x hx => hgrad x hx.1) p b) (hbad σ (hσ 1) hgradσ p b)
  obtain ⟨q, hq, hq1⟩ := hdense.exists_dist_lt (1 : Quaternion ℝ) (one_half_pos (α := ℝ))
  let τ : ℝ → Quaternion ℝ := fun t => 1 + Real.smoothTransition t • (q - 1)
  have hτ : ∀ t, τ t ≠ 0 := fun t h => by
    have h₁ : ‖Real.smoothTransition t • (q - 1)‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg t)]
      calc Real.smoothTransition t * ‖q - 1‖ ≤ 1 * ‖q - 1‖ :=
            mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one t) (norm_nonneg _)
        _ < 1 := by rw [one_mul, ← dist_eq_norm, dist_comm]; linarith
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at h₁
    exact lt_irrefl _ h₁
  have hτ0 : τ 0 = 1 := by simp [τ, Real.smoothTransition.zero]
  have hτ1 : τ 1 = q := by simp [τ, Real.smoothTransition.one]
  choose R hR using fun t => exists_isometry_quaternionTurn (hτ t)
  have hR0 : ∀ y, R 0 y = y := fun y => by
    rw [hR, hτ0]
    show quaternionToSpace (1 * spaceToQuaternion y * 1⁻¹) = y
    ext i; fin_cases i <;> simp [quaternionToSpace_apply]
  have hRs : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => R p.1 p.2 := by
    have e : (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => R p.1 p.2) = fun p =>
        quaternionToSpace (τ p.1 * spaceToQuaternion p.2 * (τ p.1)⁻¹) :=
      funext fun p => by rw [hR]; rfl
    have hτs : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => τ p.1 :=
      contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const)
    have hτinv : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (τ p.1)⁻¹ :=
      contDiff_iff_contDiffAt.2 fun p => by
        have h := ContDiffAt.comp p (contDiffAt_ringInverse ℝ (Units.mk0 (τ p.1) (hτ _)))
          hτs.contDiffAt
        rw [Ring.inverse_eq_inv'] at h
        exact h
    rw [e]
    exact quaternionToSpace.contDiff.comp
      ((hτs.mul (spaceToQuaternion.contDiff.comp contDiff_snd)).mul hτinv)
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall 0
  have hout : ∀ t, ∀ y ∉ closedBall (0 : EuclideanSpace ℝ (Fin 3)) r, 0 < f (R t y) :=
    fun t y hy => lt_of_not_ge fun h => hy (by
      simpa [mem_closedBall, (R t).norm_map] using hr h)
  let L : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun t =>
    (R t).toContinuousLinearEquiv
  have hLd : ∀ {φ : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ ∞ φ → ∀ t y,
      HasFDerivAt (fun y => φ (R t y)) ((fderiv ℝ φ (R t y)).comp (L t)) y := fun hφ t y =>
    ((hφ.differentiable (by simp) _).hasFDerivAt).comp y (L t).hasFDerivAt
  refine ⟨fun t y => f (R t y), fun t y => orthogonalSign f s (Real.smoothTransition t) (R t y),
    ⟨hf.comp hRs, ?_, ⟨_, isCompact_closedBall _ _, fun t _ => hout t⟩, ?_, ?_⟩,
    funext fun y => by simp [hR0], funext fun y => by simp [hR0, orthogonalSign], ?_⟩
  · exact (hs.comp hRs).add ((((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (hcs.comp hRs))).mul (hf.comp hRs))
  · intro t _ y hy h
    refine hreg _ hy (ContinuousLinearMap.ext fun w => ?_)
    rw [(hLd hf t y).fderiv] at h
    have := congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => T ((R t).symm w)) h
    simpa [L] using this
  · intro t _ y hy hy' z
    have hy'' : s (R t y) = 0 := by
      simp only [orthogonalSign] at hy'
      simpa [hy] using hy'
    obtain ⟨w, hw₁, hw₂⟩ := hpair (Real.smoothTransition t) _ hy hy'' z.1 z.2
    refine ⟨(R t).symm w, ?_⟩
    rw [((hLd hf t y).prodMk (hLd (hσ _) t y)).fderiv]
    simp [L, hw₁, hw₂]
  have hS1 : Real.smoothTransition 1 = 1 := Real.smoothTransition.one
  have hzero : ∀ y, f (R 1 y) = 0 → orthogonalSign f s 1 (R 1 y) = 0 → R 1 y ∈ Γ := fun y h h' =>
    ⟨h, by simpa [orthogonalSign, h] using h'⟩
  have hd : ∀ {φ : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ ∞ φ → ∀ y i,
      fderiv ℝ (fun y => φ (R 1 y)) y (EuclideanSpace.single i 1) =
        ⟪gradientVec φ (R 1 y), R 1 (EuclideanSpace.single i 1)⟫ := fun hφ y i => by
    rw [(hLd hφ 1 y).fderiv, inner_gradientVec]
    simp [L]
  have haxes : ∀ φ, (φ = f ∨ φ = σ) → ∀ y, R 1 y ∈ Γ → gradientVec φ (R 1 y) ≠ 0 → ∀ p,
      ∃ i, i ≠ p ∧ ⟪gradientVec φ (R 1 y), R 1 (EuclideanSpace.single i 1)⟫ ≠ 0 := by
    intro φ hφ y hy hne p
    refine exists_inner_ne_zero (R 1) hne fun ε hε e => hq ?_
    have hbadmem : q ∈ bad φ p (decide (0 < ε)) := by
      refine ⟨hτ1 ▸ hτ 1, R 1 y, hy, ?_⟩
      have hεval : (if decide (0 < ε) then 1 else -1 : ℝ) = ε := by
        rcases sq_eq_one_iff.1 hε with rfl | rfl <;> norm_num
      rw [hεval, ← e, hR, spaceToQuaternion_quaternionTurn (hτ 1), hτ1,
        inv_mul_cancel_right₀ (hτ1 ▸ hτ 1)]
    refine mem_iUnion₂.2 ⟨p, decide (0 < ε), ?_⟩
    rcases hφ with rfl | rfl
    exacts [.inl hbadmem, .inr hbadmem]
  simp only [hS1]
  refine ⟨hf.comp ((R 1).toContinuousLinearEquiv.contDiff), (hσ 1).comp
      ((R 1).toContinuousLinearEquiv.contDiff), ⟨_, isCompact_closedBall _ _, hout 1⟩,
    fun y hy h => ?_, fun y hy hy' p => ?_, fun y hy hy' p => ?_, fun y hy hy' => ?_⟩
  · refine hreg _ hy (ContinuousLinearMap.ext fun w => ?_)
    rw [(hLd hf 1 y).fderiv] at h
    have := congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => T ((R 1).symm w)) h
    simpa [L] using this
  · simp only [hd hf]
    exact haxes f (.inl rfl) y (hzero y hy hy') (hgrad _ hy) p
  · simp only [hd (hσ 1)]
    exact haxes σ (.inr rfl) y (hzero y hy hy') (hgradσ _ (hzero y hy hy')) p
  · simp only [hd hf, hd (hσ 1)]
    have key : ∀ g h : EuclideanSpace ℝ (Fin 3),
        ∑ i, ⟪g, R 1 (EuclideanSpace.single i 1)⟫ * ⟪h, R 1 (EuclideanSpace.single i 1)⟫ =
          ⟪g, h⟫ := fun g h => by
      rw [← OrthonormalBasis.sum_inner_mul_inner ((EuclideanSpace.basisFun (Fin 3) ℝ).map (R 1))]
      exact Finset.sum_congr rfl fun i _ => by
        rw [real_inner_comm h]
        simp
    rw [key]
    exact horth _ hy

end FloerLinks.Detection

end
