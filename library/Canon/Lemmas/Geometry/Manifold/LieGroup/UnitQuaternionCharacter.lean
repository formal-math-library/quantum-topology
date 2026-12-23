/-
The loop group of the unit quaternions is perfect, and its characters at level zero.
-/
import Canon.Lemmas.Geometry.Manifold.LieGroup.UnitQuaternionLoop
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Characters of the loop group of the unit quaternions

The group of smooth loops of unit quaternions is its own commutator subgroup. So the product of this
group with the circle has only one unitary action on a line in which the circle acts by scalars.

## Main definitions

* `UnitQuaternionLoop.phaseAction`: the action of the product on the complex line by its phase.

## Main results

* `UnitQuaternionLoop.commutator_qLoop`: the loop group is perfect.
* `UnitQuaternionLoop.eq_phaseAction`: the action by the phase is the only one.
-/

open Metric
open scoped Quaternion Manifold ContDiff commutatorElement

noncomputable section

attribute [local instance] Manifold.finrank_real_quaternion_fact
  Manifold.lieGroup_unitSphere_quaternion finrank_real_complex_fact'
  UnitQuaternionLoop.lieGroup_smooth UnitQuaternionLoop.isTopologicalGroup_unitQuat

namespace UnitQuaternionLoop

/-- A loop with values away from `-1` has a smooth square root with positive real part, on the
line of `1 + γ`. -/
theorem exists_sqrt (γ : QLoop) (hγ : ∀ z, ((γ z : ℍ)) ≠ -1) :
    ∃ β : QLoop, β * β = γ ∧ ∀ z, 0 < (β z : ℍ).re ∧
      ∃ c : ℝ, (β z : ℍ) = c • (1 + (γ z : ℍ)) := by
  have h0 : ∀ z, (1 : ℍ) + (γ z : ℍ) ≠ 0 := fun z h => hγ z (eq_neg_of_add_eq_zero_right h)
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, ℍ) ∞ fun z => (γ z : ℍ) :=
    (contMDiff_coe_sphere : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ) ∞ _).comp γ.contMDiff
  have hn : ContMDiff (𝓡 1) 𝓘(ℝ, ℍ) ∞
      fun z => ‖(1 : ℍ) + (γ z : ℍ)‖⁻¹ • ((1 : ℍ) + (γ z : ℍ)) := fun z => by
    have h1 : ContDiffAt ℝ ∞ (fun x : ℍ => ‖x‖⁻¹ • x) ((1 : ℍ) + (γ z : ℍ)) :=
      ((contDiffAt_norm ℝ (h0 z)).inv (norm_ne_zero_iff.2 (h0 z))).smul contDiffAt_id
    have h2 : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℍ) ∞ (fun w => (1 : ℍ) + (γ w : ℍ)) z :=
      (contMDiff_const.add hs) z
    exact h1.contMDiffAt.comp z h2
  have hmem : ∀ z, ‖(1 : ℍ) + (γ z : ℍ)‖⁻¹ • ((1 : ℍ) + (γ z : ℍ)) ∈ sphere (0 : ℍ) 1 := fun z => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 z))]
  refine ⟨⟨fun z => ⟨_, hmem z⟩, hn.codRestrict_sphere hmem⟩, ContMDiffMap.ext fun z =>
    Subtype.ext ?_, fun z => ?_⟩
  all_goals
    obtain ⟨q, hq⟩ : ∃ q, q = (γ z : ℍ) := ⟨_, rfl⟩
    have hq1 : q.re * q.re + q.imI * q.imI + q.imJ * q.imJ + q.imK * q.imK = 1 := by
      have := mem_sphere_zero_iff_norm.1 (γ z).2
      rw [← hq] at this
      have h2 : Quaternion.normSq q = 1 := by
        rw [Quaternion.normSq_eq_norm_mul_self, this, one_mul]
      rw [Quaternion.normSq_def'] at h2
      linarith
    have hre : -1 < q.re := by
      by_contra! h
      have h1 : q.re = -1 := by nlinarith
      refine hγ z ?_
      rw [← hq]
      ext <;> simp <;> nlinarith
    have hN : ‖(1 : ℍ) + q‖ * ‖(1 : ℍ) + q‖ = 2 * (1 + q.re) := by
      rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      simp
      linarith
    have hN0 : 0 < ‖(1 : ℍ) + q‖ := norm_pos_iff.2 (hq ▸ h0 z)
  · show (‖(1 : ℍ) + (γ z : ℍ)‖⁻¹ • ((1 : ℍ) + (γ z : ℍ))) *
      (‖(1 : ℍ) + (γ z : ℍ)‖⁻¹ • ((1 : ℍ) + (γ z : ℍ))) = (γ z : ℍ)
    rw [← hq, smul_mul_smul_comm, ← mul_inv, hN]
    have : (1 : ℝ) + q.re ≠ 0 := by linarith
    ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
      <;> field_simp <;> first | linear_combination -hq1 | ring
  · refine ⟨?_, _, rfl⟩
    show 0 < (‖(1 : ℍ) + (γ z : ℍ)‖⁻¹ • ((1 : ℍ) + (γ z : ℍ))).re
    rw [← hq]
    simp only [Quaternion.re_smul, Quaternion.re_add, Quaternion.re_one, smul_eq_mul]
    exact mul_pos (inv_pos.2 hN0) (by linarith)

/-- The loop group of `SU(2)` is perfect. -/
theorem commutator_qLoop : commutator QLoop = ⊤ := by
  obtain ⟨i, i0, i1, i2, i3⟩ : ∃ p : ℍ, p.re = 0 ∧ p.imI = 1 ∧ p.imJ = 0 ∧ p.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨k, k0, k1, k2, k3⟩ : ∃ p : ℍ, p.re = 0 ∧ p.imI = 0 ∧ p.imJ = 1 ∧ p.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  have hi : i ∈ sphere (0 : ℍ) 1 := by
    have : ‖i‖ * ‖i‖ = 1 := by
      rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', i0, i1, i2, i3]; norm_num
    rw [mem_sphere_zero_iff_norm]; nlinarith [norm_nonneg i]
  have hk : k ∈ sphere (0 : ℍ) 1 := by
    have : ‖k‖ * ‖k‖ = 1 := by
      rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', k0, k1, k2, k3]; norm_num
    rw [mem_sphere_zero_iff_norm]; nlinarith [norm_nonneg k]
  -- a loop `p` which `u` conjugates to its inverse has square a commutator
  have hcomm : ∀ (u : ℍ) (hu : u ∈ sphere (0 : ℍ) 1) (p : QLoop),
      (∀ z, u * star (p z : ℍ) = (p z : ℍ) * u) → p * p ∈ commutator QLoop := by
    intro u hu p hp
    let cu : QLoop := ⟨fun _ => ⟨u, hu⟩, contMDiff_const⟩
    have e : ⁅cu, p⁻¹⁆ = p * p := by
      rw [commutatorElement_def, inv_inv, mul_inv_eq_iff_eq_mul.2]
      refine ContMDiffMap.ext fun z => Subtype.ext ?_
      have hinv : ((p z)⁻¹ : UnitQuat) = (⟨star (p z : ℍ), by simp⟩ : UnitQuat) :=
        inv_eq_of_mul_eq_one_right (Subtype.ext (by
          show (p z : ℍ) * star (p z : ℍ) = 1
          rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
            mem_sphere_zero_iff_norm.1 (p z).2, one_mul]; rfl))
      show u * ((p z)⁻¹ : UnitQuat).1 = (p z : ℍ) * u
      rw [hinv]
      exact hp z
    exact e ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  -- loops with positive real part
  have hpos : ∀ q : QLoop, (∀ z, 0 < (q z : ℍ).re) → q ∈ commutator QLoop := by
    intro q hq
    let P : Circle → ℍ := fun z => ⟨(q z : ℍ).re, (q z : ℍ).imI, 0, 0⟩
    have hP : ∀ z, P z ≠ 0 := fun z h => (hq z).ne' (congrArg QuaternionAlgebra.re h)
    let L : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
      { toFun := fun x => ⟨x.re, x.imI, 0, 0⟩
        map_add' := fun x y =>
          QuaternionAlgebra.ext rfl rfl (add_zero (0 : ℝ)).symm (add_zero (0 : ℝ)).symm
        map_smul' := fun c x =>
          QuaternionAlgebra.ext rfl rfl (mul_zero c).symm (mul_zero c).symm }
    have hPs : ContMDiff (𝓡 1) 𝓘(ℝ, ℍ) ∞ P :=
      L.contMDiff.comp ((contMDiff_coe_sphere : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ) ∞ _).comp q.contMDiff)
    have hmem : ∀ z, ‖P z‖⁻¹ • P z ∈ sphere (0 : ℍ) 1 := fun z => by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hP z))]
    have hwS : ContMDiff (𝓡 1) 𝓘(ℝ, ℍ) ∞ fun z => ‖P z‖⁻¹ • P z := fun z =>
      (((contDiffAt_norm ℝ (hP z)).inv (norm_ne_zero_iff.2 (hP z))).smul
        contDiffAt_id).contMDiffAt.comp z (hPs z)
    let w : QLoop := ⟨fun z => ⟨_, hmem z⟩, hwS.codRestrict_sphere hmem⟩
    let v : QLoop := w⁻¹ * q
    have hw : ∀ z, (w z : ℍ) = ‖P z‖⁻¹ • P z := fun _ => rfl
    have hwre : ∀ z, 0 < (w z : ℍ).re := fun z => by
      rw [hw, Quaternion.re_smul]
      exact mul_pos (inv_pos.2 (norm_pos_iff.2 (hP z))) (hq z)
    have hv : ∀ z, (v z : ℍ) = star (w z : ℍ) * (q z : ℍ) := fun z => by
      have hinv : ((w z)⁻¹ : UnitQuat) = (⟨star (w z : ℍ), by simp⟩ : UnitQuat) :=
        inv_eq_of_mul_eq_one_right (Subtype.ext (by
          show (w z : ℍ) * star (w z : ℍ) = 1
          rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
            mem_sphere_zero_iff_norm.1 (w z).2, one_mul]; rfl))
      show ((w z)⁻¹ * q z : UnitQuat).1 = _
      rw [hinv]; rfl
    have hwc : ∀ z, (w z : ℍ).re = ‖P z‖⁻¹ * (q z : ℍ).re ∧
        (w z : ℍ).imI = ‖P z‖⁻¹ * (q z : ℍ).imI ∧ (w z : ℍ).imJ = 0 ∧ (w z : ℍ).imK = 0 := fun z =>
      ⟨rfl, rfl, mul_zero _, mul_zero _⟩
    have hv0 : ∀ z, 0 < (v z : ℍ).re ∧ (v z : ℍ).imI = 0 := fun z => by
      have h1 := inv_pos.2 (norm_pos_iff.2 (hP z))
      have h2 := hq z
      obtain ⟨w0, w1, w2, w3⟩ := hwc z
      rw [hv, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.re_star, Quaternion.imI_star,
        Quaternion.imJ_star, Quaternion.imK_star, w0, w1, w2, w3]
      constructor
      · nlinarith [mul_pos h1 (mul_pos h2 h2), mul_nonneg h1.le (sq_nonneg (q z : ℍ).imI)]
      · ring
    have hroot : ∀ γ : QLoop, (∀ z, 0 < (γ z : ℍ).re) → ∀ (u : ℍ) (_ : u ∈ sphere (0 : ℍ) 1),
        (∀ (z : Circle) (c : ℝ), u * star (c • (1 + (γ z : ℍ))) = (c • (1 + (γ z : ℍ))) * u) →
        γ ∈ commutator QLoop := by
      intro γ hγ u hu h
      obtain ⟨β, rfl, hβ⟩ := exists_sqrt γ fun z e => by
        have := hγ z
        rw [e] at this
        norm_num at this
      refine hcomm u hu β fun z => ?_
      obtain ⟨c, hc⟩ := (hβ z).2
      rw [hc]
      exact h z c
    have e : q = w * v := (mul_inv_cancel_left w q).symm
    rw [e]
    refine mul_mem (hroot w hwre k hk fun z c => ?_) (hroot v (fun z => (hv0 z).1) i hi fun z c => ?_)
    · obtain ⟨-, -, w2, w3⟩ := hwc z
      generalize (w z : ℍ) = y at w2 w3 ⊢
      ext <;> simp [w2, w3, k0, k1, k2, k3, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul]
    · have hvI := (hv0 z).2
      generalize (v z : ℍ) = y at hvI ⊢
      ext <;> simp [hvI, i0, i1, i2, i3, Quaternion.re_mul, Quaternion.imI_mul,
        Quaternion.imJ_mul, Quaternion.imK_mul]
  -- loops avoiding `-1`
  have havoid : ∀ γ : QLoop, (∀ z, (γ z : ℍ) ≠ -1) → γ ∈ commutator QLoop := by
    intro γ hγ
    obtain ⟨β, rfl, hβ⟩ := exists_sqrt γ hγ
    exact mul_mem (hpos β fun z => (hβ z).1) (hpos β fun z => (hβ z).1)
  -- constant loops
  have hconst : ∀ c : UnitQuat, (⟨fun _ => c, contMDiff_const⟩ : QLoop) ∈ commutator QLoop := by
    intro c
    by_cases hc : (c : ℍ) = -1
    · let ci : QLoop := ⟨fun _ => ⟨i, hi⟩, contMDiff_const⟩
      have hii : (⟨fun _ => c, contMDiff_const⟩ : QLoop) = ci * ci :=
        ContMDiffMap.ext fun z => Subtype.ext (by
          show (c : ℍ) = i * i
          rw [hc]
          ext <;> simp [i0, i1, i2, i3, Quaternion.re_mul, Quaternion.imI_mul,
            Quaternion.imJ_mul, Quaternion.imK_mul])
      rw [hii]
      have hi1 : ∀ z : Circle, (ci z : ℍ) ≠ -1 := fun z e => by
        have : i.re = -1 := (congrArg QuaternionAlgebra.re e).trans (by simp)
        rw [i0] at this
        norm_num at this
      exact mul_mem (havoid _ hi1) (havoid _ hi1)
    · exact havoid _ fun _ => hc
  refine eq_top_iff.2 fun f _ => ?_
  -- some direction is missed by the loop
  let g : ℝ × ℝ → ℍ := fun p => p.1 • (f (Circle.exp p.2) : ℍ)
  have hg : ContDiff ℝ 1 g := by
    refine contDiff_fst.smul ((?_ : ContDiff ℝ 1 fun t : ℝ => (f (Circle.exp t) : ℍ)).comp contDiff_snd)
    exact ((((contMDiff_coe_sphere : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ) ∞ _).comp f.contMDiff).comp
      contMDiff_circleExp).contDiff).of_le (by simp)
  obtain ⟨q, hq⟩ := (hg.dense_compl_range_of_finrank_lt_finrank (by
    rw [Module.finrank_prod, Module.finrank_self, Quaternion.finrank_eq_four]; norm_num)).nonempty
  have hq0 : q ≠ 0 := fun h => hq ⟨(0, 0), by simp [g, h]⟩
  have hu : -(‖q‖⁻¹ • q) ∈ sphere (0 : ℍ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_neg, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hq0)]
  let c : QLoop := ⟨fun _ => ⟨_, hu⟩, contMDiff_const⟩
  have e : f = c * (c⁻¹ * f) := (mul_inv_cancel_left c f).symm
  rw [e]
  refine mul_mem (hconst _) (havoid _ fun z h => hq ⟨(‖q‖, Complex.arg z), ?_⟩)
  have h1 : (f z : ℍ) = -(‖q‖⁻¹ • q) * -1 := by
    rw [← h]
    show _ = ((⟨_, hu⟩ : UnitQuat) * ((⟨_, hu⟩ : UnitQuat)⁻¹ * f z)).1
    rw [mul_inv_cancel_left]
  show ‖q‖ • (f (Circle.exp (Complex.arg z)) : ℍ) = q
  rw [Circle.exp_arg, h1, neg_mul_neg, mul_one, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hq0), one_smul]

/-- The action on the complex line by the phase. -/
def phaseAction : SplitLoop →* (ℂ ≃ₗᵢ[ℂ] ℂ) where
  toFun x :=
    { toFun := fun v => (x.phase : ℂ) * v
      invFun := fun v => (x.phase⁻¹ : Circle) * v
      map_add' := fun v w => mul_add _ v w
      map_smul' := fun c v => mul_left_comm _ c v
      left_inv := fun v => by simp
      right_inv := fun v => by simp
      norm_map' := fun v => show ‖(x.phase : ℂ) * v‖ = ‖v‖ by rw [norm_mul, Circle.norm_coe, one_mul] }
  map_one' := LinearIsometryEquiv.ext fun v => by simp
  map_mul' x y := LinearIsometryEquiv.ext fun v => by simp [mul_assoc]

/-- The action by the phase. -/
theorem phaseAction_apply (x : SplitLoop) (v : ℂ) : phaseAction x v = (x.phase : ℂ) * v :=
  rfl

/-- An action on the complex line in which the circle acts by scalars is the action by the phase:
the loops act by a character, so trivially. -/
theorem eq_phaseAction {χ : SplitLoop →* (ℂ ≃ₗᵢ[ℂ] ℂ)}
    (h : ∀ (z : Circle) (v : ℂ), χ (splitExtension.inl z) v = (z : ℂ) • v) : χ = phaseAction := by
  let ψ : QLoop →* (ℂ ≃ₗᵢ[ℂ] ℂ) := χ.comp
    { toFun := fun γ => (⟨γ, 1⟩ : SplitLoop)
      map_one' := rfl
      map_mul' := fun _ _ => SplitLoop.ext rfl (mul_one (1 : Circle)).symm }
  have hcm : ∀ a b : ℂ ≃ₗᵢ[ℂ] ℂ, a * b = b * a := fun a b => LinearIsometryEquiv.ext fun v => by
    have e : ∀ (f : ℂ ≃ₗᵢ[ℂ] ℂ) (w : ℂ), f w = w * f 1 := fun f w => by
      simpa using map_smul f w 1
    show a (b v) = b (a v)
    rw [e a (b v), e b (a v), e b v, e a v]
    ring
  have hk : commutator QLoop ≤ ψ.ker := by
    refine Subgroup.commutator_le.2 fun a _ b _ => ?_
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_def, hcm (ψ a) (ψ b),
      mul_inv_cancel_right, mul_inv_cancel]
  refine MonoidHom.ext fun x => LinearIsometryEquiv.ext fun v => ?_
  have hx : x = splitExtension.inl x.phase * ⟨x.loop, 1⟩ :=
    SplitLoop.ext (one_mul x.loop).symm (mul_one _).symm
  have h1 : χ (⟨x.loop, 1⟩ : SplitLoop) = 1 :=
    MonoidHom.mem_ker.1 (hk (by rw [commutator_qLoop]; trivial))
  rw [phaseAction_apply]
  conv_lhs => rw [hx, map_mul, h1, mul_one]
  exact h x.phase v

end UnitQuaternionLoop

end
