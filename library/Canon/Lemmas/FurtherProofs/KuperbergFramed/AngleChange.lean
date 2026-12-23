/-
Parametrisations of one circle with one base point, and the rotations read from them.
-/
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseCode
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Changes of the angle of a circle

Two parametrisations of one circle with the same base point differ by an increasing change of the
angle, perhaps after the first has been run backwards. The rotation and the twist of a framing along
the circle are read at the changed angle.

## Main definitions

* `IsAngleChange φ`: `φ` is an increasing change of the angle.

## Main results

* `exists_isAngleChange`: two parametrisations of a circle with one base point.
* `IsAngleChange.isCircleRotation`: rotation and twist after a change of the angle.
-/

open Set Filter Kuperberg Topology
open scoped Manifold ContDiff Real

namespace FurtherProofs.KuperbergFramed

/-- The function `φ` increases from the open interval from `0` to `2π` onto this interval. -/
structure IsAngleChange (φ : ℝ → ℝ) : Prop where
  strictMonoOn : StrictMonoOn φ (Ioo 0 (2 * π))
  image_eq : φ '' Ioo 0 (2 * π) = Ioo 0 (2 * π)

namespace IsAngleChange

variable {φ : ℝ → ℝ} {τ : ℝ} (h : IsAngleChange φ)

include h

/-- The changed angle lies between `0` and `2π`. -/
theorem mem (hτ : τ ∈ Ioo 0 (2 * π)) : φ τ ∈ Ioo 0 (2 * π) :=
  h.image_eq ▸ mem_image_of_mem φ hτ

/-- A change of the angle is continuous. -/
theorem continuousAt (hτ : τ ∈ Ioo 0 (2 * π)) : ContinuousAt φ τ :=
  h.strictMonoOn.continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds hτ)
    (by rw [h.image_eq]; exact isOpen_Ioo.mem_nhds (h.mem hτ))

/-- A change of the angle tends to `0` at `0`. -/
theorem tendsto_zero : Tendsto φ (𝓝[>] 0) (𝓝[>] 0) := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT h2] with s hs using ha.trans (h.mem hs).1
    · obtain ⟨t, ht, hta⟩ := h.image_eq.ge
        (show min a π / 2 ∈ Ioo 0 (2 * π) from ⟨by positivity, by
          linarith [min_le_right a π, Real.pi_pos]⟩)
      filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
      have := h.strictMonoOn ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2
      rw [hta] at this
      linarith [min_le_left a π, lt_min ha Real.pi_pos]
  · filter_upwards [Ioo_mem_nhdsGT h2] with s hs using (h.mem hs).1

/-- A change of the angle tends to `2π` at `2π`. -/
theorem tendsto_two_pi : Tendsto φ (𝓝[<] (2 * π)) (𝓝[<] (2 * π)) := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨t, ht, hta⟩ := h.image_eq.ge
        (show (max a π + 2 * π) / 2 ∈ Ioo 0 (2 * π) from ⟨by
          linarith [le_max_right a π, Real.pi_pos], by
          linarith [max_lt ha (show π < 2 * π by linarith [Real.pi_pos])]⟩)
      filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
      have := h.strictMonoOn ht ⟨ht.1.trans hs.1, hs.2⟩ hs.1
      rw [hta] at this
      linarith [le_max_left a π]
    · filter_upwards [Ioo_mem_nhdsLT h2] with s hs using (h.mem hs).2.trans ha
  · filter_upwards [Ioo_mem_nhdsLT h2] with s hs using (h.mem hs).2

end IsAngleChange

/-- **Two parametrisations of a circle with one base point** differ by a change of the angle,
perhaps after the first has been run backwards. -/
theorem exists_isAngleChange {M : Type*} [TopologicalSpace M] {c c' : Circle → M}
    (hc : IsEmbedding c) (hc' : IsEmbedding c') (hr : range c' = range c) (h1 : c' 1 = c 1) :
    ∃ φ, IsAngleChange φ ∧ ((∀ τ ∈ Ioo 0 (2 * π), c' (Circle.exp τ) = c (Circle.exp (φ τ))) ∨
      ∀ τ ∈ Ioo 0 (2 * π), c' (Circle.exp τ) = c (Circle.exp (φ τ))⁻¹) := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  -- the change of the point
  let g : Circle → Circle := fun z => hc.toHomeomorph.symm ⟨c' z, hr ▸ mem_range_self z⟩
  have hg : ∀ z, c (g z) = c' z := fun z =>
    congrArg Subtype.val (hc.toHomeomorph.apply_symm_apply ⟨c' z, hr ▸ mem_range_self z⟩)
  have hgc : Continuous g := hc.toHomeomorph.symm.continuous.comp (hc'.continuous.subtype_mk _)
  have hgi : Function.Injective g := fun z w hzw => hc'.injective (by rw [← hg, ← hg, hzw])
  have hg1 : g 1 = 1 := hc.injective ((hg 1).trans h1)
  have hne : ∀ {τ : ℝ}, τ ∈ Ioo 0 (2 * π) → Circle.exp τ ≠ 1 := fun {τ} hτ h => by
    have := Jordan.arg_neg_exp hτ.1 hτ.2
    rw [h, Circle.coe_one, Complex.arg_neg_one] at this
    linarith [hτ.2]
  have hmem : ∀ {w : Circle}, w ≠ 1 → Complex.arg (-(w : ℂ)) + π ∈ Ioo 0 (2 * π) := fun {w} hw =>
    ⟨by linarith [Complex.neg_pi_lt_arg (-(w : ℂ))], by linarith [Jordan.arg_neg_lt_pi hw]⟩
  set φ : ℝ → ℝ := fun τ => Complex.arg (-(g (Circle.exp τ) : ℂ)) + π
  have hexp : ∀ τ, Circle.exp (φ τ) = g (Circle.exp τ) := fun τ => Jordan.exp_arg_neg_add_pi _
  have hgne : ∀ {τ : ℝ}, τ ∈ Ioo 0 (2 * π) → g (Circle.exp τ) ≠ 1 := fun hτ h =>
    hne hτ (hgi (h.trans hg1.symm))
  have hinj : ∀ {a b : ℝ}, a ∈ Ioo 0 (2 * π) → b ∈ Ioo 0 (2 * π) → Circle.exp a = Circle.exp b →
      a = b := fun {a b} ha hb he => by
    have h := Jordan.arg_neg_exp ha.1 ha.2
    rw [he, Jordan.arg_neg_exp hb.1 hb.2] at h
    linarith
  have himage : φ '' Ioo 0 (2 * π) = Ioo 0 (2 * π) := by
    refine subset_antisymm (by rintro - ⟨τ, hτ, rfl⟩; exact hmem (hgne hτ)) fun s hs => ?_
    obtain ⟨z, hz⟩ : ∃ z, g z = Circle.exp s := by
      obtain ⟨z, hz⟩ := hr.ge (mem_range_self (f := c) (Circle.exp s))
      exact ⟨z, hc.injective ((hg z).trans hz)⟩
    have hz1 : z ≠ 1 := fun h => hne hs (by rw [← hz, h, hg1])
    refine ⟨_, hmem hz1, hinj (hmem (hgne (hmem hz1))) hs ?_⟩
    rw [hexp, Jordan.exp_arg_neg_add_pi, hz]
  have hcont : ContinuousOn φ (Ioo 0 (2 * π)) := fun τ hτ => by
    refine ContinuousAt.continuousWithinAt (ContinuousAt.add ?_ continuousAt_const)
    refine (Complex.continuousAt_arg ?_).comp (f := fun τ => -(g (Circle.exp τ) : ℂ))
      (by fun_prop)
    rw [Complex.mem_slitPlane_iff_arg]
    exact ⟨(Jordan.arg_neg_lt_pi (hgne hτ)).ne, neg_ne_zero.2 (Circle.coe_ne_zero _)⟩
  have hpt : ∀ τ, c' (Circle.exp τ) = c (Circle.exp (φ τ)) := fun τ => by rw [hexp, hg]
  rcases hcont.strictMonoOn_of_injOn_Ioo h2 fun a ha b hb hab =>
    hinj ha hb (hgi (by rw [← hexp, ← hexp, hab])) with hm | hm
  · exact ⟨φ, ⟨hm, himage⟩, .inl fun τ _ => hpt τ⟩
  · refine ⟨fun τ => 2 * π - φ τ, ⟨fun a ha b hb hab => sub_lt_sub_left (hm ha hb hab) _, ?_⟩,
      .inr fun τ _ => ?_⟩
    · rw [← image_image (fun s => 2 * π - s), himage, image_const_sub_Ioo, sub_self, sub_zero]
    · rw [hpt, Manifold3.circle_exp_two_pi_sub, inv_inv]

section Velocity

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {h : M → ℝ} {c c' : Circle → M}
  {φ : ℝ → ℝ} {τ : ℝ}

/-- A continuous change of the parameter between smooth curves is smooth where the first curve has a
non-zero velocity. -/
theorem contDiffAt_of_comp_eq {γ γ' : ℝ → M} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ (φ τ))
    (hγ' : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ' τ) (hφ : ContinuousAt φ τ) (he : γ' =ᶠ[𝓝 τ] γ ∘ φ)
    (h0 : mfderiv 𝓘(ℝ, ℝ) I γ (φ τ) (1 : ℝ) ≠ 0) : ContDiffAt ℝ ∞ φ τ := by
  set p := γ (φ τ)
  set e := extChartAt I p
  have hp : γ' τ = p := he.self_of_nhds
  have hg : ContDiffAt ℝ ∞ (e ∘ γ) (φ τ) :=
    ((contMDiffAt_extChartAt (I := I) (x := p)).comp (φ τ) hγ).contDiffAt
  have hg' : ContDiffAt ℝ ∞ (e ∘ γ') τ :=
    (ContMDiffAt.comp τ (hp ▸ contMDiffAt_extChartAt (I := I) (x := p)) hγ').contDiffAt
  set v := deriv (e ∘ γ) (φ τ)
  have hv : v ≠ 0 := fun hv => h0 <| by
    have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (e ∘ γ) (φ τ) (1 : ℝ) = v := by
      rw [mfderiv_eq_fderiv]
      rfl
    rw [mfderiv_comp (φ τ) ((contMDiffAt_extChartAt (I := I) (n := ∞)).mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp)), hv] at hd
    exact (isInvertible_mfderiv_extChartAt (mem_extChartAt_source (I := I) p)).injective
      (hd.trans (map_zero _).symm)
  -- the component of the first curve along its velocity has a smooth local inverse
  have ha : ContDiffAt ℝ ∞ (fun s => inner ℝ v ((e ∘ γ) s)) (φ τ) := contDiffAt_const.inner ℝ hg
  have hb : ContDiffAt ℝ ∞ (fun s => inner ℝ v ((e ∘ γ') s)) τ := contDiffAt_const.inner ℝ hg'
  have hd : HasStrictDerivAt (fun s => inner ℝ v ((e ∘ γ) s)) (inner ℝ v v) (φ τ) :=
    (innerSL ℝ v).hasStrictFDerivAt.comp_hasStrictDerivAt (φ τ) (hg.hasStrictDerivAt (by simp))
  have hd' := hd.hasStrictFDerivAt_equiv (inner_self_ne_zero.2 hv)
  have hloc := ha.to_localInverse hd'.hasFDerivAt (by simp)
  have hpt : inner ℝ v ((e ∘ γ) (φ τ)) = inner ℝ v ((e ∘ γ') τ) := by
    rw [Function.comp_apply, Function.comp_apply, hp]
  rw [hpt] at hloc
  refine (hloc.comp τ hb).congr_of_eventuallyEq ?_
  filter_upwards [he, hφ.eventually hd'.eventually_left_inverse] with s hs hs'
  rw [Function.comp_apply, Function.comp_apply, hs]
  exact hs'.symm

/-- The closed curve `c` is a simple closed curve, smooth as a function of the angle, with a
non-zero velocity off its base point. -/
structure IsBasedCircle (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B) (c : Circle → M) :
    Prop where
  isEmbedding : IsEmbedding c
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => c (Circle.exp s)
  velocity_ne_zero : ∀ τ ∈ Ioo 0 (2 * π),
    mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) τ (1 : ℝ) ≠ 0

/-- After a change of the angle the velocity is a positive multiple of the old one. -/
theorem IsAngleChange.exists_frameVelocity (hφ : IsAngleChange φ) (hc : IsBasedCircle I c)
    (hc' : IsBasedCircle I c')
    (he : ∀ τ ∈ Ioo 0 (2 * π), c' (Circle.exp τ) = c (Circle.exp (φ τ)))
    (hτ : τ ∈ Ioo 0 (2 * π)) :
    ∃ r : ℝ, 0 < r ∧ frameVelocity F c' τ = r • frameVelocity F c (φ τ) := by
  have hev : (fun s : ℝ => c' (Circle.exp s)) =ᶠ[𝓝 τ] (fun s : ℝ => c (Circle.exp s)) ∘ φ := by
    filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs using he s hs
  have hr := ((contDiffAt_of_comp_eq hc.contMDiff.contMDiffAt hc'.contMDiff.contMDiffAt
    (hφ.continuousAt hτ) hev (hc.velocity_ne_zero _ (hφ.mem hτ))).differentiableAt
      (by simp)).hasDerivAt
  set r := deriv φ τ
  have hd : (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c' (Circle.exp s)) τ (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3)) =
        r • mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) (φ τ) (1 : ℝ) := by
    rw [hev.mfderiv_eq, mfderiv_comp τ (hc.contMDiff.mdifferentiableAt (by simp))
      hr.differentiableAt.mdifferentiableAt]
    have e : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ τ (1 : ℝ) : ℝ) = r • (1 : ℝ) := by
      rw [mfderiv_eq_fderiv, smul_eq_mul, mul_one]
      exact hr.deriv
    change mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) (φ τ)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ τ (1 : ℝ)) = _
    rw [e]
    exact map_smul (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) (φ τ)) r (1 : ℝ)
  have hr0 : 0 ≤ r := by
    have := hφ.strictMonoOn.monotoneOn.derivWithin_nonneg (x := τ)
    rwa [derivWithin_of_isOpen isOpen_Ioo hτ, hr.deriv] at this
  refine ⟨r, hr0.lt_of_ne fun h0 => hc'.velocity_ne_zero τ hτ ?_, ?_⟩
  · rw [← h0, zero_smul] at hd
    exact hd
  · have hF : ∀ p q : M, p = q → ∀ v : EuclideanSpace ℝ (Fin 3),
        ((F p).symm v : EuclideanSpace ℝ (Fin 3)) = (F q).symm v := by
      rintro p q rfl v
      rfl
    exact (congrArg (fun v : EuclideanSpace ℝ (Fin 3) =>
      ((F (c' (Circle.exp τ))).symm v : EuclideanSpace ℝ (Fin 3))) hd).trans
        ((hF _ _ (he τ hτ) _).trans (map_smul (F (c (Circle.exp (φ τ)))).symm r _))

/-- **Rotation and twist after a change of the angle.** -/
theorem IsAngleChange.isCircleRotation {σ θ ψ₀ : ℝ} {ϑ ψ : ℝ → ℝ} (hφ : IsAngleChange φ)
    (hc : IsBasedCircle I c) (hc' : IsBasedCircle I c') (h1 : c' 1 = c 1)
    (he : ∀ τ ∈ Ioo 0 (2 * π), c' (Circle.exp τ) = c (Circle.exp (φ τ)))
    (hr : IsCircleRotation F h c σ ϑ ψ θ ψ₀) :
    IsCircleRotation F h c' σ (ϑ ∘ φ) (ψ ∘ φ) θ ψ₀ := by
  obtain ⟨-, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hr
  have hcont : ContinuousOn φ (Ioo 0 (2 * π)) := fun τ hτ => (hφ.continuousAt hτ).continuousWithinAt
  have hmaps : MapsTo φ (Ioo 0 (2 * π)) (Ioo 0 (2 * π)) := fun τ hτ => hφ.mem hτ
  refine ⟨hc'.contMDiff, h2.comp hcont hmaps, h3.comp hcont hmaps, fun τ hτ => ?_,
    h5.comp hφ.tendsto_zero, h6.comp hφ.tendsto_two_pi, h7.comp hφ.tendsto_zero,
    h8.comp hφ.tendsto_two_pi, h9, by rwa [h1]⟩
  obtain ⟨r, hr, hv⟩ := hφ.exists_frameVelocity (F := F) hc hc' he hτ
  obtain ⟨a1, a2⟩ := h4 _ (hφ.mem hτ)
  rw [he τ hτ, hv]
  refine ⟨?_, a2⟩
  convert a1.smul hr using 1
  · rw [PiLp.smul_apply, smul_eq_mul, mul_assoc]
  · simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  · rfl

end Velocity

end FurtherProofs.KuperbergFramed
