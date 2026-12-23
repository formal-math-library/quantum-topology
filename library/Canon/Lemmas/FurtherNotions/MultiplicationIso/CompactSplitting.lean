/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Canon.Lemmas.KTheory.FHT.Trivialisation.Cocycle
import Canon.Lemmas.KTheory.Sections.FixedFrame

/-!
# The splitting at the identity that agrees with its square

An isomorphism over the multiplication carries the product of a frame at the identity with itself
back to the frame, up to a unitary operator.  A compact group moves the frame through exactly one
unitary representation that agrees with its tensor square along this operator, so the isomorphism
trivialises the twisting there.

## Main results

* `FurtherNotions.MultiplicationIso.exists_splitting_tensor`: the representation exists.
* `FurtherNotions.MultiplicationIso.eq_one_of_apply_tensor`: it is unique, for all frames.
-/

open KTheory KTheory.CompactOperatorBundle

noncomputable section

namespace FurtherNotions.MultiplicationIso

variable {G H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) H P}

/-- The tensor product of two vectors has the product of their norms. -/
theorem norm_tensor (μ : MultiplicationIso τ) (x y : H) : ‖μ.tensor x y‖ = ‖x‖ * ‖y‖ := by
  have h := μ.inner_tensor x x y y
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    ← mul_pow] at h
  norm_cast at h
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h

/-- The tensor product of vectors is continuous. -/
theorem continuous_tensor (μ : MultiplicationIso τ) :
    Continuous fun q : H × H => μ.tensor q.1 q.2 :=
  (μ.tensor.mkContinuous₂ 1 fun x y => by rw [norm_tensor, one_mul]).continuous₂

/-- A change `u` of a frame changes the operator that carries its product with itself to the frame,
up to a scalar. -/
theorem exists_apply_tensor_eq (μ : MultiplicationIso τ) {p : P} {u w w' : unitary (H →L[ℂ] H)}
    (hw : μ.frame p p = τ.act p w)
    (hw' : μ.frame (τ.act p u) (τ.act p u) = τ.act (τ.act p u) w') :
    ∃ z : ℂ, ∀ x y, (w : H →L[ℂ] H) (μ.tensor ((u : H →L[ℂ] H) x) ((u : H →L[ℂ] H) y)) =
      z • (u : H →L[ℂ] H) ((w' : H →L[ℂ] H) (μ.tensor x y)) := by
  obtain ⟨a, ha, ha'⟩ := μ.frame_act_left p (τ.act p u) u
  obtain ⟨b, hb, hb'⟩ := μ.frame_act_right p p u
  rw [ha', hb', hw, τ.act_mul, τ.act_mul, τ.act_mul] at hw'
  obtain ⟨z, hz⟩ := (τ.act_eq_act_iff p _ _).1 hw'
  refine ⟨z, fun x y => ?_⟩
  have h := congrArg (fun T : H →L[ℂ] H => T (μ.tensor x y)) hz
  refine Eq.trans ?_ h
  show _ = (w : H →L[ℂ] H) ((b : H →L[ℂ] H) ((a : H →L[ℂ] H) (μ.tensor x y)))
  rw [ha, hb, μ.left_tensor, μ.right_tensor]

/-- **Two splittings compatible with their squares** do not differ by a character. -/
theorem eq_one_of_apply_tensor (μ : MultiplicationIso τ) {p : P} {u w w' v v' : unitary (H →L[ℂ] H)}
    (hw : μ.frame p p = τ.act p w)
    (hw' : μ.frame (τ.act p u) (τ.act p u) = τ.act (τ.act p u) w')
    (hv : ∀ x y, (v : H →L[ℂ] H) ((w : H →L[ℂ] H) (μ.tensor x y)) =
      (w : H →L[ℂ] H) (μ.tensor ((v : H →L[ℂ] H) x) ((v : H →L[ℂ] H) y)))
    (hv' : ∀ x y, (v' : H →L[ℂ] H) ((w' : H →L[ℂ] H) (μ.tensor x y)) =
      (w' : H →L[ℂ] H) (μ.tensor ((v' : H →L[ℂ] H) x) ((v' : H →L[ℂ] H) y)))
    {z : ℂ} (hz : ∀ x, (v : H →L[ℂ] H) ((u : H →L[ℂ] H) x) =
      z • (u : H →L[ℂ] H) ((v' : H →L[ℂ] H) x)) : z = 1 := by
  obtain ⟨c, hc⟩ := exists_apply_tensor_eq μ hw hw'
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hu : ∀ (U : unitary (H →L[ℂ] H)) (y : H), (U : H →L[ℂ] H) y = 0 → y = 0 := fun U y h => by
    rw [← norm_eq_zero, ← Unitary.norm_map U y, h, norm_zero]
  have ht : μ.tensor x x ≠ 0 := fun h => hx (by
    have h := norm_tensor μ x x
    rwa [‹μ.tensor x x = 0›, norm_zero, eq_comm, mul_self_eq_zero, norm_eq_zero] at h)
  have hL : (v : H →L[ℂ] H) ((w : H →L[ℂ] H)
      (μ.tensor ((u : H →L[ℂ] H) x) ((u : H →L[ℂ] H) x))) =
      (c * z) • (u : H →L[ℂ] H) ((v' : H →L[ℂ] H) ((w' : H →L[ℂ] H) (μ.tensor x x))) := by
    rw [hc, map_smul, hz, smul_smul]
  have hR : (v : H →L[ℂ] H) ((w : H →L[ℂ] H)
      (μ.tensor ((u : H →L[ℂ] H) x) ((u : H →L[ℂ] H) x))) =
      (z * (c * z)) • (u : H →L[ℂ] H) ((v' : H →L[ℂ] H) ((w' : H →L[ℂ] H) (μ.tensor x x))) := by
    rw [hv, hz, map_smul, map_smul μ.tensor, LinearMap.smul_apply, map_smul, map_smul, hc, ← hv',
      smul_smul, smul_smul, mul_comm c z, mul_assoc]
  have hne : (u : H →L[ℂ] H) ((v' : H →L[ℂ] H) ((w' : H →L[ℂ] H) (μ.tensor x x))) ≠ 0 :=
    fun h => ht (hu _ _ (hu _ _ (hu _ _ h)))
  have h := smul_left_injective ℂ hne (hL.symm.trans hR)
  have hcz : c * z ≠ 0 := fun h0 => by
    rw [h0, zero_smul] at hL
    exact hx (hu _ _ (by
      have := hu _ _ (hu _ _ hL)
      have h' := norm_tensor μ ((u : H →L[ℂ] H) x) ((u : H →L[ℂ] H) x)
      rwa [this, norm_zero, eq_comm, mul_self_eq_zero, norm_eq_zero] at h'))
  exact (mul_eq_right₀ hcz).1 h.symm

/-- The elements of the extension of a frame at the identity that are compatible with their
squares. -/
def squareSubgroup (μ : MultiplicationIso τ) (p : P) (w : unitary (H →L[ℂ] H)) :
    Subgroup (τ.FrameExtension p) where
  carrier := {z | ∀ x y, τ.frameRep p z ((w : H →L[ℂ] H) (μ.tensor x y)) =
    (w : H →L[ℂ] H) (μ.tensor (τ.frameRep p z x) (τ.frameRep p z y))}
  one_mem' x y := by rw [map_one]; rfl
  mul_mem' {z z'} hz hz' x y := by
    rw [map_mul]
    exact (congrArg (τ.frameRep p z) (hz' x y)).trans (hz _ _)
  inv_mem' {z} hz x y := by
    have h : ∀ v, τ.frameRep p z (τ.frameRep p z⁻¹ v) = v := fun v => by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
      rfl
    have h' : ∀ v, τ.frameRep p z⁻¹ (τ.frameRep p z v) = v := fun v => by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
      rfl
    have := hz (τ.frameRep p z⁻¹ x) (τ.frameRep p z⁻¹ y)
    rw [h, h] at this
    rw [← this, h']

/-- **The splitting at the identity of a compact group.**  Exactly one unitary representation moves
a frame at the identity as the group does and is compatible with its square. -/
theorem exists_splitting_tensor [CompactSpace G] [T2Space G] (μ : MultiplicationIso τ) {p : P}
    {w : unitary (H →L[ℂ] H)} (hp : τ.proj p = Conjugation.mk 1) (hw : μ.frame p p = τ.act p w) :
    ∃ π : G →* unitary (H →L[ℂ] H), (∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) ∧
      (∀ g, g • p = τ.act p (π g)) ∧ ∀ g x y, (π g : H →L[ℂ] H) ((w : H →L[ℂ] H) (μ.tensor x y)) =
        (w : H →L[ℂ] H) (μ.tensor ((π g : H →L[ℂ] H) x) ((π g : H →L[ℂ] H) y)) := by
  have hfix : ∀ g : G, g • τ.proj p = τ.proj p := fun g => by rw [hp, Conjugation.smul_one_mk]
  have := τ.compactSpace_frameExtension p hfix
  let K := squareSubgroup μ p w
  have hK : IsClosed (K : Set (τ.FrameExtension p)) := by
    have h : (K : Set (τ.FrameExtension p)) = ⋂ (x : H) (y : H),
        {z | τ.frameRep p z ((w : H →L[ℂ] H) (μ.tensor x y)) =
          (w : H →L[ℂ] H) (μ.tensor (τ.frameRep p z x) (τ.frameRep p z y))} := by
      ext z
      simp only [Set.mem_iInter]
      rfl
    rw [h]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (τ.continuous_frameRep_apply p _) ((w : H →L[ℂ] H).continuous.comp
        ((continuous_tensor μ).comp ((τ.continuous_frameRep_apply p x).prodMk
          (τ.continuous_frameRep_apply p y))))
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  let f : K →* G := (τ.frameHom p).comp K.subtype
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_one f).2 fun z hz => Subtype.ext ?_, fun g => ?_⟩
    · obtain ⟨a, ha⟩ := τ.exists_frameRep_eq_smul_one p hz
      have h1 : a = 1 := eq_one_of_apply_tensor μ (u := 1) (v := τ.frameUnitary p z) (v' := 1) hw
        (w' := w) (by rw [τ.act_one, hw]) z.2 (fun _ _ => rfl) fun x =>
          congrArg (fun T : H →L[ℂ] H => T x) ha
      refine τ.frameExtension_ext p (hz.trans (map_one _).symm) (ha.trans ?_)
      rw [h1, one_smul]
      exact (map_one (τ.frameRep p)).symm
    · obtain ⟨z, rfl⟩ := τ.exists_frameHom_eq p (hfix g)
      obtain ⟨c, hc⟩ := exists_apply_tensor_eq μ (u := τ.frameUnitary p z) (w' := w) hw (by
        rw [← τ.frameHom_smul, μ.frame_smul, hw, τ.smul_act])
      obtain ⟨x, hx⟩ := exists_ne (0 : H)
      have hn := norm_tensor μ x x
      have hcn : ‖c‖ = 1 := by
        have h := congrArg norm (hc x x)
        rw [norm_smul, Unitary.norm_map, norm_tensor, Unitary.norm_map, Unitary.norm_map,
          Unitary.norm_map, hn] at h
        exact (mul_eq_right₀ (by positivity)).1 h.symm
      let a : Circle := ⟨c, mem_sphere_zero_iff_norm.2 hcn⟩
      have hac : (a : ℂ) = c := rfl
      refine ⟨⟨(⟨(τ.frameHom p z, circleSmul a⁻¹ (τ.frameUnitary p z)),
        (τ.frameHom_smul p z).trans ((τ.act_eq_act_iff p _ _).2 ⟨a, ?_⟩)⟩ : τ.frameSubgroup p),
        fun x y => ?_⟩, rfl⟩
      · rw [coe_circleSmul, smul_smul, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]
      · show ((a⁻¹ : Circle) : ℂ) • (τ.frameUnitary p z : H →L[ℂ] H) _ = (w : H →L[ℂ] H)
          (μ.tensor (((a⁻¹ : Circle) : ℂ) • (τ.frameUnitary p z : H →L[ℂ] H) x)
            (((a⁻¹ : Circle) : ℂ) • (τ.frameUnitary p z : H →L[ℂ] H) y))
        rw [map_smul, map_smul μ.tensor, LinearMap.smul_apply, map_smul, map_smul, hc, ← hac,
          smul_smul _ (a : ℂ), ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]
  let e : K ≃* G := MulEquiv.ofBijective f hf
  have hc : Continuous f := (τ.continuous_frameHom p).comp continuous_subtype_val
  let E : K ≃ₜ G := Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) hc
  have he : ∀ g, τ.frameHom p (e.symm g : τ.FrameExtension p) = g := fun g => e.apply_symm_apply g
  refine ⟨((τ.frameUnitary p).comp K.subtype).comp e.symm.toMonoidHom, fun v => ?_, fun g => ?_,
    fun g => (e.symm g).2⟩
  · exact (τ.continuous_frameRep_apply p v).comp (continuous_subtype_val.comp E.symm.continuous)
  · have h := τ.frameHom_smul p (e.symm g : τ.FrameExtension p)
    rwa [he] at h

end FurtherNotions.MultiplicationIso
