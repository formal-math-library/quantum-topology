/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing
import Canon.Lemmas.KTheory.Banach.InvariantSubspaces
import Canon.Lemmas.KTheory.Sections.Maps
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Products of sections for a pairing of twistings

For a pairing of twistings over a homeomorphism of the base, a family of compact operators on
pairs of frames that transforms by `u ⊗ 1` and `1 ⊗ v` and vanishes at infinity is given by a
section of the target.  So `a ⊗ b`, `(a ⊗ 1) c` and `(1 ⊗ b) c` are sections.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.isCompactOperator_left_mul_right`: compact operators
  have a compact tensor product.
* `KTheory.CompactOperatorBundle.Pairing.exists_section_frame_eq`: descent to the target.
* `KTheory.CompactOperatorBundle.Pairing.section_ext`: sections are determined on product frames.
-/

open InnerProductSpace

noncomputable section

namespace KTheory

/-- The inverse of a frame at a compact operator is continuous in both. -/
theorem Frame.continuous_inverse_apply {H Y : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace Y] {φ : Y → Frame H}
    {F : Y → H →L[ℂ] H} (hφ : Continuous φ) (hF : Continuous F)
    (hc : ∀ y, IsCompactOperator (F y)) : Continuous fun y => (φ y).inverse (F y) := by
  have hiso : ∀ (ψ : Frame H) (a b : H →L[ℂ] H), ‖ψ.inverse a - ψ.inverse b‖ = ‖a - b‖ :=
    fun ψ a b => by rw [← ψ.norm_apply, ψ.map_sub, ψ.apply_inverse, ψ.apply_inverse]
  refine continuous_iff_continuousAt.2 fun y => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hb : Continuous fun y' =>
      ‖F y' - F y‖ + ‖(φ y').inverse (F y) - (φ y).inverse (F y)‖ :=
    ((hF.sub continuous_const).norm).add
      (((Frame.continuous_inverse hφ (hc y)).sub continuous_const).norm)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y' => ?_) (hb.tendsto' y 0 (by simp))
  rw [← sub_add_sub_cancel _ ((φ y').inverse (F y)) _, ← hiso (φ y')]
  exact norm_add_le _ _

namespace CompactOperatorBundle.Pairing

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}

/-- Operators with the same matrix elements between tensors are equal. -/
theorem ext_inner_tensor (μ : Pairing τ₁ τ₂ τ f) {A B : H →L[ℂ] H}
    (h : ∀ v w v' w', inner ℂ (A (μ.tensor v w)) (μ.tensor v' w') =
      inner ℂ (B (μ.tensor v w)) (μ.tensor v' w')) : A = B :=
  μ.ext_of_tensor fun v w => by
    refine ext_inner_right ℂ fun z => ?_
    exact congrFun (congrArg DFunLike.coe (ContinuousLinearMap.ext_on
      (f := innerSL ℂ (A (μ.tensor v w))) (g := innerSL ℂ (B (μ.tensor v w)))
      (Submodule.dense_iff_topologicalClosure_eq_top.2 μ.dense_tensor)
      (Set.forall_mem_range.2 fun q => h v w q.1 q.2))) z

/-- The adjoint of `T ⊗ 1` is `T* ⊗ 1`. -/
theorem left_star (μ : Pairing τ₁ τ₂ τ f) (T : H₁ →L[ℂ] H₁) :
    μ.left (star T) = star (μ.left T) :=
  μ.ext_inner_tensor fun v w v' w' => by
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      μ.left_tensor, μ.inner_tensor]

/-- The adjoint of `1 ⊗ T` is `1 ⊗ T*`. -/
theorem right_star (μ : Pairing τ₁ τ₂ τ f) (T : H₂ →L[ℂ] H₂) :
    μ.right (star T) = star (μ.right T) :=
  μ.ext_inner_tensor fun v w v' w' => by
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      μ.right_tensor, μ.inner_tensor]

/-- `T ↦ T ⊗ 1` does not increase norms. -/
theorem norm_left_le (μ : Pairing τ₁ τ₂ τ f) (T : H₁ →L[ℂ] H₁) : ‖μ.left T‖ ≤ ‖T‖ :=
  NonUnitalStarAlgHom.norm_apply_le
    ({ μ.left with map_star' := μ.left_star } : (H₁ →L[ℂ] H₁) →⋆ₐ[ℂ] (H →L[ℂ] H)) T

/-- `T ↦ 1 ⊗ T` does not increase norms. -/
theorem norm_right_le (μ : Pairing τ₁ τ₂ τ f) (T : H₂ →L[ℂ] H₂) : ‖μ.right T‖ ≤ ‖T‖ :=
  NonUnitalStarAlgHom.norm_apply_le
    ({ μ.right with map_star' := μ.right_star } : (H₂ →L[ℂ] H₂) →⋆ₐ[ℂ] (H →L[ℂ] H)) T

/-- `T ↦ T ⊗ 1` is continuous in the norm. -/
theorem continuous_left (μ : Pairing τ₁ τ₂ τ f) : Continuous μ.left :=
  AddMonoidHomClass.continuous_of_bound μ.left 1 fun T => by simpa using μ.norm_left_le T

/-- `T ↦ 1 ⊗ T` is continuous in the norm. -/
theorem continuous_right (μ : Pairing τ₁ τ₂ τ f) : Continuous μ.right :=
  AddMonoidHomClass.continuous_of_bound μ.right 1 fun T => by simpa using μ.norm_right_le T

/-- The tensor product of two rank one operators has rank one. -/
theorem left_rankOne_mul_right_rankOne (μ : Pairing τ₁ τ₂ τ f) (v v' : H₁) (w w' : H₂) :
    μ.left (rankOne ℂ v v') * μ.right (rankOne ℂ w w') =
      rankOne ℂ (μ.tensor v w) (μ.tensor v' w') :=
  μ.ext_of_tensor fun a b => by
    simp only [mul_apply_eq_comp, μ.right_tensor, μ.left_tensor, rankOne_apply, map_smul,
      LinearMap.smul_apply, μ.inner_tensor, smul_smul, mul_comm]

/-- The tensor product of two compact operators is compact. -/
theorem isCompactOperator_left_mul_right (μ : Pairing τ₁ τ₂ τ f) {T : H₁ →L[ℂ] H₁}
    {T' : H₂ →L[ℂ] H₂} (hT : IsCompactOperator T) (hT' : IsCompactOperator T') :
    IsCompactOperator (μ.left T * μ.right T' : H →L[ℂ] H) := by
  refine (isClosed_setOfPred_isCompactOperator (𝕜₁ := ℂ) (𝕜₂ := ℂ)).closure_subset
    (Metric.mem_closure_iff.2 fun ε hε => ?_)
  set δ := min 1 (ε / (2 * (‖T‖ + ‖T'‖ + 2))) with hδ
  have hpos : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨V, hV⟩ := exists_forall_norm_starProjection_mul_sub_le
    (W := (1 : Unit →* (H₁ →L[ℂ] H₁))) (fun _ => continuous_const) (fun _ _ => by simp) hT hpos
  obtain ⟨V', hV'⟩ := exists_forall_norm_starProjection_mul_sub_le
    (W := (1 : Unit →* (H₂ →L[ℂ] H₂))) (fun _ => continuous_const) (fun _ _ => by simp) hT' hpos
  set P₀ := V.1.starProjection
  set Q₀ := V'.1.starProjection
  have hPQ : IsCompactOperator (μ.left P₀ * μ.right Q₀ : H →L[ℂ] H) := by
    have hP : P₀ = _ := OrthonormalBasis.starProjection_eq_sum_rankOne (stdOrthonormalBasis ℂ V.1)
    have hQ : Q₀ = _ :=
      OrthonormalBasis.starProjection_eq_sum_rankOne (stdOrthonormalBasis ℂ V'.1)
    rw [hP, hQ, map_sum, map_sum, Finset.sum_mul_sum]
    refine Submodule.sum_mem (compactOperator (RingHom.id ℂ) H H) fun i _ => ?_
    refine Submodule.sum_mem (compactOperator (RingHom.id ℂ) H H) fun j _ => ?_
    rw [μ.left_rankOne_mul_right_rankOne]
    exact ((isCompactOperator_of_locallyCompactSpace_rng
      (T := ContinuousLinearMap.toSpanSingleton ℂ _)).comp_clm (innerSL ℂ _))
  refine ⟨μ.left (P₀ * T) * μ.right (Q₀ * T'), ?_, ?_⟩
  · have he : μ.left (P₀ * T) * μ.right (Q₀ * T') =
        (μ.left P₀ * μ.right Q₀) * (μ.left T * μ.right T') := by
      rw [map_mul, map_mul]
      exact (μ.commute_left_right T Q₀).mul_mul_mul_comm _ _
    rw [he]
    exact hPQ.comp_clm _
  · have h₁ : ‖μ.left (P₀ * T - T)‖ ≤ δ := (μ.norm_left_le _).trans (hV V le_rfl)
    have h₂ : ‖μ.right (Q₀ * T' - T')‖ ≤ δ := (μ.norm_right_le _).trans (hV' V' le_rfl)
    have hle : ‖μ.left (P₀ * T)‖ ≤ ‖T‖ + δ := by
      rw [show μ.left (P₀ * T) = μ.left T + μ.left (P₀ * T - T) by rw [map_sub]; abel]
      exact (norm_add_le _ _).trans (add_le_add (μ.norm_left_le T) h₁)
    rw [dist_eq_norm, show μ.left T * μ.right T' - μ.left (P₀ * T) * μ.right (Q₀ * T') =
      -(μ.left (P₀ * T - T) * μ.right T' + μ.left (P₀ * T) * μ.right (Q₀ * T' - T')) by
        rw [map_sub, map_sub]; noncomm_ring, norm_neg]
    have hb : δ * (‖T‖ + ‖T'‖ + 2) ≤ ε / 2 := by
      calc δ * (‖T‖ + ‖T'‖ + 2) ≤ ε / (2 * (‖T‖ + ‖T'‖ + 2)) * (‖T‖ + ‖T'‖ + 2) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = ε / 2 := by field_simp
    have hδ1 : δ ≤ 1 := min_le_left _ _
    calc _ ≤ δ * ‖T'‖ + (‖T‖ + δ) * δ :=
          (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
              (mul_le_mul h₁ (μ.norm_right_le T') (norm_nonneg _) hpos.le))
            ((norm_mul_le _ _).trans
              (mul_le_mul hle h₂ (norm_nonneg _) (by positivity))))
      _ < ε := by nlinarith

/-- The product of the moves by `u` and by `v`. -/
theorem exists_frame_act (μ : Pairing τ₁ τ₂ τ f) (p : P₁) (q : P₂)
    (u : unitary (H₁ →L[ℂ] H₁)) (v : unitary (H₂ →L[ℂ] H₂)) :
    ∃ w : unitary (H →L[ℂ] H),
      (w : H →L[ℂ] H) = μ.left (u : H₁ →L[ℂ] H₁) * μ.right (v : H₂ →L[ℂ] H₂) ∧
        μ.frame (τ₁.act p u) (τ₂.act q v) = τ.act (μ.frame p q) w := by
  obtain ⟨w₁, hw₁, h₁⟩ := μ.frame_act_left p (τ₂.act q v) u
  obtain ⟨w₂, hw₂, h₂⟩ := μ.frame_act_right p q v
  refine ⟨w₂ * w₁, ?_, by rw [h₁, h₂, τ.act_mul]⟩
  rw [Submonoid.coe_mul, hw₁, hw₂, (μ.commute_left_right _ _).eq]

/-- Over a surjection each frame is a moved product of frames. -/
theorem exists_act_frame_eq (μ : Pairing τ₁ τ₂ τ f) (hf : Function.Surjective f.1) (r : P) :
    ∃ p q u, τ.act (μ.frame p q) u = r := by
  obtain ⟨x, hx⟩ := hf (τ.proj r)
  obtain ⟨p, hp⟩ := τ₁.surjective_proj x.1
  obtain ⟨q, hq⟩ := τ₂.surjective_proj x.2
  obtain ⟨u, hu⟩ := τ.exists_act_eq (μ.frame p q) r (by rw [μ.proj_frame, hp, hq]; exact hx)
  exact ⟨p, q, u, hu⟩

/-- Sections are determined by their values on products of frames. -/
theorem section_ext (μ : Pairing τ₁ τ₂ τ f) (hf : Function.Surjective f.1)
    {c c' : τ.sectionAlgebra} (h : ∀ p q, c.1 (μ.frame p q) = c'.1 (μ.frame p q)) : c = c' :=
  Subtype.ext (funext fun r => by
    obtain ⟨p, q, u, rfl⟩ := μ.exists_act_frame_eq hf r
    rw [c.2.2.2.1, c'.2.2.2.1, h])

/-- **Descent to the target**: a family on pairs of frames that is continuous, compact, covariant
and vanishes at infinity is a section of the target. -/
theorem exists_section_frame_eq (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1)
    {F : P₁ → P₂ → H →L[ℂ] H} (hF : Continuous fun z : P₁ × P₂ => F z.1 z.2)
    (hc : ∀ p q, IsCompactOperator (F p q))
    (hl : ∀ p q (u : unitary (H₁ →L[ℂ] H₁)), F (τ₁.act p u) q =
      star (μ.left (u : H₁ →L[ℂ] H₁)) * F p q * μ.left (u : H₁ →L[ℂ] H₁))
    (hr : ∀ p q (v : unitary (H₂ →L[ℂ] H₂)), F p (τ₂.act q v) =
      star (μ.right (v : H₂ →L[ℂ] H₂)) * F p q * μ.right (v : H₂ →L[ℂ] H₂))
    (h₀ : ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ p q, τ.proj (μ.frame p q) ∉ K → ‖F p q‖ < ε) :
    ∃ c : τ.sectionAlgebra, ∀ p q, c.1 (μ.frame p q) = F p q := by
  have key : ∀ {p p' q q'} {u u' : unitary (H →L[ℂ] H)},
      τ.act (μ.frame p q) u = τ.act (μ.frame p' q') u' →
      star (u : H →L[ℂ] H) * F p q * u = star (u' : H →L[ℂ] H) * F p' q' * u' := by
    intro p p' q q' u u' h
    have hx := congrArg τ.proj h
    rw [τ.proj_act, τ.proj_act, μ.proj_frame, μ.proj_frame] at hx
    have hx' := hf.injective hx
    obtain ⟨a, rfl⟩ := τ₁.exists_act_eq p p' (congrArg Prod.fst hx')
    obtain ⟨b, rfl⟩ := τ₂.exists_act_eq q q' (congrArg Prod.snd hx')
    obtain ⟨w, hw, hwf⟩ := μ.exists_frame_act p q a b
    rw [hwf, τ.act_mul] at h
    obtain ⟨z, hz⟩ := (τ.act_eq_act_iff _ _ _).1 h
    rw [star_mul_mul_eq_of_eq_smul hz, hl, hr, Submonoid.coe_mul, hw,
      (μ.commute_left_right _ _).eq]
    simp only [star_mul, mul_assoc]
  let c : P → H →L[ℂ] H := fun r =>
    star ((μ.exists_act_frame_eq hf.surjective r).choose_spec.choose_spec.choose : H →L[ℂ] H) *
      F (μ.exists_act_frame_eq hf.surjective r).choose
        (μ.exists_act_frame_eq hf.surjective r).choose_spec.choose *
      (μ.exists_act_frame_eq hf.surjective r).choose_spec.choose_spec.choose
  have hcr : ∀ p q (u : unitary (H →L[ℂ] H)),
      c (τ.act (μ.frame p q) u) = star (u : H →L[ℂ] H) * F p q * u := fun p q u =>
    key (μ.exists_act_frame_eq hf.surjective _).choose_spec.choose_spec.choose_spec
  have hcf : ∀ p q, c (μ.frame p q) = F p q := fun p q => by
    simpa [τ.act_one] using hcr p q 1
  refine ⟨⟨c, continuous_iff_continuousAt.2 fun r₀ => ?_, fun r => ?_, fun r u => ?_,
    fun ε hε => ?_⟩, hcf⟩
  · -- near a frame the values come from local sections of the factors
    let e := hf.homeomorph f.1
    obtain ⟨U₁, hU₁, hx₁, σ₁, hσ₁, hσ₁'⟩ := τ₁.exists_section (e.symm (τ.proj r₀)).1
    obtain ⟨U₂, hU₂, hx₂, σ₂, hσ₂, hσ₂'⟩ := τ₂.exists_section (e.symm (τ.proj r₀)).2
    obtain ⟨U, hU, hx, φ, hφ₁, hφ₂⟩ := τ.exists_trivialization (τ.proj r₀)
    let V : Set X := U ∩ e.symm ⁻¹' (U₁ ×ˢ U₂)
    have hV : IsOpen V := hU.inter ((hU₁.prod hU₂).preimage e.symm.continuous)
    have hr₀ : r₀ ∈ τ.proj ⁻¹' V := ⟨hx, hx₁, hx₂⟩
    refine ContinuousOn.continuousAt ?_
      ((hV.preimage τ.continuous_proj).mem_nhds hr₀)
    rw [continuousOn_iff_continuous_domRestrict]
    let W := ↥(τ.proj ⁻¹' V)
    let sp : W → P₁ := fun r => σ₁ (e.symm (τ.proj r.1)).1
    let sq : W → P₂ := fun r => σ₂ (e.symm (τ.proj r.1)).2
    have hey : Continuous fun r : W => e.symm (τ.proj r.1) :=
      e.symm.continuous.comp (τ.continuous_proj.comp continuous_subtype_val)
    have hsp : Continuous sp :=
      hσ₁.comp_continuous (continuous_fst.comp hey) fun r => r.2.2.1
    have hsq : Continuous sq :=
      hσ₂.comp_continuous (continuous_snd.comp hey) fun r => r.2.2.2
    have hproj : ∀ r : W, τ.proj (μ.frame (sp r) (sq r)) = τ.proj r.1 := fun r => by
      rw [μ.proj_frame, hσ₁' _ r.2.2.1, hσ₂' _ r.2.2.2]
      exact e.apply_symm_apply (τ.proj r.1)
    have hmem : ∀ r : W, μ.frame (sp r) (sq r) ∈ τ.proj ⁻¹' U := fun r => by
      rw [Set.mem_preimage, hproj r]
      exact r.2.1
    have hψ : Continuous fun r : W => (φ ⟨r.1, r.2.1⟩).2 :=
      continuous_snd.comp (φ.continuous.comp (continuous_subtype_val.subtype_mk _))
    have hψ₀ : Continuous fun r : W => (φ ⟨_, hmem r⟩).2 :=
      continuous_snd.comp (φ.continuous.comp
        ((μ.continuous_frame.comp (hsp.prodMk hsq)).subtype_mk _))
    refine (Frame.continuous_apply_comp hψ (Frame.continuous_inverse_apply hψ₀
      (hF.comp (hsp.prodMk hsq)) fun r => hc _ _)
      fun r => Frame.isCompactOperator_inverse _ (hc _ _)).congr fun r => ?_
    obtain ⟨u, hu⟩ := τ.exists_act_eq _ r.1 (hproj r)
    have hm : τ.act (μ.frame (sp r) (sq r)) u ∈ τ.proj ⁻¹' U := by
      rw [hu]
      exact r.2.1
    have hrr : (⟨τ.act (μ.frame (sp r) (sq r)) u, hm⟩ : τ.proj ⁻¹' U) = ⟨r.1, r.2.1⟩ :=
      Subtype.ext hu
    rw [Set.domRestrict_apply, show c r.1 = c (τ.act (μ.frame (sp r) (sq r)) u) by rw [hu], hcr,
      show (φ ⟨r.1, r.2.1⟩).2 = (φ ⟨_, hm⟩).2 by rw [hrr], hφ₂ ⟨_, hmem r⟩ u hm, Frame.act_apply,
      Frame.apply_inverse]
    rfl
  · obtain ⟨p, q, u, rfl⟩ := μ.exists_act_frame_eq hf.surjective r
    rw [hcr]
    exact ((hc p q).clm_comp (star (u : H →L[ℂ] H))).comp_clm (u : H →L[ℂ] H)
  · obtain ⟨p, q, v, rfl⟩ := μ.exists_act_frame_eq hf.surjective r
    rw [τ.act_mul, hcr, hcr, Submonoid.coe_mul, star_mul]
    simp only [mul_assoc]
  · obtain ⟨K, hK, hFK⟩ := h₀ ε hε
    refine ⟨K, hK, fun r hr' => ?_⟩
    obtain ⟨p, q, u, rfl⟩ := μ.exists_act_frame_eq hf.surjective r
    rw [τ.proj_act] at hr'
    rw [hcr, CStarRing.norm_mul_coe_unitary, ← Unitary.coe_star, CStarRing.norm_coe_unitary_mul]
    exact hFK p q hr'

end CompactOperatorBundle.Pairing

end KTheory
