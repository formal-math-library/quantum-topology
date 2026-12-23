/-
The points at infinity of a hyperbolic surface and its deck transformations.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Holonomy.Area
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Holonomy.Commute
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Holonomy.Plane
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Holonomy.Ray
import Canon.Lemmas.Teichmuller.ShearHolonomy

/-!
# Attracting points of deck transformations

Every deck transformation of a hyperbolic surface other than the identity has one attracting point
at infinity: that of a hyperbolic transformation, or the fixed point of a parabolic one.  Deck
transformations that share an attracting point commute.  If the surface has finite area, then the
attracting points lie on both sides of every geodesic between two of them.

## Main definitions and statements

* `GarsideBaxter.HigherTeichmuller.IsEnd`: the attracting point of an element.
* `GarsideBaxter.HigherTeichmuller.IsFreeRep`: a group as a discrete group of motions without fixed
  points.
* `GarsideBaxter.HigherTeichmuller.IsDeckRep`: a group as deck transformations of a surface.
* `GarsideBaxter.HigherTeichmuller.IsFreeRep.exists_isEnd`,
  `GarsideBaxter.HigherTeichmuller.IsFreeRep.crossValue_eq_zero`: existence and uniqueness.
* `GarsideBaxter.HigherTeichmuller.IsFreeRep.commute`
* `GarsideBaxter.HigherTeichmuller.IsDeckRep.hasSideEnd`
-/

open Set Filter Topology Teichmuller Matrix
open scoped UpperHalfPlane MatrixGroups

namespace GarsideBaxter.HigherTeichmuller

open Anosov

variable {Γ : Type*} [Group Γ] {ρ : Γ →* PSL(2, ℝ)} {γ δ : Γ} {v w : Fin 2 → ℝ} {M N : SL(2, ℝ)}

/-- The vector `v` spans the attracting fixed point at infinity of `ρ γ`, a hyperbolic or parabolic
element. -/
def IsEnd (ρ : Γ →* PSL(2, ℝ)) (γ : Γ) (v : Fin 2 → ℝ) : Prop :=
  v ≠ 0 ∧ ρ γ ≠ 1 ∧ ∃ (M : SL(2, ℝ)) (lam : ℝ), (M : PSL(2, ℝ)) = ρ γ ∧ 1 ≤ |lam| ∧
    (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = lam • v

/-- The attracting point is fixed by every lift. -/
theorem IsEnd.exists_mulVec (h : IsEnd ρ γ v) (hM : (M : PSL(2, ℝ)) = ρ γ) :
    ∃ lam : ℝ, 1 ≤ |lam| ∧ (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = lam • v := by
  obtain ⟨-, -, N, lam, hN, hlam, hv⟩ := h
  rcases sl2_mk_eq_mk_iff.1 (hM.trans hN.symm) with rfl | rfl
  · exact ⟨lam, hlam, hv⟩
  · exact ⟨-lam, by rwa [abs_neg], by
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_mulVec, hv, neg_smul]⟩

/-- Being an attracting point depends on the line of the vector alone. -/
theorem IsEnd.smul (h : IsEnd ρ γ v) {c : ℝ} (hc : c ≠ 0) : IsEnd ρ γ (c • v) := by
  obtain ⟨hv, h1, M, lam, hM, hlam, hMv⟩ := h
  exact ⟨smul_ne_zero hc hv, h1, M, lam, hM, hlam, by rw [mulVec_smul, hMv, smul_comm]⟩

/-- A conjugate attracts to the translate. -/
theorem IsEnd.conj (h : IsEnd ρ γ v) (hN : (N : PSL(2, ℝ)) = ρ δ) :
    IsEnd ρ (δ * γ * δ⁻¹) ((N : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) := by
  obtain ⟨hv, h1, M, lam, hM, hlam, hMv⟩ := h
  have hNM : ((N * M * N⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) = ρ (δ * γ * δ⁻¹) := by
    rw [map_mul, map_mul, map_inv, ← hN, ← hM]
    rfl
  refine ⟨mulVec_ne_zero N hv, fun h0 => h1 ?_, N * M * N⁻¹, lam, hNM, hlam, ?_⟩
  · rw [map_mul, map_mul, map_inv, mul_inv_eq_one] at h0
    exact mul_eq_left.1 h0
  · rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_right,
      Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_smul]

/-- In a coordinate with the attracting point at infinity, a curve that the transformation carries
along runs to infinity. -/
theorem IsEnd.tendsto_norm (h : IsEnd ρ γ v) (hM : (M : PSL(2, ℝ)) = ρ γ)
    (hfree : ∀ z : ℍ, M • z ≠ z) (hw : crossValue v w = 1) {u : ℝ → ℍ} (hu : Continuous u)
    (hMu : ∀ t, u (t + 1) = M • u t) :
    Tendsto (fun t => ‖(((ofColumns v w hw)⁻¹ • u t : ℍ) : ℂ)‖) atTop atTop := by
  obtain ⟨lam, hlam, hv⟩ := h.exists_mulVec hM
  set P := ofColumns v w hw
  have hPM : ∀ z : ℍ, P⁻¹ • M • z = (P⁻¹ * M * P) • P⁻¹ • z := fun z => by
    rw [← mul_smul, ← mul_smul, mul_inv_cancel_right]
  have h10 : (P⁻¹ * M * P) 1 0 = 0 := by
    rw [ofColumns_conj, hv]
    simp [crossValue]
    ring
  have h00 : (P⁻¹ * M * P) 0 0 = lam := by
    rw [ofColumns_conj, hv]
    simp only [crossValue] at hw
    simp [crossValue]
    linear_combination lam * hw
  refine tendsto_norm_orbit h10 (by rw [h00, ← sq_abs]; exact one_le_pow₀ hlam)
    (fun h2 h01 => hfree (P • UpperHalfPlane.I) ?_) ((continuous_const_smul _).comp hu)
    fun t => by rw [hMu, hPM]
  refine smul_left_cancel P⁻¹ (UpperHalfPlane.ext ?_)
  rw [hPM, smul_coe_of_lower_left_eq_zero h10, h2, h01]
  simp

/-- A curve that the transformation carries along runs to the attracting point. -/
theorem IsEnd.tendsto (h : IsEnd ρ γ v) (hM : (M : PSL(2, ℝ)) = ρ γ) (hfree : ∀ z : ℍ, M • z ≠ z)
    {u : ℝ → ℍ} (hu : Continuous u) (hMu : ∀ t, u (t + 1) = M • u t) :
    Tendsto (fun t => horoCayley (u t)) atTop (𝓝 (horoCentre (v 0, v 1))) := by
  obtain ⟨w, hw⟩ := exists_crossValue_eq_one h.1
  have hlim := tendsto_horoCayley_smul (ofColumns v w hw) (h.tendsto_norm hM hfree hw hu hMu)
  simp only [smul_inv_smul] at hlim
  exact hlim

/-- Matrices of a discrete group with a common eigenvector commute. -/
theorem commute_of_mulVec {Δ : Subgroup SL(2, ℝ)} [DiscreteTopology Δ] (hM : M ∈ Δ) (hN : N ∈ Δ)
    (hv : v ≠ 0) (h1 : crossValue v ((M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) = 0)
    (h2 : crossValue v ((N : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) = 0) : Commute M N := by
  obtain ⟨w, hw⟩ := exists_crossValue_eq_one hv
  refine commute_of_lowerLeft (P := ofColumns v w hw) hM hN ?_ ?_ <;> rwa [ofColumns_conj]

variable {X : Type*} [TopologicalSpace X]

/-- The homomorphism `ρ` identifies the group with a discrete group of motions of the hyperbolic
plane, by the matrices of `Δ`, that has no fixed points. -/
structure IsFreeRep (ρ : Γ →* PSL(2, ℝ)) (Δ : Subgroup SL(2, ℝ)) : Prop where
  /-- Different elements act differently. -/
  injective : Function.Injective ρ
  /-- The image is the group of the matrices. -/
  range_eq : ρ.range = Δ.map (QuotientGroup.mk' _)
  /-- The group is discrete. -/
  discreteTopology : DiscreteTopology Δ
  /-- The matrices have no fixed points. -/
  eq_one_or_eq_neg_one : ∀ {M : SL(2, ℝ)} {z : ℍ}, M ∈ Δ → M • z = z → M = 1 ∨ M = -1

namespace IsFreeRep

variable {Δ : Subgroup SL(2, ℝ)}

/-- Every element acts by a matrix of the group. -/
theorem exists_mem (h : IsFreeRep ρ Δ) (γ : Γ) : ∃ M ∈ Δ, (M : PSL(2, ℝ)) = ρ γ := by
  have : ρ γ ∈ ρ.range := ⟨γ, rfl⟩
  rwa [h.range_eq] at this

/-- The elements other than `1` have no fixed points. -/
theorem smul_ne (h : IsFreeRep ρ Δ) (hγ : γ ≠ 1) (hM : (M : PSL(2, ℝ)) = ρ γ) (z : ℍ) :
    M • z ≠ z := fun hz => hγ <| h.injective <| by
  obtain ⟨N, hN, hNγ⟩ := h.exists_mem γ
  have hNz : N • z = z := by
    rcases sl2_mk_eq_mk_iff.1 (hM.trans hNγ.symm) with rfl | rfl
    · exact hz
    · rwa [neg_smul_eq] at hz
  rw [map_one, ← hNγ]
  rcases h.eq_one_or_eq_neg_one hN hNz with rfl | rfl
  · rfl
  · exact sl2_mk_eq_mk_iff.2 (.inr rfl)

/-- The elements other than `1` have attracting points. -/
theorem exists_isEnd (h : IsFreeRep ρ Δ) (hγ : γ ≠ 1) : ∃ v, IsEnd ρ γ v := by
  obtain ⟨M, -, hM⟩ := h.exists_mem γ
  have ht : 4 ≤ (M 0 0 + M 1 1) ^ 2 := not_lt.1 fun ht =>
    (exists_fix_of_trace_sq_lt M ht).elim fun z => h.smul_ne hγ hM z
  have hdet := sl2_det M
  obtain ⟨lam, hlam, hroot⟩ : ∃ lam : ℝ, 1 ≤ |lam| ∧ lam ^ 2 - (M 0 0 + M 1 1) * lam + 1 = 0 := by
    set t := M 0 0 + M 1 1
    have hs := Real.sq_sqrt (sub_nonneg.2 ht)
    set s := Real.sqrt (t ^ 2 - 4)
    have hmul : |(t + s) / 2| * |(t - s) / 2| = 1 := by
      rw [← abs_mul, abs_eq zero_le_one]
      left
      linear_combination -hs / 4
    rcases le_total 1 |(t + s) / 2| with h1 | h1
    · exact ⟨_, h1, by linear_combination hs / 4⟩
    · exact ⟨(t - s) / 2, hmul.symm.trans_le (mul_le_of_le_one_left (abs_nonneg _) h1),
        by linear_combination hs / 4⟩
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2
    (show ((M : Matrix (Fin 2) (Fin 2) ℝ) - lam • 1).det = 0 by
      simp [Matrix.det_fin_two]
      linear_combination hroot + hdet)
  refine ⟨v, hv, fun h1 => hγ (h.injective (h1.trans (map_one ρ).symm)), M, lam, hM, hlam, ?_⟩
  rwa [sub_mulVec, sub_eq_zero, smul_mulVec, one_mulVec] at hv0

/-- The attracting point is unique. -/
theorem crossValue_eq_zero (h : IsFreeRep ρ Δ) (hv : IsEnd ρ γ v) (hw : IsEnd ρ γ w) :
    crossValue v w = 0 := by
  obtain ⟨M, -, hM⟩ := h.exists_mem γ
  have hfree := h.smul_ne (fun h1 => hv.2.1 (by rw [h1, map_one])) hM
  obtain ⟨u, hu, -, hMu⟩ := exists_orbit hfree .I
  have e := tendsto_nhds_unique (hv.tendsto hM hfree hu hMu) (hw.tendsto hM hfree hu hMu)
  rw [horoCentre, horoCentre, div_eq_div_iff
    (ofReal_add_ofReal_mul_I_ne_zero (w := (v 0, v 1)) (pair_ne_zero hv.1))
    (ofReal_add_ofReal_mul_I_ne_zero (w := (w 0, w 1)) (pair_ne_zero hw.1))] at e
  have e' := congrArg Complex.im e
  simp at e'
  rw [crossValue]
  linarith

/-- Elements with a common fixed point at infinity commute. -/
theorem commute (h : IsFreeRep ρ Δ) (hγ : IsEnd ρ γ v) (hN : (N : PSL(2, ℝ)) = ρ δ)
    (h0 : crossValue v ((N : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) = 0) : Commute γ δ := by
  have := h.discreteTopology
  obtain ⟨M, hM, hMγ⟩ := h.exists_mem γ
  obtain ⟨L, hL, hLδ⟩ := h.exists_mem δ
  obtain ⟨lam, -, hv⟩ := hγ.exists_mulVec hMγ
  have hc : Commute M L := by
    refine commute_of_mulVec hM hL hγ.1 ?_ ?_
    · rw [hv]
      simp [crossValue]
      ring
    · rcases sl2_mk_eq_mk_iff.1 (hN.trans hLδ.symm) with rfl | rfl
      · exact h0
      · rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_mulVec] at h0
        show crossValue v ((L : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) = 0
        simp only [crossValue, Pi.neg_apply] at h0 ⊢
        linarith
  refine h.injective ?_
  rw [map_mul, map_mul, ← hMγ, ← hLδ]
  exact congrArg QuotientGroup.mk hc.eq

/-- The frame of two vectors. -/
theorem crossValue_inv_smul (hvw : crossValue v w ≠ 0) :
    crossValue v ((crossValue v w)⁻¹ • w) = 1 := by
  rw [← inv_mul_cancel₀ hvw]
  simp only [crossValue, Pi.smul_apply, smul_eq_mul]
  ring

/-- On one side of the geodesic from the attracting point `v` of `γ` to the attracting point `w` of
`δ`, the right one for `v = ∞` and `w = 0`, lies an attracting point of a conjugate of one of the
two. -/
def HasSideEnd (ρ : Γ →* PSL(2, ℝ)) (γ δ : Γ) (v w : Fin 2 → ℝ) : Prop :=
  ∃ α ε u, (ε = γ ∨ ε = δ) ∧ IsEnd ρ (α * ε * α⁻¹) u ∧
    0 < crossValue v w * (crossValue u w * crossValue v u)

/-- A matrix that carries an end of the geodesic to the side, in the frame of the two ends. -/
theorem hasSideEnd_of_mem (h : IsFreeRep ρ Δ) (hγ : IsEnd ρ γ v) (hδ : IsEnd ρ δ w)
    (hvw : crossValue v w ≠ 0) {P g : SL(2, ℝ)} (hP : P = ofColumns _ _ (crossValue_inv_smul hvw))
    (hg : g ∈ Δ) (hpos : 0 < (P⁻¹ * g * P) 0 0 * (P⁻¹ * g * P) 1 0 ∨
      0 < (P⁻¹ * g * P) 0 1 * (P⁻¹ * g * P) 1 1) : HasSideEnd ρ γ δ v w := by
  obtain ⟨α, hα⟩ : (g : PSL(2, ℝ)) ∈ ρ.range := h.range_eq ▸ ⟨g, hg, rfl⟩
  rw [hP, ofColumns_conj] at hpos
  unfold HasSideEnd
  set D := crossValue v w
  rcases hpos with hpos | hpos
  · refine ⟨α, γ, _, .inl rfl, hγ.conj hα.symm, (mul_pos (sq_pos_of_ne_zero hvw) hpos).trans_eq ?_⟩
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, crossValue,
      Pi.smul_apply, smul_eq_mul]
    field_simp
  · refine ⟨α, δ, _, .inr rfl, hδ.conj hα.symm,
      (mul_pos (pow_pos (sq_pos_of_ne_zero hvw) 2) hpos).trans_eq ?_⟩
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, crossValue,
      Pi.smul_apply, smul_eq_mul, mulVec_smul]
    field_simp

end IsFreeRep

/-- The homomorphism `ρ` identifies the group with the deck transformations, by matrices of `Δ`, of
the complete hyperbolic metric of finite area with universal covering `p`. -/
structure IsDeckRep (ρ : Γ →* PSL(2, ℝ)) (Δ : Subgroup SL(2, ℝ)) (p : ℍ → X) : Prop extends
    IsFreeRep ρ Δ where
  /-- The matrices act on the universal covering. -/
  isUniformization : IsUniformization Δ p
  /-- The surface has finite area. -/
  isFiniteArea : IsFiniteAreaUniformization p

namespace IsDeckRep

variable {Δ : Subgroup SL(2, ℝ)} {p : ℍ → X}

/-- The group of deck transformations of a uniformisation of finite area. -/
theorem of_isUniformization (hi : Function.Injective ρ) (hr : ρ.range = Δ.map (QuotientGroup.mk' _))
    (hΔ : IsUniformization Δ p) (hp : IsFiniteAreaUniformization p) : IsDeckRep ρ Δ p :=
  ⟨⟨hi, hr, hΔ.1, fun hM hz => hΔ.eq_one_or_eq_neg_one hM hz⟩, hΔ, hp⟩

/-- **The attracting points on both sides of a geodesic.**  The two points are the ends of a
geodesic; a conjugate of one of the elements attracts to a point strictly on a given side. -/
theorem hasSideEnd (h : IsDeckRep ρ Δ p) (hγ : IsEnd ρ γ v) (hδ : IsEnd ρ δ w)
    (hvw : crossValue v w ≠ 0) : IsFreeRep.HasSideEnd ρ γ δ v w := by
  obtain ⟨g, hg, hpos⟩ := exists_mem_mul_pos h.isUniformization h.isFiniteArea _
  exact h.hasSideEnd_of_mem hγ hδ hvw rfl hg hpos

end IsDeckRep

end GarsideBaxter.HigherTeichmuller
