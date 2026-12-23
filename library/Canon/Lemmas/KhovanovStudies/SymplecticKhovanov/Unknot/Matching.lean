/-
The Lagrangian of one arc is the real sphere of the quadric.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Nested.Lagrangian
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.Unknot.Slice

/-!
# One arc

For one arc the Lagrangian of the matching is the sphere of Hermitian matrices in the fibre of the
slice.

## Main results

* `KhovanovStudies.SymplecticKhovanov.isNestedMatchingLagrangian_one_iff`.
-/

open Set EmbeddedKahler SymplecticKhovanov
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace KhovanovStudies.SymplecticKhovanov

/-- The fibres over the collision of the ends of one arc. -/
theorem fibre_collision_one (μ : Fin (2 * (0 + 1)) → ℝ) (s : ℝ) :
    fibre (0 + 1) (collision (nestedArcs μ) s) =
      quadric (E := Slice 1) adjointMap (((1 - s) ^ 2 * ((μ 0 - μ 1) ^ 2 / 2) : ℝ) : ℂ) := by
  have h : ∀ r, nestedArcs μ 0 r = μ 0 + (μ 1 - μ 0) * (r + arch r * Complex.I) := fun r => rfl
  have h' : arch (s / 2 + (1 : ℕ) * (1 - s)) = arch (s / 2 + (0 : ℕ) * (1 - s)) := by
    rw [← FurtherTheory.SymplecticKhovanov.arch_symm]
    congr 1
    push_cast
    ring
  refine (fibre_one _).trans (congrArg (quadric (E := Slice 1) adjointMap) ?_)
  have h0 : collision (nestedArcs μ) s 0 = nestedArcs μ 0 (s / 2 + (0 : ℕ) * (1 - s)) := rfl
  have h1 : collision (nestedArcs μ) s 1 = nestedArcs μ 0 (s / 2 + (1 : ℕ) * (1 - s)) := rfl
  rw [h0, h1, h, h, h']
  push_cast
  ring

/-- For one arc the Lagrangian of no arc is not moved. -/
theorem lociPath_one (δ : Fin (0 + 1) → ℝ → ℂ) (s : ℝ) : lociPath δ s = {0} := by
  have : IsEmpty (Fin (2 * 0)) := Fin.isEmpty'
  rw [lociPath]
  simp [doubleLocus_zero]

/-- Transport of real spheres along the quadrics of the slice of one arc. -/
theorem image_transport_realSphere {r : ℝ} (hr : 0 < r) {F : ℝ → Set (Slice 1)} {s₀ : ℝ}
    (h0 : 0 ≤ s₀) (h1 : s₀ < 1)
    (hF : ∀ t, F t = quadric (E := Slice 1) adjointMap (((1 - s₀ * (1 - t)) ^ 2 * r : ℝ) : ℂ))
    {c σ : ℝ} {U : Slice 1 → ℝ → Slice 1} (hU : IsRescaledTransport F c σ U)
    (hc : ∀ y ∈ realSphere (E := Slice 1) adjointMap ((1 - s₀) ^ 2 * r), ‖y‖ ^ 2 / 4 ≤ c) :
    (fun y => U y (1 + σ)) '' realSphere (E := Slice 1) adjointMap ((1 - s₀) ^ 2 * r) =
      realSphere (E := Slice 1) adjointMap r := by
  have hJ := isConjugation_adjointMap
  have ha : 0 < 1 - s₀ := sub_pos.2 h1
  have key : ∀ y ∈ realSphere (E := Slice 1) adjointMap ((1 - s₀) ^ 2 * r),
      U y (1 + σ) = (((1 - s₀)⁻¹ : ℝ) : ℂ) • y := fun y hy => by
    have hyF : y ∈ F 0 := by
      rw [hF, sub_zero, mul_one]
      exact hy.2
    have hy0 := hU.start y hyF (hc y hy)
    have hl := hU.isLiouvilleLine y hyF (hc y hy)
    have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (1 - s₀ * (1 - t)) ^ 2 * r := fun t ht =>
      mul_pos (pow_pos (by nlinarith [ht.1, ht.2]) 2) hr
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => (1 - s₀ * (1 - t)) ^ 2 * r)
        (2 * (1 - s₀ * (1 - t)) * s₀ * r) (Icc 0 1) t := fun t _ =>
      ((((((hasDerivAt_id t).const_sub 1).const_mul s₀).const_sub 1).pow 2).mul_const r
        |>.congr_deriv (by simp)).hasDerivWithinAt
    have e1 := hJ.eq_smul_of_isTransportLine (hU.isTransportLine y hyF (hc y hy)) zero_lt_one
      (fun t _ => hF t) hd (by fun_prop) hpos (by rw [hy0]; exact hy.1) 1 ⟨zero_le_one, le_rfl⟩
    rw [hy0, sub_self, mul_zero, sub_zero, one_pow, one_mul, mul_one,
      show r / ((1 - s₀) ^ 2 * r) = (1 - s₀)⁻¹ ^ 2 by field_simp,
      Real.sqrt_sq (inv_nonneg.2 ha.le)] at e1
    have hF1 : F 1 = quadric (E := Slice 1) adjointMap (r : ℂ) := by simp [hF]
    rw [hF1] at hl
    have e2 := hJ.eq_smul_of_isTransportLine (isTransportLine_of_isLiouvilleLine hl)
      (lt_add_of_pos_right 1 hU.rescaling_pos) (fun _ _ => rfl) (ρ := fun _ => r) (ρ' := fun _ => 0)
      (fun t _ => hasDerivWithinAt_const t _ r) continuousOn_const (fun _ _ => hr)
      (by rw [e1, hJ.map_real_smul, hy.1]) (1 + σ) ⟨by linarith [hU.rescaling_pos], le_rfl⟩
    rw [div_self hr.ne', Real.sqrt_one, Complex.ofReal_one, one_smul, e1] at e2
    exact e2
  rw [image_congr key]
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨by rw [hJ.map_real_smul, hy.1], ?_⟩
    rw [hJ.quad_smul, hy.2]
    push_cast
    have : ((1 - s₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    push_cast at this
    field_simp
  · intro hz
    refine ⟨((1 - s₀ : ℝ) : ℂ) • z, ⟨by rw [hJ.map_real_smul, hz.1], ?_⟩, ?_⟩
    · rw [hJ.quad_smul, hz.2]; push_cast; ring
    · rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ha.ne', Complex.ofReal_one, one_smul]

/-- Rescaled transport along a constant path fixes a real sphere. -/
theorem eq_self_of_isRescaledTransport {r : ℝ} (hr : 0 < r) {c σ : ℝ} {U : Slice 1 → ℝ → Slice 1}
    (hU : IsRescaledTransport (fun _ => quadric (E := Slice 1) adjointMap (r : ℂ)) c σ U)
    {y : Slice 1} (hy : y ∈ realSphere (E := Slice 1) adjointMap r) (hc : ‖y‖ ^ 2 / 4 ≤ c) :
    ∀ s ∈ Icc 0 (1 + σ), U y s = y := fun s hs => by
  have hJ := isConjugation_adjointMap
  have h0 := hU.start y hy.2 hc
  have key : ∀ {a b τ : ℝ}, a < b → IsTransportLine
      (fun _ => quadric (E := Slice 1) adjointMap (r : ℂ)) τ (U y) (Icc a b) → U y a = y →
      ∀ s ∈ Icc a b, U y s = y := fun hab h ha s hs => by
    have h1 := hJ.eq_smul_of_isTransportLine h hab (fun _ _ => rfl) (ρ := fun _ => r)
      (ρ' := fun _ => 0) (fun t _ => hasDerivWithinAt_const t _ r) continuousOn_const
      (fun _ _ => hr) (by rw [ha, hy.1]) s hs
    rwa [div_self hr.ne', Real.sqrt_one, Complex.ofReal_one, one_smul, ha] at h1
  have h1 := key zero_lt_one (hU.isTransportLine y hy.2 hc) h0
  rcases le_total s 1 with h | h
  · exact h1 s ⟨hs.1, h⟩
  · exact key (lt_add_of_pos_right 1 hU.rescaling_pos)
      (isTransportLine_of_isLiouvilleLine (hU.isLiouvilleLine y hy.2 hc))
      (h1 1 (right_mem_Icc.2 zero_le_one)) s ⟨h, hs.2⟩

/-- The Lagrangians of one arc between `μ 0 < μ 1` are the sphere of Hermitian matrices in the
fibre. -/
theorem isNestedMatchingLagrangian_one_iff {μ : Fin (2 * 1) → ℝ} (hlt : μ 0 < μ 1)
    (L : Set (Slice 1)) :
    IsNestedMatchingLagrangian 1 μ L ↔
      L = realSphere (E := Slice 1) adjointMap ((μ 0 - μ 1) ^ 2 / 2) := by
  have hr : 0 < (μ 0 - μ 1) ^ 2 / 2 :=
    div_pos (pow_two_pos_of_ne_zero (sub_ne_zero.2 hlt.ne)) two_pos
  have key : ∀ L, IsNestedMatchingLagrangian 1 μ L →
      L = realSphere (E := Slice 1) adjointMap ((μ 0 - μ 1) ^ 2 / 2) := by
    rintro _ ⟨-, -, L', c, σ, U, s₀, V, c', σ', U', rfl, hU, hc, hs₀, hV, hU', hc', rfl⟩
    have h0 : ∀ y : Slice 0, extendByZero 0 y = 0 := fun y => Subtype.ext (PiLp.ext fun p => by
      simp [extendByZero])
    have hend : (fun y => U (extendByZero 0 y) (1 + σ)) '' univ = {0} := by
      have h := (hU.isLiouvilleLine 0 (by rw [lociPath_one]; rfl)
        (by simpa using hU.level_pos.le) (1 + σ) ⟨by linarith [hU.rescaling_pos], le_rfl⟩).1
      rw [lociPath_one] at h
      simp only [h0, mem_singleton_iff.1 h]
      rw [image_univ, range_const]
    rw [hend] at hV
    obtain ⟨hs₁, -, -, -, rfl⟩ := hV
    have hvan := isConjugation_adjointMap.vanishingSet_eq_realSphere hr hs₁ fun s _ =>
      fibre_collision_one μ s
    rw [hvan] at hc' ⊢
    exact image_transport_realSphere hr hs₀ hs₁ (fun t => fibre_collision_one μ _) hU' hc'
  refine ⟨key L, fun h => ?_⟩
  obtain ⟨L', hL'⟩ := FurtherTheory.SymplecticKhovanov.exists_isNestedMatchingLagrangian
    (n := 1) (t := μ) (fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all)
  rwa [h, ← key L' hL']

end KhovanovStudies.SymplecticKhovanov

end
