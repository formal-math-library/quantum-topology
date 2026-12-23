import Canon.Lemmas.NegativeDefiniteFilling.LoopSurgery.Positivity
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.PositivePath
import Mathlib.RingTheory.TotallySplit

/-!
# Paths of positive structures

Positivity of complex structures of `ℝ³ × ℝ` is preserved along paths, and two families of
positive structures whose vectors `upright M` are homotopic without zeros are joined by a family
of positive structures, through the standard structures of the directions.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.isPositiveTubeMap_of_preconnected`:
  positivity along a connected family.
* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.exists_path_of_upright`: the path between
  two families. -/

open Set Function Metric Module

open scoped unitInterval Manifold

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery

open _root_.FloerAnalysis _root_.FloerAnalysis.LoopSurgery

@[reducible] private def E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {M : TubeVector →L[ℝ] TubeVector}

/-- The quadruples of a structure have one sign, and not all are degenerate. -/
theorem exists_sign_quadruple (hsq : ∀ v, M (M v) = -v) : ∃ k : ℝ, k ≠ 0 ∧
    (∀ v w, 0 ≤ k * tubeBasis.det ![v, M v, w, M w]) ∧
      ∃ v w, k * tubeBasis.det ![v, M v, w, M w] ≠ 0 := by
  obtain ⟨c, hc1, hc3⟩ := exists_quadruple_basis (J := M.toLinearMap)
    (by simp : finrank ℝ TubeVector = 4) hsq
  have hne : tubeBasis.det c ≠ 0 := (tubeBasis.isUnit_det c).ne_zero
  refine ⟨tubeBasis.det c, hne, fun v w => ?_, c 0, c 2, ?_⟩
  · have e : tubeBasis.det ![v, M v, w, M w] = tubeBasis.det c * c.det ![v, M v, w, M w] := by
      conv_lhs => rw [AlternatingMap.eq_smul_basis_det c tubeBasis.det]
      rfl
    rw [e, ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) (det_quadruple_nonneg (J := M.toLinearMap) hsq c hc1 hc3 v w)
  · rw [show (![c 0, M (c 0), c 2, M (c 2)] : Fin 4 → _) = c from funext fun i => by
      fin_cases i <;> simp [hc1, hc3]]
    exact mul_ne_zero hne hne

/-- A structure is positive when one quadruple is. -/
theorem isPositiveTubeMap_iff_exists_pos (hsq : ∀ v, M (M v) = -v) :
    IsPositiveTubeMap M ↔ ∃ v w, 0 < tubeBasis.det ![v, M v, w, M w] := by
  obtain ⟨k, hk, hnn, v, w, hne⟩ := exists_sign_quadruple hsq
  refine ⟨fun h => ⟨v, w, lt_of_le_of_ne (h v w) fun h0 => hne (by rw [← h0, mul_zero])⟩,
    fun ⟨a, b, hab⟩ a' b' => ?_⟩
  exact nonneg_of_mul_nonneg_right (hnn a' b')
    (lt_of_le_of_ne (nonneg_of_mul_nonneg_left (hnn a b) hab) hk.symm)

/-- **Positivity is preserved along a connected family of structures.** -/
theorem isPositiveTubeMap_of_preconnected {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    {G : Z → TubeVector →L[ℝ] TubeVector} (hG : Continuous G) (hsq : ∀ z v, G z (G z v) = -v)
    {z₀ : Z} (h₀ : IsPositiveTubeMap (G z₀)) (z : Z) : IsPositiveTubeMap (G z) := by
  let P : Set Z := {z | ∃ v w, 0 < tubeBasis.det ![v, G z v, w, G z w]}
  let N : Set Z := {z | ∃ v w, tubeBasis.det ![v, G z v, w, G z w] < 0}
  have hc : ∀ v w, Continuous fun z => tubeBasis.det ![v, G z v, w, G z w] := fun v w => by
    refine (Manifold.continuous_basis_det tubeBasis).comp (continuous_pi fun i => ?_)
    fin_cases i
    exacts [continuous_const, hG.clm_apply continuous_const, continuous_const,
      hG.clm_apply continuous_const]
  have hP : IsOpen P := by
    simp only [P, ofPred_exists]
    exact isOpen_iUnion fun v => isOpen_iUnion fun w => isOpen_lt continuous_const (hc v w)
  have hN : IsOpen N := by
    simp only [N, ofPred_exists]
    exact isOpen_iUnion fun v => isOpen_iUnion fun w => isOpen_lt (hc v w) continuous_const
  have hcompl : Pᶜ = N := by
    ext z
    refine ⟨fun hz => ?_, fun ⟨v, w, hvw⟩ hzP => ?_⟩
    · obtain ⟨k, -, -, v, w, hne⟩ := exists_sign_quadruple (hsq z)
      exact ⟨v, w, lt_of_le_of_ne (not_lt.1 fun h => hz ⟨v, w, h⟩) fun h0 => hne (by rw [h0, mul_zero])⟩
    · exact absurd (((isPositiveTubeMap_iff_exists_pos (hsq z)).2 hzP) v w) (not_le.2 hvw)
  have hclopen : IsClopen P := ⟨⟨hcompl ▸ hN⟩, hP⟩
  have := (hclopen.eq_univ ⟨z₀, (isPositiveTubeMap_iff_exists_pos (hsq z₀)).1 h₀⟩).ge (mem_univ z)
  exact (isPositiveTubeMap_iff_exists_pos (hsq z)).2 this

/-- **Two families of positive structures with homotopic upright vectors are joined by one of
positive structures.** -/
theorem exists_path_of_upright {Z : Type*} [TopologicalSpace Z]
    {M₀ M₁ : Z → TubeVector →L[ℝ] TubeVector} (h₀ : Continuous M₀) (h₁ : Continuous M₁)
    (hsq₀ : ∀ z v, M₀ z (M₀ z v) = -v) (hsq₁ : ∀ z v, M₁ z (M₁ z v) = -v)
    (hpos₀ : ∀ z, IsPositiveTubeMap (M₀ z)) (hpos₁ : ∀ z, IsPositiveTubeMap (M₁ z))
    {F : I × Z → E3} (hF : Continuous F) (hF0 : ∀ p, F p ≠ 0)
    (hF₀ : ∀ z, F (0, z) = upright (M₀ z)) (hF₁ : ∀ z, F (1, z) = upright (M₁ z)) :
    ∃ G : ℝ → Z → TubeVector →L[ℝ] TubeVector, Continuous (uncurry G) ∧
      (∀ s z v, G s z (G s z v) = -v) ∧ (∀ s z, IsPositiveTubeMap (G s z)) ∧
      (∀ z, G 0 z = M₀ z) ∧ ∀ z, G 1 z = M₁ z := by
  let lift : ∀ M : Z → TubeVector →L[ℝ] TubeVector, Continuous M → (∀ z v, M z (M z v) = -v) →
      C(Z, TubeStructure) := fun M hM hsq =>
    ⟨fun z => ⟨M z, ContinuousLinearMap.ext fun v => by simp [hsq z v]⟩, hM.subtype_mk _⟩
  let d : C(I × Z, sphere (0 : E3) 1) :=
    ⟨fun p => ⟨‖F p‖⁻¹ • F p, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hF0 p))⟩,
      ((hF.norm.inv₀ fun p => norm_ne_zero_iff.2 (hF0 p)).smul hF).subtype_mk _⟩
  let e : I → C(Z, sphere (0 : E3) 1) := fun t => d.comp ⟨fun z => (t, z), by fun_prop⟩
  have hm : (e 0).Homotopic (e 1) := ⟨⟨d, fun _ => rfl, fun _ => rfl⟩⟩
  have ha := homotopic_standardStructure_direction (M := lift M₀ h₀ hsq₀) hpos₀ (e := e 0)
    fun z => by
      show ‖F (0, z)‖⁻¹ • F (0, z) = direction (M₀ z)
      rw [hF₀]; rfl
  have hb := homotopic_standardStructure_direction (M := lift M₁ h₁ hsq₁) hpos₁ (e := e 1)
    fun z => by
      show ‖F (1, z)‖⁻¹ • F (1, z) = direction (M₁ z)
      rw [hF₁]; rfl
  obtain ⟨H⟩ := ha.trans (((ContinuousMap.Homotopic.refl sphereStructure).comp hm).trans hb.symm)
  have hG : Continuous fun p : ℝ × Z => (H (projIcc 0 1 zero_le_one p.1, p.2)).1 :=
    continuous_subtype_val.comp (H.continuous.comp
      ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd))
  have hsq : ∀ (s : ℝ) z v, (H (projIcc 0 1 zero_le_one s, z)).1
      ((H (projIcc 0 1 zero_le_one s, z)).1 v) = -v := fun s z v => by
    simpa using congrArg (fun J : TubeVector →L[ℝ] TubeVector => J v)
      (H (projIcc 0 1 zero_le_one s, z)).2
  refine ⟨fun s z => (H (projIcc 0 1 zero_le_one s, z)).1, hG, hsq, fun s z => ?_, fun z => ?_,
    fun z => ?_⟩
  · refine isPositiveTubeMap_of_preconnected (G := fun s => (H (projIcc 0 1 zero_le_one s, z)).1)
      (hG.comp (continuous_id.prodMk continuous_const)) (fun s => hsq s z) (z₀ := 0) ?_ s
    rw [projIcc_left]
    exact (congrArg Subtype.val (H.apply_zero z)) ▸ hpos₀ z
  · show (H (projIcc 0 1 zero_le_one 0, z)).1 = M₀ z
    rw [projIcc_left]
    exact congrArg Subtype.val (H.apply_zero z)
  · show (H (projIcc 0 1 zero_le_one 1, z)).1 = M₁ z
    rw [projIcc_right]
    exact congrArg Subtype.val (H.apply_one z)

end FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery

end
