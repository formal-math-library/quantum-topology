import Canon.Lemmas.FurtherNotions.TensorCat.NormalisedSolution
import Canon.Lemmas.Semisimple.Fusion
import Canon.Lemmas.TensorCat.CStar.OrthogonalSum
import Canon.Lemmas.TensorCat.ExactPairingSum
import Canon.Lemmas.TensorCat.SimpleDual
import Canon.Lemmas.TensorCat.Unitarise.SemisimpleCStar
import Canon.TensorCat.UnitaryDimension

/-!
# The unitary dimension in C*-tensor categories

* `FurtherNotions.UnitaryDimension.eq_of_isUnitaryDim`: an object has at most one unitary dimension.
* `FurtherNotions.UnitaryDimension.one_le_of_isUnitaryDim`: it is at least `1` on non-zero objects.
* `FurtherNotions.UnitaryDimension.exists_isUnitaryDim`: in a rigid C*-tensor category with simple unit
  every object has one.
-/

universe v u

namespace FurtherNotions.UnitaryDimension

open CategoryTheory MonoidalCategory TensorCat DaggerCategory NormalisedSolution

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C]

/-- An object has at most one unitary dimension. -/
theorem eq_of_isUnitaryDim {X : C} {d d' : ℝ} (h : IsUnitaryDim X d) (h' : IsUnitaryDim X d') :
    d = d' := by
  obtain ⟨⟨hC, h1⟩, Y, P, n, S, T, w, v, Q, -, hε, hs, hw, -, hws, hv, hv0, -, hQ, hP⟩ := h
  obtain ⟨-, Y', P', n', S', T', w', v', Q', -, hε', hs', hw', -, hws', hv', hv0', -, hQ', hP'⟩ := h'
  have hone : 𝟙 (𝟙_ C) ≠ 0 := id_ne_zero_of_bijective_algebraMap h1
  choose c hc using fun i => exists_smul_id_eq h1 (dagger (Q i).evaluation' ≫ (Q i).evaluation')
  choose c' hc' using fun i => exists_smul_id_eq h1 (dagger (Q' i).evaluation' ≫ (Q' i).evaluation')
  have e : (d : ℂ) = ∑ i, c i := by
    refine smul_id_injective ℂ hone ?_
    beta_reduce
    rw [← hε, ← comp_dagger_sum (fun i => dagger (Q i).evaluation') v w c
      (fun i => by rw [dagger_dagger, hc]) hv hv0 hw, ← hP, dagger_dagger]
  have e' : (d' : ℂ) = ∑ i, c' i := by
    refine smul_id_injective ℂ hone ?_
    beta_reduce
    rw [← hε', ← comp_dagger_sum (fun i => dagger (Q' i).evaluation') v' w' c'
      (fun i => by rw [dagger_dagger, hc']) hv' hv0' hw', ← hP', dagger_dagger]
  apply Complex.ofReal_injective
  rw [e, e']
  exact sum_eq_sum_of_isometries (fun i => (hs i).1) (fun i => (hs' i).1) w w' hw hw' hws hws' c c'
    fun i j f hf => norm_eq_of_hom hone (hs i).1 (hs' j).1 (hs i).2 (hs' j).2 hf (Q i) (Q' j)
      ((hQ i).trans (hc i).symm) (hc i).symm ((hQ' j).trans (hc' j).symm) (hc' j).symm

/-- The unitary dimension of a non-zero object is at least `1`. -/
theorem one_le_of_isUnitaryDim {X : C} (hX : 𝟙 X ≠ 0) {d : ℝ} (h : IsUnitaryDim X d) : 1 ≤ d := by
  obtain ⟨⟨hC, h1⟩, Y, P, n, S, T, w, v, Q, -, hε, hs, hw, -, hws, hv, hv0, -, hQ, hP⟩ := h
  have hone : 𝟙 (𝟙_ C) ≠ 0 := id_ne_zero_of_bijective_algebraMap h1
  have hc : ∀ i, ∃ c : ℝ, 1 ≤ c ∧
      dagger (Q i).evaluation' ≫ (Q i).evaluation' = (c : ℂ) • 𝟙 (𝟙_ C) := by
    intro i
    obtain ⟨c, hc⟩ := exists_smul_id_eq h1 (dagger (Q i).evaluation' ≫ (Q i).evaluation')
    obtain ⟨r, hr, rfl⟩ := exists_one_le_norm (hs i).1 (Q i) ((hQ i).trans hc.symm) hc.symm
    exact ⟨r, hr, hc.symm⟩
  choose c hc1 hc using hc
  have e : d = ∑ i, c i := by
    apply Complex.ofReal_injective
    refine smul_id_injective ℂ hone ?_
    beta_reduce
    rw [← hε, Complex.ofReal_sum, ← comp_dagger_sum (fun i => dagger (Q i).evaluation') v w
      (fun i => (c i : ℂ)) (fun i => by rw [dagger_dagger, hc]) hv hv0 hw, ← hP, dagger_dagger]
  obtain _ | n := n
  · refine absurd ?_ hX
    rw [← hws, Finset.univ_eq_empty, Finset.sum_empty]
  · rw [e]
    exact (hc1 0).trans (Finset.single_le_sum (fun i _ => zero_le_one.trans (hc1 i))
      (Finset.mem_univ 0))

section Existence

variable [IsTensor ℂ C] [IsCStarTensorCategory C]

omit [MonoidalCategory C] [IsTensor ℂ C] [IsCStarTensorCategory C] in
/-- A locally finite C*-category is semisimple. -/
theorem isSemisimple_of_isLocallyFinite [IsLocallyFinite ℂ C] [IsCStarCategory C] :
    IsSemisimple C :=
  let := IsLocallyFinite.toAbelian ℂ C
  isSemisimple_of_proper_dagger (fun _ _ f => IsCStarCategory.eq_zero_of_dagger_comp_self C f)
    (fun X => IsLocallyFinite.finite_hom (k := ℂ) X X) fun X p hp _ => by
      obtain ⟨Z, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split X p hp
      exact ⟨Z, i, r, hir, hri⟩

/-- A solution of the conjugate equations of an irreducible object can be rescaled to a normalised
one. -/
theorem exists_exactPairing_normalised {S T : C} (hS : 𝟙 S ≠ 0) (p : ExactPairing S T) :
    ∃ (q : ExactPairing S T) (c : ℝ), q.coevaluation' ≫ dagger q.coevaluation' =
        (c : ℂ) • 𝟙 (𝟙_ C) ∧ dagger q.evaluation' ≫ q.evaluation' = (c : ℂ) • 𝟙 (𝟙_ C) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨a, ha, h1⟩ := exists_nonneg_comp_dagger (IsTensor.unit_end (k := ℂ)) p.coevaluation'
  obtain ⟨b, hb, h2⟩ := exists_nonneg_comp_dagger (IsTensor.unit_end (k := ℂ))
    (dagger p.evaluation')
  rw [dagger_dagger] at h2
  have ha0 : 0 < a := ha.lt_of_ne' fun h => by
    rw [h, Complex.ofReal_zero, zero_smul] at h1
    refine letI := p; CategoryTheory.Semisimple.coevaluation_ne_zero S T hS ?_
    have h' := IsCStarCategory.eq_zero_of_dagger_comp_self C (dagger p.coevaluation')
      (by rw [dagger_dagger, h1])
    exact (dagger_eq_zero_iff _).1 h'
  have hb0 : 0 < b := hb.lt_of_ne' fun h => by
    rw [h, Complex.ofReal_zero, zero_smul] at h2
    exact letI := p; CategoryTheory.Semisimple.evaluation_ne_zero S T hS
      (IsCStarCategory.eq_zero_of_dagger_comp_self C _ h2)
  -- the factor `t` with `t² a = t⁻² b`
  obtain ⟨t, ht, hab⟩ : ∃ t : ℝ, 0 < t ∧ t * t * a = t⁻¹ * t⁻¹ * b := by
    refine ⟨Real.sqrt (Real.sqrt (b / a)), Real.sqrt_pos.2 (Real.sqrt_pos.2 (div_pos hb0 ha0)), ?_⟩
    have h := Real.mul_self_sqrt (Real.sqrt_nonneg (b / a))
    rw [← mul_inv, h]
    have h' := Real.mul_self_sqrt (div_nonneg hb ha)
    have h0 := Real.sqrt_pos.2 (div_pos hb0 ha0)
    field_simp
    rw [sq, h']
    field_simp
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  let q : ExactPairing S T :=
    { coevaluation' := (t : ℂ) • p.coevaluation'
      evaluation' := (t : ℂ)⁻¹ • p.evaluation'
      coevaluation_evaluation' := by
        rw [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
          Linear.comp_smul, Linear.comp_smul, smul_smul, mul_inv_cancel₀ htC, one_smul]
        exact p.coevaluation_evaluation'
      evaluation_coevaluation' := by
        rw [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
          Linear.comp_smul, Linear.comp_smul, smul_smul, mul_inv_cancel₀ htC, one_smul]
        exact p.evaluation_coevaluation' }
  refine ⟨q, t * t * a, ?_, ?_⟩
  · show ((t : ℂ) • p.coevaluation') ≫ dagger ((t : ℂ) • p.coevaluation') = _
    rw [dagger_smul, Linear.smul_comp, Linear.comp_smul, h1, Complex.conj_ofReal, smul_smul,
      smul_smul]
    push_cast
    rfl
  · show dagger ((t : ℂ)⁻¹ • p.evaluation') ≫ ((t : ℂ)⁻¹ • p.evaluation') = _
    rw [hab, dagger_smul, Linear.smul_comp, Linear.comp_smul, h2, map_inv₀, Complex.conj_ofReal,
      smul_smul, smul_smul]
    push_cast
    rfl

/-- In a rigid C*-tensor category with simple unit every object has a unitary dimension. -/
theorem exists_isUnitaryDim (X : C) : ∃ d : ℝ, IsUnitaryDim X d := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have : IsSemisimple C := isSemisimple_of_isLocallyFinite
  have : IsCStarCat C := IsCStarCategory.isCStarCat C
  obtain ⟨D⟩ := nonempty_isometricDecomposition X
  have hQ : ∀ j : D.J, ∃ (i : SimpleClass C) (q : ExactPairing (D.cls j).out i.out) (c : ℝ),
      q.coevaluation' ≫ dagger q.coevaluation' = (c : ℂ) • 𝟙 (𝟙_ C) ∧
        dagger q.evaluation' ≫ q.evaluation' = (c : ℂ) • 𝟙 (𝟙_ C) := by
    intro j
    obtain ⟨T, ⟨p⟩⟩ := IsMultitensor.exists_rightDual ℂ (D.cls j).out
    have hT : Simple T := IsMultitensor.simple_of_exactPairing ℂ (D.cls j).out T
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso T
    exact ⟨SimpleClass.mk T, exists_exactPairing_normalised (id_nonzero _)
      (exactPairingCongrRight (X := (D.cls j).out) e)⟩
  choose i Q c h1 h2 using hQ
  obtain ⟨Y, u, hu, hu0, hus⟩ := exists_isometries_of_simpleClass i
  let P : ExactPairing X Y := exactPairingOfSum (T := fun j => (D.cls j).out)
    (T' := fun j => (i j).out) D.v (fun j => dagger (D.v j)) u (fun j => dagger (u j))
    D.comp_dagger_self D.comp_dagger_of_ne D.sum_dagger_comp hu hu0 hus
  have hev : dagger P.evaluation' = ∑ j, dagger (Q j).evaluation' ≫ (u j ⊗ₘ D.v j) := by
    show dagger (sumEvaluation (fun j => dagger (D.v j)) (fun j => dagger (u j))) = _
    rw [sumEvaluation, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dagger_comp, IsCStarTensorCategory.dagger_tensorHom, dagger_dagger, dagger_dagger]
    rfl
  let e := (Fintype.equivFin D.J).symm
  refine ⟨∑ j, c j, ⟨inferInstance, IsTensor.unit_end⟩, Y, P, Fintype.card D.J,
    fun k => (D.cls (e k)).out, fun k => (i (e k)).out, fun k => D.v (e k), fun k => u (e k),
    fun k => Q (e k), ?_, ?_, fun k => ⟨bijective_algebraMap_end_of_simple' _,
      bijective_algebraMap_end_of_simple' _⟩, fun k => D.comp_dagger_self _,
    fun k l h => D.comp_dagger_of_ne _ _ (e.injective.ne h),
    (e.sum_comp fun j => dagger (D.v j) ≫ D.v j).trans D.sum_dagger_comp, fun k => hu _,
    fun k l h => hu0 _ _ (e.injective.ne h), (e.sum_comp fun j => dagger (u j) ≫ u j).trans hus,
    fun k => (h1 _).trans (h2 _).symm, hev.trans (e.sum_comp _).symm⟩
  · rw [Complex.ofReal_sum]
    exact comp_dagger_sum (fun j => (Q j).coevaluation') D.v u (fun j => (c j : ℂ)) h1
      D.comp_dagger_self D.comp_dagger_of_ne hu
  · rw [Complex.ofReal_sum, ← dagger_dagger P.evaluation', hev, dagger_dagger (∑ j, _)]
    exact comp_dagger_sum (fun j => dagger (Q j).evaluation') u D.v (fun j => (c j : ℂ))
      (fun j => by rw [dagger_dagger]; exact h2 j) hu hu0 D.comp_dagger_self

end Existence

end FurtherNotions.UnitaryDimension
