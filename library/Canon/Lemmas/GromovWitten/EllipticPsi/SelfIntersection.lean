/-
The self-intersection of the section of the universal torus.
-/
import Canon.Lemmas.GromovWitten.EllipticPsi.Crossing
import Canon.Lemmas.GromovWitten.EllipticPsi.ModulusNumber
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.Numbers

/-!
# The self-intersection of the section

The section of the space of tori with two marks over that of tori with one mark, given by attaching
a sphere at the mark, has the self-intersection `-1/24`: the cycle of four triangles in the section
is moved by points of the tori to one which meets the section once, with the negative orientation.

## Main results

* `GromovWitten.integral_pullback_sectionFst`.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Filter Topology
open StableMappingClass.Moduli ModuliIntersectionData

noncomputable section

namespace GromovWitten

variable {B : StableNodalCurve 0 3}
  {Θ₀ Θ₁ : C(stdSimplex ℝ (Fin 3) × unitInterval, StableNodalCurve.Moduli 1 2)}

/-- The cycle of tori with vanishing points is the image of a cycle in the section. -/
theorem exists_push_modulusCycle_eq (h₀ : ∀ p ∈ offCusps, Θ₀ p = formFamily B 1 p.2 p.1)
    (h₁ : ∀ p ∈ offCusps, Θ₁ p = formFamily B ![1, 1, -1] p.2 p.1) :
    ∃ f : C(stdSimplex ℝ (Fin 3), StableNodalCurve.Moduli 1 1),
      (∀ t : stdSimplex ℝ (Fin 3), 0 < formDet t → f t = torusClass (formModulus t) ![0]) ∧
        singularChainBoundary _ 2 (modulusCycle f) = 0 ∧
          singularChainPush 2 (sectionFst B) (modulusCycle f) = extensionCycle Θ₀ Θ₁ 0 := by
  have := t2Space 1 2
  have hfam : ∀ (η t : Fin 3 → ℝ),
      formFamily B η 0 t = sectionFst B (torusClass (formModulus t) ![0]) := fun η t =>
    if_pos (by simp)
  set f := forgetFst.comp (slice Θ₀ 0)
  have hf : ∀ t : stdSimplex ℝ (Fin 3), 0 < formDet t → f t = torusClass (formModulus t) ![0] :=
    fun t ht => by
      refine (congrArg forgetFst ((h₀ (t, 0) ht).trans (hfam _ _))).trans ?_
      exact forgetFst_sectionFst _
  have hs : ∀ {Θ : C(stdSimplex ℝ (Fin 3) × unitInterval, StableNodalCurve.Moduli 1 2)}
      {η : Fin 3 → ℝ}, (∀ p ∈ offCusps, Θ p = formFamily B η p.2 p.1) →
        (sectionFst B).comp f = slice Θ 0 := fun {Θ η} h => by
    refine DFunLike.coe_injective (Continuous.ext_on dense_forall_pos (map_continuous _)
      (map_continuous _) fun t ht => ?_)
    have hd := formDet_pos_of_pos ht
    rw [ContinuousMap.comp_apply, hf t hd]
    exact ((h (t, 0) hd).trans (hfam _ _)).symm
  refine ⟨f, hf, ?_, ?_⟩
  · have h := singularChainBoundary_push_eq_zero forgetFst
      (singularChainBoundary_extensionCycle h₀ h₁ 0)
    rwa [extensionCycle, ← (hs h₀).symm.trans (hs h₁), singularChainPush_triangleCycle] at h
  · rw [modulusCycle, singularChainPush_triangleCycle, extensionCycle, ← hs h₀, ← hs h₁]
    rfl

variable {T : singularCochain (StableNodalCurve.Moduli 1 2) ℂ 2}

/-- **The value on the cycle** of tori with points is minus that on a small positive disc. -/
theorem value_extensionCycle_one (hT : IsRelCocycleOn (range (sectionFst B)) univ T)
    (h₀ : ∀ p ∈ offCusps, Θ₀ p = formFamily B 1 p.2 p.1)
    (h₀' : ∀ p ∉ offCusps, p.2 = 1 → Θ₀ p ∉ range (sectionFst B))
    (h₁ : ∀ p ∈ offCusps, Θ₁ p = formFamily B ![1, 1, -1] p.2 p.1)
    (h₁' : ∀ p ∉ offCusps, p.2 = 1 → Θ₁ p ∉ range (sectionFst B)) {τ : ℂ} (hτ : 0 < τ.im) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1)
    {σ : (TopCat.toSSet.obj (TopCat.of (StableNodalCurve.Moduli 1 2))) _⦋2⦌}
    (hσ : IsDisc (fun z => collision₂ B ![(r : ℂ) * z, τ]) ![(τ - 1) / 2, -τ / 2, 1 / 2] σ) :
    Finsupp.linearCombination ℤ T (extensionCycle Θ₀ Θ₁ 1) = -T σ := by
  have hn := extension_notMem_range (fun i => by fin_cases i <;> simp) (by simp) h₁ h₁'
  have hz : ∀ g : Fin 3 → Fin 3, T (SingularSimplex.reindex g
      (SingularSimplex.ofMap (slice Θ₁ 1))) = 0 := fun g => hT.1 _ fun t => by
    rw [SingularSimplex.reindex, SingularSimplex.toMap_ofMap]
    exact ⟨mem_univ _, hn _⟩
  rw [extensionCycle, value_triangleCycle, SingularSimplex.reindex_reindex,
    SingularSimplex.reindex_reindex, hz, hz, ← SingularSimplex.reindex_id
      (SingularSimplex.ofMap (slice Θ₁ 1)), hz, value_eq_neg_of_isDisc hT h₀ h₀' hτ hr hr1 hσ]
  ring

/-- The triangle of the terms of the point is positive. -/
theorem isPositiveTriangle_terms {τ : ℂ} (hτ : 0 < τ.im) :
    IsPositiveTriangle ![(τ - 1) / 2, -τ / 2, 1 / 2] := by
  refine ⟨⟨fun _ => 1 / 3, fun _ => by norm_num, by norm_num [Fin.sum_univ_three], ?_⟩, ?_⟩
  · simp only [Fin.sum_univ_three, Matrix.cons_val]
    ring
  · simp
    linarith

variable [T2Space (StableNodalCurve.Moduli 1 1)] [CompactSpace (StableNodalCurve.Moduli 1 1)]
  [T2Space (StableNodalCurve.Moduli 1 2)] [CompactSpace (StableNodalCurve.Moduli 1 2)]
  {wX : StableNodalCurve.Moduli 1 1 → ℕ}
  {cX : StableNodalCurve.Moduli 1 1 → OrbifoldChart 1 (StableNodalCurve.Moduli 1 1)}
  {wY : StableNodalCurve.Moduli 1 2 → ℕ}
  {cY : StableNodalCurve.Moduli 1 2 → OrbifoldChart 2 (StableNodalCurve.Moduli 1 2)}

/-- **The self-intersection of the section is `-1/24`.** -/
theorem integral_pullback_sectionFst (hX : IsOrbifoldAtlas wX cX)
    (hwX : ∀ C : StableNodalCurve 1 1, C.nodes = 0 → wX (.mk C) = C.automorphismCount)
    (hlX : ∀ x, LiftsFamilies (cX x)) (hY : IsOrbifoldAtlas wY cY)
    (hwY : ∀ C : StableNodalCurve 1 2, C.nodes = 0 → wY (.mk C) = C.automorphismCount)
    (hlY : ∀ y, LiftsFamilies (cY y)) {c : singularCohomologyB ℂ (StableNodalCurve.Moduli 1 2) ℂ 2}
    (hc : IsPushforward (sectionFst B) hX.integral hY.integral 1 (ComplexCohomology.of 2 c)) :
    24 * hX.integral (ComplexCohomology.pullback (sectionFst B) (ComplexCohomology.of 2 c)) =
      -1 := by
  -- a small disc across the section at a generic modulus
  have hU : IsOpen {τ | 0 < Complex.im τ ∧ ‖τ‖ < 2 ∧ ‖τ - 1‖ < 2} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      ((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const))
  obtain ⟨τ, hgen, hτ, hn, hn'⟩ := dense_isGenericModulus.exists_mem_open hU
    ⟨⟨1 / 2, 1 / 2⟩, by norm_num, (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by norm_num),
      (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by norm_num)⟩
  have hα : ∀ i, ‖(![(τ - 1) / 2, -τ / 2, 1 / 2] : Fin 3 → ℂ) i‖ < 1 := fun i => by
    fin_cases i
    · simpa [div_lt_one] using hn'
    · simpa [div_lt_one] using hn
    · norm_num
  obtain ⟨r, ⟨hr, hr1⟩, σ, hσ, -, -, hval⟩ := ((Filter.Eventually.and (Ioo_mem_nhdsGT one_pos)
    (eventually_value_collision₂ hX hY hc hτ (countsPoint_torusClass_one hX hwX hlX hτ hgen)
      ((countsPoint_collision_two B hY hwY hlY hτ hgen
        ((eventually_isGood₂ hτ).mono fun _ h => h.1)).mono fun _ h => h.2.2)
      (isPositiveTriangle_terms hτ) hα isOpen_univ (mem_univ _)))).exists
  obtain ⟨T, hTc, hT⟩ := hY.exists_isRelCocycleOn_of_isPushforward two_ne_zero (by norm_num) hc
  -- the two triangles of tori
  obtain ⟨Θ₀, h₀, h₀'⟩ := exists_extension_formFamily (B := B) (η := 1) (by simp)
  obtain ⟨Θ₁, h₁, h₁'⟩ := exists_extension_formFamily (B := B) (η := ![1, 1, -1])
    fun i => by fin_cases i <;> simp
  obtain ⟨f, hf, hcyc, hpush⟩ := exists_push_modulusCycle_eq h₀ h₁
  have h := value_extensionCycle_eq h₀ h₁ (T := T.1)
    ⟨hT.1.mono fun y hy => absurd hy.1 hy.2, hT.2⟩
  rw [value_extensionCycle_one hT h₀ h₀' h₁ h₁' hτ hr hr1 hσ, hval T hTc hT, ← hpush] at h
  have hp : ComplexCohomology.pullback (sectionFst B) (ComplexCohomology.of 2 c) =
      ComplexCohomology.of 2 (singularCohomologyB.map ℂ ℂ 2 (sectionFst B) c) :=
    singularCohomologyRingMap_of ℂ _ 2 c
  rw [hp, ← evalCycle_modulusCycle hX hwX hlX hf hcyc, ← hp, evalCycle_pullback, ← hTc,
    evalCycle_of_mk]
  exact h.symm

end GromovWitten
