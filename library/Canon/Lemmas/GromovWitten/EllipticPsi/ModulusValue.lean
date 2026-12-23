/-
The value of the class of a point on the triangle of tori with one mark.
-/
import Canon.Lemmas.GromovWitten.EllipticPsi.ModulusTriangle

/-!
# The value of the class of a point on the triangle of tori

The triangle of quadratic forms covers the space of tori with one mark three times with the
positive orientation, so the class of a point has on it six times its integral.

## Main results

* `GromovWitten.eventually_value_cone_eq`: the value on the cone over the first side.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Filter Topology
open StableMappingClass.Moduli ModuliIntersectionData

noncomputable section

namespace GromovWitten

/-- The vertices of the cone over the first side. -/
def coneVertex : Fin 3 → stdSimplex ℝ (Fin 3) :=
  ![stdSimplex.vertex 1, stdSimplex.vertex 2, stdSimplex.barycenter]

theorem simplexMap_coneVertex (w : stdSimplex ℝ (Fin 3)) :
    ⇑(simplexMap coneVertex w) = ![w 2 / 3, w 0 + w 2 / 3, w 1 + w 2 / 3] := by
  have hc : ∀ i, (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) i = 3⁻¹ := fun i => by
    change ((Fintype.card (Fin 3) : ℕ) : ℝ)⁻¹ = 3⁻¹
    simp
  funext k
  rw [simplexMap_apply, Fin.sum_univ_three]
  fin_cases k <;> simp [coneVertex, hc, div_eq_mul_inv]

/-- The values on the cone. -/
theorem affine_coneValue (τ₁ : ℂ) (κ : ℝ) (w : stdSimplex ℝ (Fin 3)) :
    SingularSimplex.affine (fun i => κ * Complex.I * coneValue τ₁ i) w =
      κ * Complex.I * formValue τ₁ (simplexMap coneVertex w) := by
  rw [simplexMap_coneVertex, formValue, SingularSimplex.affine_apply, Fin.sum_univ_three]
  simp only [coneValue, Matrix.cons_val, Complex.real_smul]
  push_cast
  ring

variable {f : C(stdSimplex ℝ (Fin 3), StableNodalCurve.Moduli 1 1)} {τ₁ : ℂ}

/-- The points of the cone with the given torus are the zeros of the values. -/
theorem affine_coneValue_eq_zero
    (hf : ∀ t : stdSimplex ℝ (Fin 3), 0 < formDet t → f t = torusClass (formModulus t) ![0])
    (him : 2 < τ₁.im) (hre : 1 / 2 < τ₁.re) (hre' : τ₁.re < 1)
    (hx : torusClass τ₁ ![0] ≠ f (stdSimplex.vertex 2)) (κ : ℝ) {w : stdSimplex ℝ (Fin 3)}
    (hw : f (simplexMap coneVertex w) = torusClass τ₁ ![0]) :
    SingularSimplex.affine (fun i => κ * Complex.I * coneValue τ₁ i) w = 0 := by
  have h0 := stdSimplex.zero_le w 0
  have h1 := stdSimplex.zero_le w 1
  obtain ⟨hd, hm⟩ := formModulus_eq_of_cone hf him hre hre' hx (t := simplexMap coneVertex w)
    (by simp only [simplexMap_coneVertex, Matrix.cons_val]; linarith)
    (by simp only [simplexMap_coneVertex, Matrix.cons_val]; linarith) hw
  rw [affine_coneValue, formValue_eq (stdSimplex.zero_le _) hd, hm, sub_self, mul_zero, mul_zero]

/-- A positive triangle has one zero, in its interior. -/
theorem _root_.StableMappingClass.Moduli.IsPositiveTriangle.exists_affine_eq_zero_iff
    {α : Fin 3 → ℂ} (hα : IsPositiveTriangle α) (hα1 : ∀ i, ‖α i‖ < 1) :
    ∃ c : stdSimplex ℝ (Fin 3), (∀ i, 0 < c i) ∧
      ∀ w, SingularSimplex.affine α w = 0 ↔ w = c := by
  obtain ⟨A, hA, hA1, hA0⟩ := hα.1
  let c : stdSimplex ℝ (Fin 3) := ⟨A, fun i => (hA i).le, hA1⟩
  have hc : SingularSimplex.affine α c = 0 := by
    rw [SingularSimplex.affine_apply, ← hA0]
    exact Finset.sum_congr rfl fun i _ => Complex.real_smul
  refine ⟨c, hA, fun w => ⟨fun hw => ?_, fun h => h ▸ hc⟩⟩
  refine eq_of_affine_eq (d := 1) (isPositiveSimplexAtZero_triangle hα hα1) (funext fun _ => ?_)
  simp only [SingularSimplex.affine_apply, Finset.sum_apply, Pi.smul_apply]
  exact hw.trans hc.symm

/-- **The value on the cone** over the first side is that on a small positive triangle. -/
theorem eventually_value_cone_eq
    (hf : ∀ t : stdSimplex ℝ (Fin 3), 0 < formDet t → f t = torusClass (formModulus t) ![0])
    (hgen : IsGenericModulus τ₁) (him : 2 < τ₁.im) (hre : 1 / 2 < τ₁.re) (hre' : τ₁.re < 1)
    (hx : torusClass τ₁ ![0] ≠ f (stdSimplex.vertex 2)) {κ : ℝ} (hκ : 0 < κ)
    (hα : IsPositiveTriangle fun i => κ * Complex.I * coneValue τ₁ i)
    (hα1 : ∀ i, ‖κ * Complex.I * coneValue τ₁ i‖ < 1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ T : singularCochain (StableNodalCurve.Moduli 1 1) ℂ 2,
      IsRelCocycleOn {torusClass τ₁ ![0]} univ T →
        ∀ s : (TopCat.toSSet.obj (TopCat.of (StableNodalCurve.Moduli 1 1))) _⦋2⦌,
          (∀ w, SingularSimplex.toMap s w = torusClass (τ₁ + r *
            SingularSimplex.affine (fun i => κ * Complex.I * coneValue τ₁ i) w) ![0]) →
            T (SingularSimplex.ofMap (f.comp (simplexMap coneVertex))) = T s := by
  have h₁ : 0 < τ₁.im := two_pos.trans him
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (show ∀ᶠ τ in 𝓝 τ₁, 0 < τ.im ∧
      (torusClass τ₁ ![0] = torusClass τ ![0] → τ = τ₁) from
    (Complex.continuous_im.tendsto τ₁).eventually_const_lt h₁ |>.and
      ((Continuous.tendsto (by fun_prop : Continuous fun τ' : ℂ => (τ₁, τ')) τ₁).eventually
        (eventually_eq_of_torusClass_one h₁ hgen)))
  set V := SingularSimplex.affine fun i => κ * Complex.I * coneValue τ₁ i with hVdef
  obtain ⟨c, hA, hV0⟩ := hα.exists_affine_eq_zero_iff hα1
  have hVc : V c = 0 := (hV0 c).2 rfl
  have hc : 0 < formDet (simplexMap coneVertex c) := by
    refine formDet_pos_of_pos fun i => ?_
    have h0 : 0 < c 0 := hA 0
    have h1 : 0 < c 1 := hA 1
    have h2 : 0 < c 2 := hA 2
    rw [simplexMap_coneVertex]
    fin_cases i
    · exact div_pos h2 three_pos
    · exact add_pos h0 (div_pos h2 three_pos)
    · exact add_pos h1 (div_pos h2 three_pos)
  have hcτ : formModulus (simplexMap coneVertex c) = τ₁ := by
    obtain ⟨K, -, hK⟩ :=
      exists_factor (t := simplexMap coneVertex c) (stdSimplex.zero_le _) hc h₁ hκ
    rw [← affine_coneValue, ← hVdef, hVc, mul_zero] at hK
    exact sub_eq_zero.1 hK
  have hVr : ∀ w s, V (contract c (w, s)) = (1 - (s : ℝ)) * V w := fun w s => by
    have h : V (contract c (w, s)) = (1 - (s : ℝ)) * V w + (s : ℝ) * V c := by
      simp only [hVdef, SingularSimplex.affine_apply, Complex.real_smul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [contract_apply c w s i]
      push_cast
      ring
    rw [h, hVc, mul_zero, add_zero]
  -- a contraction with moduli in the ball
  obtain ⟨ρ, hρ, hρ1⟩ : ∃ ρ : unitInterval, (∀ w, 0 < formDet (simplexMap coneVertex
      (contract c (w, ρ))) ∧ formModulus (simplexMap coneVertex (contract c (w, ρ))) ∈
        Metric.ball τ₁ δ) ∧ ρ < 1 := by
    have hev : ∀ᶠ ρ in 𝓝 (1 : unitInterval), ∀ w ∈ (univ : Set (stdSimplex ℝ (Fin 3))),
        0 < formDet (simplexMap coneVertex (contract c (w, ρ))) ∧
          formModulus (simplexMap coneVertex (contract c (w, ρ))) ∈ Metric.ball τ₁ δ := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun w _ => ?_
      have h1 : contract c (w, 1) = c := stdSimplex.ext (funext fun i => by
        simp [contract_apply c w 1 i])
      have hcont : Continuous fun q : unitInterval × stdSimplex ℝ (Fin 3) =>
          ⇑(simplexMap coneVertex (contract c (q.2, q.1))) := by fun_prop
      have htend := hcont.tendsto (1, w)
      simp only [h1] at htend
      have hdet : Continuous formDet := by unfold formDet; fun_prop
      exact (htend.eventually ((hdet.tendsto _).eventually_const_lt hc)).and
        (((continuousAt_formModulus (stdSimplex.zero_le _) hc).tendsto.comp htend).eventually_mem
          (hcτ ▸ Metric.ball_mem_nhds _ hδ))
    have := nhdsLT_neBot_of_exists_lt (b := (1 : unitInterval)) ⟨0, zero_lt_one⟩
    obtain ⟨ρ, h1, h2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ ρ in 𝓝[<] (1 : unitInterval), ρ ∈ Iio 1)).exists
    exact ⟨ρ, fun w => h1 w (mem_univ _), h2⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr T hT s hs
  rw [value_contract hT _ hA (fun w hw => (hV0 w).1
    (affine_coneValue_eq_zero hf him hre hre' hx κ hw)) hρ1 (σ := SingularSimplex.ofMap
    ⟨fun w => f (simplexMap coneVertex (contract c (w, ρ))), by fun_prop⟩) fun w => by
      rw [SingularSimplex.toMap_ofMap]; rfl]
  have hm : Continuous fun w => formModulus (simplexMap coneVertex (contract c (w, ρ))) :=
    continuous_iff_continuousAt.2 fun w =>
      (continuousAt_formModulus (stdSimplex.zero_le _) (hρ w).1).comp_of_eq
        (f := fun w => ⇑(simplexMap coneVertex (contract c (w, ρ))))
        (Continuous.continuousAt (by fun_prop)) rfl
  set m : stdSimplex ℝ (Fin 3) → ℂ :=
    fun w => formModulus (simplexMap coneVertex (contract c (w, ρ)))
  have hmem : ∀ q : stdSimplex ℝ (Fin 3) × unitInterval,
      (1 - (q.2 : ℝ)) • m q.1 + (q.2 : ℝ) • (τ₁ + r * V q.1) ∈ Metric.ball τ₁ δ := fun q => by
    refine (convex_ball τ₁ δ) (hρ q.1).2 ?_ (sub_nonneg.2 q.2.2.2) q.2.2.1 (sub_add_cancel _ _)
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le]
    exact (mul_lt_of_lt_one_right hr.1 (norm_affine_triangle_lt_one hα1 q.1)).trans hr.2
  refine value_eq_of_homotopy hT ⟨fun q => torusClass
    ((1 - (q.2 : ℝ)) • m q.1 + (q.2 : ℝ) • (τ₁ + r * V q.1)) ![0], ?_⟩
    (fun w ⟨i, hi⟩ s' hs' => ?_) (fun w => ?_) fun w => ?_
  · exact continuous_iff_continuousAt.2 fun q => (continuousAt_torusClass_one
      (hball _ (hmem q)).1).comp_of_eq (f := fun q : stdSimplex ℝ (Fin 3) × unitInterval =>
        (1 - (q.2 : ℝ)) • m q.1 + (q.2 : ℝ) • (τ₁ + r * V q.1))
      (Continuous.continuousAt (by fun_prop)) rfl
  · obtain ⟨K, hK, hKm⟩ := exists_factor (t := simplexMap coneVertex (contract c (w, ρ)))
      (stdSimplex.zero_le _) (hρ w).1 h₁ hκ
    rw [← affine_coneValue, ← hVdef, hVr] at hKm
    have h := (hball _ (hmem (w, s'))).2 hs'.symm
    have h0 : (((1 - s' : ℝ) : ℂ) * K * (1 - ρ : ℝ) + (s' * r : ℝ)) * V w = 0 := by
      rw [Complex.real_smul, Complex.real_smul] at h
      push_cast at h hKm ⊢
      linear_combination h - (1 - (s' : ℂ)) * hKm
    have hre0 : 0 < (((1 - s' : ℝ) : ℂ) * K * (1 - ρ : ℝ) + (s' * r : ℝ)).re := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.re_mul_ofReal, Complex.re_ofReal_mul]
      have k1 : 0 < 1 - (ρ : ℝ) := sub_pos.2 hρ1
      rcases s'.2.1.eq_or_lt with h1 | h1
      · rw [← h1]
        simpa using mul_pos hK k1
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (sub_nonneg.2 s'.2.2) hK.le) k1.le)
          (mul_pos h1 hr.1)
    have h1 := (hV0 w).1 ((mul_eq_zero.1 h0).resolve_left fun h1 =>
      hre0.ne' ((congrArg Complex.re h1).trans Complex.zero_re))
    rw [h1] at hi
    exact (hA i).ne' hi
  · rw [SingularSimplex.toMap_ofMap]
    refine (hf _ (hρ w).1).trans ?_
    simp [m]
  · rw [hs]
    simp

end GromovWitten
