/-
Families of eigenlines on a cylinder.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CylinderDbar
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CylinderIntegral
import Canon.Lemmas.FurtherProofs.PropertyP.Number.LineProjection

/-!
# Holomorphic families of eigenlines

The connection and the endomorphism on the cylinder may depend on a parameter, such that the
endomorphism is holomorphic in the parameter, too, and the two operators of Cauchy and Riemann
commute.  If the section with limits at both ends exists for one parameter, then it exists for all
parameters nearby, with the same degree, and its right limit is holomorphic in the parameter.

## Main definitions

* `FurtherProofs.PropertyP.IsFieldFamily`: the families.
* `FurtherProofs.PropertyP.IsLineFamily`: those with limits at both ends.

## Main result

* `FurtherProofs.PropertyP.IsLineFamily.exists_differentiableOn`: the right limits.
-/

open Set Filter MeasureTheory
open scoped ContDiff Quaternion Topology
open Complex (I)

noncomputable section

namespace FurtherProofs.PropertyP

/-- A family of endomorphisms on the cylinder, holomorphic in the parameter `ξ` in an open set of
the plane: `a`, `b` are the components of the connection along the cylinder and `c`, `e` those in
the directions of the parameter. -/
structure IsFieldFamily (D : Set ℂ) (a b c e x y : ℂ × ℂ → ℍ[ℝ]) : Prop where
  isOpen : IsOpen D
  contDiffOn : ∀ f ∈ ({a, b, c, e, x, y} : Set (ℂ × ℂ → ℍ[ℝ])), ContDiffOn ℝ ∞ f (univ ×ˢ D)
  isLineField {ξ : ℂ} (hξ : ξ ∈ D) : IsLineField (fun z => a (z, ξ)) (fun z => b (z, ξ))
    (fun z => x (z, ξ)) fun z => y (z, ξ)
  add (z : ℂ) {ξ : ℂ} (hξ : ξ ∈ D) : c (z + 2 * I, ξ) = c (z, ξ) ∧ e (z + 2 * I, ξ) = e (z, ξ)
  fderiv_left (z : ℂ) {ξ : ℂ} (hξ : ξ ∈ D) :
    fderiv ℝ (fun ξ => x (z, ξ)) ξ 1 + ⁅c (z, ξ), x (z, ξ)⁆ =
      fderiv ℝ (fun ξ => y (z, ξ)) ξ I + ⁅e (z, ξ), y (z, ξ)⁆
  fderiv_right (z : ℂ) {ξ : ℂ} (hξ : ξ ∈ D) :
    fderiv ℝ (fun ξ => y (z, ξ)) ξ 1 + ⁅c (z, ξ), y (z, ξ)⁆ =
      -(fderiv ℝ (fun ξ => x (z, ξ)) ξ I + ⁅e (z, ξ), x (z, ξ)⁆)
  comm {s : ℂ × ℂ → ℍ[ℝ]} (hs : ContDiffOn ℝ ∞ s (univ ×ˢ D)) (z : ℂ) {ξ : ℂ} (hξ : ξ ∈ D) :
    lineDbar (fun ξ => c (z, ξ)) (fun ξ => e (z, ξ)) (fun ξ => lineDbar (fun z => a (z, ξ))
      (fun z => b (z, ξ)) (fun z => s (z, ξ)) z) ξ =
    lineDbar (fun z => a (z, ξ)) (fun z => b (z, ξ)) (fun z => lineDbar (fun ξ => c (z, ξ))
      (fun ξ => e (z, ξ)) (fun ξ => s (z, ξ)) ξ) z

/-- The connection is small at both ends, and the endomorphisms have limits there which do not
depend on the parameter. -/
structure IsLineFamily (D : Set ℂ) (C δ : ℝ) (a b c e x y : ℂ × ℂ → ℍ[ℝ]) (x₀ x₁ y₀ y₁ : ℍ[ℝ]) :
    Prop extends IsFieldFamily D a b c e x y where
  pos : 0 < δ
  hasEnds {ξ : ℂ} (hξ : ξ ∈ D) {f : ℂ × ℂ → ℍ[ℝ]} (hf : f ∈ ({a, b, c, e} : Set (ℂ × ℂ → ℍ[ℝ]))) :
    HasEnds C δ (fun z => f (z, ξ)) 0 0
  hasEnds_left {ξ : ℂ} (hξ : ξ ∈ D) : HasEnds C δ (fun z => x (z, ξ)) x₀ x₁
  hasEnds_right {ξ : ℂ} (hξ : ξ ∈ D) : HasEnds C δ (fun z => y (z, ξ)) y₀ y₁

namespace HasEnds

variable {W : Type*} [NormedAddCommGroup W] {C δ : ℝ} {f : ℂ → W} {a b : W}

theorem tendsto_left (h : HasEnds C δ f a b) (hδ : 0 < δ) :
    Tendsto f (comap Complex.re atBot) (𝓝 a) := by
  have h1 : Tendsto (fun z : ℂ => C * Real.exp (-(δ * |z.re|))) (comap Complex.re atBot) (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => C * Real.exp (-(δ * |x|))) atBot (𝓝 0) := by
      simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_abs_atBot_atTop.const_mul_atTop hδ)).const_mul C)
    exact h2.comp tendsto_comap
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) ?_ h1)
  filter_upwards [tendsto_comap.eventually (eventually_lt_atBot (0 : ℝ))] with z hz
  have h2 := h z
  rwa [if_pos hz] at h2

theorem tendsto_right (h : HasEnds C δ f a b) (hδ : 0 < δ) :
    Tendsto f (comap Complex.re atTop) (𝓝 b) := by
  have h1 : Tendsto (fun z : ℂ => C * Real.exp (-(δ * |z.re|))) (comap Complex.re atTop) (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => C * Real.exp (-(δ * |x|))) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_abs_atTop_atTop.const_mul_atTop hδ)).const_mul C)
    exact h2.comp tendsto_comap
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) ?_ h1)
  filter_upwards [tendsto_comap.eventually (eventually_ge_atTop (0 : ℝ))] with z hz
  have h2 := h z
  rwa [if_neg hz.not_gt] at h2

theorem norm_le (h : HasEnds C δ f a b) (hδ : 0 < δ) (z : ℂ) : ‖f z‖ ≤ ‖a‖ + ‖b‖ + C := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  have h1 := h z
  have h2 : C * Real.exp (-(δ * |z.re|)) ≤ C :=
    mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  have h3 : ‖if z.re < 0 then a else b‖ ≤ ‖a‖ + ‖b‖ := by
    split_ifs
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  have h4 := norm_le_norm_add_norm_sub' (f z) (if z.re < 0 then a else b)
  linarith

end HasEnds

/-- Functions on the cylinder with the same limits at the ends depend uniformly on the parameter. -/
theorem eventually_forall_norm_sub_lt {D : Set ℂ} (hD : IsOpen D) {W : Type*} [NormedAddCommGroup W]
    {f : ℂ × ℂ → W} (hf : ContinuousOn f (univ ×ˢ D))
    (hp : ∀ z, ∀ ξ ∈ D, f (z + 2 * I, ξ) = f (z, ξ)) {C δ : ℝ} (hδ : 0 < δ) {a b : W}
    (h : ∀ ξ ∈ D, HasEnds C δ (fun z => f (z, ξ)) a b) {ξ₀ : ℂ} (hξ₀ : ξ₀ ∈ D) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ ξ in 𝓝 ξ₀, ∀ z, ‖f (z, ξ) - f (z, ξ₀)‖ < ε := by
  have h1 : Tendsto (fun x : ℝ => 2 * (C * Real.exp (-(δ * x)))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hδ)).const_mul C).const_mul 2
  obtain ⟨R, hR⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hε))
  have hK : IsCompact (Icc (-R) R ×ℂ Icc (0 : ℝ) 2) := isCompact_Icc.reProdIm isCompact_Icc
  have h2 : ∀ᶠ ξ in 𝓝 ξ₀, ∀ z ∈ Icc (-R) R ×ℂ Icc (0 : ℝ) 2, ‖f (z, ξ) - f (z, ξ₀)‖ < ε := by
    refine hK.eventually_forall_of_forall_eventually fun z _ => ?_
    have h3 : ContinuousAt f (z, ξ₀) :=
      hf.continuousAt ((isOpen_univ.prod hD).mem_nhds ⟨mem_univ _, hξ₀⟩)
    have h4 : ContinuousAt (fun q : ℂ × ℂ => f (q.2, q.1)) (ξ₀, z) :=
      h3.comp (f := fun q : ℂ × ℂ => (q.2, q.1)) (x := (ξ₀, z)) (by fun_prop)
    have h5 : ContinuousAt (fun q : ℂ × ℂ => f (q.2, ξ₀)) (ξ₀, z) :=
      h3.comp (f := fun q : ℂ × ℂ => (q.2, ξ₀)) (x := (ξ₀, z)) (by fun_prop)
    exact (h4.sub h5).norm.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [h2, hD.mem_nhds hξ₀] with ξ h3 hξ z
  rcases le_total |z.re| R with h4 | h4
  · have h5 : ∀ ξ ∈ D, f (z - ⌊z.im / 2⌋ • (2 * I), ξ) = f (z, ξ) := fun ξ hξ =>
      (show Function.Periodic (fun z => f (z, ξ)) (2 * I) from fun z => hp z ξ hξ).sub_zsmul_eq _
    rw [← h5 ξ hξ, ← h5 ξ₀ hξ₀]
    have h6 := Int.floor_le (z.im / 2)
    have h7 := Int.lt_floor_add_one (z.im / 2)
    refine h3 _ ⟨?_, ?_, ?_⟩
    · simpa using abs_le.1 h4
    · simp
      linarith
    · simp
      linarith
  · have h5 := h ξ hξ z
    have h6 := h ξ₀ hξ₀ z
    have h7 := hR _ h4
    refine lt_of_le_of_lt ?_ h7
    rw [← sub_sub_sub_cancel_right _ _ (if z.re < 0 then a else b), two_mul]
    exact (norm_sub_le _ _).trans (add_le_add h5 h6)

/-- The factors of the two derivatives of a section satisfy the equation of Cauchy and Riemann. -/
theorem dbar_eq_dbar {a b c e σ : ℂ × ℂ → ℍ[ℝ]} {R M : ℂ × ℂ → ℂ} {z ξ : ℂ}
    (hσ : DifferentiableAt ℝ σ (z, ξ)) (hR : DifferentiableAt ℝ R (z, ξ))
    (hM : DifferentiableAt ℝ M (z, ξ)) (h0 : σ (z, ξ) ≠ 0)
    (hσR : ∀ᶠ ξ in 𝓝 ξ, lineDbar (fun z => a (z, ξ)) (fun z => b (z, ξ)) (fun z => σ (z, ξ)) z =
      σ (z, ξ) * (R (z, ξ) : ℍ[ℝ]))
    (hσM : ∀ z, lineDbar (fun ξ => c (z, ξ)) (fun ξ => e (z, ξ)) (fun ξ => σ (z, ξ)) ξ =
      σ (z, ξ) * (M (z, ξ) : ℍ[ℝ]))
    (h : lineDbar (fun ξ => c (z, ξ)) (fun ξ => e (z, ξ)) (fun ξ => lineDbar (fun z => a (z, ξ))
      (fun z => b (z, ξ)) (fun z => σ (z, ξ)) z) ξ =
      lineDbar (fun z => a (z, ξ)) (fun z => b (z, ξ)) (fun z => lineDbar (fun ξ => c (z, ξ))
        (fun ξ => e (z, ξ)) (fun ξ => σ (z, ξ)) ξ) z) :
    HolomorphicCurve.dbar (fun ξ => R (z, ξ)) ξ = HolomorphicCurve.dbar (fun z => M (z, ξ)) z := by
  have h1 : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℂ × ℂ → W},
      DifferentiableAt ℝ f (z, ξ) → DifferentiableAt ℝ (fun ξ => f (z, ξ)) ξ := fun hf =>
    DifferentiableAt.comp ξ hf ((differentiableAt_const z).prodMk differentiableAt_id)
  have h2 : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℂ × ℂ → W},
      DifferentiableAt ℝ f (z, ξ) → DifferentiableAt ℝ (fun z => f (z, ξ)) z := fun hf =>
    DifferentiableAt.comp z hf (differentiableAt_id.prodMk (differentiableAt_const ξ))
  rw [lineDbar_congr hσR, funext hσM, lineDbar_mul (h1 hσ) (h1 hR),
    lineDbar_mul (h2 hσ) (h2 hM), hσM, hσR.self_of_nhds, mul_assoc, mul_assoc,
    ← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_mul, mul_comm (M _), add_right_inj] at h
  have h3 := mul_left_cancel₀ h0 h
  exact Complex.ext (by simpa using congrArg QuaternionAlgebra.re h3)
    (by simpa using congrArg QuaternionAlgebra.imI h3)

variable {D : Set ℂ} {C δ : ℝ} {a b c e x y : ℂ × ℂ → ℍ[ℝ]} {x₀ x₁ y₀ y₁ : ℍ[ℝ]}

namespace IsLineFamily

variable (F : IsLineFamily D C δ a b c e x y x₀ x₁ y₀ y₁) {s : ℂ → ℍ[ℝ]}

include F in
/-- The operator in the direction of the parameter on the projections to the eigenlines. -/
theorem lineDbar_lineProj_param (z : ℂ) {ξ : ℂ} (hξ : ξ ∈ D) :
    lineDbar (fun ξ => c (z, ξ)) (fun ξ => e (z, ξ))
      (fun ξ => lineProj (x (z, ξ)) (y (z, ξ)) (s z)) ξ =
      lineProj (x (z, ξ)) (y (z, ξ)) (c (z, ξ) * s z + e (z, ξ) * s z * (I : ℂ)) := by
  have h1 : ∀ f ∈ ({a, b, c, e, x, y} : Set (ℂ × ℂ → ℍ[ℝ])),
      DifferentiableAt ℝ (fun ξ => f (z, ξ)) ξ := fun f hf => by
    have h2 : DifferentiableAt ℝ f (z, ξ) := ((F.contDiffOn f hf).contDiffAt
      ((isOpen_univ.prod F.isOpen).mem_nhds ⟨mem_univ z, hξ⟩)).differentiableAt (by simp)
    exact DifferentiableAt.comp ξ h2 ((differentiableAt_const z).prodMk differentiableAt_id)
  have h3 := lineDbar_lineProj (a := fun ξ => c (z, ξ)) (b := fun ξ => e (z, ξ))
    (s := fun _ => s z) (h1 x (by simp)) (h1 y (by simp)) (differentiableAt_const _)
    (F.fderiv_left z hξ) (F.fderiv_right z hξ)
  refine h3.trans ?_
  rw [lineDbar, fderiv_fun_const, Pi.zero_apply, zero_apply, zero_apply, zero_add, zero_add]

/-- **The right limits** are holomorphic in the parameter, and the degree is locally constant. -/
theorem exists_differentiableOn (F : IsLineFamily D C δ a b c e x y x₀ x₁ y₀ y₁)
    {v w : ℍ[ℝ]} (hv : lineEnd x₀ y₀ v = v * (I : ℂ)) (hw : lineEnd x₁ y₁ w = w * (I : ℂ)) {ξ₀ : ℂ}
    (hξ₀ : ξ₀ ∈ D) {d : ℤ} {s : ℂ → ℍ[ℝ]} {u : ℂ} (hu : u ≠ 0)
    (hs : IsLineSection (fun z => a (z, ξ₀)) (fun z => b (z, ξ₀)) (fun z => x (z, ξ₀))
      (fun z => y (z, ξ₀)) d s v (w * u)) :
    ∃ (U : ℂ → ℂ) (V : Set ℂ), V ∈ 𝓝 ξ₀ ∧ DifferentiableOn ℂ U V ∧ ∀ ξ ∈ V, U ξ ≠ 0 ∧
      ∃ t, IsLineSection (fun z => a (z, ξ)) (fun z => b (z, ξ)) (fun z => x (z, ξ))
        (fun z => y (z, ξ)) d t v (w * U ξ) := by
  have hx := F.contDiffOn x (by simp)
  have hy := F.contDiffOn y (by simp)
  have ha := F.contDiffOn a (by simp)
  have hb := F.contDiffOn b (by simp)
  have hc := F.contDiffOn c (by simp)
  have he := F.contDiffOn e (by simp)
  -- the neighbourhood
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (F.isOpen.mem_nhds hξ₀) (inter_mem
    (eventually_forall_norm_sub_lt F.isOpen hx.continuousOn
      (fun z ξ hξ => ((F.isLineField hξ).add z).2.2.1) F.pos (fun ξ hξ => F.hasEnds_left hξ) hξ₀
      (ε := 1 / 4) (by norm_num))
    (eventually_forall_norm_sub_lt F.isOpen hy.continuousOn
      (fun z ξ hξ => ((F.isLineField hξ).add z).2.2.2) F.pos (fun ξ hξ => F.hasEnds_right hξ) hξ₀
      (ε := 1 / 4) (by norm_num))))
  set V := Metric.ball ξ₀ r with hV
  have hVD : V ⊆ D := fun ξ hξ => (hball hξ).1
  have hsub : (univ : Set ℂ) ×ˢ V ⊆ univ ×ˢ D := prod_mono subset_rfl hVD
  -- the projection of the section to the eigenlines
  set σ : ℂ × ℂ → ℍ[ℝ] := fun q => lineProj (x q) (y q) (s q.1) with hσ
  have hσc : ContDiffOn ℝ ∞ σ (univ ×ˢ D) :=
    (contDiffOn_lineProj hx hy).clm_apply (hs.contDiff.comp contDiff_fst).contDiffOn
  have hσ1 : ∀ z, ∀ ξ ∈ V, ‖s z‖ ≤ 2 * ‖σ (z, ξ)‖ := fun z ξ hξ => by
    have h3 := norm_lineProj_sub_le (lineProj_eq_iff.2 (hs.lineEnd_eq z)) ((hball hξ).2.1 z).le
      ((hball hξ).2.2 z).le
    have h4 := norm_sub_norm_le (s z) (σ (z, ξ))
    rw [norm_sub_rev] at h4
    linarith [norm_nonneg (s z)]
  have hσ0 : ∀ z, ∀ ξ ∈ V, σ (z, ξ) ≠ 0 := fun z ξ hξ h0 => by
    have h1 := hσ1 z ξ hξ
    rw [h0, norm_zero, mul_zero] at h1
    exact hs.ne_zero z (norm_le_zero_iff.1 h1)
  have hds := hs.contDiff.differentiable (by simp)
  -- its derivatives
  set N₁ : ℂ × ℂ → ℍ[ℝ] := fun q => (a q - a (q.1, ξ₀)) * s q.1 +
    (b q - b (q.1, ξ₀)) * s q.1 * (I : ℂ) with hN₁
  set N₂ : ℂ × ℂ → ℍ[ℝ] := fun q => c q * s q.1 + e q * s q.1 * (I : ℂ) with hN₂
  have hT₁ : ∀ z, ∀ ξ ∈ D, lineDbar (fun z => a (z, ξ)) (fun z => b (z, ξ)) (fun z => σ (z, ξ)) z =
      lineProj (x (z, ξ)) (y (z, ξ)) (N₁ (z, ξ)) := fun z ξ hξ => by
    refine ((F.isLineField hξ).lineDbar_lineProj (hds z)).trans (congrArg _ ?_)
    have h2 := hs.lineDbar_eq z
    rw [lineDbar] at h2 ⊢
    simp only [hN₁]
    linear_combination (norm := noncomm_ring) h2
  -- the factors
  set R : ℂ × ℂ → ℂ := fun q => lineQuot (σ q) (lineProj (x q) (y q) (N₁ q)) with hR
  set M : ℂ × ℂ → ℂ := fun q => lineQuot (σ q) (lineProj (x q) (y q) (N₂ q)) with hM
  have hp : ∀ n z, ∀ ξ ∈ V, σ (z, ξ) * lineQuot (σ (z, ξ)) (lineProj (x (z, ξ)) (y (z, ξ)) n) =
      lineProj (x (z, ξ)) (y (z, ξ)) n := fun n z ξ hξ => by
    have L := F.isLineField (hVD hξ)
    exact mul_lineQuot (L.re_eq z).2.2.1 (L.re_eq z).2.2.2
      (lineProj_lineProj (L.sq_eq z) (L.mul_add z) _)
      (lineProj_lineProj (L.sq_eq z) (L.mul_add z) _) (hσ0 z ξ hξ)
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (F.hasEnds_left hξ₀ 0)
  set X := 1 + (‖x₀‖ + ‖x₁‖ + C + (‖y₀‖ + ‖y₁‖ + C)) with hX
  have hX0 : 0 ≤ X := by positivity
  have hle : ∀ n z, ∀ ξ ∈ V, ‖n‖ ≤ 4 * (C * Real.exp (-(δ * |z.re|))) * ‖s z‖ →
      ‖lineQuot (σ (z, ξ)) (lineProj (x (z, ξ)) (y (z, ξ)) n)‖ ≤
        8 * X * C * Real.exp (-(δ * |z.re|)) := fun n z ξ hξ hn => by
    refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 (hσ0 z ξ hξ))
    rw [mul_comm, ← norm_coeComplex, ← norm_mul, hp n z ξ hξ]
    refine (norm_lineProj_le _ _ _).trans ?_
    have h1 := (F.hasEnds_left (hVD hξ)).norm_le F.pos z
    have h2 := (F.hasEnds_right (hVD hξ)).norm_le F.pos z
    calc _ ≤ X * (4 * (C * Real.exp (-(δ * |z.re|))) * (2 * ‖σ (z, ξ)‖)) := by
          refine mul_le_mul (by linarith) (hn.trans ?_) (norm_nonneg _) hX0
          exact mul_le_mul_of_nonneg_left (hσ1 z ξ hξ) (by positivity)
      _ = _ := by ring
  have hend : ∀ f ∈ ({a, b, c, e} : Set (ℂ × ℂ → ℍ[ℝ])), ∀ z, ∀ ξ ∈ D,
      ‖f (z, ξ)‖ ≤ C * Real.exp (-(δ * |z.re|)) := fun f hf z ξ hξ => by
    simpa using F.hasEnds hξ hf z
  have hbd : ∀ z, ∀ ξ ∈ V, ‖R (z, ξ)‖ ≤ 8 * X * C * Real.exp (-(δ * |z.re|)) ∧
      ‖M (z, ξ)‖ ≤ 8 * X * C * Real.exp (-(δ * |z.re|)) := fun z ξ hξ => by
    have h1 := hend a (by simp) z ξ (hVD hξ)
    have h2 := hend a (by simp) z ξ₀ hξ₀
    have h3 := hend b (by simp) z ξ (hVD hξ)
    have h4 := hend b (by simp) z ξ₀ hξ₀
    have h5 := hend c (by simp) z ξ (hVD hξ)
    have h6 := hend e (by simp) z ξ (hVD hξ)
    refine ⟨hle _ z ξ hξ ((norm_add_le _ _).trans ?_), hle _ z ξ hξ ((norm_add_le _ _).trans ?_)⟩
    · rw [norm_mul_coeComplex_I, norm_mul, norm_mul, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h7 := norm_sub_le (a (z, ξ)) (a (z, ξ₀))
      have h8 := norm_sub_le (b (z, ξ)) (b (z, ξ₀))
      linarith
    · rw [norm_mul_coeComplex_I, norm_mul, norm_mul, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h7 : 0 ≤ C * Real.exp (-(δ * |z.re|)) := by positivity
      linarith
  -- their smoothness and periodicity
  have hsc : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => s q.1) (univ ×ˢ D) :=
    (hs.contDiff.comp contDiff_fst).contDiffOn
  have hslice : ∀ f ∈ ({a, b, c, e, x, y} : Set (ℂ × ℂ → ℍ[ℝ])),
      ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => f (q.1, ξ₀)) (univ ×ˢ D) := fun f hf =>
    (F.contDiffOn f hf).comp (contDiff_fst.prodMk contDiff_const).contDiffOn
      fun q _ => ⟨mem_univ _, hξ₀⟩
  have hN₁c : ContDiffOn ℝ ∞ N₁ (univ ×ˢ D) := ((ha.sub (hslice a (by simp))).mul hsc).add
    (((hb.sub (hslice b (by simp))).mul hsc).mul contDiffOn_const)
  have hN₂c : ContDiffOn ℝ ∞ N₂ (univ ×ˢ D) := (hc.mul hsc).add ((he.mul hsc).mul contDiffOn_const)
  have hRc : ContDiffOn ℝ ∞ R (univ ×ˢ V) := contDiffOn_lineQuot (hσc.mono hsub)
    (((contDiffOn_lineProj hx hy).clm_apply hN₁c).mono hsub) fun q hq => hσ0 q.1 q.2 hq.2
  have hMc : ContDiffOn ℝ ∞ M (univ ×ˢ V) := contDiffOn_lineQuot (hσc.mono hsub)
    (((contDiffOn_lineProj hx hy).clm_apply hN₂c).mono hsub) fun q hq => hσ0 q.1 q.2 hq.2
  have hper : ∀ z, ∀ ξ ∈ D, σ (z + 2 * I, ξ) = σ (z, ξ) ∧ R (z + 2 * I, ξ) = R (z, ξ) ∧
      M (z + 2 * I, ξ) = M (z, ξ) := fun z ξ hξ => by
    have L := (F.isLineField hξ).add z
    have L₀ := (F.isLineField hξ₀).add z
    have L₁ := F.add z hξ
    simp only [hσ, hR, hM, hN₁, hN₂, hs.add z, L.1, L.2.1, L.2.2.1, L.2.2.2, L₀.1, L₀.2.1, L₁.1,
      L₁.2, and_self]
  have hcomm : ∀ z, ∀ ξ ∈ V, HolomorphicCurve.dbar (fun ξ => R (z, ξ)) ξ =
      HolomorphicCurve.dbar (fun z => M (z, ξ)) z := fun z ξ hξ => by
    have h4 : (univ : Set ℂ) ×ˢ V ∈ 𝓝 (z, ξ) :=
      (isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨mem_univ _, hξ⟩
    refine dbar_eq_dbar (((hσc.mono hsub).contDiffAt h4).differentiableAt (by simp))
      ((hRc.contDiffAt h4).differentiableAt (by simp))
      ((hMc.contDiffAt h4).differentiableAt (by simp)) (hσ0 z ξ hξ) ?_ (fun z => ?_)
      (F.comm hσc z (hVD hξ))
    · filter_upwards [Metric.isOpen_ball.mem_nhds hξ] with η hη
      rw [hT₁ z η (hVD hη), hp _ z η hη]
    · rw [hp _ z ξ hξ]
      exact F.lineDbar_lineProj_param z (hVD hξ)
  refine ⟨fun ξ => u * Complex.exp (∫ z in {z : ℂ | z.im ∈ Ioc (-1 : ℝ) 1}, -R (z, ξ) / 2), V,
    Metric.ball_mem_nhds _ hr, ?_, fun ξ hξ => ⟨mul_ne_zero hu (Complex.exp_ne_zero _), ?_⟩⟩
  · simp only [integral_div, integral_neg]
    exact ((differentiableOn_integral_cylinder Metric.isOpen_ball hRc hMc
      (fun z ξ hξ => (hper z ξ (hVD hξ)).2.2) F.pos hbd hcomm).neg.div_const 2).cexp.const_mul u
  have hslice' : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℂ × ℂ → W},
      ContDiffOn ℝ ∞ f (univ ×ˢ V) → ContDiff ℝ ∞ fun z => f (z, ξ) := fun hf =>
    contDiffOn_univ.1 (hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun z _ => ⟨mem_univ _, hξ⟩)
  have L := F.isLineField (hVD hξ)
  obtain ⟨h, hh, hhp, hhd, hl, hr⟩ := exists_dbar_eq_cylinder (b := fun z => -R (z, ξ))
    (hslice' hRc).neg (fun z => by rw [(hper z ξ (hVD hξ)).2.1]) F.pos
      fun z => by rw [norm_neg]; exact (hbd z ξ hξ).1
  have hexp := coeCLM.continuous.comp Complex.continuous_exp
  refine ⟨fun z => σ (z, ξ) * (Complex.exp (h z) : ℂ), ⟨?_, fun z => ?_, fun z => ?_, fun z => ?_,
    fun z => ?_, ?_, ?_⟩⟩
  · exact (hslice' (hσc.mono hsub)).mul (coeCLM.contDiff.comp hh.cexp)
  · rw [(hper z ξ (hVD hξ)).1, hhp]
  · exact mul_ne_zero (hσ0 z ξ hξ) ((map_ne_zero Quaternion.ofComplex).2 (Complex.exp_ne_zero _))
  · exact lineProj_eq_iff.1 ((lineProj_mul _ _ _ _).trans (by
      rw [lineProj_lineProj (L.sq_eq z) (L.mul_add z)]))
  · rw [lineDbar_mul ((hslice' (hσc.mono hsub)).differentiable (by simp) z)
      (hh.cexp.differentiable (by simp) z), dbar_exp (hh.differentiable (by simp) z), hhd,
      hT₁ z ξ (hVD hξ), ← hp _ z ξ hξ, mul_assoc, ← Quaternion.coeComplex_mul, ← mul_add,
      ← Quaternion.coeComplex_add]
    simp [hR, mul_comm]
  · have h1 := tendsto_lineProj ((F.hasEnds_left (hVD hξ)).tendsto_left F.pos)
      ((F.hasEnds_right (hVD hξ)).tendsto_left F.pos) hs.tendsto_left
    have h2 := (hexp.tendsto _).comp hl
    have h3 := h1.mul h2
    rw [lineProj_eq_iff.2 hv] at h3
    simpa [coeCLM] using h3
  · have h1 := tendsto_lineProj ((F.hasEnds_left (hVD hξ)).tendsto_right F.pos)
      ((F.hasEnds_right (hVD hξ)).tendsto_right F.pos) hs.tendsto_right
    have h2 := (hexp.tendsto _).comp hr
    have h3 := h1.mul h2
    rw [lineProj_mul, lineProj_eq_iff.2 hw, mul_assoc] at h3
    rw [Quaternion.coeComplex_mul]
    refine h3.congr fun z => ?_
    have h4 : ∀ p q : ℂ, σ (z, ξ) * (p : ℍ[ℝ]) * (q : ℍ[ℝ]) = σ (z, ξ) * q * p := fun p q => by
      rw [mul_assoc, ← Quaternion.coeComplex_mul, mul_comm p, Quaternion.coeComplex_mul, mul_assoc]
    rw [lineProj_mul]
    exact h4 _ _

end IsLineFamily

end FurtherProofs.PropertyP
