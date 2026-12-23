/-
Limits of elements of the cokernel on the covering of the cylinder.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.AlmostHarmonic
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoverField
import Canon.Lemmas.FurtherProofs.PropertyP.Number.FormSigns
import Canon.Lemmas.FurtherProofs.PropertyP.Number.ProductCokernel
import Canon.Lemmas.FurtherProofs.PropertyP.Number.RootLimit
import Canon.Lemmas.FurtherProofs.PropertyP.Number.SliceField
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Proofs.CurveLabel

/-!
# Limits at a flat end

On the covering of the cylinder let `w` be an element of the cokernel which grows slowly, and let
the connection be exponentially small on one half of the cylinder.  There the slices of `w` are
almost harmonic, so their quotients by the three twisted holomorphic forms are almost constant on the
curve.  The squares of `w` are constant on the plane.  So the quotients have limits.

## Main results

* `FurtherProofs.PropertyP.IsCoverField.exists_sheetMap_limit`: the limits.
* `FurtherProofs.PropertyP.IsCoverField.sum_coordCoeff_sq_eq`: the squares.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold Filter
open FloerAnalysis.Diag.Hyperelliptic
open Complex (I)

noncomputable section

namespace FurtherProofs.PropertyP

/-- Conjugation by a unit quaternion preserves the square of a form. -/
theorem formSquare_twistForm {G : Type*} {q : G → ℍ[ℝ]} {g : G} (hg : ‖q g‖ = 1) (n v : Fin 3 → ℝ)
    (a : FormSpace) : formSquare n v (twistForm q g a) = formSquare n v a := by
  have h1 : ∀ v, formAlong v (twistForm q g a) = (q g)⁻¹⁻¹ * formAlong v a * (q g)⁻¹ := fun v => by
    simp [formAlong_apply, Finset.mul_sum, Finset.sum_mul]
  simp only [formSquare, h1, inner_conj (u := (q g)⁻¹) (by rw [norm_inv, hg, inv_one])]

theorem sheetMap_twistForm {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}
    (p : curveRoots.Cover) (g : Fin 2 → ℤˣ) (l : Fin 3) (a : FormSpace) :
    sheetMap u p l (twistForm pairTwist g a) = (quaternionSign g l : ℤ) * sheetMap u p l a := by
  simp only [sheetMap_apply, twistForm_apply, coordCoeff_conj, mul_left_comm]

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}
  {hn : IsStableFrame 𝓘(ℝ, ℂ) n u} {a : Fin 2 → ℤˣ} {A : Fin 4 → ℂ × curveRoots.Cover → ℍ[ℝ]}
  {w : ℂ × curveRoots.Cover → FormSpace}

namespace IsCoverField

variable (h : IsCoverField hn a A w)

/-- The slices of an element of the cokernel are forms over the covering of the curve. -/
def slice (z : ℂ) : surfaceForms 𝓘(ℝ, ℂ) pairTwist fun k p => n k (curveRoots.proj p) :=
  ⟨⟨fun p => w (z, p), h.contMDiff_form.continuous.comp (Continuous.prodMk_right z)⟩,
    h.contMDiff_form.comp (contMDiff_const.prodMk contMDiff_id),
    ⟨fun p => h.mem (z, p), fun g p => h.form_smul g z p⟩,
    fun p => ⟨h.isNormalFree.apply_zero (z, p), h.isNormalFree.sum_smul (z, p)⟩⟩

include h

theorem form_translate (z : ℂ) (p : curveRoots.Cover) :
    w (z + I, p) = twistForm pairTwist a (w (z, p)) := by
  have h1 := h.form_add_I z (a • p)
  rwa [smul_smul, show a * a = 1 from funext fun i => Int.units_mul_self (a i), one_smul,
    h.form_smul] at h1

/-- The slices are almost harmonic where the connection is small. -/
theorem norm_surfaceAdjoint_slice_le {z : ℂ} {ε : ℝ} (hε : ∀ k p, ‖A k (z, p)‖ ≤ ε) :
    ‖surfaceAdjoint isLocalFrameOn_planeFrame (hn.liftFrame curveRoots) 0 (h.slice z)‖ ≤
      32 * ε * ‖(h.slice z).1‖ := by
  have : CompactSpace curveRoots.Cover :=
    ⟨by simpa using RootData.isCompact_preimage_proj (a := curveRoots) isCompact_univ⟩
  obtain ⟨k, ψ, hψ, -, hψ'⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, ℂ))
    (M := curveRoots.Cover)
  have hφ : ∀ z, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : ℂ → ℂ) z) := fun z => by
    rw [mfderiv_id]
    exact Function.injective_id
  obtain ⟨p⟩ : Nonempty curveRoots.Cover := inferInstance
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0 p)
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun p => ?_
  refine (congrArg norm (deformationAdjointAt_comp_snd_eq contMDiff_id hφ hψ hψ'
    isLocalFrameOn_planeFrame (hn.liftFrame curveRoots) (structureFunction_planeFrame 0 1) 0 z
      (mdifferentiableAt_surfaceForms (h.slice z) p))).trans_le ?_
  refine (h.isNormalFree.norm_deformationAdjointAt_slice_le contMDiff_id hφ hψ hψ'
    isLocalFrameOn_planeFrame (hn.liftFrame curveRoots) (structureFunction_planeFrame 0 1)
      (x := (z, p)) (fun k => h.re_eq k _) ((h.contMDiff_form _).mdifferentiableAt (by simp))
        (h.deformationAdjointAt_eq _)).trans ?_
  have h1 : ∑ k, ‖A k (z, p)‖ ≤ 4 * ε := (Finset.sum_le_sum fun k _ => hε k p).trans (by simp)
  have h2 := (h.slice z).1.norm_coe_le_norm p
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (norm_nonneg _)
    (by positivity)).trans_eq ?_
  ring

/-- The squares of the form do not depend on the point of the plane. -/
theorem formSquare_eq {b C : ℝ} (hb : b < Real.pi)
    (hC : ∀ z, ‖w z‖ ≤ C * Real.exp (b * |z.1.re|)) (p : curveRoots.Cover) (v : Fin 3 → ℝ)
    (z z' : ℂ) : formSquare (fun i => n i (curveRoots.proj p)) v (w (z, p)) =
      formSquare (fun i => n i (curveRoots.proj p)) v (w (z', p)) := by
  have : CompactSpace curveRoots.Cover :=
    ⟨by simpa using RootData.isCompact_preimage_proj (a := curveRoots) isCompact_univ⟩
  obtain ⟨k, ψ, hψ, -, hψ'⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, ℂ))
    (M := curveRoots.Cover)
  have hφ : ∀ z, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : ℂ → ℂ) z) := fun z => by
    rw [mfderiv_id]
    exact Function.injective_id
  refine h.isNormalFree.formSquare_eq contMDiff_id hφ hψ hψ' isLocalFrameOn_planeFrame
    (hn.liftFrame curveRoots) (structureFunction_planeFrame 0 1) (fun k x => h.re_eq k x)
      h.contMDiff_form h.deformationAdjointAt_eq (c := id) contMDiff_id (fun z => ?_) (fun z => ?_)
        one_pos (fun z => ?_) (by rwa [div_one]) (fun z => hC (z, p)) z z'
  · rw [mfderiv_id]
    rfl
  · rw [mfderiv_id]
    rfl
  · simp only [id, Complex.ofReal_one, one_mul, h.form_translate]
    exact formSquare_twistForm (norm_pairTwist a) _ _ _

/-- **The limits** of an element of the cokernel where the connection tends to zero. -/
theorem exists_sheetMap_limit (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r)
    (hw : w ≠ 0) {σ T K δ b C : ℝ} (hσ : |σ| = 1) (hδ : 0 < δ)
    (hA : ∀ k z, T ≤ σ * z.1.re → ‖A k z‖ ≤ K * Real.exp (-(δ * |z.1.re|)))
    (hb : b < Real.pi) (hC : ∀ z, ‖w z‖ ≤ C * Real.exp (b * |z.1.re|)) :
    ∃ c : Fin 3 → ℂ, c ≠ 0 ∧ (∀ l, quaternionSign a l = -1 → c l = 0) ∧
      ∀ p₁, curveRoots.proj p₁ ∈ ordinary 2 → ∃ B, ∀ᶠ p in 𝓝 p₁, ∀ l (z : ℂ), T ≤ σ * z.re →
        ‖sheetMap u p l (w (z, p)) - c l‖ ≤ B * Real.exp (-(δ / 2 * |z.re|)) := by
  have hσ' : ∀ z : ℂ, |z.re| = |σ * z.re| := fun z => by rw [abs_mul, hσ, one_mul]
  obtain ⟨r, hr⟩ := (dense_ordinary 2).nonempty
  obtain ⟨p₀, rfl⟩ := surjective_proj_curveRoots r
  set f : ℂ → Fin 3 → ℂ := fun z l => sheetMap u p₀ l (w (z, p₀))
  set N : ℂ → ℝ := fun z => ‖(h.slice z).1‖
  obtain ⟨⟨C₁, hC₁, h1⟩, h3⟩ := exists_norm_sheetMap_sub_le hn hu hr
  obtain ⟨p', v, C₂, hC₂, h2⟩ := exists_norm_sheetMap_sq_sub_le hn hu hr
  obtain ⟨q, hq⟩ := h2 fun k => formSquare (fun i => n i (curveRoots.proj (p' k))) (v k)
    (w (0, p' k))
  have hD : ∀ z : ℂ, T ≤ σ * z.re →
      ‖surfaceAdjoint isLocalFrameOn_planeFrame (hn.liftFrame curveRoots) 0 (h.slice z)‖ ≤
        32 * |K| * Real.exp (-(δ * (σ * z.re))) * N z := fun z hz => by
    rw [mul_assoc 32]
    refine h.norm_surfaceAdjoint_slice_le fun k p => (hA k (z, p) hz).trans (mul_le_mul
      (le_abs_self K) (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hδ.le)))
        (Real.exp_nonneg _) (abs_nonneg K))
    rw [hσ' z]
    exact le_abs_self _
  have hK : 32 * |K| ≤ 32 * |K| * (1 + C₂) := le_mul_of_one_le_right (by positivity) (by linarith)
  have hK' : C₂ * (32 * |K|) ≤ 32 * |K| * (1 + C₂) := by
    linarith [mul_nonneg hC₂ (abs_nonneg K), abs_nonneg K]
  obtain ⟨c, T', K', h4⟩ := exists_norm_sub_le_of_norm_sq_sub_le (f := f) (N := N) (q := q) (σ := σ)
    (T := T) (C := C₁) (K := 32 * |K| * (1 + C₂)) hδ hC₁ (by positivity)
    (continuous_pi fun l => (sheetMap u p₀ l).continuous.comp
      (h.contMDiff_form.continuous.comp (Continuous.prodMk_left p₀))) (fun z => norm_nonneg _)
    (fun z hz => (h1 (h.slice z)).trans (mul_le_mul_of_nonneg_left (add_le_add_right
      ((hD z hz.le).trans (by gcongr)) _) hC₁))
    (fun z hz => (hq (h.slice z) fun k => h.formSquare_eq hb hC _ _ _ _).trans (by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hD z hz.le) (norm_nonneg _))
        hC₂).trans ?_
      have h5 : 0 ≤ Real.exp (-(δ * (σ * z.re))) * N z ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hK' h5]))
  have hσσ : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  refine ⟨c, fun hc => hw ?_, fun l hl => ?_, fun p₁ hp₁ => ?_⟩
  · refine eq_zero_of_deformationAdjointAt_of_eq_zero (hn.liftFrame curveRoots)
      h.contMDiff_connection h.contMDiff_form h.deformationAdjointAt_eq
      (U := {z : ℂ | T' < σ * z.re}) (isOpen_lt continuous_const (by fun_prop))
      (ζ₀ := (σ * (T' + 1) : ℝ)) ?_ fun z hz p => ?_
    · simp [← mul_assoc, hσσ]
    · have h5 := ((h.slice z).1.norm_coe_le_norm p).trans (h4 z hz).1
      rw [hc, norm_zero, mul_zero] at h5
      exact norm_le_zero_iff.1 h5
  · have h5 : ∀ y : ℂ, y.re = 0 → Tendsto (fun x : ℝ => f ((σ * x : ℝ) + y) l) atTop (𝓝 (c l)) :=
      fun y hy => by
        refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
          norm_nonneg _) ((eventually_gt_atTop T').mono fun x hx => ?_) (by
            simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
              (tendsto_id.const_mul_atTop (half_pos hδ))).const_mul K'))
        have h6 : σ * (((σ * x : ℝ) : ℂ) + y).re = x := by simp [hy, ← mul_assoc, hσσ]
        have h7 := (h4 ((σ * x : ℝ) + y) (by rwa [h6])).2
        rw [h6] at h7
        exact (norm_le_pi_norm (f ((σ * x : ℝ) + y) - c) l).trans h7
    have h6 : ∀ z, f (z + I) l = -f z l := fun z => by
      simp only [f, h.form_translate, sheetMap_twistForm, hl]
      simp
    exact self_eq_neg.1 (tendsto_nhds_unique (h5 I Complex.I_re) ((h5 0 Complex.zero_re).neg.congr
      fun x => by rw [h6, add_zero]))
  · obtain ⟨C₃, hC₃, h5⟩ := h3 p₁ hp₁
    obtain ⟨M, hM0, hM⟩ := exists_norm_sheetMap_le hn hp₁
    have hE : ∀ z : ℂ, T ≤ σ * z.re → Real.exp (-(δ / 2 * (σ * z.re))) ≤
        Real.exp (δ * |T|) * Real.exp (-(δ / 2 * |z.re|)) := fun z hz => by
      rw [← Real.exp_add, hσ']
      refine Real.exp_le_exp.2 ?_
      have h6 : |σ * z.re| ≤ σ * z.re + 2 * |T| := abs_le.2
        ⟨by linarith [neg_abs_le T], by linarith [abs_nonneg T]⟩
      nlinarith
    refine ⟨(C₃ * (32 * |K| * Real.exp (-(δ / 2 * T)) * (|K'| * ‖c‖)) + |K'| +
      (M * (|C| * Real.exp (|b| * (|T| + |T'|))) + ‖c‖) * Real.exp (δ / 2 * T')) *
        Real.exp (δ * |T|), ?_⟩
    filter_upwards [h5, hM] with p h5 hM l z hz
    rw [mul_assoc _ (Real.exp (δ * |T|))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hE z hz) (by positivity))
    rcases lt_or_ge T' (σ * z.re) with h6 | h6
    · have h7 := (norm_le_pi_norm (f z - c) l).trans (h4 z h6).2
      have h8 : N z ≤ |K'| * ‖c‖ :=
        (h4 z h6).1.trans (mul_le_mul_of_nonneg_right (le_abs_self K') (norm_nonneg c))
      have h9 : Real.exp (-(δ * (σ * z.re))) ≤
          Real.exp (-(δ / 2 * T)) * Real.exp (-(δ / 2 * (σ * z.re))) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)
      have h10 : ‖sheetMap u p l (w (z, p)) - f z l‖ ≤ C₃ * (32 * |K| *
          (Real.exp (-(δ / 2 * T)) * Real.exp (-(δ / 2 * (σ * z.re)))) * (|K'| * ‖c‖)) :=
        (h5 (h.slice z) l).trans (mul_le_mul_of_nonneg_left ((hD z hz).trans (by gcongr)) hC₃)
      refine (norm_sub_le_norm_sub_add_norm_sub _ (f z l) _).trans ((add_le_add h10 h7).trans ?_)
      have h11 := mul_le_mul_of_nonneg_right (le_abs_self K') (Real.exp_nonneg
        (-(δ / 2 * (σ * z.re))))
      have h12 : 0 ≤ (M * (|C| * Real.exp (|b| * (|T| + |T'|))) + ‖c‖) * Real.exp (δ / 2 * T') *
        Real.exp (-(δ / 2 * (σ * z.re))) := by positivity
      linarith
    · have h7 : |z.re| ≤ |T| + |T'| := by
        rw [hσ']
        exact abs_le.2 ⟨by linarith [neg_abs_le T, abs_nonneg T'],
          by linarith [le_abs_self T', abs_nonneg T]⟩
      have h8 := (hM l (w (z, p))).trans (mul_le_mul_of_nonneg_left ((hC (z, p)).trans (mul_le_mul
        (le_abs_self C) (Real.exp_le_exp.2 (mul_le_mul (le_abs_self b) h7 (abs_nonneg _)
          (abs_nonneg b))) (Real.exp_nonneg _) (abs_nonneg C))) hM0)
      have h9 : 1 ≤ Real.exp (δ / 2 * T') * Real.exp (-(δ / 2 * (σ * z.re))) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      refine ((norm_sub_le _ _).trans (add_le_add h8 (norm_le_pi_norm c l))).trans
        ((le_mul_of_one_le_right (by positivity) h9).trans ?_)
      rw [add_mul (_ + |K'|), mul_assoc (_ + ‖c‖)]
      exact le_add_of_nonneg_left (by positivity)

/-- The sum of the squares of the coefficients in terms of the limits. -/
theorem sum_coordCoeff_sq_eq (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r)
    {σ T B ε b C : ℝ} (hσ : |σ| = 1) (hε : 0 < ε) (hb : b < Real.pi)
    (hC : ∀ z, ‖w z‖ ≤ C * Real.exp (b * |z.1.re|)) {p : curveRoots.Cover}
    (hp : curveRoots.proj p ∈ ordinary 2) {c : Fin 3 → ℂ} (hc : ∀ l (z : ℂ), T ≤ σ * z.re →
      ‖sheetMap u p l (w (z, p)) - c l‖ ≤ B * Real.exp (-(ε * |z.re|))) (z : ℂ) :
    ∑ j, coordCoeff u (fun k => w (z, p) k.succ) p j ^ 2 = ∑ j, (c j / sheetForm j p) ^ 2 := by
  obtain ⟨v, hv⟩ := exists_sum_coordCoeff_sq hn hu hp
  have h1 : ∀ z z', ∑ j, coordCoeff u (fun k => w (z, p) k.succ) p j ^ 2 =
      ∑ j, coordCoeff u (fun k => w (z', p) k.succ) p j ^ 2 := fun z z' => by
    rw [hv _ (h.mem _) (h.isNormalFree.sum_smul (z, p)),
      hv _ (h.mem _) (h.isNormalFree.sum_smul (z', p)), h.formSquare_eq hb hC p v z z']
  have h2 : ∀ j, Tendsto (fun x : ℝ => sheetMap u p j (w ((σ * x : ℝ), p))) atTop (𝓝 (c j)) :=
    fun j => by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
        norm_nonneg _) ((eventually_ge_atTop (max T 0)).mono fun x hx => ?_) (by
          simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (tendsto_id.const_mul_atTop hε)).const_mul B))
      have h3 : |((σ * x : ℝ) : ℂ).re| = x := by
        rw [Complex.ofReal_re, abs_mul, hσ, one_mul, abs_of_nonneg ((le_max_right _ _).trans hx)]
      have h4 := hc j (σ * x : ℝ) (by
        rw [Complex.ofReal_re, ← mul_assoc, ← abs_mul_abs_self, hσ, one_mul, one_mul]
        exact (le_max_left _ _).trans hx)
      rwa [h3] at h4
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun x => (h1 z (σ * x : ℝ)).trans ?_)
    (tendsto_finsetSum _ fun j _ => ((h2 j).div_const (sheetForm j p)).pow 2)
  exact Finset.sum_congr rfl fun j _ => by
    rw [sheetMap_apply, mul_div_cancel_left₀ _ (sheetForm_ne_zero hp j)]

end IsCoverField

end FurtherProofs.PropertyP
