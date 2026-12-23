/-
A field of complex structures which interchanges two others near an orbit.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.DegreeIntegral
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Imaginary
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symmetry
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Deformation

/-!
# Fields which interchange two complex structures

At a point two imaginary unit quaternions are interchanged by the half turn about the middle between
them.  So for any two fields of complex structures on forms there is a third one which interchanges
them near some orbit, and is equal to one of them far out.

## Main results

* `FurtherProofs.PropertyP.IsComplexField.of_eq_compl`: changes in a compact set.
* `FurtherProofs.PropertyP.exists_swapField`: the third field.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {s s' v : M → ℍ[ℝ]}

/-- **A field of complex structures may be changed in a compact set.** -/
theorem IsComplexField.of_eq_compl (hs : IsComplexField he G s) (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v)
    (hv2 : ∀ x, v x * v x = -1) (hvG : ∀ (g : G) x, v (g • x) = v x) {K : Set M} (hK : IsCompact K)
    (h : ∀ x ∉ K, v x = s x) : IsComplexField he G v := by
  have hvs : ∀ x ∉ K, v =ᶠ[𝓝 x] s := fun x hx => by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using h y hy
  have hd : ∀ x ∉ K, ∀ i, frameDeriv e i v x = frameDeriv e i s x := fun x hx i => by
    simp only [frameDeriv, (hvs x hx).mfderiv_eq]
    rfl
  refine ⟨hv, hv2, hvG, ?_, HasCompactSupport.intro
    (hK.union hs.hasCompactSupport.isCompact) fun x hx => ?_⟩
  · obtain ⟨C, hC⟩ := hs.exists_bound
    have h1 : ∀ i, ∃ D, ∀ x ∈ K, ‖frameDeriv e i v x‖ ≤ D := fun i =>
      hK.exists_bound_of_continuousOn (continuous_frameDeriv
        (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hv (by simp)).continuousOn
    choose D hD using h1
    refine ⟨max C (∑ i, |D i|), fun i x => ?_⟩
    by_cases hx : x ∈ K
    · exact (hD i x hx).trans ((le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |D i|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans (le_max_right _ _)))
    · exact (hd x hx i ▸ hC i x).trans (le_max_left _ _)
  · rw [mem_union, not_or] at hx
    have h1 : leftCommutator he v x = leftCommutator he s x := by
      simp only [leftCommutator, hd x hx.1, h x hx.1]
    rw [h1]
    exact image_eq_zero_of_notMem_tsupport hx.2

/-- Square roots of `-1` are imaginary. -/
private theorem re_eq_zero_of_mul_self {p : ℍ[ℝ]} (h : p * p = -1) : p.re = 0 := by
  have h1 : ‖p‖ * ‖p‖ = 1 := by rw [← norm_mul, h, norm_neg, norm_one]
  exact Quaternion.sq_eq_neg_normSq.1 (by
    rw [sq, h, Quaternion.normSq_eq_norm_mul_self, h1, Quaternion.coe_one])

/-- No square root of `-1` commutes with all imaginary quaternions. -/
private theorem exists_ne_of_mul_self {p : ℍ[ℝ]} (h : p * p = -1) :
    ∃ c : ℍ[ℝ], c.re = 0 ∧ p * c ≠ c * p := by
  by_contra! h1
  obtain ⟨i, hi0, hi1, hi2, hi3⟩ : ∃ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨j, hj0, hj1, hj2, hj3⟩ : ∃ j : ℍ[ℝ], j.re = 0 ∧ j.imI = 0 ∧ j.imJ = 1 ∧ j.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  have h2 := congrArg (fun w : ℍ[ℝ] => (w.imJ, w.imK)) (h1 i hi0)
  have h3 := congrArg (fun w : ℍ[ℝ] => w.imK) (h1 j hj0)
  have h4 := congrArg (fun w : ℍ[ℝ] => w.re) h
  simp only [Quaternion.re_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Prod.mk.injEq, hi0, hi1,
    hi2, hi3, hj0, hj1, hj2, hj3, Quaternion.re_neg, Quaternion.re_one] at h2 h3 h4
  have h5 := re_eq_zero_of_mul_self h
  have h6 : p.imI = 0 := by linarith
  have h7 : p.imJ = 0 := by linarith
  have h8 : p.imK = 0 := by linarith
  rw [h5, h6, h7, h8] at h4
  linarith

omit [T2Space M] in
/-- The half turn about `b` interchanges the complex structures, and `b` is not opposite to `s'`. -/
private theorem exists_bisector [Nonempty M] (hs : IsComplexField he G s)
    (hs' : IsComplexField he G s') : ∃ b : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ b ∧
      (∀ (g : G) x, b (g • x) = b x) ∧ (∀ x, (b x).re = 0 ∧ b x * s x = s' x * b x ∧
        b x * s' x = s x * b x ∧ (b x * s' x).re ≤ 0) ∧ ∃ x, b x ≠ 0 := by
  by_cases h : ∃ x, s x + s' x ≠ 0
  · refine ⟨fun x => s x + s' x, hs.contMDiff.add hs'.contMDiff, fun g x => by
      simp only [hs.smul, hs'.smul], fun x => ⟨?_, ?_, ?_, ?_⟩, h⟩
    · rw [Quaternion.re_add, re_eq_zero_of_mul_self (hs.mul_self x),
        re_eq_zero_of_mul_self (hs'.mul_self x), add_zero]
    · rw [add_mul, mul_add, hs.mul_self, hs'.mul_self, add_comm]
    · rw [add_mul, mul_add, hs.mul_self, hs'.mul_self, add_comm]
    · have h1 : ‖s x * s' x‖ = 1 := by rw [norm_mul, hs.norm_eq_one, hs'.norm_eq_one, one_mul]
      rw [add_mul, hs'.mul_self, Quaternion.re_add, Quaternion.re_neg, Quaternion.re_one]
      linarith [(le_abs_self _).trans (abs_re_le_norm (s x * s' x))]
  · push Not at h
    have h' : ∀ x, s' x = -s x := fun x => eq_neg_of_add_eq_zero_right (h x)
    have x₀ := Classical.arbitrary M
    obtain ⟨c, hc, hc0⟩ := exists_ne_of_mul_self (hs.mul_self x₀)
    have hc1 : c + s x₀ * c * s x₀ ≠ 0 := fun h1 => hc0 (by
      have h2 := congrArg (s x₀ * ·) h1
      simp only [mul_add, mul_zero, ← mul_assoc, hs.mul_self] at h2
      rwa [neg_one_mul, neg_mul, ← sub_eq_add_neg, sub_eq_zero] at h2)
    refine ⟨fun x => c + s x * c * s x, contMDiff_const.add (contDiff_mul.comp_contMDiff
      ((contDiff_mul.comp_contMDiff (hs.contMDiff.prodMk_space contMDiff_const)).prodMk_space
        hs.contMDiff)), fun g x => by simp only [hs.smul], fun x => ⟨?_, ?_, ?_, ?_⟩, x₀, hc1⟩
    · rw [Quaternion.re_add, re_mul_comm, ← mul_assoc, hs.mul_self, neg_one_mul, Quaternion.re_neg,
        add_neg_cancel]
    · rw [h', add_mul, mul_assoc _ (s x) (s x), hs.mul_self]
      simp only [neg_mul, mul_add, ← mul_assoc, hs.mul_self]
      simp
      abel
    · rw [h', mul_neg, add_mul, mul_assoc _ (s x) (s x), hs.mul_self]
      simp only [mul_add, ← mul_assoc, hs.mul_self]
      simp
    · rw [h', mul_neg, add_mul, mul_assoc _ (s x) (s x), hs.mul_self, mul_neg_one,
        Quaternion.re_neg, Quaternion.re_add, Quaternion.re_neg, re_mul_comm]
      linarith

/-- **A third field of complex structures** interchanges two others where the function `f` is not
negative. -/
theorem exists_swapField [Nonempty M] (hs : IsComplexField he G s) (hs' : IsComplexField he G s')
    {τ : M → ℝ} (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hτc : ∀ R, IsCompact {x | τ x ≤ R})
    (hτG : ∀ (g : G) x, τ (g • x) = τ x) :
    ∃ (v : M → ℍ[ℝ]) (f : M → ℝ), IsComplexField he G v ∧ ContMDiff I 𝓘(ℝ) ∞ f ∧
      (∀ (g : G) x, f (g • x) = f x) ∧ IsCompact {x | 0 ≤ f x} ∧ (∃ x, 1 < f x) ∧
        ∀ x, 0 ≤ f x → v x * s x = s' x * v x ∧ v x * s' x = s x * v x := by
  obtain ⟨b, hb, hbG, hbs, x₀, hx₀⟩ := exists_bisector hs hs'
  -- a function of compact support which is positive at the point only where `b` is not zero
  set f₀ : M → ℝ := fun x => ‖b x‖ ^ 2 * Real.smoothTransition (τ x₀ + 2 - τ x) with hf₀
  have hf₀s : ContMDiff I 𝓘(ℝ) ∞ f₀ := (((contDiff_norm_sq ℝ).comp_contMDiff hb).mul
    (Real.smoothTransition.contDiff.comp_contMDiff (contMDiff_const.sub hτ)) :)
  have hf₀c : 0 < f₀ x₀ := mul_pos (by positivity)
    (Real.smoothTransition.pos_of_pos (by linarith))
  have hf₀b : ∀ x, 0 < f₀ x → b x ≠ 0 ∧ τ x ≤ τ x₀ + 2 := fun x hx => by
    refine ⟨fun h => ?_, ?_⟩
    · simp [hf₀, h] at hx
    · by_contra! h
      simp only [hf₀] at hx
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero] at hx
      exact hx.false
  set f : M → ℝ := fun x => 3 * (f₀ x / f₀ x₀) - 1 with hf
  have hfs : ContMDiff I 𝓘(ℝ) ∞ f := (contMDiff_const.mul (hf₀s.div_const _)).sub contMDiff_const
  have hff : ∀ x, 0 < f x + 1 → 0 < f₀ x := fun x hx => by
    have h1 : 0 < f₀ x / f₀ x₀ := by
      simp only [hf] at hx
      linarith
    exact (div_pos_iff_of_pos_right hf₀c).1 h1
  have hfc : IsCompact {x | 0 ≤ f x} := by
    exact (hτc (τ x₀ + 2)).of_isClosed_subset (isClosed_le continuous_const hfs.continuous)
      fun x (hx : 0 ≤ f x) => (hf₀b x (hff x (by linarith))).2
  -- the third field
  set θ : M → ℝ := fun x => Real.smoothTransition (f x + 1) with hθ
  have hθs : ContMDiff I 𝓘(ℝ) ∞ θ :=
    Real.smoothTransition.contDiff.comp_contMDiff (hfs.add contMDiff_const)
  have hθ0 : ∀ x, θ x ≠ 0 → 0 < f₀ x := fun x hx => hff x (by
    by_contra! h
    exact hx (Real.smoothTransition.zero_of_nonpos h))
  set u : M → ℍ[ℝ] := fun x => (1 - θ x) • s' x + θ x • b x with hu
  have hus : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u :=
    ((contMDiff_const.sub hθs).smul hs'.contMDiff).add (hθs.smul hb)
  have hu0 : ∀ x, u x ≠ 0 := fun x hx => by
    have h1 := congrArg (fun w : ℍ[ℝ] => (w * s' x).re) hx
    simp only [hu, add_mul, smul_mul_assoc, hs'.mul_self, Quaternion.re_add, Quaternion.re_smul,
      smul_eq_mul, Quaternion.re_neg, Quaternion.re_one, zero_mul, Quaternion.re_zero] at h1
    have h2 := mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg (f x + 1))
      (hbs x).2.2.2
    have h3 : θ x = 1 := by linarith [Real.smoothTransition.le_one (f x + 1)]
    have h4 := hx
    simp only [hu, h3, sub_self, zero_smul, one_smul, zero_add] at h4
    exact (hf₀b x (hθ0 x (by rw [h3]; exact one_ne_zero))).1 h4
  have hur : ∀ x, (u x).re = 0 := fun x => by
    simp [hu, re_eq_zero_of_mul_self (hs'.mul_self x), (hbs x).1]
  refine ⟨fun x => ‖u x‖⁻¹ • u x, f, hs'.of_eq_compl (fun x => ?_) (fun x => ?_) (fun g x => ?_)
    (hτc (τ x₀ + 2)) fun x hx => ?_, hfs, fun g x => ?_, hfc, ⟨x₀, ?_⟩, fun x hx => ?_⟩
  · exact (contMDiffOn_normalize hus).contMDiffAt
      ((isOpen_ne.preimage hus.continuous).mem_nhds (hu0 x))
  · have h1 := norm_ne_zero_iff.2 (hu0 x)
    rw [smul_mul_smul_comm, ← sq (u x), Quaternion.sq_eq_neg_normSq.2 (hur x), smul_neg,
      Quaternion.normSq_eq_norm_mul_self, Quaternion.smul_coe, mul_mul_mul_comm,
      inv_mul_cancel₀ h1, one_mul, Quaternion.coe_one]
  · simp only [hu, hθ, hf, hf₀, hs'.smul, hbG, hτG]
  · have h1 : θ x = 0 := by
      by_contra h1
      exact hx (hf₀b x (hθ0 x h1)).2
    simp only [hu, h1, sub_zero, one_smul, zero_smul, add_zero, hs'.norm_eq_one, inv_one]
  · simp only [hf, hf₀, hbG, hτG]
  · simp only [hf, div_self hf₀c.ne']
    norm_num
  · have h1 : θ x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [hu, h1, sub_self, zero_smul, one_smul, zero_add, smul_mul_assoc, mul_smul_comm,
      (hbs x).2.1, (hbs x).2.2.1, and_self]

end FurtherProofs.PropertyP
