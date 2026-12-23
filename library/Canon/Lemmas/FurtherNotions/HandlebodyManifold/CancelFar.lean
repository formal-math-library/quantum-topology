/-
Maps of the half-space of dimension four that are made the identity far out.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.HalfSpace

/-!
# The identity far out

Let `f` be a map of the half-space `ℝ⁴₊` which, seen from infinity by the inversion, is smooth at
the point at infinity with the differential `1`.  Then `f` is followed by a diffeomorphism of the
half-space such that the composite is the identity far out.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_diffeomorph_far`: the diffeomorphism.
-/

open Set Function Metric Topology Filter Module
open EuclideanGeometry (inversion)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- A smooth map of `ℝⁿ` with the differential `1` at the origin that maps the boundary of the
half-space into itself is near the origin the end of a family that keeps the half-space. -/
theorem exists_supportedFamily_of_germ {n : ℕ} {i : Fin n}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ F y)
    (hd : fderiv ℝ F 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
    (hb : ∀ᶠ y in 𝓝 0, y i = 0 → F y i = 0) :
    ∃ Θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Manifold.IsSupportedFamily univ Θ ∧ (∀ᶠ y in 𝓝 0, Θ 1 y = F y) ∧
      ∀ t y, SignType.sign (Θ t y i) = SignType.sign (y i) := by
  have hs : ∀ᶠ y in 𝓝 0, |F y i - y i| ≤ |y i| / 2 := by
    have h1 : HasStrictFDerivAt F (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) 0 :=
      hd ▸ hF.self_of_nhds.hasStrictFDerivAt (by simp)
    obtain ⟨S, hS, happ⟩ := h1.approximates_deriv_on_nhds (c := 1 / 2) (Or.inr (by norm_num))
    have h2 : Tendsto (fun y : EuclideanSpace ℝ (Fin n) => y - y i • EuclideanSpace.single i 1)
        (𝓝 0) (𝓝 0) := by
      have : Continuous fun y : EuclideanSpace ℝ (Fin n) =>
          y - y i • EuclideanSpace.single i (1 : ℝ) := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hS, h2.eventually hS, h2.eventually hb] with y hy hy' hy0
    have h3 := (PiLp.norm_apply_le _ i).trans (happ y hy _ hy')
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
    have h4 : F (y - y i • EuclideanSpace.single i 1) i = 0 := hy0 (by simp)
    simpa [h4, norm_smul, div_eq_inv_mul] using h3
  obtain ⟨W, hW, hWo, hW0⟩ := _root_.eventually_nhds_iff.1 (hF.and hs)
  have hℓ : ‖(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)‖ *
      ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by
    have : ‖(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        simpa using PiLp.norm_apply_le x i
    simpa using this
  obtain ⟨Θ, τ, hΘ, hkeep, -, -, hτ1, -, hΘF⟩ := Manifold.exists_supportedFamily_extending
    (K := {0}) (W := W) (O := univ) (V := ∅) (f := fun s y => y + s • (F y - y)) isCompact_singleton
    hWo (singleton_subset_iff.2 hW0)
    (by
      have h1 : ContDiffOn ℝ ∞ F W := fun y hy => (hW y hy).1.contDiffWithinAt
      have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => F p.2) (univ ×ˢ W) :=
        h1.comp contDiffOn_snd fun p hp => hp.2
      exact contDiffOn_snd.add (contDiffOn_fst.smul (h2.sub contDiffOn_snd)))
    (fun y _ => by simp) isOpen_univ isOpen_empty (fun _ y hy => hy.1.elim)
    (fun _ _ => injOn_singleton _ _)
    (fun s _ y hy => by
      obtain rfl := mem_singleton_iff.1 hy
      have h1 := (hF.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      rw [hd] at h1
      have h2 := (hasFDerivAt_id (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin n))).add
        ((h1.sub (hasFDerivAt_id (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin n)))).const_smul s)
      have h3 : fderiv ℝ (fun y => y + s • (F y - y)) 0 = _ := h2.fderiv
      rw [h3]
      simpa using bijective_id)
    (fun _ _ _ _ => Or.inl (mem_univ _))
  refine ⟨Θ, hΘ, ?_, fun t y => ?_⟩
  · rw [nhdsSet_singleton] at hΘF
    filter_upwards [hΘF] with y hy
    rw [hy 1, hτ1]
    simp
  · have h := hkeep (EuclideanSpace.proj i) 0 (EuclideanSpace.single i 1) (by simp) hℓ
      (fun r hr y hy => ?_) t y
    · simpa using h
    · have h1 := (hW y hy).2
      refine ⟨fun h2 => ?_, fun h2 => ?_⟩
      · have h3 : y i + r * (F y i - y i) = 0 := by simpa using h2
        have h4 : |y i| = r * |F y i - y i| := by
          rw [← abs_of_nonneg hr.1, ← abs_mul, ← abs_neg]
          exact congrArg _ (by linarith)
        have h5 := mul_le_mul hr.2 h1 (abs_nonneg _) zero_le_one
        have h6 : |y i| = 0 := le_antisymm (by linarith) (abs_nonneg _)
        exact abs_eq_zero.1 h6
      · have h3 : y i = 0 := h2
        rw [h3] at h1
        have h4 : F y i = 0 := by simpa using h1
        simp [h3, h4]

/-- A diffeomorphism of space that fixes the origin and the points far out, seen from infinity. -/
theorem contDiff_inversion_conj {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hA : ContDiff ℝ ∞ A) (hdet : ∀ y, 0 < (fderiv ℝ A y).det) (h0 : ∀ y, A y = 0 ↔ y = 0)
    {C : Set (EuclideanSpace ℝ (Fin 4))} (hC : IsCompact C) (hAC : ∀ y ∉ C, A y = y)
    (y : EuclideanSpace ℝ (Fin 4)) :
    ContDiffAt ℝ ∞ (fun y => inversion 0 1 (A (inversion 0 1 y))) y ∧
      0 < (fderiv ℝ (fun y => inversion 0 1 (A (inversion 0 1 y))) y).det := by
  rcases eq_or_ne y 0 with rfl | hy
  · have h1 : (fun y => inversion 0 1 (A (inversion 0 1 y))) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 4))]
        fun y => y := by
      have h2 := (EuclideanGeometry.tendsto_inversion_nhdsNE_center_cobounded
        (c := (0 : EuclideanSpace ℝ (Fin 4))) one_ne_zero).eventually
        (Bornology.isBounded_def.1 hC.isBounded)
      filter_upwards [eventually_nhdsWithin_iff.1 h2] with y hy
      rcases eq_or_ne y 0 with rfl | hy0
      · rw [EuclideanGeometry.inversion_self, (h0 0).2 rfl, EuclideanGeometry.inversion_self]
      · rw [hAC _ (hy hy0), EuclideanGeometry.inversion_inversion _ one_ne_zero]
    exact ⟨contDiffAt_id.congr_of_eventuallyEq h1, by
      rw [h1.fderiv_eq]
      simp [ContinuousLinearMap.det]⟩
  · have hI : ∀ {z : EuclideanSpace ℝ (Fin 4)}, z ≠ 0 → ContDiffAt ℝ ∞ (inversion 0 1) z :=
      fun hz => contDiffAt_const.inversion contDiffAt_const contDiffAt_id hz
    have h1 : inversion 0 1 y ≠ 0 := (EuclideanGeometry.inversion_eq_center one_ne_zero).not.2 hy
    have h2 : A (inversion 0 1 y) ≠ 0 := (h0 _).not.2 h1
    have h3 : ContDiffAt ℝ ∞ (fun y => A (inversion 0 1 y)) y := hA.contDiffAt.comp y (hI hy)
    refine ⟨ContDiffAt.comp (g := inversion 0 1) y (hI h2) h3, ?_⟩
    have h4 : fderiv ℝ (fun y => inversion 0 1 (A (inversion 0 1 y))) y =
        (fderiv ℝ (inversion 0 1) (A (inversion 0 1 y))).comp
          ((fderiv ℝ A (inversion 0 1 y)).comp (fderiv ℝ (inversion 0 1) y)) := by
      rw [← fderiv_comp y (hA.differentiable (by simp) _) ((hI hy).differentiableAt (by simp))]
      exact fderiv_comp y ((hI h2).differentiableAt (by simp)) (h3.differentiableAt (by simp))
    have h5 : ∀ L M : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4),
        (L.comp M).det = L.det * M.det := fun L M => LinearMap.det_comp _ _
    rw [h4, h5, h5]
    have h6 := det_fderiv_inversion_neg hy
    have h7 := det_fderiv_inversion_neg h2
    have h8 := hdet (inversion 0 1 y)
    nlinarith [mul_pos_of_neg_of_neg h6 h7]

/-- **The identity far out**: a map `f` of the half-space which, seen from infinity, is smooth with
the differential `1` is followed by a diffeomorphism such that the composite is the identity far
out. -/
theorem exists_diffeomorph_far {f : EuclideanHalfSpace 4 → EuclideanHalfSpace 4}
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hF : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ F y) (h0 : F 0 = 0)
    (hd : fderiv ℝ F 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)))
    (hb : ∀ᶠ y in 𝓝 0, y 0 = 0 → F y 0 = 0)
    (hf : ∃ R, ∀ x : EuclideanHalfSpace 4, R ≤ ‖x.1‖ → (halfInvert (f x)).1 = F (halfInvert x).1) :
    ∃ Ψ : EuclideanHalfSpace 4 ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ EuclideanHalfSpace 4,
      (∃ R, ∀ x : EuclideanHalfSpace 4, R ≤ ‖x.1‖ → Ψ (f x) = x) ∧
      ∀ o x, (Manifold.Orientation.ofModel (𝓡∂ 4) o).PreservesAt
        (Manifold.Orientation.ofModel (𝓡∂ 4) o) Ψ x := by
  obtain ⟨Θ, hΘ, hΘF, hsign⟩ := exists_supportedFamily_of_germ hF hd hb
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hsign' : ∀ t y, SignType.sign (Θ' t y 0) = SignType.sign (y 0) := fun t y => by
    rw [← hsign t (Θ' t y), (hinv t y).2]
  have h1 : Θ 1 0 = 0 := hΘF.self_of_nhds.trans h0
  have h1' : Θ' 1 0 = 0 := by simpa [h1] using (hinv 1 0).1
  have key : ∀ A : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      Manifold.IsSupportedFamily univ A → (∀ t y, SignType.sign (A t y 0) = SignType.sign (y 0)) →
      A 1 0 = 0 → ∃ G : EuclideanHalfSpace 4 → EuclideanHalfSpace 4,
        (∀ x, (G x).1 = inversion 0 1 (A 1 (inversion 0 1 x.1))) ∧
        ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ G ∧ ∀ o x, (Manifold.Orientation.ofModel (𝓡∂ 4) o).PreservesAt
          (Manifold.Orientation.ofModel (𝓡∂ 4) o) G x := by
    intro A hA hs hA0
    have h2 : ∀ y, A 1 y = 0 ↔ y = 0 := fun y =>
      ⟨fun h => (hA.bijective 1).1 (h.trans hA0.symm), fun h => h ▸ hA0⟩
    obtain ⟨C, hC, -, hAC⟩ := hA.2.2.2
    have h3 := contDiff_inversion_conj (hA.contDiff 1) (hA.det_fderiv_pos 1) h2 hC (hAC 1)
    refine ⟨fun x => halfInvert ⟨A 1 (halfInvert x).1, ?_⟩, fun x => rfl, fun x =>
      contMDiffAt_of_ambient (h3 x.1).1 (Eventually.of_forall fun _ => rfl), fun o x =>
      preservesAt_of_ambient (h3 x.1).1 (Eventually.of_forall fun _ => rfl) (h3 x.1).2 o⟩
    have h4 := (halfInvert x).2
    rw [← sign_nonneg_iff] at h4 ⊢
    exact h4.trans_eq (hs 1 _).symm
  obtain ⟨G, hG, hGs, -⟩ := key Θ hΘ hsign h1
  obtain ⟨G', hG', hGs', ho⟩ := key Θ' hΘ' hsign' h1'
  refine ⟨⟨⟨G', G, fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩, hGs', hGs⟩, ?_, ho⟩
  · rw [hG, hG', EuclideanGeometry.inversion_inversion _ one_ne_zero, (hinv 1 _).2,
      EuclideanGeometry.inversion_inversion _ one_ne_zero]
  · rw [hG', hG, EuclideanGeometry.inversion_inversion _ one_ne_zero, (hinv 1 _).1,
      EuclideanGeometry.inversion_inversion _ one_ne_zero]
  · obtain ⟨R, hR⟩ := hf
    obtain ⟨ε, hε, hΘε⟩ := Metric.eventually_nhds_iff.1 hΘF
    refine ⟨max R (2 / ε), fun x hx => Subtype.ext ((hG' _).trans ?_)⟩
    have h2 : Θ 1 (halfInvert x).1 = F (halfInvert x).1 := by
      refine hΘε ?_
      rw [dist_zero_right, norm_halfInvert]
      have h3 := (le_max_right _ _).trans hx
      calc ‖x.1‖⁻¹ ≤ (2 / ε)⁻¹ := inv_anti₀ (by positivity) h3
        _ = ε / 2 := by rw [inv_div]
        _ < ε := half_lt_self hε
    have h4 : inversion 0 1 (f x).1 = Θ 1 (halfInvert x).1 :=
      (hR x ((le_max_left _ _).trans hx)).trans h2.symm
    rw [h4, (hinv 1 _).1]
    exact EuclideanGeometry.inversion_inversion _ one_ne_zero _

end FurtherNotions.RelativeHandlebody

end
