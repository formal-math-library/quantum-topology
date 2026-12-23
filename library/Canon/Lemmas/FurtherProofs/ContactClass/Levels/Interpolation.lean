/-
An isotopy between the negative sides of two functions with regular interpolation.
-/
import Canon.Lemmas.Manifold.VectorFieldThrough
import Canon.Lemmas.FurtherProofs.ContactClass.Levels.AlongField

/-!
# Interpolation between levels

If zero is a regular value of each function on the segment between two functions on a closed
manifold, then an isotopy carries the part where the first function is negative to that where the
second is.  It fixes the points at which the functions agree.

## Main results

* `FurtherProofs.ContactClass.exists_isotopy_interpolation`: the isotopy.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A functional that is not zero is positive somewhere. -/
theorem exists_apply_pos {A : E →L[ℝ] ℝ} (hA : A ≠ 0) : ∃ v, 0 < A v := by
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 hA
  rcases lt_or_gt_of_ne (show A w ≠ 0 from hw) with h | h
  exacts [⟨-w, by simpa using h⟩, ⟨w, h⟩]

/-- Two functionals are positive at one place if no functional between them vanishes. -/
private theorem exists_pos_pos {A B : E →L[ℝ] ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • A + s • B ≠ 0) : ∃ v, 0 < A v ∧ 0 < B v := by
  by_contra! hAB
  obtain ⟨v, hv⟩ := exists_apply_pos (A := A) (by simpa using h 0 (by simp))
  have hB := hAB v hv
  have hker : ∀ w, A w = 0 → B w = 0 := fun w hw => by
    by_contra hw0
    have h1 := hAB (v + ((1 - B v) / B w) • w) (by simpa [hw] using hv)
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw0] at h1
    exact h1.not_gt (sub_lt_iff_lt_add'.1 (sub_lt_sub_right zero_lt_one _))
  have hd : 0 < A v - B v := sub_pos.2 (hB.trans_lt hv)
  refine h (A v / (A v - B v)) ⟨by positivity, (div_le_one hd).2
      (le_sub_iff_add_le.2 (add_le_of_le_of_nonpos le_rfl hB))⟩
    (ContinuousLinearMap.ext fun w => ?_)
  have h1 := hker (w - (A w / A v) • v) (by simp [hv.ne'])
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h1
  show (1 - A v / (A v - B v)) * A w + A v / (A v - B v) * B w = 0
  rw [h1]
  field_simp
  ring

variable [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- **Interpolation between levels.**  If zero is a regular value of each function between `f` and
`g`, an isotopy carries the negative side of `f` to that of `g` and fixes the points at which the
functions agree. -/
theorem exists_isotopy_interpolation [CompactSpace M] {f g : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g)
    (hfg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (1 - s) * f x + s * g x = 0 →
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => (1 - s) * f y + s * g y) x ≠ 0) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, E) ψ ∧
      ψ 1 '' {x | f x < 0} = {x | g x < 0} ∧ ∀ x, f x = g x → ∀ r, ψ r x = x := by
  let A : M → E →L[ℝ] ℝ := fun x => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x
  let B : M → E →L[ℝ] ℝ := fun x => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x
  have hAB : ∀ s x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => (1 - s) * f y + s * g y) x =
      ((1 - s) • A x + s • B x : E →L[ℝ] ℝ) := fun s x =>
    (((hf.mdifferentiableAt (by simp)).hasMFDerivAt.const_smul (1 - s)).add
      ((hg.mdifferentiableAt (by simp)).hasMFDerivAt.const_smul s)).mfderiv
  let t : (x : M) → Set (TangentSpace 𝓘(ℝ, E) x) := fun x =>
    ⋂ s ∈ {s ∈ Icc (0 : ℝ) 1 | (1 - s) * f x + s * g x = 0},
      {v : E | 0 < ((1 - s) • A x + s • B x : E →L[ℝ] ℝ) v}
  -- one vector serves all times
  have hne : ∀ x, (t x).Nonempty := fun x => by
    by_cases h0 : f x = 0 ∧ g x = 0
    · obtain ⟨v, hv, hv'⟩ := exists_pos_pos fun s hs => hAB s x ▸ hfg s hs x (by simp [h0])
      refine ⟨v, mem_iInter₂.2 fun s hs => ?_⟩
      show 0 < (1 - s) * A x v + s * B x v
      rcases hs.1.1.eq_or_lt with h1 | h1
      · simpa [← h1] using hv
      · have := mul_nonneg (sub_nonneg.2 hs.1.2) hv.le
        positivity
    · by_cases h1 : ∃ s ∈ Icc (0 : ℝ) 1, (1 - s) * f x + s * g x = 0
      · obtain ⟨s, hs, hs0⟩ := h1
        obtain ⟨v, hv⟩ := exists_apply_pos (hAB s x ▸ hfg s hs x hs0)
        refine ⟨v, mem_iInter₂.2 fun r hr => ?_⟩
        have hrs : r = s := by
          have h2 : (r - s) * (g x - f x) = 0 := by linarith [hr.2]
          refine sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right fun h3 => h0 ?_)
          rw [sub_eq_zero.1 h3] at hs0 ⊢
          exact ⟨by linarith, by linarith⟩
        exact hrs ▸ hv
      · exact ⟨0, mem_iInter₂.2 fun s hs => (h1 ⟨s, hs⟩).elim⟩
  have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ Z : (x : M) → TangentSpace 𝓘(ℝ, E) x,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle 𝓘(ℝ, E) M)) U ∧
        ∀ y ∈ U, Z y ∈ t y := fun x₀ => by
    obtain ⟨v, hv⟩ := hne x₀
    obtain ⟨Z, hZ, rfl⟩ := Manifold.exists_contMDiff_vectorField_apply_eq x₀ v
    have ha : Continuous fun y => A y (Z y) := (contMDiffOn_univ.1
      (Manifold.contMDiffOn_mfderiv_apply_field hf hZ.contMDiffOn)).continuous
    have hb : Continuous fun y => B y (Z y) := (contMDiffOn_univ.1
      (Manifold.contMDiffOn_mfderiv_apply_field hg hZ.contMDiffOn)).continuous
    have h1 := IsCompact.eventually_forall_of_forall_eventually
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (x₀ := x₀)
      (P := fun y s => (1 - s) * f y + s * g y = 0 →
        0 < (1 - s) * A y (Z y) + s * B y (Z y)) fun s hs => by
          by_cases h0 : (1 - s) * f x₀ + s * g x₀ = 0
          · have h1 := mem_iInter₂.1 hv s ⟨hs, h0⟩
            have h2 : Continuous fun p : M × ℝ =>
              (1 - p.2) * A p.1 (Z p.1) + p.2 * B p.1 (Z p.1) :=
              ((continuous_const.sub continuous_snd).mul (ha.comp continuous_fst)).add
                (continuous_snd.mul (hb.comp continuous_fst))
            filter_upwards [h2.continuousAt.eventually_const_lt h1] with p hp _ using hp
          · have h2 : Continuous fun p : M × ℝ => (1 - p.2) * f p.1 + p.2 * g p.1 :=
              ((continuous_const.sub continuous_snd).mul (hf.continuous.comp continuous_fst)).add
                (continuous_snd.mul (hg.continuous.comp continuous_fst))
            filter_upwards [h2.continuousAt.eventually_ne h0] with p hp hp' using (hp hp').elim
    exact ⟨_, h1, Z, hZ.contMDiffOn, fun y hy => mem_iInter₂.2 fun s hs => hy s hs.1 hs.2⟩
  obtain ⟨X, hX⟩ := exists_contMDiffSection_forall_mem_convex_of_local 𝓘(ℝ, E)
    (TangentSpace 𝓘(ℝ, E)) t (fun x => convex_iInter₂ fun s _ => convex_halfSpace_gt
      ((1 - s) • A x + s • B x : E →L[ℝ] ℝ).toLinearMap.isLinear 0) hloc
  obtain ⟨θ, hθ, hθ0, hθv, hθa, -⟩ := Manifold.exists_contMDiff_flow X.contMDiff isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => (hx (mem_univ x)).elim
  obtain ⟨ψ, hψ, hψfg, -, -, hψx⟩ := exists_isotopy_level_along X.contMDiff hθ hθ0 hθv hθa
    (h := fun p => (1 - p.1) * f p.2 + p.1 * g p.2)
    (((contMDiff_const.sub contMDiff_fst).mul (hf.comp contMDiff_snd)).add
      (contMDiff_fst.mul (hg.comp contMDiff_snd))) fun s hs x h0 => by
        have h1 := mem_iInter₂.1 (hX x) s ⟨hs, h0⟩
        exact (congrArg (fun D : E →L[ℝ] ℝ => D (X x)) (hAB s x)).trans_ne h1.ne'
  refine ⟨ψ, hψ, by simpa using hψfg, fun x hx => hψx x fun s _ => ?_⟩
  show (1 - s) * f x + s * g x = (1 - 0) * f x + 0 * g x
  rw [hx]
  ring

end FurtherProofs.ContactClass

end
