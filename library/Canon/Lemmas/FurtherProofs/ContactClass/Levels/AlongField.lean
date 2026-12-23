/-
Following a regular level of a family of functions along the orbits of a field.
-/
import Canon.Lemmas.Manifold.GrayStability.Flow
import Canon.Lemmas.Manifold.LevelFamily

/-!
# Levels along a field

Let a vector field be nowhere tangent to the zero levels of a family of functions on a closed
manifold.  Then an isotopy which moves every point on its orbit of the field carries the part where
the first function is negative to the same part of the last.

## Main results

* `FurtherProofs.ContactClass.eq_flow_of_velocity`: a curve whose velocity is a multiple of a
  field runs on one orbit.
* `FurtherProofs.ContactClass.exists_isotopy_level_along`: the isotopy.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {v : (x : M) → TangentSpace 𝓘(ℝ, E) x} {θ : ℝ → M → M}

omit [FiniteDimensional ℝ E] in
/-- **A curve whose velocity is a multiple of a field runs on one orbit** of the flow `θ` of the
field; the time of the flow is the integral of the factor. -/
theorem eq_flow_of_velocity
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × M => θ p.1 p.2)
    (hθ0 : ∀ x, θ 0 x = x) (hθv : ∀ x, IsMIntegralCurve (fun t => θ t x) v)
    (hθa : ∀ s t x, θ (s + t) x = θ s (θ t x)) {γ : ℝ → M} {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (hγ : ∀ s ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (f s • v (γ s)))) {s t : ℝ} (hs : s ∈ Ioo a b)
    (ht : t ∈ Ioo a b) : γ t = θ (∫ r in s..t, f r) (γ s) := by
  let F : ℝ → ℝ := fun t => ∫ r in s..t, f r
  have hF : ∀ t, HasDerivAt F (f t) t := fun t => (hf.integral_hasStrictDerivAt s t).hasDerivAt
  have hθd : ∀ p : ℝ × M, MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E)
      (fun p : ℝ × M => θ p.1 p.2) p := fun p => (hθ p).mdifferentiableAt (by simp)
  -- the flow keeps its field
  have hkeep : ∀ t x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (θ t) x (v x) = v (θ t x) := fun t x => by
    have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (θ t) (θ 0 x) :=
      (hθ.comp (contMDiff_const.prodMk contMDiff_id) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (θ t)
        ).mdifferentiableAt (by simp)
    have h1 := hd.hasMFDerivAt.comp (0 : ℝ) (hθv x 0)
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => θ (s + t) x) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (v (θ (0 + t) x))) := (hθv x).comp_add t 0
    rw [show (fun s => θ (s + t) x) = θ t ∘ fun s => θ s x from
      funext fun s => by rw [add_comm, hθa, comp_apply]] at h2
    have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)
    have h4 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (θ t) (θ 0 x) ((1 : ℝ) • v (θ 0 x)) =
      (1 : ℝ) • v (θ (0 + t) x) := h3
    rwa [one_smul, one_smul, hθ0, zero_add] at h4
  have h1 : IsMIntegralCurveOn (fun t => θ (-F t) (γ t))
      (fun x => (0 : TangentSpace 𝓘(ℝ, E) x)) (Ioo a b) := by
    intro t ht
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => -F t) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (-f t)) := (hF t).neg.hasFDerivAt.hasMFDerivAt
    refine (HasMFDerivAt.comp t (hθd (-F t, γ t)).hasMFDerivAt
      (h2.prodMk (hγ t ht))).hasMFDerivWithinAt.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    have h3 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun p : ℝ × M => θ p.1 p.2) (-F t, γ t)
        ((1 : ℝ) • -f t, (1 : ℝ) • f t • v (γ t)) = 0 := by
      refine (mfderiv_prod_eq_add_apply (hθd (-F t, γ t))).trans ?_
      have h4 := DFunLike.congr_fun (hθv (γ t) (-F t)).mfderiv ((1 : ℝ) • -f t)
      have h5 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (θ (-F t)) (γ t) ((1 : ℝ) • f t • v (γ t)) =
          f t • v (θ (-F t) (γ t)) := by rw [map_smul, map_smul, hkeep, one_smul]
      refine (congrArg₂ (fun a b : E => a + b) h4 h5).trans ?_
      show ((1 : ℝ) • -f t) • (v (θ (-F t) (γ t)) : E) + f t • v (θ (-F t) (γ t)) = 0
      rw [one_smul, neg_smul, neg_add_cancel]
    exact h3.trans (smul_zero (1 : ℝ)).symm
  have h2 := Manifold.eq_of_isMIntegralCurveOn_Ioo_of_eq_zero h1 hs isOpen_univ
    (fun _ _ => rfl) (mem_univ _) ht
  rw [show F s = 0 from intervalIntegral.integral_same, neg_zero, hθ0] at h2
  rw [← h2, ← hθa, add_neg_cancel, hθ0]

/-- **A regular level is followed along a field.**  If the field `v` with the flow `θ` is nowhere
tangent to the zero levels of the functions `h (s, ·)`, `s ∈ [0, 1]`, on a closed manifold, then an
isotopy that moves the points along the orbits of `v` carries the negative side of `h (0, ·)` to
that of `h (1, ·)`.  It keeps the signs of the functions at all times, and points at which the
functions agree stay. -/
theorem exists_isotopy_level_along [CompactSpace M]
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × M => θ p.1 p.2)
    (hθ0 : ∀ x, θ 0 x = x) (hθv : ∀ x, IsMIntegralCurve (fun t => θ t x) v)
    (hθa : ∀ s t x, θ (s + t) x = θ s (θ t x)) {h : ℝ × M → ℝ}
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ h)
    (hvh : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, h (s, x) = 0 →
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => h (s, y)) x (v x) ≠ 0) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, E) ψ ∧
      ψ 1 '' {x | h (0, x) < 0} = {x | h (1, x) < 0} ∧
      (∀ x, ∃ a : ℝ → ℝ, Continuous a ∧ a 0 = 0 ∧ ∀ r, ψ r x = θ (a r) x) ∧
      (∃ σ : ℝ → ℝ, Continuous σ ∧ σ 0 = 0 ∧ σ 1 = 1 ∧ (∀ r, σ r ∈ Icc (0 : ℝ) 1) ∧
        ∀ r x, ∃ k : ℝ, 0 < k ∧ h (σ r, ψ r x) = k * h (0, x)) ∧
      ∀ x, (∀ s ∈ Icc (0 : ℝ) 1, h (s, x) = h (0, x)) → ∀ r, ψ r x = x := by
  let J := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)
  -- the family at times that stay in the unit interval
  let H : ℝ × M → ℝ := fun p => h (Real.smoothTransition p.1, p.2)
  have hH : ContMDiff J 𝓘(ℝ, ℝ) ∞ H := hh.comp
    (((Real.smoothTransition.contDiff (n := ⊤)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  let d : ℝ × M → ℝ := fun p => mfderiv J 𝓘(ℝ, ℝ) H p ((1 : ℝ), (0 : E))
  let g : ℝ × M → ℝ := fun p => mfderiv J 𝓘(ℝ, ℝ) H p ((0 : ℝ), (v p.2 : E))
  have hd : ContMDiff J 𝓘(ℝ, ℝ) ∞ d := contMDiffOn_univ.1
    (Manifold.contMDiffOn_mfderiv_apply_field hH Manifold.contMDiff_timeField.contMDiffOn)
  have hvert : ContMDiff J J.tangent ∞
      (fun p : ℝ × M => (⟨p, ((0 : ℝ), (v p.2 : E))⟩ : TangentBundle J (ℝ × M))) := by
    have := Manifold.contMDiffOn_verticalField (I := 𝓘(ℝ, E)) hv.contMDiffOn (U := univ)
    rwa [univ_prod_univ, contMDiffOn_univ] at this
  have hg : ContMDiff J 𝓘(ℝ, ℝ) ∞ g := contMDiffOn_univ.1
    (Manifold.contMDiffOn_mfderiv_apply_field hH hvert.contMDiffOn)
  have hσ : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hHd : ∀ p, MDifferentiableAt J 𝓘(ℝ, ℝ) H p := fun p => (hH p).mdifferentiableAt (by simp)
  have hpos : ∀ p, 0 < g p ^ 2 + H p ^ 2 := fun p => by
    by_cases hp : H p = 0
    · have h1 : g p = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => H (p.1, y)) p.2 (v p.2) := by
        refine (mfderiv_prod_eq_add_apply (hHd p)).trans ?_
        exact (congrArg (· + _) (map_zero _)).trans (zero_add _)
      have h2 : g p ≠ 0 := h1 ▸ hvh _ (hσ p.1) p.2 hp
      positivity
    · positivity
  have hdc : ∀ (p : ℝ × M) (c : ℝ), (fun s => H (s, p.2)) =ᶠ[nhds p.1] (fun _ => c) → d p = 0 :=
    fun p c hc => by
    refine (mfderiv_prod_eq_add_apply (hHd p)).trans ?_
    rw [hc.mfderiv_eq, mfderiv_const]
    exact (congrArg (_ + ·) (map_zero _)).trans (add_zero _)
  have hd0 : ∀ t ∉ Icc (0 : ℝ) 1, ∀ x, d (t, x) = 0 := fun t ht x => by
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · exact hdc _ (h (0, x)) (Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs =>
        congrArg (fun a => h (a, x)) (Real.smoothTransition.zero_of_nonpos (le_of_lt hs)))
    · exact hdc _ (h (1, x)) (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs =>
        congrArg (fun a => h (a, x)) (Real.smoothTransition.one_of_one_le (le_of_lt hs)))
  let c : ℝ × M → ℝ := fun p => -(d p * g p / (g p ^ 2 + H p ^ 2))
  have hc : ContMDiff J 𝓘(ℝ, ℝ) ∞ c :=
    ((hd.mul hg).div₀ ((hg.pow 2).add (hH.pow 2)) fun p => (hpos p).ne').neg
  have hsplit : ∀ (a : ℝ) (w : E), ((1 : ℝ), a • w) = (1, 0) + a • ((0 : ℝ), w) := by simp
  let V : ℝ → M → E := fun s x => c (s, x) • v x
  have hV : ContMDiff J 𝓘(ℝ, E).tangent ∞
      fun p : ℝ × M => (⟨p.2, V p.1 p.2⟩ : TangentBundle 𝓘(ℝ, E) M) := by
    have h1 := (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, E)) (M := ℝ) (N := M) (n := ∞)
      ).contMDiff_tangentMap (m := ∞) le_rfl |>.comp (hc.smul_section hvert)
    refine h1.congr fun p => ?_
    show (⟨p.2, V p.1 p.2⟩ : TangentBundle 𝓘(ℝ, E) M) =
      ⟨p.2, mfderiv J 𝓘(ℝ, E) Prod.snd p (c p • ((0 : ℝ), (v p.2 : E)))⟩
    rw [mfderiv_snd]
    rfl
  have hV0 : ∀ t x, d (t, x) = 0 → V t x = 0 := fun t x h0 => by
    simp only [V, c, h0, zero_mul, zero_div, neg_zero]
    exact zero_smul ℝ _
  obtain ⟨φ, hφ, hφ0, hφv, ψ, hψ, hψφ⟩ := GrayTrick.exists_flow hV fun t ht x =>
    hV0 t x (hd0 t ht x)
  have hcurve : ∀ x, ∀ s ∈ Ioo (-2 : ℝ) 3, HasMFDerivAt 𝓘(ℝ, ℝ) J (fun s => (s, φ s x)) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ), V s (φ s x))) := fun x s hs => by
    refine ((hasMFDerivAt_id s).prodMk (hφv s hs x)).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    exact Prod.ext (one_smul ℝ (1 : ℝ)).symm rfl
  have hφx : ∀ x, Continuous fun s => (s, φ s x) := fun x =>
    continuous_id.prodMk (hφ.continuous.comp (continuous_id.prodMk continuous_const))
  have hval : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, ∃ k : ℝ, 0 < k ∧ H (t, φ t x) = k * H (0, x) :=
    fun x t ht => by
    let k : ℝ → ℝ := fun s =>
      d (s, φ s x) * H (s, φ s x) / (g (s, φ s x) ^ 2 + H (s, φ s x) ^ 2)
    have hk : Continuous k := ((hd.continuous.mul hH.continuous).div
      ((hg.continuous.pow 2).add (hH.continuous.pow 2)) fun p => (hpos p).ne').comp (hφx x)
    have hu : ∀ s ∈ Ioo (-2 : ℝ) 3, HasDerivAt (fun s => H (s, φ s x)) (k s * H (s, φ s x)) s := by
      intro s hs
      refine (Manifold.hasDerivAt_comp_of_hasMFDerivAt (hHd _) (hcurve x s hs)).congr_deriv ?_
      let p : ℝ × M := (s, φ s x)
      let D : ℝ × E →L[ℝ] ℝ := mfderiv J 𝓘(ℝ, ℝ) H p
      let w : E := v p.2
      have h1 : D (1, c p • w) = d p + c p * g p := by
        rw [hsplit, map_add, map_smul]
        rfl
      have h2 := (hpos p).ne'
      refine h1.trans ?_
      show d p + -(d p * g p / (g p ^ 2 + H p ^ 2)) * g p = d p * H p / (g p ^ 2 + H p ^ 2) * H p
      field_simp
      ring
    refine ⟨Real.exp (∫ r in (0 : ℝ)..t, k r), Real.exp_pos _, ?_⟩
    have hK : ∀ s, HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, k r) (k s) s := fun s =>
      (hk.integral_hasStrictDerivAt 0 s).hasDerivAt
    have h1 := constant_of_has_deriv_right_zero (a := 0) (b := 1)
      (f := fun s => H (s, φ s x) * Real.exp (-∫ r in (0 : ℝ)..s, k r))
      ((hH.continuous.comp (hφx x)).mul (Real.continuous_exp.comp
        (continuous_iff_continuousAt.2 fun s => (hK s).continuousAt).neg)).continuousOn
      (fun s hs => (((hu s ⟨by linarith [hs.1], by linarith [hs.2]⟩).mul
        (hK s).neg.exp).congr_deriv (by ring)).hasDerivWithinAt) t ht
    simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one, hφ0] at h1
    rw [← h1, mul_comm, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hσc : Continuous Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous
  have hσ' : ∀ r, Real.smoothTransition r ∈ Ioo (-2 : ℝ) 3 := fun r =>
    ⟨by linarith [(hσ r).1], by linarith [(hσ r).2]⟩
  have hsign : ∀ r x, ∃ k : ℝ, 0 < k ∧
      h (Real.smoothTransition (Real.smoothTransition r), ψ r x) = k * h (0, x) := fun r x => by
    obtain ⟨k, hk, hx⟩ := hval x _ (hσ r)
    refine ⟨k, hk, ?_⟩
    simpa only [H, hψφ, Real.smoothTransition.zero] using hx
  refine ⟨ψ, hψ, ?_, fun x => ?_, ⟨fun r => Real.smoothTransition (Real.smoothTransition r),
    hσc.comp hσc, by simp, by simp, fun r => hσ _, hsign⟩, fun x hx r => ?_⟩
  · rw [show {x | h (0, x) < 0} = ψ 1 ⁻¹' {x | h (1, x) < 0} from Set.ext fun x => ?_]
    · exact image_preimage_eq _ (ψ 1).surjective
    obtain ⟨k, hk, hx⟩ := hsign 1 x
    rw [Real.smoothTransition.one, Real.smoothTransition.one] at hx
    show h (0, x) < 0 ↔ h (1, ψ 1 x) < 0
    rw [hx, ← smul_eq_mul, smul_neg_iff_of_pos_left hk]
  · have hcx := hc.continuous.comp (hφx x)
    refine ⟨fun r => ∫ s in (0 : ℝ)..Real.smoothTransition r, c (s, φ s x), ?_, by simp,
      fun r => ?_⟩
    · exact (continuous_iff_continuousAt.2 fun s =>
        (hcx.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt).comp hσc
    · have h1 := eq_flow_of_velocity hθ hθ0 hθv hθa hcx
        (fun s hs => hφv s hs x) (s := 0) (by norm_num) (hσ' r)
      rw [hψφ, h1, hφ0]
      rfl
  · have hW : ContMDiff J J.tangent ∞
        (fun p : ℝ × M => (⟨p, ((1 : ℝ), V p.1 p.2)⟩ : TangentBundle J (ℝ × M))) := by
      refine (Manifold.contMDiff_timeField.add_section (hc.smul_section hvert)).congr fun p => ?_
      exact congrArg (fun w : ℝ × E => (⟨p, w⟩ : TangentBundle J (ℝ × M)))
        (hsplit (c p) (v p.2))
    have h1 : ∀ s, V s x = 0 := fun s => hV0 s x
      (hdc _ (h (0, x)) (Filter.Eventually.of_forall fun s => hx _ (hσ s)))
    have h2 := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0) (by norm_num)
      (hW.of_le (by simp)) (fun s hs => (hcurve x s hs).hasMFDerivWithinAt)
      (γ' := fun s => (s, x)) (fun s hs => ?_) (by simp [hφ0]) (hσ' r)
    · rw [hψφ]
      exact congrArg Prod.snd h2
    · refine (((hasMFDerivAt_id s).prodMk (hasMFDerivAt_const x s)).congr_mfderiv
        (ContinuousLinearMap.ext_ring ?_)).hasMFDerivWithinAt
      exact Prod.ext (one_smul ℝ (1 : ℝ)).symm ((congrArg ((1 : ℝ) • ·) (h1 s)).trans
        (smul_zero (1 : ℝ))).symm

end FurtherProofs.ContactClass
