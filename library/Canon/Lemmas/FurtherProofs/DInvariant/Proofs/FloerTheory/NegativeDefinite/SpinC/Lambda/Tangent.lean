import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Lambda.Value

/-!
# The index of a tangent field against a lift

On a coordinate disc of a surface in an end let a lift to spinors be given and let a family of
real linear maps carry `ℂ` to the tangent planes so that the normal coordinates of the images of
`1` and `i` are a positive basis.  A loop without zeros of `ℂ` along the rim and its image then
turn alike: the index of a tangent field is the number of turns of its normal coordinate.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.winds_normal_of_disc`.
-/

open Set Function Metric FloerAnalysis.SpinClass PoleDegree EulerVect

open scoped Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

/-- A function without zeros on the closed disc turns zero times along the rim. -/
theorem winds_zero_of_disc {f : closedBall (0 : ℂ) 1 → ℂ} (hf : Continuous f) (h0 : ∀ a, f a ≠ 0) :
    Winds (fun θ => f (discRim (Circle.exp θ))) 0 := by
  have hmem : ∀ q : ℝ × ℝ, ((projIcc (0 : ℝ) 1 zero_le_one q.1 : ℝ) : ℂ) *
      (Circle.exp q.2 : ℂ) ∈ closedBall (0 : ℂ) 1 := fun q => by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (projIcc (0 : ℝ) 1 zero_le_one q.1).2.1]
    exact (projIcc (0 : ℝ) 1 zero_le_one q.1).2.2
  set G : ℝ → ℝ → ℂ := fun τ θ => f ⟨_, hmem (τ, θ)⟩ with hG
  have hGc : Continuous (uncurry G) := hf.comp <| Continuous.subtype_mk
    ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp
      (continuous_projIcc.comp continuous_fst))).mul
      (continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_snd))) _
  have hGp : ∀ τ ∈ Icc (0 : ℝ) 1, Periodic (G τ) (2 * π) := fun τ _ θ =>
    congrArg f (Subtype.ext (by simp [Circle.exp_add]))
  obtain ⟨l, hl⟩ : ∃ l : ℂ, Complex.exp l = f ⟨0, mem_closedBall_self zero_le_one⟩ :=
    ⟨_, Complex.exp_log (h0 _)⟩
  have hstart : Winds (G 0) 0 := by
    refine ⟨fun _ => l, continuous_const, fun θ => hl.trans (congrArg f (Subtype.ext ?_)), by simp⟩
    simp
  have h := winds_of_homotopy hGc.continuousOn (fun _ _ _ => h0 _) hGp hstart
  have e : G 1 = fun θ => f (discRim (Circle.exp θ)) := funext fun θ =>
    congrArg f (Subtype.ext (by simp [discRim]))
  exact e ▸ h

/-- **The index of a tangent field against a lift over the disc.** -/
theorem winds_normal_of_disc {s : closedBall (0 : ℂ) 1 → ℂ × ℂ} (hs : Continuous s)
    {L : closedBall (0 : ℂ) 1 → ℂ →L[ℝ] ℝ × ℂ} (hL : Continuous L)
    (hpos : ∀ a, 0 < (normal (s a) (L a Complex.I) / normal (s a) (L a 1)).im)
    {f : ℝ → ℂ} (hf : Continuous f) (hfp : Periodic f (2 * π)) {k : ℤ} (hk : Winds f k) :
    Winds (fun θ => normal (s (discRim (Circle.exp θ))) (L (discRim (Circle.exp θ)) (f θ))) k := by
  have hc : Continuous fun θ : ℝ => discRim (Circle.exp θ) :=
    discRim.continuous.comp Circle.exp.continuous
  have hper : Periodic (fun θ : ℝ => discRim (Circle.exp θ)) (2 * π) := fun θ => by
    simp [Circle.exp_add]
  have hy : ∀ z : ℂ, Continuous fun a => L a z := fun z => hL.clm_apply continuous_const
  have hν : Continuous fun a => normal (s a) (L a 1) :=
    Continuous.comp' (f := fun a => (s a, L a 1))
      (g := fun q : (ℂ × ℂ) × (ℝ × ℂ) => normal q.1 q.2) continuous_normal (hs.prodMk (hy 1))
  have h0 := winds_zero_of_disc hν fun a e => by simpa [e] using hpos a
  have h := winds_normal_re_add_im (s := fun θ => s (discRim (Circle.exp θ)))
    (y := fun θ => L (discRim (Circle.exp θ)) 1) (y' := fun θ => L (discRim (Circle.exp θ)) Complex.I)
    (hs.comp hc) (hper.comp s) ((hy 1).comp hc) (hper.comp fun a => L a 1) ((hy _).comp hc)
    (hper.comp fun a => L a Complex.I) hf hfp (fun θ => hpos _) hk h0
  rw [add_zero] at h
  have e : ∀ θ, L (discRim (Circle.exp θ)) (f θ) = (f θ).re • L (discRim (Circle.exp θ)) 1 +
      (f θ).im • L (discRim (Circle.exp θ)) Complex.I := fun θ => by
    conv_lhs => rw [show f θ = (f θ).re • (1 : ℂ) + (f θ).im • Complex.I by simp]
    rw [map_add, map_smul, map_smul]
  simpa only [← e] using h

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
