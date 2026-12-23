/-
The degree of maps that are holomorphic on the kernels of a family of linear maps.
-/
import Canon.Lemmas.GromovWitten.LocalDegree.Fibred
import Canon.Lemmas.GromovWitten.LocalDegree.Frames

/-!
# The degree over the kernels of linear maps

Let `R t` be linear maps that depend continuously on `t`, and `Φ` a continuous function of `t` and
`v` which is for every `t` holomorphic on the kernel of `R t`.  The map `(R t v, Φ (t, v))` has a
zero of degree one where the derivative of `Φ` along the kernel is injective, if `Φ` has on the
kernels a right inverse with a holomorphic component.

## Main results

* `GromovWitten.HasDegreeOneAt.comp_hasFDerivAt`: coordinates of the source.
* `GromovWitten.hasDegreeOneAt_of_kernel`.
-/

open Set Filter Topology Metric Function Module

noncomputable section

namespace GromovWitten

section Coordinates

variable {V V' W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V']
  [NormedSpace ℂ V'] [NormedAddCommGroup W] [NormedSpace ℂ W] {F : V → W}

/-- Translations do not matter. -/
theorem HasDegreeOneAt.comp_add {x : V} (c : V) (h : HasDegreeOneAt F (x + c)) :
    HasDegreeOneAt (fun y => F (y + c)) x := by
  obtain ⟨r, hr, H, L, hc, he, hz⟩ := h
  have hmem : ∀ y ∈ closedBall x r, y + c ∈ closedBall (x + c) r := fun y hy => by
    rwa [mem_closedBall, dist_add_right]
  refine ⟨r, hr, fun q => H (q.1, q.2 + c), L, hc.comp (by fun_prop) fun q hq =>
    ⟨hq.1, hmem _ hq.2⟩, fun y hy => ⟨(he _ (hmem y hy)).1, ?_⟩, fun t ht y hy h0 =>
      add_right_cancel (hz t ht _ (hmem y hy) h0)⟩
  exact (he _ (hmem y hy)).2.trans (congrArg L (add_sub_add_right_eq_sub y x c))

/-- **Coordinates of the source** do not matter. -/
theorem HasDegreeOneAt.comp_hasFDerivAt {g : V' → V} {y : V'} {M : V' ≃L[ℂ] V}
    (h : HasDegreeOneAt F (g y)) (hF : ∀ᶠ x in 𝓝 (g y), ContinuousAt F x)
    (hg : HasFDerivAt g (M : V' →L[ℂ] V) y) (hgc : ∀ᶠ z in 𝓝 y, ContinuousAt g z) :
    HasDegreeOneAt (fun z => F (g z)) y := by
  have h₁ : HasDegreeOneAt (fun z => F (M z + (g y - M y))) y :=
    HasDegreeOneAt.comp_linear M (F := fun x => F (x + (g y - M y)))
      (HasDegreeOneAt.comp_add _ (by rwa [add_sub_cancel]))
  refine h₁.of_homotopy (H := fun q => F (g y + ((1 - q.1 : ℂ) • (g q.2 - g y) +
    (q.1 : ℂ) • M (q.2 - y)))) ?_ (by simp) ?_
  swap
  · refine Eventually.of_forall fun z => congrArg F ?_
    simp only [Complex.ofReal_one, sub_self, zero_smul, one_smul, zero_add, map_sub]
    abel
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hF.and h.eventually_eq)
  have hseg := eventually_segment_ne_zero (F := fun z => g z - g y) (L := M) (x := y)
    (hg.sub_const _) (sub_self _)
  have hc₁ : ContinuousAt (fun z => g z - g y) y := hgc.self_of_nhds.sub continuousAt_const
  have hc₂ : ContinuousAt (fun z => M (z - y)) y := by fun_prop
  filter_upwards [hgc, hseg, hc₁.eventually (ball_mem_nhds _ (half_pos hr)),
    hc₂.eventually (ball_mem_nhds _ (half_pos hr))] with z hz₁ hz₂ hz₃ hz₄ t ht
  simp only [sub_self, map_zero, dist_zero_right] at hz₃ hz₄
  have hle : ∀ (c : ℂ) (v : V), ‖c‖ ≤ 1 → ‖v‖ < r / 2 → ‖c • v‖ < r / 2 := fun c v hc hv => by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt hv
  have hmem : g y + ((1 - t : ℂ) • (g z - g y) + (t : ℂ) • M (z - y)) ∈ ball (g y) r := by
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    refine (norm_add_le _ _).trans_lt ((add_lt_add (hle _ _ ?_ hz₃) (hle _ _ ?_ hz₄)).trans_eq
      (add_halves r))
    · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [ht.2])]
      linarith [ht.1]
    · rw [Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact ht.2
  refine ⟨ContinuousAt.comp (g := F) (f := fun q : ℝ × V' => g y + ((1 - q.1 : ℂ) • (g q.2 - g y) +
    (q.1 : ℂ) • M (q.2 - y))) (hball hmem).1 ?_, fun h0 => hz₂ t ht ?_⟩
  · have h₂ : ContinuousAt (fun q : ℝ × V' => g q.2 - g y) (t, z) :=
      (ContinuousAt.comp (g := g) (f := Prod.snd) hz₁ continuousAt_snd).sub continuousAt_const
    exact continuousAt_const.add ((ContinuousAt.smul (by fun_prop) h₂).add (by fun_prop))
  · simpa using (hball hmem).2 h0

end Coordinates

variable {T V G W : Type} [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

omit [NormedSpace ℂ T] [FiniteDimensional ℂ T] [FiniteDimensional ℂ V] in
/-- **Projections to the kernels** of a continuous family of linear maps near a surjective one. -/
theorem exists_projection_kernel {R : T → V →L[ℂ] G} {t₀ : T}
    (hR : ∀ᶠ t in 𝓝 t₀, ContinuousAt R t) (hsurj : Surjective (R t₀)) :
    ∃ π : T → V →L[ℂ] V, ∀ᶠ t in 𝓝 t₀, ContinuousAt π t ∧ (∀ v, R t (π t v) = 0) ∧
      ∀ v, R t v = 0 → π t v = v := by
  obtain ⟨J, hJ⟩ := (R t₀ : V →ₗ[ℂ] G).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hsurj)
  set J' : G →L[ℂ] V := LinearMap.toContinuousLinearMap J
  have hJ' : (R t₀).comp J' = 1 := ContinuousLinearMap.ext fun v => LinearMap.congr_fun hJ v
  have hu : ∀ᶠ t in 𝓝 t₀, IsUnit ((R t).comp J') := by
    have hc : ContinuousAt (fun t => (R t).comp J') t₀ :=
      hR.self_of_nhds.clm_comp continuousAt_const
    refine hc.eventually (p := IsUnit) ?_
    simp only [hJ']
    exact Units.isOpen.mem_nhds isUnit_one
  refine ⟨fun t => 1 - J'.comp ((Ring.inverse ((R t).comp J')).comp (R t)), ?_⟩
  filter_upwards [hu, hR] with t h₁ h₂
  refine ⟨?_, fun v => ?_, fun v hv => by simp [hv]⟩
  · obtain ⟨u, hu⟩ := h₁
    have h₃ : ContinuousAt (fun t => Ring.inverse ((R t).comp J')) t :=
      ContinuousAt.comp (g := Ring.inverse) (f := fun t => (R t).comp J')
        (by rw [← hu]; exact NormedRing.inverse_continuousAt u) (h₂.clm_comp continuousAt_const)
    exact continuousAt_const.sub (continuousAt_const.clm_comp (h₃.clm_comp h₂))
  · have h₃ := Ring.mul_inverse_cancel _ h₁
    have h₄ := DFunLike.congr_fun h₃ (R t v)
    simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
      one_apply_eq_self] at h₄
    simp [map_sub, h₄]

/-- **The degree at a zero over the kernels.** -/
theorem hasDegreeOneAt_of_kernel {R : T → V →L[ℂ] G} {Φ : T × V → W} {t₀ : T} {v₀ : V} {b₀ : W}
    {ψ : W → T} {κ : W → V} {D : V →L[ℂ] W}
    (hdim : finrank ℂ T + finrank ℂ V = finrank ℂ G + finrank ℂ W)
    (hR : ∀ᶠ t in 𝓝 t₀, ContinuousAt R t) (hsurj : Surjective (R t₀)) (hv₀ : R t₀ v₀ = 0)
    (hΦ : ∀ᶠ x in 𝓝 (t₀, v₀), ContinuousAt Φ x) (hΦ₀ : Φ (t₀, v₀) = b₀)
    (hd : ∀ᶠ x in 𝓝 (t₀, v₀), R x.1 x.2 = 0 →
      DifferentiableWithinAt ℂ (fun v => Φ (x.1, v)) {v | R x.1 v = 0} x.2)
    (hD : HasFDerivWithinAt (fun v => Φ (t₀, v)) D {v | R t₀ v = 0} v₀)
    (hinj : ∀ v, R t₀ v = 0 → D v = 0 → v = 0)
    (hψ : ∀ᶠ b in 𝓝 b₀, DifferentiableAt ℂ ψ b) (hψ₀ : ψ b₀ = t₀) (hκ : Tendsto κ (𝓝 b₀) (𝓝 v₀))
    (hsec : ∀ᶠ b in 𝓝 b₀, R (ψ b) (κ b) = 0 ∧ Φ (ψ b, κ b) = b) :
    HasDegreeOneAt (fun x => (R x.1 x.2, Φ x - b₀)) (t₀, v₀) := by
  obtain ⟨π, hπ⟩ := exists_projection_kernel hR hsurj
  have hfst : Tendsto Prod.fst (𝓝 (t₀, v₀)) (𝓝 t₀) := continuous_fst.tendsto _
  obtain ⟨hπc₀, hπ₀, hπ₀'⟩ := hπ.self_of_nhds
  have hp₀ : π t₀ v₀ = v₀ := hπ₀' v₀ hv₀
  have hpc : ∀ {x : T × V}, ContinuousAt π x.1 →
      ContinuousAt (fun x : T × V => (x.1, π x.1 x.2)) x := fun h =>
    continuousAt_fst.prodMk ((ContinuousAt.comp h continuousAt_fst).clm_apply continuousAt_snd)
  have hp : Tendsto (fun x : T × V => (x.1, π x.1 x.2)) (𝓝 (t₀, v₀)) (𝓝 (t₀, v₀)) := by
    have := hpc (x := (t₀, v₀)) hπc₀
    rwa [ContinuousAt, hp₀] at this
  have hs : IsFibreHolomorphicAt (fun x : T × V => R x.1 x.2) (t₀, v₀) := by
    filter_upwards [hfst.eventually hR] with x hx
    exact ⟨(ContinuousAt.comp hx continuousAt_fst).clm_apply continuousAt_snd,
      (R x.1).differentiableAt⟩
  have hθ : IsFibreHolomorphicAt (fun x : T × V => Φ (x.1, π x.1 x.2)) (t₀, v₀) := by
    filter_upwards [hfst.eventually hπ, hp.eventually hΦ, hp.eventually hd] with x h₁ h₂ h₃
    refine ⟨ContinuousAt.comp (f := fun x : T × V => (x.1, π x.1 x.2)) h₂ (hpc h₁.1), ?_⟩
    have := (h₃ (h₁.2.1 _)).comp x.2 ((π x.1).differentiableWithinAt (s := univ))
      fun v _ => h₁.2.1 v
    exact differentiableWithinAt_univ.1 this
  have hD' : HasFDerivAt (fun v => Φ (t₀, π t₀ v)) (D.comp (π t₀)) v₀ := by
    rw [← hp₀] at hD
    exact hasFDerivWithinAt_univ.1 (hD.comp v₀ (π t₀).hasFDerivWithinAt fun v _ => hπ₀ v)
  have h := hasDegreeOneAt_of_section (s := fun x : T × V => R x.1 x.2)
    (θ := fun x : T × V => Φ (x.1, π x.1 x.2)) (b₀ := b₀) hdim hs hθ hv₀ (by simp only [hp₀, hΦ₀])
    (by simpa only [ContinuousLinearMap.fderiv] using hsurj) (fun v h₁ h₂ => by
      simp only [ContinuousLinearMap.fderiv] at h₁
      rw [hD'.fderiv, ContinuousLinearMap.comp_apply, hπ₀' v h₁] at h₂
      exact hinj v h₁ h₂) hψ hψ₀ hκ (by
      have hψt : Tendsto ψ (𝓝 b₀) (𝓝 t₀) := hψ₀ ▸ hψ.self_of_nhds.continuousAt
      filter_upwards [hsec, hψt.eventually hπ] with b h₁ h₂
      exact ⟨h₁.1, by rw [h₂.2.2 _ h₁.1, h₁.2]⟩)
  refine h.congr_snd (hs.mono fun x hx => hx.1)
    (hθ.mono fun x hx => hx.1.sub continuousAt_const) (hΦ.mono fun x hx =>
      hx.sub continuousAt_const) ?_
  filter_upwards [hfst.eventually hπ] with x h₁ h₂
  rw [h₁.2.2 _ h₂]

end GromovWitten
