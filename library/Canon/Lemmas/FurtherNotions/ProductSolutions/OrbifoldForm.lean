/-
Smooth forms over a cobordism have bounded covariant derivatives.
-/
import Canon.InstantonFloer.CobordismSign
import Canon.Lemmas.FurtherNotions.ProductSolutions.BoundedFrame
import Canon.Lemmas.FurtherProofs.SingularCobordism.ConeMetric
import Canon.Lemmas.FurtherProofs.SingularCobordism.Sections

/-!
# Smooth forms over a cobordism

A smooth one-form over a cobordism of links is, over a double cover which is branched along the
surface, a combination of sections whose covariant derivatives are again combinations of them.  So
all covariant derivatives of the form are bounded near the surface.

## Main result

* `FurtherProofs.InstantonKnot.IsCobordismReading.exists_orderSize_readPath_le`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Filter Manifold SingularInstanton

noncomputable section

namespace FurtherProofs.InstantonKnot.IsCobordismReading

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 4} {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ u : PairPath}
  {F : QuaternionBundle T} {p : N → ℝ × ℍ[ℝ]} {y : N} {S U : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ}
  {f : N → ℂ}

omit [TopologicalSpace N] in
/-- The values of a one-form on the frame. -/
theorem readPath_apply_eq (R : Gram4) (p : N → ℝ × ℍ[ℝ]) (u : PairPath) (z : N) (μ : Fin 4) :
    readPath R p u z μ = formValue u (p z).1 (p z).2 (R (p z).1 (p z).2 μ) := by
  exact Fin.sum_univ_succ fun ν => R (p z).1 (p z).2 μ ν • component u ν (p z).1 (p z).2

/-- The point of the double cover which a square root gives. -/
private def lift (p : N → ℝ × ℍ[ℝ]) (f : N → ℂ) (z : N) : ℝ × ℍ[ℝ] × ℂ := ((p z).1, (p z).2, f z)

/-- The lifts of the vectors of the frame. -/
private theorem frameDeriv_lift (h : IsCobordismReading W G A₀ R F p)
    (hζ : IsSurfaceFunctionOn S U ζ) (hy : (p y).2 ∈ W (p y).1) (hU : p y ∈ U)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f y) (hf0 : f y ≠ 0)
    (hf2 : ∀ᶠ z in 𝓝 y, f z ^ 2 = ζ (p z).1 (p z).2) (μ : Fin 4) :
    Manifold.frameDeriv T.frame μ (lift p f) y = liftVector (p y).2 (R (p y).1 (p y).2 μ)
      (surfaceDeriv ζ (p y) (R (p y).1 (p y).2 μ) / (2 * f y)) := by
  have hp := (h.contMDiff.mdifferentiableAt (by simp) : MDifferentiableAt I _ p y).hasMFDerivAt
  have h1 : HasMFDerivAt I 𝓘(ℝ, (ℝ × ℍ[ℝ]) × ℂ) (fun z => (p z, f z)) y
      ((mfderiv I 𝓘(ℝ, ℝ × ℍ[ℝ]) p y).prod (mfderiv I 𝓘(ℝ, ℂ) f y)) :=
    ⟨hp.1.prodMk hf.hasMFDerivAt.1, hp.2.prodMk hf.hasMFDerivAt.2⟩
  have h2 := ((ContinuousLinearEquiv.prodAssoc ℝ ℝ ℍ[ℝ] ℂ).toContinuousLinearMap.hasFDerivAt
    (x := (p y, f y))).hasMFDerivAt.comp y h1
  have h3 : mfderiv I 𝓘(ℝ, ℂ) f y (T.frame μ y) =
      surfaceDeriv ζ (p y) (R (p y).1 (p y).2 μ) / (2 * f y) := by
    set g := fun q : ℝ × ℍ[ℝ] => ζ q.1 (‖q.2‖⁻¹ • q.2)
    have hg : DifferentiableAt ℝ g (p y) := by
      have h4 : (p y).2 ≠ 0 := fun h0 => by simpa [h0] using h.norm_eq_one y
      have h5 : ContinuousAt (fun q : ℝ × ℍ[ℝ] => (q.1, ‖q.2‖⁻¹ • q.2)) (p y) :=
        continuousAt_fst.prodMk ((continuousAt_snd.norm.inv₀ (norm_ne_zero_iff.2 h4)).smul
          continuousAt_snd)
      refine (hζ.2.1.contDiffAt (Filter.inter_mem ((isOpen_ne.preimage continuous_snd).mem_nhds h4)
        (h5.preimage_mem_nhds (hζ.1.mem_nhds ?_)))).differentiableAt (by simp)
      simpa [h.norm_eq_one y] using hU
    have h4 := ((hasDerivAt_pow 2 (f y)).hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.comp y
      hf.hasMFDerivAt
    have h5 := hasMFDerivAt_unique (h4.congr_of_eventuallyEq (f₁ := g ∘ p) (hf2.mono fun z hz => by
      simp [g, h.norm_eq_one z, hz])) (hg.hasFDerivAt.hasMFDerivAt.comp y hp)
    have h6 := congrArg (fun L : TangentSpace I y →L[ℝ] ℂ => L (T.frame μ y)) h5
    have h7 : fderiv ℝ g (p y) (mfderiv I 𝓘(ℝ, ℝ × ℍ[ℝ]) p y (T.frame μ y)) =
        surfaceDeriv ζ (p y) (R (p y).1 (p y).2 μ) := by
      rw [h.mfderiv_frame μ hy]
      exact Orbifold.fderiv_radial (h.norm_eq_one y) hg _
    refine eq_div_of_mul_eq (mul_ne_zero two_ne_zero hf0) (Eq.trans ?_ (h6.trans h7))
    show _ = mvfderiv I f y (T.frame μ y) * (((2 : ℕ) : ℂ) * f y ^ (2 - 1))
    rw [Nat.cast_ofNat, pow_one]
    rfl
  refine (congrArg (fun L : TangentSpace I y →L[ℝ] ℝ × ℍ[ℝ] × ℂ => L (T.frame μ y))
    h2.mfderiv).trans ?_
  refine Eq.trans (b := ((mfderiv I 𝓘(ℝ, ℝ × ℍ[ℝ]) p y (T.frame μ y)).1,
    (mfderiv I 𝓘(ℝ, ℝ × ℍ[ℝ]) p y (T.frame μ y)).2, mfderiv I 𝓘(ℝ, ℂ) f y (T.frame μ y))) rfl ?_
  rw [h3, h.mfderiv_frame μ hy]
  rfl

/-- The covariant derivatives of a section which is a composition. -/
private theorem deriv_comp (h : IsCobordismReading W G A₀ R F p) (hy : (p y).2 ∈ W (p y).1)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Φ : N → X}
    (hΦ : MDifferentiableAt I 𝓘(ℝ, X) Φ y) {n : X → ℍ[ℝ]} (hn : DifferentiableAt ℝ n (Φ y)) :
    F.IsDiffAt (fun z => n (Φ z)) y ∧ ∀ μ, F.deriv μ (fun z => n (Φ z)) y =
      fderiv ℝ n (Φ y) (Manifold.frameDeriv T.frame μ Φ y) +
        ⁅formValue A₀ (p y).1 (p y).2 (R (p y).1 (p y).2 μ), n (Φ y)⁆ := by
  obtain ⟨k, hk, h1⟩ := h.exists_gauge hy
  have h2 : F.read k (fun z => n (Φ z)) =ᶠ[𝓝 y] fun z => n (Φ z) := by
    filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz using (h1 z hz).2.2.1 _
  have h3 := hn.hasFDerivAt.hasMFDerivAt.comp y hΦ.hasMFDerivAt
  have h4 : F.IsDiffAt (fun z => n (Φ z)) y := (MetricBundle.isDiffAt_iff hk).2
    (h3.congr_of_eventuallyEq h2).mdifferentiableAt
  refine ⟨h4, fun μ => ((h1 y hk).2.2.1 _).symm.trans ((MetricBundle.turn_deriv hk h4 μ).trans ?_)⟩
  rw [F.form_apply, (h1 y hk).2.2.2, readPath_apply_eq, h2.eq_of_nhds]
  exact congrArg (· + _) (congrArg (fun L : TangentSpace I y →L[ℝ] ℍ[ℝ] => L (T.frame μ y))
    (h2.mfderiv_eq.trans h3.mfderiv))

omit [TopologicalSpace N] in
/-- Combinations in a gauge. -/
private theorem sum_turn {X ι : Type*} [AddCommGroup X] [Module ℝ X] [Fintype ι]
    (U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (L : ι → X →ₗ[ℝ] ℝ) (c : Fin 4 → ℝ) (v : Fin 4 → X) (w : ι → ℍ[ℝ]) :
    ∑ μ, c μ • U (∑ j, L j (v μ) • w j) = ∑ j, L j (∑ μ, c μ • v μ) • U (w j) := by
  simp only [map_sum, map_smul, Finset.smul_sum, Finset.sum_smul, smul_smul, smul_eq_mul]
  exact Finset.sum_comm

/-- **Smooth forms over a cobordism** have bounded covariant derivatives of all orders near each
point at which the equation of the surface has a smooth square root. -/
theorem exists_orderSize_readPath_le [CompleteSpace E] (h : IsCobordismReading W G A₀ R F p)
    (hS : ∀ t, ∀ x ∈ W t, (t, x) ∉ S) (hu : IsOrbifoldForm S W G A₀ u)
    (hf : ∀ U ζ, p y ∈ U → IsSurfaceFunctionOn S U ζ → IsSmoothOnCover G U ζ →
      ∃ f : N → ℂ, (∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f z) ∧
        ∀ᶠ z in 𝓝 y, f z ^ 2 = ζ (p z).1 (p z).2) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ᶠ z in 𝓝 y, (p z).2 ∈ W (p z).1 →
      F.forms.orderSize m (readPath R p u) z ≤ C := by
  obtain ⟨U, ζ, d, n, Λ, Ω, hU, hζ, hG, hΛ, hΩ, hn⟩ := hu (p y).1 (p y).2 (h.norm_eq_one y)
  obtain ⟨f, hf, hf2⟩ := hf U ζ hU hζ hG
  set k := T.index y
  have hk : y ∈ T.source k := T.mem_source_index y
  set Φ := lift p f
  have hΦ : ∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, ℝ × ℍ[ℝ] × ℂ) ∞ Φ z := by
    filter_upwards [hf] with z hz
    exact (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℍ[ℝ] ℂ).contDiff.contMDiff.contMDiffAt.comp z
      (h.contMDiff.contMDiffAt.prodMk_space hz)
  let D (a : Fin 4) (z : N) : ℝ × ℍ[ℝ] × ℂ := Manifold.frameDeriv (T.gauge k) a Φ z
  have hD (a : Fin 4) : ContMDiffAt I 𝓘(ℝ, ℝ × ℍ[ℝ] × ℂ) ∞ (D a) y := contMDiffAt_frameDeriv
    ((T.isLocalFrameOn_gauge k).contMDiffAt (T.isOpen_source k) hk a) hΦ.self_of_nhds
  have hc {Ψ : ℝ × ℍ[ℝ] × ℂ → ℝ × ℍ[ℝ] × ℂ →L[ℝ] ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (a : Fin 4) :
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun z => Ψ (Φ z) (D a z)) y :=
    (hΨ.contMDiff.contMDiffAt.comp y hΦ.self_of_nhds).clm_apply (hD a)
  let ν (z : N) (i : Fin d) : ℍ[ℝ] := F.turn k z (n i (Φ z))
  let Θ (a : Fin 4) (z : N) : (Fin d → ℍ[ℝ]) →L[ℝ] Fin d → ℍ[ℝ] := .pi fun i =>
    ∑ j, Ω i j (Φ z) (D a z) • .proj j - F.gaugeForm k a z ∘L .proj i
  let Q (z : N) : (Fin d → ℍ[ℝ]) →L[ℝ] PiLp 2 fun _ : Fin 4 => ℍ[ℝ] :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.toContinuousLinearMap ∘L
      .pi fun a => ∑ i, Λ i (Φ z) (D a z) • .proj i
  have hW : IsOpen {z : N | (p z).2 ∈ W (p z).1} := by
    have h1 := h.isOpen.preimage h.contMDiff.continuous
    simpa only [preimage_ofPred_eq, h.norm_eq_one, inv_one, one_smul] using h1
  have hmain : ∀ᶠ z in 𝓝 y, (p z).2 ∈ W (p z).1 →
      (‖ν z‖ ≤ 1 ∧ MDifferentiableAt I 𝓘(ℝ, Fin d → ℍ[ℝ]) ν z ∧
        ∀ a, Manifold.frameDeriv (T.gauge k) a ν z = Θ a z (ν z)) ∧
      F.forms.read k (readPath R p u) z = Q z (ν z) := by
    filter_upwards [hΦ, hf, hf2.eventually_nhds, (T.isOpen_source k).mem_nhds hk,
      h.contMDiff.continuous.continuousAt.eventually (hζ.1.mem_nhds hU)] with z h1 h2 h3 h4 h5 hx
    have hf0 : f z ≠ 0 := fun h0 => hS _ _ hx ((hζ.2.2.1 _ _ (h.norm_eq_one z) h5).1 (by
      rw [← h3.self_of_nhds, h0, zero_pow two_ne_zero]))
    obtain ⟨h6, h7⟩ := hn _ _ _ ⟨h.norm_eq_one z, h5, h3.self_of_nhds⟩ hx
    have h8 (μ : Fin 4) := h.frameDeriv_lift hζ hx h5 (h2.mdifferentiableAt (by simp)) hf0 h3 μ
    have h9 (i : Fin d) := h.deriv_comp hx (h1.mdifferentiableAt (by simp)) (h6 i).2.2
    have h10 (a : Fin 4) : D a z = ∑ μ, T.turn k z a μ • Manifold.frameDeriv T.frame μ Φ z :=
      (map_sum _ _ _).trans (Finset.sum_congr rfl fun μ _ => map_smul _ _ _)
    have h11 (i : Fin d) (a : Fin 4) :
        F.forms.read k (F.gradient fun z => n i (Φ z)) z a = ∑ j, Ω i j (Φ z) (D a z) • ν z j := by
      rw [h10]
      refine (F.forms_turn_apply k z _ a).trans ((Finset.sum_congr rfl fun μ _ => ?_).trans
        (sum_turn (F.turn k z) (fun j => (Ω i j (Φ z)).toLinearMap) _ _ fun j => n j (Φ z)))
      rw [MetricBundle.gradient_apply, (h9 i).2, h8]
      exact congrArg (fun q => T.turn k z a μ • F.turn k z q) ((h7 _).2 i)
    have h12 (i : Fin d) : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun z => ν z i) z :=
      (MetricBundle.isDiffAt_iff h4).1 (h9 i).1
    have h13 : HasMFDerivAt I 𝓘(ℝ, Fin d → ℍ[ℝ]) ν z
        (.pi fun i => mfderiv I 𝓘(ℝ, ℍ[ℝ]) (fun z => ν z i) z) :=
      ⟨continuousAt_pi.2 fun i => (h12 i).continuousAt,
        hasFDerivWithinAt_pi.2 fun i => (h12 i).hasMFDerivAt.2⟩
    refine ⟨⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
      ((F.turn k z).norm_map _).trans_le (h6 i).1.le, h13.mdifferentiableAt, fun a =>
        (congrArg (fun L : TangentSpace I z →L[ℝ] Fin d → ℍ[ℝ] => L (T.gauge k a z))
          h13.mfderiv).trans (funext fun i => ?_)⟩, PiLp.ext fun a => ?_⟩
    · refine (eq_sub_of_add_eq (MetricBundle.forms_read_gradient h4 (h9 i).1 a).symm).trans ?_
      rw [h11]
      simp [Θ, ν, MetricBundle.read]
    · refine (F.forms_turn_apply k z _ a).trans ((Finset.sum_congr rfl fun μ _ => ?_).trans
        ((sum_turn (F.turn k z) (fun j => (Λ j (Φ z)).toLinearMap) (T.turn k z a)
          (fun μ => Manifold.frameDeriv T.frame μ Φ z) fun j => n j (Φ z)).trans ?_))
      · rw [readPath_apply_eq, h8]
        exact congrArg (fun q => T.turn k z a μ • F.turn k z q) (h7 _).1
      · rw [← h10]
        simp [Q, ν]
  have hΘ (a : Fin 4) : ContMDiffAt I 𝓘(ℝ, (Fin d → ℍ[ℝ]) →L[ℝ] Fin d → ℍ[ℝ]) ∞ (Θ a) y := by
    refine contMDiffAt_clm_of_apply fun w => contMDiffAt_pi_space.2 fun i => ?_
    refine ((contMDiffAt_finsetSum (t := .univ) fun j _ => (hc (hΩ i j) a).smul
      (contMDiffAt_const (c := w j))).sub ((F.contMDiffAt_gaugeForm hk a).clm_apply
        (contMDiffAt_const (c := w i)))).congr_of_eventuallyEq (.of_forall fun z => ?_)
    simp [Θ]
  have hQ : ContMDiffAt I 𝓘(ℝ, (Fin d → ℍ[ℝ]) →L[ℝ] PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) ∞ Q y := by
    refine contMDiffAt_clm_of_apply fun w => (PiLp.contDiff_toLp (p := 2)).contMDiff.contMDiffAt
      |>.comp y (contMDiffAt_pi_space.2 fun a => ?_)
    refine (contMDiffAt_finsetSum (t := .univ) fun j _ => (hc (hΛ j) a).smul
      (contMDiffAt_const (c := w j))).congr_of_eventuallyEq (.of_forall fun z => ?_)
    simp
  obtain ⟨C, hC⟩ := MetricBundle.exists_orderSize_le_of_equation hW.isClosed_compl hk hΘ
    (hmain.mono fun z hz h0 => (hz (not_not.1 h0)).1) hQ
    (hmain.mono fun z hz h0 => (hz (not_not.1 h0)).2) m
  exact ⟨C, hC.mono fun z hz h0 => hz (not_not.2 h0)⟩

end FurtherProofs.InstantonKnot.IsCobordismReading
