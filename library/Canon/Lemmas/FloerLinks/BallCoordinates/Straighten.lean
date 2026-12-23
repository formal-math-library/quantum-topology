/-
Straightening a germ along a round sphere by a diffeomorphism that keeps the norm.
-/
import Canon.Lemmas.FloerLinks.BallCoordinates.SphereInverse
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Straightening along a round sphere

A germ `K` along the sphere of radius `a`, as in `exists_inverse_near_sphere`, carries each
radius to a curve crossing the sphere.  A diffeomorphism of `ℝ⁴` that keeps the norm, is the
identity on the sphere and away from it, turns these curves into radii near the sphere.

## Main results

* `FloerLinks.Ball.exists_straightening`: that diffeomorphism.
-/

open Set Function Metric Module Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The point of radius `‖x‖` on the ray of the image of the foot, on the sphere of radius `a`,
of the curve through the point of radius `s` above `x`. -/
def footMap (a : ℝ) (K T : E₄ → E₄) (q : ℝ × E₄) : E₄ :=
  (‖q.2‖ / a) • K ((a / ‖T ((q.1 / ‖q.2‖) • q.2)‖) • T ((q.1 / ‖q.2‖) • q.2))

/-- A norm-preserving smooth map of `ℝ⁴` with injective derivatives which is injective is a
diffeomorphism. -/
theorem exists_diffeomorph_of_norm_preserving {f : E₄ → E₄} (hf : ContDiff ℝ ∞ f)
    (hn : ∀ x, ‖f x‖ = ‖x‖) (hinj : Injective f) (hd : ∀ x, Injective (fderiv ℝ f x)) :
    ∃ F : E₄ ≃ₘ⟮𝓡 4, 𝓡 4⟯ E₄, ⇑F = f := by
  have hb : ∀ x, Bijective (fderiv ℝ f x) := fun x =>
    ⟨hd x, LinearMap.surjective_of_injective (f := (fderiv ℝ f x).toLinearMap) (hd x)⟩
  have hopen : IsOpen (range f) :=
    (isLocalDiffeomorph_of_bijective_fderiv hf hb).isOpenMap.isOpen_range
  have hclosed : IsClosed (range f) := by
    refine isClosed_of_closure_subset fun y hy => ?_
    set C := f '' closedBall 0 (‖y‖ + 1)
    have hC : IsClosed C := ((isCompact_closedBall _ _).image hf.continuous).isClosed
    have hy' : y ∈ closure (range f ∩ ball 0 (‖y‖ + 1)) := by
      rw [inter_comm]
      exact isOpen_ball.inter_closure ⟨mem_ball_zero_iff.2 (lt_add_one _), hy⟩
    refine image_subset_range f _ (hC.closure_subset_iff.2 ?_ hy')
    rintro _ ⟨⟨x, rfl⟩, hx⟩
    exact ⟨x, mem_closedBall_zero_iff.2 (hn x ▸ mem_ball_zero_iff.1 hx).le, rfl⟩
  have hsurj : Surjective f := range_eq_univ.1
    ((IsClopen.eq_univ ⟨hclosed, hopen⟩) (range_nonempty f))
  exact Manifold.exists_diffeomorph_of_bijective_mfderiv (by simp) hf.contMDiff ⟨hinj, hsurj⟩
    fun x => by rw [mfderiv_eq_fderiv]; exact hb x

/-- A real function near `a` that is the identity near `a` and the constant `a` away from it. -/
theorem exists_radius_cutoff (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ r, |ρ r - a| ≤ τ) ∧
      (∀ r, |r - a| ≤ τ / 2 → ρ r = r) ∧ ∀ r, τ ≤ |r - a| → ρ r = a := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨fun r => a + (r - a) * χ ((r - a) / τ), contDiff_const.add
    ((contDiff_id.sub contDiff_const).mul
      (χ.contDiff.comp ((contDiff_id.sub contDiff_const).div_const τ))), fun r => ?_,
    fun r hr => ?_, fun r hr => ?_⟩
  · rw [add_sub_cancel_left, abs_mul, abs_of_nonneg χ.nonneg]
    rcases le_or_gt τ |r - a| with h | h
    · rw [χ.zero_of_le_dist (by
        show 1 ≤ dist ((r - a) / τ) 0
        rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hτ, le_div_iff₀ hτ, one_mul]
        exact h), mul_zero]
      exact hτ.le
    · exact (mul_le_of_le_one_right (abs_nonneg _) χ.le_one).trans h.le
  · dsimp only
    rw [χ.one_of_mem_closedBall (by
      show dist ((r - a) / τ) 0 ≤ 1 / 2
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
      linarith), mul_one, add_sub_cancel]
  · dsimp only
    rw [χ.zero_of_le_dist (by
      show 1 ≤ dist ((r - a) / τ) 0
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hτ, le_div_iff₀ hτ, one_mul]
      exact hr), mul_zero, add_zero]

/-- A smooth family `Ψ` near the radius `a`, the identity at `a`, embeds a thick shell for all
radii near `a`. -/
theorem exists_family_tube {a : ℝ} (ha : 0 < a) {Ψ : ℝ × E₄ → E₄} {Ω : Set (ℝ × E₄)}
    (hΩ : IsOpen Ω) (hΨs : ContDiffOn ℝ ∞ Ψ Ω)
    (hida : ∀ x : E₄, x ≠ 0 → (a, x) ∈ Ω ∧ Ψ (a, x) = x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ > 0, τ ≤ a / 3 ∧ τ ≤ δ ∧
      (∀ s x, |s - a| ≤ τ → |‖x‖ - a| ≤ τ →
        (s, x) ∈ Ω ∧ Injective (fun w : E₄ => fderiv ℝ Ψ (s, x) ((0 : ℝ), w))) ∧
      ∀ s x y, |s - a| ≤ τ → |‖x‖ - a| ≤ τ → |‖y‖ - a| ≤ τ → Ψ (s, x) = Ψ (s, y) → x = y := by
  set P : ℝ × E₄ → E₄ →L[ℝ] E₄ :=
    fun q => (fderiv ℝ Ψ q).comp (ContinuousLinearMap.inr ℝ ℝ E₄) with hPdef
  have hPc : ContinuousOn P Ω :=
    (hΨs.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_comp continuousOn_const
  have hPa : ∀ x : E₄, x ≠ 0 → P (a, x) = ContinuousLinearMap.id ℝ E₄ := fun x hx => by
    have h1 : HasFDerivAt (fun y => Ψ (a, y)) (P (a, x)) x :=
      ((hΨs.contDiffAt (hΩ.mem_nhds (hida x hx).1)).differentiableAt
        (by simp)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right a x)
    exact h1.unique ((hasFDerivAt_id x).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy => (hida y hy).2))
  -- a thin tube over a thick shell
  set A : Set E₄ := closedBall 0 (3 * a / 2) \ ball 0 (a / 2) with hAdef
  have hA : IsCompact A := (isCompact_closedBall _ _).diff isOpen_ball
  have hA0 : ∀ x ∈ A, x ≠ 0 := fun x hx h => hx.2 (h ▸ mem_ball_self (by linarith))
  set Φ : ℝ × E₄ → ℝ × E₄ := fun q => (q.1, Ψ q) with hΦdef
  set O : Set (ℝ × E₄) := Ω ∩ {q | LinearMap.det (P q : E₄ →ₗ[ℝ] E₄) ≠ 0}
  have hO : IsOpen O :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn hPc).isOpen_inter_preimage hΩ
      isOpen_ne
  have hSO : ({a} : Set ℝ) ×ˢ A ⊆ O := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    rw [mem_singleton_iff] at hs
    subst hs
    exact ⟨(hida x (hA0 x hx)).1, by
      rw [mem_ofPred_eq, hPa x (hA0 x hx), ContinuousLinearMap.coe_id, LinearMap.det_id]
      exact one_ne_zero⟩
  have hΦc : ∀ q ∈ Ω, ContDiffAt ℝ ∞ Φ q := fun q hq =>
    contDiffAt_fst.prodMk (hΨs.contDiffAt (hΩ.mem_nhds hq))
  have hΦloc : ∀ q ∈ O, ∃ u ∈ 𝓝 q, InjOn Φ u := fun q hq => by
    have hd : HasFDerivAt Φ ((ContinuousLinearMap.fst ℝ ℝ E₄).prod (fderiv ℝ Ψ q)) q :=
      hasFDerivAt_fst.prodMk
        ((hΨs.contDiffAt (hΩ.mem_nhds hq.1)).differentiableAt (by simp)).hasFDerivAt
    set D := (ContinuousLinearMap.fst ℝ ℝ E₄).prod (fderiv ℝ Ψ q)
    have hDinj : Injective D := fun v w h => by
      have h1 : v.1 = w.1 := (congrArg (fun z : ℝ × E₄ => z.1) h :)
      have h2 : fderiv ℝ Ψ q v = fderiv ℝ Ψ q w := (congrArg (fun z : ℝ × E₄ => z.2) h :)
      have h3 : P q v.2 = P q w.2 := by
        have hv : ∀ z : ℝ × E₄, P q z.2 = fderiv ℝ Ψ q z - fderiv ℝ Ψ q (z.1, 0) := fun z => by
          rw [← map_sub, show z - (z.1, 0) = (0, z.2) from by ext <;> simp]
          rfl
        rw [hv v, hv w, h2, h1]
      exact Prod.ext h1 (((P q : E₄ →ₗ[ℝ] E₄).equivOfDetNeZero hq.2).injective h3)
    let D' : (ℝ × E₄) ≃L[ℝ] ℝ × E₄ := (LinearEquiv.ofBijective D.toLinearMap
      ⟨hDinj, LinearMap.surjective_of_injective hDinj⟩).toContinuousLinearEquiv
    have hd' : HasFDerivAt Φ (D' : ℝ × E₄ →L[ℝ] ℝ × E₄) q := hd
    let Γ := (hΦc q hq.1).toOpenPartialHomeomorph Φ hd' (by simp)
    exact ⟨Γ.source, Γ.open_source.mem_nhds
      ((hΦc q hq.1).mem_toOpenPartialHomeomorph_source hd' (by simp)), Γ.injOn⟩
  have hΦinj : InjOn Φ (({a} : Set ℝ) ×ˢ A) := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩ ⟨t, y⟩ ⟨ht, hy⟩ h
    rw [mem_singleton_iff] at hs ht
    subst hs ht
    have h2 : Ψ (t, x) = Ψ (t, y) := congrArg (fun z : ℝ × E₄ => z.2) h
    rw [(hida x (hA0 x hx)).2, (hida y (hA0 y hy)).2] at h2
    rw [h2]
  obtain ⟨W, hW, hSW, hWinj⟩ := hΦinj.exists_isOpen_superset (isCompact_singleton.prod hA)
    (fun q hq => (hΦc q (hSO hq).1).continuousAt) fun q hq => hΦloc q (hSO hq)
  obtain ⟨u, v, hu, -, hau, hAv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hA (hO.inter hW) (subset_inter hSO hSW)
  obtain ⟨τ₀, hτ₀, hτu⟩ := Metric.isOpen_iff.1 hu a (hau rfl)
  set τ := min (τ₀ / 2) (min (a / 3) δ) with hτdef
  have hτ : 0 < τ := lt_min (by linarith) (lt_min (by linarith) hδ)
  have hτa : τ ≤ a / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hτδ : τ ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have htube : ∀ s, |s - a| ≤ τ → ∀ x ∈ A, (s, x) ∈ O ∧ (s, x) ∈ W := fun s hs x hx =>
    huv ⟨hτu (mem_ball.2 (by
      rw [Real.dist_eq]
      linarith [min_le_left (τ₀ / 2) (min (a / 3) δ)])), hAv hx⟩
  have hmemA : ∀ x : E₄, |‖x‖ - a| ≤ τ → x ∈ A := fun x hx => by
    rw [abs_le] at hx
    refine ⟨mem_closedBall_zero_iff.2 (by linarith), fun h => ?_⟩
    rw [mem_ball_zero_iff] at h
    linarith
  exact ⟨τ, hτ, hτa, hτδ, fun s x hs hx => ⟨(htube s hs x (hmemA x hx)).1.1,
      ((P (s, x) : E₄ →ₗ[ℝ] E₄).equivOfDetNeZero (htube s hs x (hmemA x hx)).1.2).injective⟩,
    fun s x y hs hx hy h => congrArg Prod.snd (hWinj (htube s hs x (hmemA x hx)).2
      (htube s hs y (hmemA y hy)).2 (Prod.ext rfl h))⟩

/-- A family that keeps the norm and embeds the shell gives, cut off by a function of the norm, a
norm-preserving diffeomorphism of the space. -/
theorem exists_diffeomorph_of_family {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) (hτa : τ ≤ a / 3)
    {Ψ : ℝ × E₄ → E₄} {Ω : Set (ℝ × E₄)} (hΩ : IsOpen Ω) (hΨs : ContDiffOn ℝ ∞ Ψ Ω)
    (hnΨ : ∀ q ∈ Ω, ‖Ψ q‖ = ‖q.2‖)
    (hida : ∀ x : E₄, x ≠ 0 → (a, x) ∈ Ω ∧ Ψ (a, x) = x)
    (htube : ∀ s x, |s - a| ≤ τ → |‖x‖ - a| ≤ τ →
      (s, x) ∈ Ω ∧ Injective (fun w : E₄ => fderiv ℝ Ψ (s, x) ((0 : ℝ), w)))
    (htinj : ∀ s x y, |s - a| ≤ τ → |‖x‖ - a| ≤ τ → |‖y‖ - a| ≤ τ →
      Ψ (s, x) = Ψ (s, y) → x = y) :
    ∃ L : E₄ ≃ₘ⟮𝓡 4, 𝓡 4⟯ E₄, (∀ x, ‖L x‖ = ‖x‖) ∧ (∀ x, τ ≤ |‖x‖ - a| → L x = x) ∧
      ∀ x, |‖x‖ - a| ≤ τ / 2 → L x = Ψ (‖x‖, x) := by
  have hA0 : ∀ x : E₄, |‖x‖ - a| ≤ τ → x ≠ 0 := fun x hx h => by
    rw [h, norm_zero, zero_sub, abs_neg, abs_of_pos ha] at hx
    linarith
  obtain ⟨ρ, hρ, hρb, hρid, hρa⟩ := exists_radius_cutoff a hτ
  classical
  let f : E₄ → E₄ := fun x => if x = 0 then 0 else Ψ (ρ ‖x‖, x)
  have hf0 : ∀ x : E₄, τ ≤ |‖x‖ - a| → f x = x := fun x hx => by
    by_cases h : x = 0
    · simp [f, h]
    · simp only [f, if_neg h, hρa _ hx]
      exact (hida x h).2
  have hfA : ∀ x : E₄, x ≠ 0 → (ρ ‖x‖, x) ∈ Ω ∧ f x = Ψ (ρ ‖x‖, x) := fun x hx => by
    refine ⟨?_, if_neg hx⟩
    rcases le_or_gt τ |‖x‖ - a| with h | h
    · rw [hρa _ h]
      exact (hida x hx).1
    · exact (htube _ x (hρb _) h.le).1
  have hfs : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x = 0
    · refine contDiffAt_id.congr_of_eventuallyEq ?_
      have hx' : ‖x‖ < a - τ := by rw [hx, norm_zero]; linarith
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx'] with y hy
      refine hf0 y ?_
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hin : ContDiffAt ℝ ∞ (fun y : E₄ => (ρ ‖y‖, y)) x :=
        (hρ.contDiffAt.comp x (contDiffAt_norm ℝ hx)).prodMk contDiffAt_id
      refine (ContDiffAt.comp (g := Ψ) (f := fun y : E₄ => (ρ ‖y‖, y)) x (hΨs.contDiffAt (hΩ.mem_nhds (hfA x hx).1))
        hin).congr_of_eventuallyEq ?_
      exact eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy => (hfA y hy).2
  have hfn : ∀ x, ‖f x‖ = ‖x‖ := fun x => by
    by_cases hx : x = 0
    · simp [f, hx]
    · rw [(hfA x hx).2]
      exact hnΨ _ (hfA x hx).1
  have hfinj : Injective f := fun x y h => by
    have hn : ‖x‖ = ‖y‖ := by rw [← hfn x, ← hfn y, h]
    rcases le_or_gt τ |‖x‖ - a| with hx | hx
    · rwa [hf0 x hx, hf0 y (hn ▸ hx)] at h
    rw [(hfA x (hA0 x hx.le)).2, (hfA y (hA0 y (hn ▸ hx.le))).2, ← hn] at h
    exact htinj _ x y (hρb _) hx.le (hn ▸ hx.le) h
  have hfd : ∀ x, Injective (fderiv ℝ f x) := fun x => by
    rcases lt_or_ge τ |‖x‖ - a| with hx | hx
    · have he : f =ᶠ[𝓝 x] id := by
        filter_upwards [(((continuous_norm (E := E₄)).sub continuous_const).abs
          ).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hx)] with y hy using hf0 y (le_of_lt hy)
      rw [he.fderiv_eq, fderiv_id]
      exact injective_id
    · have hx0 := hA0 x hx
      have hρd : DifferentiableAt ℝ (fun y : E₄ => ρ ‖y‖) x :=
        ((hρ.contDiffAt.comp x (contDiffAt_norm (E := E₄) ℝ hx0)).differentiableAt
          (by simp : (∞ : WithTop ℕ∞) ≠ 0))
      have hd : HasFDerivAt f ((fderiv ℝ Ψ (ρ ‖x‖, x)).comp
          ((fderiv ℝ (fun y : E₄ => ρ ‖y‖) x).prod (ContinuousLinearMap.id ℝ E₄))) x :=
        ((HasFDerivAt.comp (g := Ψ) (f := fun y : E₄ => (ρ ‖y‖, y)) x
          ((hΨs.contDiffAt (hΩ.mem_nhds (hfA x hx0).1)).differentiableAt (by simp)).hasFDerivAt
          (hρd.hasFDerivAt.prodMk (hasFDerivAt_id x)))).congr_of_eventuallyEq
          (eventually_of_mem (isOpen_ne.mem_nhds hx0) fun y hy => (hfA y hy).2)
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      have hsq : HasFDerivAt (fun y => ‖f y‖ ^ 2) (2 • (innerSL ℝ (f x)).comp (fderiv ℝ f x)) x :=
        ((hfs.differentiable (by simp) x).hasFDerivAt).norm_sq
      have h1 : ⟪x, w⟫ = 0 := by
        have := DFunLike.congr_fun (hsq.unique
          (((hasFDerivAt_id x).norm_sq).congr_of_eventuallyEq
            (Eventually.of_forall fun y => congrArg (· ^ 2) (hfn y)))) w
        simpa [hw] using this.symm
      have hn : HasFDerivAt (fun y : E₄ => ‖y‖) ((1 / (2 * ‖x‖)) • 2 • innerSL ℝ x) x := by
        refine (((hasFDerivAt_id x).norm_sq).sqrt
          (by simpa using norm_ne_zero_iff.2 hx0)).congr_of_eventuallyEq
            (Eventually.of_forall fun y => (Real.sqrt_sq (norm_nonneg y)).symm) |>.congr_fderiv ?_
        simp [Real.sqrt_sq (norm_nonneg x)]
      have h2 : fderiv ℝ (fun y : E₄ => ρ ‖y‖) x w = 0 := by
        have hc : HasFDerivAt (fun y : E₄ => ρ ‖y‖)
            ((fderiv ℝ ρ ‖x‖).comp ((1 / (2 * ‖x‖)) • 2 • innerSL ℝ x)) x :=
          ((hρ.differentiable (by simp) _).hasFDerivAt).comp x hn
        rw [hc.fderiv]
        simp [h1]
      rw [hd.fderiv] at hw
      refine (htube (ρ ‖x‖) x (hρb _) hx).2 (a₂ := 0) ?_
      simpa [h2, ← Prod.zero_eq_mk] using hw
  obtain ⟨L, hL⟩ := exists_diffeomorph_of_norm_preserving hfs hfn hfinj hfd
  refine ⟨L, fun x => by rw [hL]; exact hfn x, fun x hx => by rw [hL]; exact hf0 x hx,
    fun x hx => ?_⟩
  rw [hL, (hfA x (hA0 x (hx.trans (half_le_self hτ.le)))).2, hρid _ hx]

/-- **Straightening along a round sphere.** -/
theorem exists_straightening {a : ℝ} (ha : 0 < a) {K : E₄ → E₄} (hK : ContDiff ℝ ∞ K)
    (hnorm : MapsTo K (sphere (0 : E₄) a) (sphere 0 a)) (hinj : InjOn K (sphere (0 : E₄) a))
    (hbij : ∀ x ∈ sphere (0 : E₄) a, Bijective (fderiv ℝ K x))
    (hrad : ∀ x ∈ sphere (0 : E₄) a, 0 < ⟪K x, fderiv ℝ K x x⟫) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (L : E₄ ≃ₘ⟮𝓡 4, 𝓡 4⟯ E₄) (ε : ℝ), 0 < ε ∧ (∀ x, ‖L x‖ = ‖x‖) ∧
      (∀ x, δ ≤ |‖x‖ - a| → L x = x) ∧ (∀ x, ‖x‖ = a → L x = x) ∧
      ∀ x, |‖x‖ - a| < ε → ∃ y, K y = x ∧ y ≠ 0 ∧ |‖y‖ - a| < δ ∧ (a ≤ ‖x‖ ↔ a ≤ ‖y‖) ∧
        (‖x‖ = a ↔ ‖y‖ = a) ∧ L x = (‖x‖ / a) • K ((a / ‖y‖) • y) := by
  obtain ⟨η, V, T, hη, hV, hSV, hTs, hTV, -⟩ :=
    exists_inverse_near_sphere ha hK hnorm hinj hbij hrad hδ
  set Ψ := footMap a K T with hΨdef
  -- where the map is defined
  set Ω : Set (ℝ × E₄) := {q | q.2 ≠ 0 ∧ (q.1 / ‖q.2‖) • q.2 ∈ V} with hΩdef
  have hpt : ContDiffOn ℝ ∞ (fun q : ℝ × E₄ => (q.1 / ‖q.2‖) • q.2) {q | q.2 ≠ 0} :=
    fun q hq => (((contDiffAt_fst).div ((contDiffAt_norm ℝ hq).comp q contDiffAt_snd)
      (norm_ne_zero_iff.2 hq)).smul contDiffAt_snd).contDiffWithinAt
  have hΩ : IsOpen Ω := hpt.continuousOn.isOpen_inter_preimage
    (isOpen_ne.preimage continuous_snd) hV
  have hΨs : ContDiffOn ℝ ∞ Ψ Ω := fun q hq => by
    have hp : ContDiffAt ℝ ∞ (fun q : ℝ × E₄ => T ((q.1 / ‖q.2‖) • q.2)) q :=
      (hTs.contDiffAt (hV.mem_nhds hq.2)).comp q
        (hpt.contDiffAt ((isOpen_ne.preimage continuous_snd).mem_nhds hq.1))
    have hne : T ((q.1 / ‖q.2‖) • q.2) ≠ 0 := (hTV _ hq.2).2.1
    exact ((((contDiffAt_norm ℝ hq.1).comp q contDiffAt_snd).div_const a).smul
      (hK.contDiffAt.comp q ((contDiffAt_const.div ((contDiffAt_norm ℝ hne).comp q hp)
        (norm_ne_zero_iff.2 hne)).smul hp))).contDiffWithinAt
  have hnΨ : ∀ q ∈ Ω, ‖Ψ q‖ = ‖q.2‖ := fun q hq => by
    have hne := (hTV _ hq.2).2.1
    have h1 : ‖K ((a / ‖T ((q.1 / ‖q.2‖) • q.2)‖) • T ((q.1 / ‖q.2‖) • q.2))‖ = a :=
      mem_sphere_zero_iff_norm.1 (hnorm (mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ (norm_ne_zero_iff.2 hne)])))
    rw [hΨdef, footMap, norm_smul, h1, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ ha.ne']
  have hida : ∀ x : E₄, x ≠ 0 → (a, x) ∈ Ω ∧ Ψ (a, x) = x := fun x hx => by
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hnorm' : ‖(a / ‖x‖) • x‖ = a := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
    have hmem : (a / ‖x‖) • x ∈ V := hSV (mem_sphere_zero_iff_norm.2 hnorm')
    refine ⟨⟨hx, hmem⟩, ?_⟩
    obtain ⟨h1, -, -, -, h5⟩ := hTV _ hmem
    rw [hΨdef, footMap]
    dsimp only
    rw [h5.1 hnorm', div_self ha.ne', one_smul, h1, smul_smul,
      div_mul_div_cancel₀ ha.ne', div_self hn.ne', one_smul]
  obtain ⟨τ, hτ, hτa, hτδ, htube, htinj⟩ := exists_family_tube ha hΩ hΨs hida hδ
  obtain ⟨L, hLn, hL0, hLΨ⟩ :=
    exists_diffeomorph_of_family ha hτ hτa hΩ hΨs hnΨ hida htube htinj
  refine ⟨L, τ / 2, half_pos hτ, hLn, fun x hx => hL0 x (hτδ.trans hx), fun x hx => ?_,
    fun x hx => ?_⟩
  · have hx0 : x ≠ 0 := fun h => ha.ne' (by rw [← hx, h, norm_zero])
    rw [hLΨ x (by rw [hx, sub_self, abs_zero]; positivity), hx]
    exact (hida x hx0).2
  · have hτx : |‖x‖ - a| ≤ τ := hx.le.trans (half_le_self hτ.le)
    have hmem := (htube ‖x‖ x hτx hτx).1
    have hn := norm_ne_zero_iff.2 hmem.1
    have hxV : x ∈ V := by simpa [div_self hn] using hmem.2
    obtain ⟨h1, h2, h3, h4, h5⟩ := hTV x hxV
    refine ⟨T x, h1, h2, h3, h4, h5, ?_⟩
    rw [hLΨ x hx.le, hΨdef, footMap]
    simp only [div_self hn, one_smul]

end FloerLinks.Ball

end
