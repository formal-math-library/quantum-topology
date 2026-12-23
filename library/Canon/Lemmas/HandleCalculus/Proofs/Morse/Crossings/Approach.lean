/-
Near a crossing a moving link is its position at the crossing pushed to either side.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Germs
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Regular

/-!
# The two sides of a crossing

Let the core `i` cross the circle with velocity `c` in the normal plane at the parameter zero,
where its tangent is `1` and `0 < im c`.  Shortly before and after, the link is joined off the
circles to its position at the crossing pushed by `u • I`: along the family between the two the
normal part near the crossing is close to `s + u (λ c + (1 - λ) I)`, which vanishes at `u = 0`
only.

## Main results

* `HandleCalculus.Cerf.eventually_isGermJoined_sidePush`.
-/

noncomputable section

open Set Filter Metric Function Real
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {m k : ℕ} {τ : Fin k → ℝ × ℂ → N}

/-- The push by `u` to the side `I` in every normal disc. -/
def sidePush {X : Type*} (τ : Fin k → ℝ × ℂ → X) (u : ℝ) (x : X) : X :=
  push τ unitCutoff (0, u * Complex.I) x

omit [IsManifold (𝓡 3) ∞ N] in
/-- In the unit discs the side push is a translation. -/
theorem sidePush_apply (hτ : IsTubes τ) (u : ℝ) (a : Fin k) {q : ℝ × ℂ} (hq : ‖q.2‖ ≤ 1) :
    sidePush τ u (τ a q) = τ a (q.1, q.2 + u * Complex.I) := by
  rw [sidePush, push_apply hτ isTubeCutoff_unitCutoff, unitCutoff_eq_one a hq, one_smul]
  exact congrArg (τ a) (Prod.ext (add_zero _) rfl)

omit [IsManifold (𝓡 3) ∞ N] in
/-- The side push by zero is the identity. -/
theorem sidePush_zero (hτ : IsTubes τ) (x : N) : sidePush τ 0 x = x := by
  rw [sidePush, Complex.ofReal_zero, zero_mul]
  exact push_zero hτ isTubeCutoff_unitCutoff x

/-- The elementary inequality at a transverse crossing: a small error does not cancel a
velocity pointing to one side. -/
theorem eq_zero_of_norm_le {u s v R μ ε : ℝ} {c : ℂ} (hv : v ∈ Icc (0 : ℝ) 1) (hμ : 0 < μ)
    (hμc : μ ≤ c.im) (hμ1 : μ ≤ 1) (hR : |c.re| ≤ R) (hε : ε * (2 * R + 3) < μ) (hε0 : 0 ≤ ε)
    (hε2 : ε ≤ 1 / 2)
    (h : ‖(s : ℂ) + u * (v * c + (1 - v) * Complex.I)‖ ≤ ε * (|u| + |s|)) : u = 0 := by
  have hre : |s + u * (v * c.re)| ≤ ε * (|u| + |s|) := by
    refine le_trans ?_ h
    simpa using Complex.abs_re_le_norm ((s : ℂ) + u * (v * c + (1 - v) * Complex.I))
  have him : |u * (v * c.im + (1 - v))| ≤ ε * (|u| + |s|) := by
    refine le_trans ?_ h
    simpa using Complex.abs_im_le_norm ((s : ℂ) + u * (v * c + (1 - v) * Complex.I))
  have hm : μ ≤ v * c.im + (1 - v) := by nlinarith [hv.1, hv.2]
  have h1 : μ * |u| ≤ ε * (|u| + |s|) := by
    refine le_trans ?_ him
    rw [abs_mul, abs_of_pos (hμ.trans_le hm), mul_comm]
    exact mul_le_mul_of_nonneg_left hm (abs_nonneg u)
  have h2 : |s| ≤ ε * (|u| + |s|) + R * |u| := by
    have hb : |u * (v * c.re)| ≤ R * |u| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hv.1, mul_comm R]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) hv.2).trans hR)
        (abs_nonneg u)
    have he : |s| ≤ |s + u * (v * c.re)| + |u * (v * c.re)| := by
      simpa using abs_sub (s + u * (v * c.re)) (u * (v * c.re))
    linarith
  have h3 : |s| ≤ (1 + 2 * R) * |u| := by nlinarith [abs_nonneg u, abs_nonneg s]
  have h4 : μ * |u| ≤ ε * (2 * R + 2) * |u| := by nlinarith
  have h5 : (μ - ε * (2 * R + 2)) * |u| ≤ 0 := by linarith
  have h6 : |u| ≤ 0 := nonpos_of_mul_nonpos_right h5 (by linarith [hε, hε0]) 
  exact abs_eq_zero.1 (le_antisymm h6 (abs_nonneg u))

variable [T2Space N]

/-- Shortly before and after a transverse crossing a moving link is joined to its position at the
crossing pushed to the sides. -/
theorem eventually_isGermJoined_sidePush (hτ : IsTubes τ) {K : ℝ → Fin m → ℝ × ℂ → N}
    (hK : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => K q.1 i q.2)
    (hper : ∀ u i t w, K u i (t + 2 * π, w) = K u i (t, w)) (hcores : IsCores (K 0))
    {i : Fin m} {a : Fin k} {γ : ℝ × ℝ → ℝ × ℂ} (hγ : ContDiffAt ℝ ∞ γ 0) (hγ0 : γ 0 = 0)
    (hev : ∀ᶠ q in 𝓝 0, τ a (γ q) = K q.1 i (q.2, 0))
    (hs : fderiv ℝ (fun q => (γ q).2) 0 (0, 1) = 1)
    (hu : 0 < (fderiv ℝ (fun q => (γ q).2) 0 (1, 0)).im)
    (honly : ∀ j b s t, K 0 j (s, 0) = τ b (t, 0) → j = i ∧ ∃ n : ℤ, s = n * (2 * π)) :
    ∀ᶠ u in 𝓝[≠] (0 : ℝ),
      IsGermJoined τ (fun j p => sidePush τ u (K 0 j p)) (K u) := by
  set F : ℝ × ℝ → Fin m → ℝ × ℂ → N :=
    fun vu j p => sidePush τ ((1 - vu.1) * vu.2) (K (vu.1 * vu.2) j p)
  have hF : ∀ j, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : (ℝ × ℝ) × ℝ × ℂ => F q.1 j q.2 := fun j =>
    contMDiff_push_comp hτ isTubeCutoff_unitCutoff
      (contMDiff_const.prodMk ((((Complex.ofRealCLM.contDiff.comp
        ((contDiff_const.sub contDiff_fst).mul contDiff_snd)).mul contDiff_const).contMDiff).comp
          contMDiff_fst))
      ((hK j).comp (((contDiff_fst.mul contDiff_snd).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
  have hFper : ∀ vu j t w, F vu j (t + 2 * π, w) = F vu j (t, w) := fun vu j t w => by
    simp only [F, hper]
  have hF0 : ∀ v : ℝ, F (v, 0) = K 0 := fun v => by
    funext j p
    simp [F, sidePush_zero hτ]
  obtain ⟨U, hU, hSU, hUc⟩ := exists_isCores hF hFper (isCompact_Icc.prod isCompact_singleton)
    (S := Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) (by
      rintro ⟨v, u⟩ ⟨-, rfl : u = 0⟩
      rw [hF0]
      exact hcores)
  obtain ⟨A, B, -, hB, hA, hB0, hAB⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hU hSU
  -- near the crossing the normal part is close to a linear one
  set z : ℝ × ℝ → ℂ := fun q => (γ q).2
  set c := fderiv ℝ z 0 (1, 0)
  have hz : HasFDerivAt z (fderiv ℝ z 0) 0 := (hγ.snd.differentiableAt (by simp)).hasFDerivAt
  have hlin : ∀ p : ℝ × ℝ, fderiv ℝ z 0 p = p.1 * c + p.2 := fun p => by
    have e : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by simp
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, hs]
    simp [c]
  have hloc : ∀ v ∈ Icc (0 : ℝ) 1, ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((v, 0), 0),
      q.1.2 ≠ 0 → q.1.1 ∈ Icc (0 : ℝ) 1 → ∀ b t, F q.1 i (q.2, 0) ≠ τ b (t, 0) := by
    intro v _
    set μ := min c.im 1
    have hμ : 0 < μ := lt_min hu one_pos
    set ε := μ / (2 * |c.re| + 4)
    have hε : 0 < ε := by positivity
    have hden : ε * (2 * |c.re| + 3) < μ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have hε2 : ε ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [min_le_right c.im 1, abs_nonneg c.re]
    have hmap : Tendsto (fun q : (ℝ × ℝ) × ℝ => (q.1.1 * q.1.2, q.2)) (𝓝 ((v, 0), 0)) (𝓝 0) := by
      have h : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1 * q.1.2, q.2) := by fun_prop
      simpa [Prod.mk_zero_zero] using h.tendsto ((v, 0), (0 : ℝ))
    have hsm : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ‖z p‖ < 1 :=
      hz.continuousAt.norm.eventually_lt continuousAt_const (by simp [z, hγ0])
    filter_upwards [hmap.eventually hev, hmap.eventually hsm,
      hmap.eventually ((hz.isLittleO).def hε)] with ⟨⟨w, u⟩, s⟩ hq hq1 hq2 hne hw b t he
    simp only [sub_zero, hlin] at hq2
    have hFq : F (w, u) i (s, 0) = τ a ((γ (w * u, s)).1,
        z (w * u, s) + ((1 - w) * u : ℝ) * Complex.I) := by
      show sidePush τ ((1 - w) * u) (K (w * u) i (s, 0)) = _
      rw [← hq, sidePush_apply hτ _ _ hq1.le]
    obtain ⟨-, hz0, -⟩ := hτ.injective a b _ _ _ _ (hFq.symm.trans he)
    have hzz : z (w * u, s) = -(((1 - w) * u : ℝ) * Complex.I) := eq_neg_of_add_eq_zero_left hz0
    refine hne (eq_zero_of_norm_le hw hμ (min_le_left _ _) (min_le_right _ _) le_rfl hden hε.le hε2
      (c := c) (s := s) ?_)
    have hnorm : ‖((w * u, s) : ℝ × ℝ)‖ ≤ |u| + |s| := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw.1]
      exact max_le ((mul_le_of_le_one_left (abs_nonneg u) hw.2).trans
        (le_add_of_nonneg_right (abs_nonneg s))) (le_add_of_nonneg_left (abs_nonneg u))
    refine le_trans (le_of_eq ?_) (hq2.trans (mul_le_mul_of_nonneg_left hnorm hε.le))
    rw [← norm_neg, hzz, show z 0 = 0 by simp [z, hγ0]]
    congr 1
    push_cast
    ring
  have hoff := eventually_off_of_local hτ (fun j => (hF j).continuous) hFper (i := i)
    (fun v _ j b s t h => honly j b s t (by rwa [hF0] at h)) hloc
  filter_upwards [hoff, eventually_nhdsWithin_of_eventually_nhds (hB.mem_nhds (hB0 rfl))]
    with u hu huB
  have h := isGermJoined_of_family hτ (K := fun v => F (v, u))
    (fun j => (hF j).comp (((contDiff_id.prodMk contDiff_const).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd))
    (fun v => hFper _) (fun v hv => hUc _ (hAB (mk_mem_prod (hA hv) huB)))
    hu
  have e0 : F (0, u) = fun j p => sidePush τ u (K 0 j p) := by
    funext j p
    simp [F]
  have e1 : F (1, u) = K u := by
    funext j p
    simp [F, sidePush_zero hτ]
  rwa [e0, e1] at h

end HandleCalculus.Cerf

end
