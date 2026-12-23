/-
The two sides of a straight crossing differ by a strip crossing.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Approach

/-!
# The model crossing

When a link meets the circles once, and there in straight position, its pushes to the two sides
are its translates in the source; the translates may be made of the crossing component only and
near the crossing only.  Squeezed along the circle and shrunk, the translates are a
straight piece of a tube on one side of the circle and the same piece over the graph of
`slideGraph` on the other: they differ by a strip crossing.

## Main results

* `HandleCalculus.Cerf.exists_isStripCrossing_of_straight`
* `HandleCalculus.Cerf.exists_isGermJoined_of_straight`.
-/

noncomputable section

open Set Filter Metric Function Real
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {m k : ℕ} {τ : Fin k → ℝ × ℂ → N}

/-- A shear of the product of the line and the plane over a map with positive derivative. -/
theorem bijective_fderiv_shear {g c : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : ContDiff ℝ ∞ c)
    {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) {p : ℝ × ℂ} (hgd : deriv g p.1 ≠ 0)
    (hφd : Injective (fderiv ℝ φ p.2)) :
    Bijective (fderiv ℝ (fun q : ℝ × ℂ => (g q.1, φ q.2 + (c q.1 : ℂ))) p) := by
  set L : ℝ × ℂ →L[ℝ] ℝ × ℂ := (deriv g p.1 • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    ((fderiv ℝ φ p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ) +
      Complex.ofRealCLM.comp (deriv c p.1 • ContinuousLinearMap.fst ℝ ℝ ℂ))
  have hd : HasFDerivAt (fun q : ℝ × ℂ => (g q.1, φ q.2 + (c q.1 : ℂ))) L p :=
    (((hg.differentiable (by simp)) p.1).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst).prodMk
      ((((hφ.differentiable (by simp)) p.2).hasFDerivAt.comp p hasFDerivAt_snd).add
        (Complex.ofRealCLM.hasFDerivAt.comp p
          (((hc.differentiable (by simp)) p.1).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst)))
  rw [hd.fderiv]
  have hi : Injective L := (injective_iff_map_eq_zero _).2 fun v hv => by
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 hv
    have hv1 : v.1 = 0 := by simpa [hgd] using h1
    refine Prod.ext hv1 (hφd ?_)
    simpa [hv1] using h2
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hi⟩

/-- The reparametrisation fixes the multiples of the period. -/
theorem circleSqueeze_int (η : ℝ) (n : ℤ) : circleSqueeze η (n * (2 * π)) = n * (2 * π) := by
  simpa using circleSqueeze_eq η n (s := 0) (by simp)

variable [T2Space N]

/-- Near the cores of a link with one straight crossing only the normal line of the crossing meets
the circles. -/
theorem exists_radius_straight (hτ : IsTubes τ) {G : Fin m → ℝ × ℂ → N} (hG : IsCores G)
    {i : Fin m} {a : Fin k} {e : ℝ} {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hwin : ∀ (s : ℝ) (w : ℂ), |s| ≤ η₀ → ‖w‖ ≤ η₀ →
      G i (s, w) = τ a (e * w.im, s + w.re * Complex.I))
    (honly : ∀ j b s t, G j (s, 0) = τ b (t, 0) → j = i ∧ ∃ n : ℤ, s = n * (2 * π)) :
    ∃ r > (0 : ℝ),
      (∀ j s, ∀ w ∈ ball (0 : ℂ) r,
        Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (G j) (s, w))) ∧
      (∀ j l s t, ∀ w ∈ ball (0 : ℂ) r, ∀ w' ∈ ball (0 : ℂ) r, G j (s, w) = G l (t, w') →
        j = l ∧ w = w' ∧ ∃ n : ℤ, s - t = n * (2 * π)) ∧
      ∀ j b s t, ∀ w ∈ ball (0 : ℂ) r, G j (s, w) = τ b (t, 0) →
        j = i ∧ (∃ n : ℤ, s = n * (2 * π)) ∧ w.re = 0 := by
  obtain ⟨U, -, hU, r, hr, hrad⟩ := exists_radius (K := fun _ : ℝ => G)
    (fun j => (hG.contMDiff j).comp contMDiff_snd) (fun _ => hG.periodic)
    (isCompact_singleton (x := (0 : ℝ))) fun _ _ => hG
  set A := ⋃ b, range fun t : ℝ => τ b (t, 0)
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ y ∈ (univ : Set (Fin m)) ×ˢ Icc (-π) π,
      G y.1 (y.2, w) ∈ A → y.1 = i ∧ y.2 = 0 ∧ w.re = 0 := by
    refine (isCompact_univ.prod isCompact_Icc).eventually_forall_of_forall_eventually fun y hy => ?_
    obtain ⟨j, s⟩ := y
    have hij : ∀ᶠ z : ℂ × Fin m × ℝ in 𝓝 (0, j, s), z.2.1 = j :=
      ((continuous_fst.comp continuous_snd).tendsto _).eventually (p := fun w => w = j)
        (by rw [nhds_discrete]; exact rfl)
    by_cases hA : G j (s, 0) ∈ A
    · obtain ⟨b, t, ht⟩ := mem_iUnion.1 hA
      obtain ⟨rfl, n, rfl⟩ := honly j b s t ht.symm
      obtain rfl : n = 0 := by
        rcases lt_trichotomy n 0 with h | h | h
        · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
          nlinarith [hy.2.1, pi_pos]
        · exact h
        · have : (1 : ℝ) ≤ n := by exact_mod_cast h
          nlinarith [hy.2.2, pi_pos]
      have hs : ∀ᶠ z : ℂ × Fin m × ℝ in 𝓝 (0, j, ((0 : ℤ) : ℝ) * (2 * π)), |z.2.2| ≤ η₀ :=
        ((continuous_snd.comp continuous_snd).abs.tendsto _).eventually_le_const (by simpa)
      have hw : ∀ᶠ z : ℂ × Fin m × ℝ in 𝓝 (0, j, ((0 : ℤ) : ℝ) * (2 * π)), ‖z.1‖ ≤ η₀ :=
        (continuous_fst.norm.tendsto _).eventually_le_const (by simpa)
      filter_upwards [hij, hs, hw] with z hz hzs hzw hmem
      rw [hz, hwin _ _ hzs hzw] at hmem
      obtain ⟨b, t, ht⟩ := mem_iUnion.1 hmem
      obtain ⟨-, h0, -⟩ := hτ.injective _ _ _ _ _ _ ht.symm
      exact ⟨hz, by simpa using congrArg Complex.re h0, by simpa using congrArg Complex.im h0⟩
    · have hop : IsOpen {z : ℂ × Fin m × ℝ | G j (z.2.2, z.1) ∉ A} :=
        (isCompact_circles hτ).isClosed.isOpen_compl.preimage ((hG.contMDiff j).continuous.comp
          (by fun_prop : Continuous fun z : ℂ × Fin m × ℝ => (z.2.2, z.1)))
      filter_upwards [hij, hop.mem_nhds (x := ((0 : ℂ), j, s)) hA] with z hz hz' hmem
      rw [hz] at hmem
      exact absurd hmem hz'
  obtain ⟨r', hr', hr'A⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨min r r', lt_min hr hr', fun j s w hw => (hrad 0 (hU rfl)).1 j s w
      (ball_subset_ball (min_le_left _ _) hw),
    fun j l s t w hw w' hw' => (hrad 0 (hU rfl)).2 j l s t w (ball_subset_ball (min_le_left _ _) hw)
      w' (ball_subset_ball (min_le_left _ _) hw'),
    fun j b s t w hw h => ?_⟩
  obtain ⟨s', n, hs', rfl⟩ := exists_eq_add_int s
  rw [apply_add_int (hG.periodic j)] at h
  obtain ⟨h1, h2, h3⟩ := hr'A w (ball_subset_ball (min_le_right _ _) hw) (j, s')
    ⟨mem_univ _, Ioc_subset_Icc_self hs'⟩ (mem_iUnion.2 ⟨b, t, h.symm⟩)
  exact ⟨h1, ⟨n, by simp only at h2; rw [h2, zero_add]⟩, h3⟩

/-- Shortly before and after a straight crossing the pushes to the sides are the translates. -/
theorem eventually_isGermJoined_translate (hτ : IsTubes τ) {G : Fin m → ℝ × ℂ → N}
    (hG : IsCores G) {i : Fin m} {a : Fin k} {e : ℝ} {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hwin : ∀ (s : ℝ) (w : ℂ), |s| ≤ η₀ → ‖w‖ ≤ η₀ →
      G i (s, w) = τ a (e * w.im, s + w.re * Complex.I))
    (honly : ∀ j b s t, G j (s, 0) = τ b (t, 0) → j = i ∧ ∃ n : ℤ, s = n * (2 * π)) :
    ∀ᶠ u in 𝓝[≠] (0 : ℝ), IsGermJoined τ (fun j p => sidePush τ u (G j p))
      fun j p => G j (p.1, p.2 + (u : ℂ)) := by
  set F : ℝ × ℝ → Fin m → ℝ × ℂ → N :=
    fun vu j p => sidePush τ ((1 - vu.1) * vu.2) (G j (p.1, p.2 + ((vu.1 * vu.2 : ℝ) : ℂ)))
  have hF : ∀ j, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : (ℝ × ℝ) × ℝ × ℂ => F q.1 j q.2 := fun j =>
    contMDiff_push_comp hτ isTubeCutoff_unitCutoff
      (contMDiff_const.prodMk ((((Complex.ofRealCLM.contDiff.comp
        ((contDiff_const.sub contDiff_fst).mul contDiff_snd)).mul contDiff_const).contMDiff).comp
          contMDiff_fst))
      ((hG.contMDiff j).comp ((contMDiff_fst.comp contMDiff_snd).prodMk
        ((contMDiff_snd.comp contMDiff_snd).add
          ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_snd)).contMDiff.comp
            contMDiff_fst))))
  have hFper : ∀ vu j t w, F vu j (t + 2 * π, w) = F vu j (t, w) := fun vu j t w => by
    simp only [F, hG.periodic]
  have hF0 : ∀ v : ℝ, F (v, 0) = G := fun v => by
    funext j p
    simp [F, sidePush_zero hτ]
  obtain ⟨U, hU, hSU, hUc⟩ := exists_isCores hF hFper (isCompact_Icc.prod isCompact_singleton)
    (S := Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) (by
      rintro ⟨v, u⟩ ⟨-, rfl : u = 0⟩
      rw [hF0]
      exact hG)
  obtain ⟨A, B, -, hB, hA, hB0, hAB⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hU hSU
  have hoff := eventually_off_of_local hτ (fun j => (hF j).continuous) hFper (i := i)
    (fun v _ j b s t h => honly j b s t (by rwa [hF0] at h)) fun v _ => by
      set μ := min η₀ (1 / 2)
      have hμ : 0 < μ := lt_min hη₀ (by norm_num)
      have h1 : ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((v, 0), 0), |q.2| ≤ μ :=
        (continuous_snd.abs.tendsto _).eventually_le_const (by simpa)
      have h2 : ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((v, 0), 0), |q.1.1 * q.1.2| ≤ μ :=
        ((by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => |q.1.1 * q.1.2|).tendsto _
          ).eventually_le_const (by simpa)
      filter_upwards [h1, h2] with q hq1 hq2 hne hv b t he
      have hn : ‖((q.2 : ℂ) + (q.1.1 * q.1.2 : ℝ) * Complex.I)‖ ≤ 1 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        linarith [min_le_right η₀ (1 / 2)]
      have he' : F q.1 i (q.2, 0) = τ a (0, (q.2 : ℂ) + (q.1.2 : ℝ) * Complex.I) := by
        show sidePush τ _ (G i (q.2, 0 + _)) = _
        rw [zero_add, hwin _ _ (hq1.trans (min_le_left _ _))
          (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hq2.trans (min_le_left _ _)),
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sidePush_apply hτ _ _ hn]
        refine congrArg (τ a) (Prod.ext rfl ?_)
        push_cast
        ring
      obtain ⟨-, h0, -⟩ := hτ.injective _ _ _ _ _ _ (he'.symm.trans he)
      exact hne (by simpa using congrArg Complex.im h0)
  filter_upwards [hoff, eventually_nhdsWithin_of_eventually_nhds (hB.mem_nhds (hB0 rfl))]
    with u hu huB
  have h := isGermJoined_of_family hτ (K := fun v => F (v, u))
    (fun j => (hF j).comp (((contDiff_id.prodMk contDiff_const).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd))
    (fun v => hFper _) (fun v hv => hUc _ (hAB (mk_mem_prod (hA hv) huB))) hu
  have e0 : F (0, u) = fun j p => sidePush τ u (G j p) := by
    funext j p
    simp [F]
  have e1 : F (1, u) = fun j p => G j (p.1, p.2 + (u : ℂ)) := by
    funext j p
    simp [F, sidePush_zero hτ]
  rwa [e0, e1] at h

section Translate

variable {G : Fin m → ℝ × ℂ → N} {i : Fin m} {r η : ℝ} {c : Fin m → ℝ → ℝ}

/-- A translate to one side of the crossing is joined to a squeezed translate by varying offsets
to the same side. -/
theorem isGermJoined_squeeze (hτ : IsTubes τ) (hG : IsCores G)
    (hbij : ∀ j s, ∀ w ∈ ball (0 : ℂ) r,
      Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (G j) (s, w)))
    (hinj : ∀ j l s t, ∀ w ∈ ball (0 : ℂ) r, ∀ w' ∈ ball (0 : ℂ) r, G j (s, w) = G l (t, w') →
      j = l ∧ w = w' ∧ ∃ n : ℤ, s - t = n * (2 * π))
    (hcirc : ∀ j b s t, ∀ w ∈ ball (0 : ℂ) r, G j (s, w) = τ b (t, 0) →
      j = i ∧ (∃ n : ℤ, s = n * (2 * π)) ∧ w.re = 0)
    (hη : 0 < η) (hη1 : η ≤ 1) (hc : ∀ j, ContDiff ℝ ∞ (c j))
    (hcp : ∀ j s, c j (s + 2 * π) = c j s) (hcr : ∀ j s, |c j s| < r) {u : ℝ} (hu : |u| < r)
    (hcu : ∀ n : ℤ, 0 < c i (n * (2 * π)) * u) :
    IsGermJoined τ (fun j p => G j (p.1, p.2 + (u : ℂ)))
      fun j p => G j (circleSqueeze η p.1, p.2 + (c j p.1 : ℂ)) := by
  set ev : ℝ → ℝ := fun v => (1 - v) + v * η
  set cv : ℝ → Fin m → ℝ → ℝ := fun v j s => (1 - v) * u + v * c j s
  set Ψ : ℝ → Fin m → ℝ × ℂ → ℝ × ℂ :=
    fun v j p => (circleSqueeze (ev v) p.1, p.2 + (cv v j p.1 : ℂ))
  have hev : ∀ v ∈ Icc (0 : ℝ) 1, 0 < ev v ∧ ev v ≤ 1 := fun v hv => by
    refine ⟨?_, by simp only [ev]; nlinarith [hv.1]⟩
    rcases eq_or_lt_of_le hv.2 with rfl | h
    · simpa [ev] using hη
    · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hv.1 hη.le)
  have hgmono : ∀ v ∈ Icc (0 : ℝ) 1, StrictMono (circleSqueeze (ev v)) := fun v hv =>
    strictMono_of_deriv_pos (deriv_circleSqueeze_pos (hev v hv).1 (hev v hv).2)
  have hΨ : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => Ψ q.1 j q.2 := fun j =>
    (contDiff_circleSqueeze.comp (((contDiff_const.sub contDiff_fst).add
      (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd.fst)).prodMk
      (contDiff_snd.snd.add (Complex.ofRealCLM.contDiff.comp
        (((contDiff_const.sub contDiff_fst).mul contDiff_const).add
          (contDiff_fst.mul ((hc j).comp contDiff_snd.fst)))))
  have hS : ∀ v ∈ Icc (0 : ℝ) 1, ∀ j s, (Ψ v j (s, 0)).2 ∈ ball (0 : ℂ) r := fun v hv j s => by
    simp only [Ψ, zero_add, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, cv]
    have h1 := abs_lt.1 (hcr j s)
    have h2 := abs_lt.1 hu
    rw [abs_lt]
    rcases eq_or_lt_of_le hv.1 with rfl | h
    · simpa using h2
    · constructor <;> nlinarith [hv.2]
  have h := isGermJoined_comp hτ hG.contMDiff hG.periodic hbij hinj hΨ
    (fun v j t w => Prod.ext (by simp [Ψ, circleSqueeze_add]) (by simp [Ψ, cv, hcp]))
    (fun v hv j s t e => (hgmono v hv).injective (congrArg Prod.fst e :))
    (fun v hv j s => bijective_fderiv_shear
      (contDiff_circleSqueeze.comp ((contDiff_const (c := ev v)).prodMk contDiff_id))
      (((contDiff_const.mul contDiff_const).add (contDiff_const.mul (hc j))))
      contDiff_id (deriv_circleSqueeze_pos (hev v hv).1 (hev v hv).2 s).ne'
      (by rw [fderiv_id]; exact injective_id))
    hS fun v hv j b s t e => by
      obtain ⟨rfl, ⟨n, hn⟩, hre⟩ := hcirc j b _ t _ (hS v hv j s) e
      have hs : s = n * (2 * π) := (hgmono v hv).injective (hn.trans (circleSqueeze_int _ n).symm)
      subst hs
      have hre' : (1 - v) * u + v * c j (n * (2 * π)) = 0 := by simpa [Ψ, cv] using hre
      have hz : ((1 - v) * u + v * c j (n * (2 * π))) * u = 0 := by rw [hre', zero_mul]
      have hu0 : u ≠ 0 := fun h0 => by simpa [h0] using hcu n
      have h1 : 0 ≤ (1 - v) * (u * u) := mul_nonneg (sub_nonneg.2 hv.2) (mul_self_nonneg u)
      rcases eq_or_lt_of_le hv.1 with rfl | hv0
      · simp at hre'
        exact hu0 hre'
      · nlinarith [mul_pos hv0 (hcu n)]
  have e0 : (fun j => G j ∘ Ψ 0 j) = fun j p => G j (p.1, p.2 + (u : ℂ)) := by
    funext j p
    simp [Ψ, ev, cv, circleSqueeze]
  have e1 : (fun j => G j ∘ Ψ 1 j) =
      fun j p => G j (circleSqueeze η p.1, p.2 + (c j p.1 : ℂ)) := by
    funext j p
    simp [Ψ, ev, cv]
  rwa [e0, e1] at h

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- Squeezed translates shrunk to a small radius are tubes. -/
theorem isTubes_shrink_translate (hG : IsCores G)
    (hbij : ∀ j s, ∀ w ∈ ball (0 : ℂ) r,
      Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (G j) (s, w)))
    (hinj : ∀ j l s t, ∀ w ∈ ball (0 : ℂ) r, ∀ w' ∈ ball (0 : ℂ) r, G j (s, w) = G l (t, w') →
      j = l ∧ w = w' ∧ ∃ n : ℤ, s - t = n * (2 * π))
    (hη : 0 < η) (hη1 : η ≤ 1) (hc : ∀ j, ContDiff ℝ ∞ (c j))
    (hcp : ∀ j s, c j (s + 2 * π) = c j s) {ρ : ℝ} (hρ : 0 < ρ)
    (hS : ∀ j s w, squeezeMix 0 ρ w + (c j s : ℂ) ∈ ball (0 : ℂ) r) :
    IsTubes (shrink ρ fun j p => G j (circleSqueeze η p.1, p.2 + (c j p.1 : ℂ))) := by
  have hφ : ContDiff ℝ ∞ (squeezeMix 0 ρ) :=
    contDiff_squeezeMix.comp ((contDiff_const (c := ((0 : ℝ), ρ))).prodMk contDiff_id)
  have hg : ContDiff ℝ ∞ (circleSqueeze η) :=
    contDiff_circleSqueeze.comp ((contDiff_const (c := η)).prodMk contDiff_id)
  refine isTubes_comp (Ψ := fun j p => (circleSqueeze η p.1, squeezeMix 0 ρ p.2 + (c j p.1 : ℂ)))
    hG.contMDiff hG.periodic hbij hinj
    (fun j => (hg.comp contDiff_fst).prodMk
      ((hφ.comp contDiff_snd).add (Complex.ofRealCLM.contDiff.comp ((hc j).comp contDiff_fst))))
    (fun j t w => Prod.ext (by simp [circleSqueeze_add]) (by simp [hcp]))
    (fun j p q e => ?_)
    (fun j p => bijective_fderiv_shear hg (hc j) hφ (deriv_circleSqueeze_pos hη hη1 p.1).ne'
      (injective_fderiv_squeezeMix le_rfl hρ.le (by linarith) p.2))
    fun j p => hS j p.1 p.2
  have h1 : p.1 = q.1 :=
    (strictMono_of_deriv_pos (deriv_circleSqueeze_pos hη hη1)).injective (congrArg Prod.fst e :)
  refine Prod.ext h1 (injective_squeezeMix le_rfl hρ.le (by linarith) ?_)
  have h2 := congrArg Prod.snd e
  simp only [h1] at h2
  exact add_right_cancel h2

end Translate

/-- The squeezed translates of the piece `i` of straight cores by the offset `d`, shrunk to the
radius `ρ`; the other pieces are kept where they are. -/
def translateTubes (G : Fin m → ℝ × ℂ → N) (i : Fin m) (η ρ : ℝ) (d : ℝ → ℝ) :
    Fin m → ℝ × ℂ → N :=
  shrink ρ fun j p => G j (circleSqueeze η p.1, p.2 + ((if j = i then d p.1 else 0 : ℝ) : ℂ))

/-- **The translates of one straight crossing piece differ by a strip crossing.**  Only the
crossing component is moved, and only near the crossing. -/
theorem exists_isStripCrossing_of_straight (hτ : IsTubes τ) {G : Fin m → ℝ × ℂ → N} (hG : IsCores G)
    {i : Fin m} {a : Fin k} {e : ℝ} (he : e = 1 ∨ e = -1) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hwin : ∀ (s : ℝ) (w : ℂ), |s| ≤ η₀ → ‖w‖ ≤ η₀ →
      G i (s, w) = τ a (e * w.im, s + w.re * Complex.I))
    (honly : ∀ j b s t, G j (s, 0) = τ b (t, 0) → j = i ∧ ∃ n : ℤ, s = n * (2 * π)) :
    ∃ (η ρ : ℝ) (c c' : ℝ → ℝ), 0 < η ∧ η ≤ 1 ∧ η ≤ η₀ ∧ 0 < ρ ∧
      (ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ c') ∧
      (Periodic c (2 * π) ∧ Periodic c' (2 * π)) ∧
      (∀ s, |c s| ≤ η₀ ∧ |c' s| ≤ η₀) ∧
      (∀ s, |s| ≤ π → 1 ≤ |s| → c s = 0 ∧ c' s = 0) ∧ c 0 < 0 ∧ 0 < c' 0 ∧
      IsTubes (translateTubes G i η ρ c) ∧ IsTubes (translateTubes G i η ρ c') ∧
      IsOff τ (translateTubes G i η ρ c) ∧ IsOff τ (translateTubes G i η ρ c') ∧
      IsStripCrossing τ (translateTubes G i η ρ c) (translateTubes G i η ρ c') := by
  obtain ⟨r, hr, hbij, hinj, hcirc⟩ := exists_radius_straight hτ hG hη₀ hwin honly
  set η := min (min η₀ (r / 2)) 1
  have hη : 0 < η := lt_min (lt_min hη₀ (half_pos hr)) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hη0 : η ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hηr : η < r := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hr)
  -- the offsets of the two positions
  set f : ℝ × ℂ → ℝ := fun q => smoothTransition ((9 - (16 * q.1) ^ 2) / 5)
  have hf : ∀ t w, 1 / 4 ≤ |t| → f (t, w) = 0 := fun t w ht =>
    smoothTransition.zero_of_nonpos (by nlinarith [sq_abs t, abs_nonneg t])
  have hfs : ContDiff ℝ ∞ (periodize f) := contDiff_periodize
    (smoothTransition.contDiff.comp
      ((contDiff_const.sub ((contDiff_const.mul contDiff_fst).pow 2)).div_const 5))
    (show (1 / 4 : ℝ) < π by linarith [pi_gt_three]) hf
  have hf01 : ∀ q, periodize f q ∈ Icc (0 : ℝ) 1 := fun q =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  set g : ℝ × ℂ → ℝ := fun q => smoothTransition ((1 - q.1 ^ 2) * (4 / 3))
  have hg : ∀ t w, 1 ≤ |t| → g (t, w) = 0 := fun t w ht =>
    smoothTransition.zero_of_nonpos (by nlinarith [sq_abs t, abs_nonneg t])
  have hg1 : ∀ t w, |t| ≤ 1 / 2 → g (t, w) = 1 := fun t w ht =>
    smoothTransition.one_of_one_le (by nlinarith [sq_abs t, abs_nonneg t])
  have hgs : ContDiff ℝ ∞ (periodize g) := contDiff_periodize
    (smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_fst.pow 2)).mul contDiff_const))
    (show (1 : ℝ) < π by linarith [pi_gt_three]) hg
  have hg01 : ∀ q, periodize g q ∈ Icc (0 : ℝ) 1 := fun q =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  set d : ℝ → ℝ := fun s => -(3 * η / 16) * periodize g (s, 0)
  set d' : ℝ → ℝ := fun s => d s + 6 * η / 16 * periodize f (s, 0)
  have hd : ContDiff ℝ ∞ d := contDiff_const.mul (hgs.comp (contDiff_id.prodMk contDiff_const))
  have hd' : ContDiff ℝ ∞ d' := hd.add
    (contDiff_const.mul (hfs.comp (contDiff_id.prodMk contDiff_const)))
  have hdp : Periodic d (2 * π) := fun s => by simp only [d, periodize_add]
  have hdp' : Periodic d' (2 * π) := fun s => by simp only [d', d, periodize_add]
  -- near the crossing the first is constant, the second a bump over it
  have hnear : ∀ t, |t| ≤ 1 / 2 → d t = -(3 * η / 16) ∧
      d' t = -(3 * η / 16) + 6 * η / 16 * f (t, 0) := fun t ht => by
    have hI : t ∈ Ioc (-π) π :=
      ⟨by linarith [(abs_le.1 ht).1, pi_gt_three], by linarith [(abs_le.1 ht).2, pi_gt_three]⟩
    have h1 := periodize_eq g 0 hI 0
    have h2 := periodize_eq f 0 hI 0
    simp only [Int.cast_zero, zero_mul, add_zero] at h1 h2
    simp [d, d', h1, h2, hg1 t 0 ht]
  have hfar : ∀ t (n : ℤ), t ∈ Ioc (-π) π → (1 / 4 ≤ |t| → d' (t + n * (2 * π)) =
      d (t + n * (2 * π))) ∧ (1 ≤ |t| → d (t + n * (2 * π)) = 0) := fun t n ht =>
    ⟨fun h => by simp [d', periodize_eq f n ht, hf t 0 h],
      fun h => by simp [d, periodize_eq g n ht, hg t 0 h]⟩
  have hdb : ∀ s, |d s| ≤ 3 * η / 16 := fun s => by
    rw [abs_le]
    simp only [d]
    constructor <;> nlinarith [(hg01 (s, 0)).1, (hg01 (s, 0)).2]
  have hdb' : ∀ s, |d' s| ≤ 3 * η / 16 := fun s => by
    obtain ⟨t, n, ht, rfl⟩ := exists_eq_add_int s
    by_cases h : 1 / 4 ≤ |t|
    · rw [(hfar t n ht).1 h]
      exact hdb _
    · rw [not_le] at h
      rw [show d' (t + n * (2 * π)) = d' t from hdp'.int_mul n t,
        (hnear t (by linarith)).2, abs_le]
      constructor <;> nlinarith [smoothTransition.nonneg ((9 - (16 * t) ^ 2) / 5),
        smoothTransition.le_one ((9 - (16 * t) ^ 2) / 5),
        show f (t, 0) = smoothTransition ((9 - (16 * t) ^ 2) / 5) from rfl]
  have hd0 : d 0 = -(3 * η / 16) ∧ d' 0 = 3 * η / 16 := by
    obtain ⟨h1, h2⟩ := hnear 0 (by norm_num)
    refine ⟨h1, ?_⟩
    rw [h2, show f ((0 : ℝ), (0 : ℂ)) = 1 from smoothTransition.one_of_one_le (by norm_num)]
    ring
  set cm : Fin m → ℝ → ℝ := fun j s => if j = i then d s else 0
  set cp : Fin m → ℝ → ℝ := fun j s => if j = i then d' s else 0
  have hcpi : ∀ s, cp i s = d' s := fun s => by simp [cp]
  have hcmi : ∀ s, cm i s = d s := fun s => by simp [cm]
  have hcm : ∀ j, ContDiff ℝ ∞ (cm j) := fun j => by
    by_cases hj : j = i <;> simp only [cm, hj, if_true, if_false]
    exacts [hd, contDiff_const]
  have hcp : ∀ j, ContDiff ℝ ∞ (cp j) := fun j => by
    by_cases hj : j = i <;> simp only [cp, hj, if_true, if_false]
    exacts [hd', contDiff_const]
  have hcmp : ∀ j s, cm j (s + 2 * π) = cm j s := fun j s => by simp only [cm, hdp s]
  have hcpp : ∀ j s, cp j (s + 2 * π) = cp j s := fun j s => by simp only [cp, hdp' s]
  have hcmb : ∀ j s, |cm j s| ≤ 3 * η / 16 := fun j s => by
    simp only [cm]
    split_ifs
    exacts [hdb s, by rw [abs_zero]; positivity]
  have hcpb : ∀ j s, |cp j s| ≤ 3 * η / 16 := fun j s => by
    simp only [cp]
    split_ifs
    exacts [hdb' s, by rw [abs_zero]; positivity]
  -- both are tubes off the circles once shrunk
  set ρ := η / 128
  have hρ : 0 < ρ := by positivity
  have hS : ∀ c : Fin m → ℝ → ℝ, (∀ j s, |c j s| ≤ 3 * η / 16) →
      ∀ j s w, squeezeMix 0 ρ w + (c j s : ℂ) ∈ ball (0 : ℂ) r := fun c hc j s w => by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [norm_squeezeMix_zero_lt hρ w, hc j s, show ρ = η / 128 from rfl]
  set Tm : Fin m → ℝ × ℂ → N := fun j p => G j (circleSqueeze η p.1, p.2 + (cm j p.1 : ℂ))
  set Tp : Fin m → ℝ × ℂ → N := fun j p => G j (circleSqueeze η p.1, p.2 + (cp j p.1 : ℂ))
  have hTm : IsTubes (shrink ρ Tm) := isTubes_shrink_translate hG hbij hinj hη hη1 hcm hcmp hρ
    (hS cm hcmb)
  have hTp : IsTubes (shrink ρ Tp) := isTubes_shrink_translate hG hbij hinj hη hη1 hcp hcpp hρ
    (hS cp hcpb)
  have hmono : StrictMono (circleSqueeze η) :=
    strictMono_of_deriv_pos (deriv_circleSqueeze_pos hη hη1)
  have hoff : ∀ c : Fin m → ℝ → ℝ, (∀ j s, |c j s| ≤ 3 * η / 16) →
      (∀ n : ℤ, |c i (n * (2 * π))| = 3 * η / 16) →
      IsOff τ (shrink ρ fun j p => G j (circleSqueeze η p.1, p.2 + (c j p.1 : ℂ))) := by
    intro c hc hcn j b p t h
    obtain ⟨rfl, ⟨n, hn⟩, hre⟩ := hcirc j b _ t _ (hS c hc j p.1 p.2) h
    rw [show p.1 = n * (2 * π) from hmono.injective (hn.trans (circleSqueeze_int _ n).symm),
      Complex.add_re, Complex.ofReal_re] at hre
    have h2 := (Complex.abs_re_le_norm _).trans_lt (norm_squeezeMix_zero_lt hρ p.2)
    rw [show (squeezeMix 0 ρ p.2).re = -c j (n * (2 * π)) by linarith, abs_neg, hcn] at h2
    linarith [show ρ = η / 128 from rfl]
  -- they differ by a strip crossing
  have hcross : IsStripCrossing τ (shrink ρ Tm) (shrink ρ Tp) := by
    have hε : |e * η / 16| = η / 16 := by
      rcases he with rfl | rfl <;> simp [abs_div, abs_of_pos hη, neg_div]
    have hbox : ∀ p ∈ stripBox, stripMap (τ a) 0 (e * η / 16) ((η / 16 : ℝ) : ℂ) id p =
        G i (η / 16 * p.1.re, ⟨η / 16 * p.1.im, η / 16 * p.2⟩) ∧
        (⟨η / 16 * p.1.im, η / 16 * p.2⟩ : ℂ) ∈ ball (0 : ℂ) r := by
      rintro ⟨z, y⟩ ⟨h1, h2, h3⟩
      have hnorm : ‖(⟨η / 16 * z.im, η / 16 * y⟩ : ℂ)‖ ≤ η := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < η / 16)]
        nlinarith
      refine ⟨?_, mem_ball_zero_iff.2 (hnorm.trans_lt hηr)⟩
      rw [hwin _ _ ?_ (hnorm.trans hη0)]
      · refine congrArg (τ a) (Prod.ext (by simp; ring) ?_)
        apply Complex.ext <;> simp
      · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < η / 16)]
        show η / 16 * |z.re| ≤ η₀
        nlinarith
    have hpiece : ∀ j s w, shrink ρ Tm j (s, w) ∈
        stripMap (τ a) 0 (e * η / 16) ((η / 16 : ℝ) : ℂ) id '' stripBox →
        j = i ∧ ∃ (x : ℝ) (n : ℤ), |x| < 8 ∧ s = x / 16 + n * (2 * π) := by
      rintro j s w ⟨p, hp, hpe⟩
      rw [(hbox p hp).1] at hpe
      obtain ⟨hji, -, n, hn⟩ := hinj i j _ _ _ (hbox p hp).2 _ (hS cm hcmb j s w) hpe
      refine ⟨hji.symm, 16 * (s + n * (2 * π)), -n, ?_, by push_cast; ring⟩
      have hg : circleSqueeze η (s + n * (2 * π)) = η / 16 * p.1.re := by
        have := shift_add_int (Φ := fun q => (circleSqueeze η q.1, q.2))
          (fun t w => Prod.ext (circleSqueeze_add η t) (add_zero w).symm) n s 0
        have h' := congrArg Prod.fst this
        simp only [Prod.fst_add] at h'
        linarith
      have hhalf : ∀ x : ℝ, |x| ≤ 1 → circleSqueeze η x = η * x := fun x hx => by
        simpa using circleSqueeze_eq η 0 hx
      have hre := abs_lt.1 hp.1
      rw [abs_lt]
      constructor
      · have : -(1 / 2) < s + n * (2 * π) := hmono.lt_iff_lt.1 (by
          rw [hg, hhalf _ (by norm_num)]; nlinarith)
        linarith
      · have : s + n * (2 * π) < 1 / 2 := hmono.lt_iff_lt.1 (by
          rw [hg, hhalf _ (by norm_num)]; nlinarith)
        linarith
    refine ⟨i, a, 0, e * η / 16, ((η / 16 : ℝ) : ℂ), id, ?_, ?_, ?_, Or.inl rfl, fun j hj => ?_,
      fun j hj => ?_, fun s w _ h => (hpiece i s w h).2, fun x w hx hw => ?_, fun s w _ h => ?_⟩
    · rw [← abs_pos, hε]; positivity
    · rw [hε]; linarith
    · exact Complex.ofReal_ne_zero.2 (by positivity)
    · funext p
      simp [shrink, Tm, Tp, cm, cp, hj]
    · refine Set.disjoint_right.2 ?_
      rintro _ ⟨⟨s, w⟩, -, rfl⟩ h
      exact hj (hpiece j s w h).1
    · have hx1 : |x / 16| ≤ 1 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]; linarith
      have hg : circleSqueeze η (x / 16) = η * (x / 16) := by
        simpa using circleSqueeze_eq η 0 hx1
      have hx2 : |x / 16| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]; linarith
      have hmx : cm i (x / 16) = -(3 * η / 16) := by rw [hcmi, (hnear _ hx2).1]
      have hcx : cp i (x / 16) = η / 16 * slideGraph x := by
        rw [hcpi, (hnear _ hx2).2, slideGraph]
        simp only [f, mul_div_cancel₀ x (by norm_num : (16 : ℝ) ≠ 0)]
        ring
      have hc' : ∀ c : ℝ, |c| ≤ 3 * η / 16 → G i (η * (x / 16), ρ • w + (c : ℂ)) =
          τ a (e * (ρ * w.im),
            ((η * (x / 16) : ℝ) : ℂ) + ((ρ * w.re + c : ℝ) : ℂ) * Complex.I) := by
        intro c hc
        rw [hwin]
        · simp
        · rw [abs_mul, abs_of_pos hη]; nlinarith
        · refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ, Complex.norm_real, Real.norm_eq_abs]
          nlinarith [show ρ = η / 128 from rfl]
      rw [shrink_apply_of_norm_le _ _ _ _ hw, shrink_apply_of_norm_le _ _ _ _ hw]
      simp only [Tm, Tp, hg]
      rw [hc' _ (hcmb i (x / 16)), hc' _ (hcpb i (x / 16)), hcx, hmx]
      constructor <;>
      · refine congrArg (τ a) (Prod.ext ?_ ?_)
        · simp only [zero_add]
          simp only [ρ]
          ring
        · apply Complex.ext <;> simp [ρ] <;> ring
    · obtain ⟨t, n, ht, rfl⟩ := exists_eq_add_int s
      have h4 := h n
      rw [add_sub_cancel_right] at h4
      simp only [shrink, Tm, Tp, hcmi, hcpi, (hfar t n ht).1 (by linarith)]
  have hom := hoff cm hcmb fun n => by
    rw [hcmi, hdp.int_mul_eq, hd0.1, abs_neg, abs_of_pos (by positivity)]
  have hop := hoff cp hcpb fun n => by
    rw [hcpi, hdp'.int_mul_eq, hd0.2, abs_of_pos (by positivity)]
  refine ⟨η, ρ, d, d', hη, hη1, hη0, hρ, ⟨hd, hd'⟩, ⟨hdp, hdp'⟩,
    fun s => ⟨(hdb s).trans (by linarith), (hdb' s).trans (by linarith)⟩, fun s hs hs1 => ?_,
    by rw [hd0.1]; linarith, by rw [hd0.2]; positivity, hTm, hTp, hom, hop, hcross⟩
  obtain ⟨t, n, ht, ht1, rfl⟩ : ∃ (t : ℝ) (n : ℤ), t ∈ Ioc (-π) π ∧ 1 ≤ |t| ∧
      s = t + n * (2 * π) := by
    rcases eq_or_lt_of_le (abs_le.1 hs).1 with rfl | h
    · exact ⟨π, -1, ⟨by linarith [pi_pos], le_rfl⟩,
        by rw [abs_of_pos pi_pos]; linarith [pi_gt_three], by push_cast; ring⟩
    · exact ⟨s, 0, ⟨h, (abs_le.1 hs).2⟩, hs1, by simp⟩
  rw [(hfar t n ht).1 (by linarith)]
  exact ⟨(hfar t n ht).2 ht1, (hfar t n ht).2 ht1⟩

/-- The pushes of a link with one straight crossing to the two sides are joined. -/
theorem exists_isGermJoined_of_straight (hτ : IsTubes τ) {G : Fin m → ℝ × ℂ → N} (hG : IsCores G)
    {i : Fin m} {a : Fin k} {e : ℝ} (he : e = 1 ∨ e = -1) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hwin : ∀ (s : ℝ) (w : ℂ), |s| ≤ η₀ → ‖w‖ ≤ η₀ →
      G i (s, w) = τ a (e * w.im, s + w.re * Complex.I))
    (honly : ∀ j b s t, G j (s, 0) = τ b (t, 0) → j = i ∧ ∃ n : ℤ, s = n * (2 * π)) :
    ∃ δ > 0, ∀ u ∈ Ioo (0 : ℝ) δ, IsGermJoined τ (fun j p => sidePush τ (-u) (G j p))
      fun j p => sidePush τ u (G j p) := by
  obtain ⟨r, hr, hbij, hinj, hcirc⟩ := exists_radius_straight hτ hG hη₀ hwin honly
  -- the crossing, within the radius
  set η₁ := min η₀ (r / 2)
  obtain ⟨η, ρ, c, c', hη, hη1, -, hρ, ⟨hc, hc'⟩, ⟨hcper, hcper'⟩, hb, -, hc0, hc0', hTm, hTp,
    hom, hop, hcross⟩ := exists_isStripCrossing_of_straight hτ hG he (lt_min hη₀ (half_pos hr))
      (fun s w hs hw => hwin s w (hs.trans (min_le_left _ _)) (hw.trans (min_le_left _ _))) honly
  let C : (ℝ → ℝ) → Fin m → ℝ → ℝ := fun d j s => if j = i then d s else 0
  have hC : ∀ d, ContDiff ℝ ∞ d → ∀ j, ContDiff ℝ ∞ (C d j) := fun d hd j => by
    by_cases hj : j = i <;> simp only [C, hj, if_true, if_false]
    exacts [hd, contDiff_const]
  have hCr : ∀ d : ℝ → ℝ, (∀ s, |d s| ≤ η₁) → ∀ j s, |C d j s| < r := fun d hd j s => by
    simp only [C]
    split_ifs
    exacts [((hd s).trans (min_le_right _ _)).trans_lt (half_lt_self hr), by simpa using hr]
  have hjoin : IsGermJoined τ
      (fun j p => G j (circleSqueeze η p.1, p.2 + (C c j p.1 : ℂ)))
      fun j p => G j (circleSqueeze η p.1, p.2 + (C c' j p.1 : ℂ)) :=
    IsGermJoined.of_shrink hρ hTm hTp hom hop
      (Relation.EqvGen.rel _ _ ⟨hTm, hTp, hom, hop, Or.inr hcross⟩)
  -- the pushes to the two sides
  obtain ⟨δ, hδ, hδu⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    (eventually_isGermJoined_translate hτ hG hη₀ hwin honly))
  refine ⟨min δ r, lt_min hδ hr, fun u hu => ?_⟩
  have hu0 := hu.1
  have huδ : u < δ := hu.2.trans_le (min_le_left _ _)
  have hur : u < r := hu.2.trans_le (min_le_right _ _)
  have hplus := (hδu (y := u) (by simpa [abs_of_pos hu0] using huδ) hu0.ne').trans
    (isGermJoined_squeeze hτ hG hbij hinj hcirc hη hη1 (hC c' hc')
      (fun j s => by simp only [C, hcper' s]) (hCr c' fun s => (hb s).2)
      (by rwa [abs_of_pos hu0]) fun n => by
        simp only [C, if_true, hcper'.int_mul_eq]; positivity)
  have hminus := (hδu (y := -u) (by simpa [abs_of_pos hu0] using huδ) (neg_ne_zero.2 hu0.ne')).trans
    (isGermJoined_squeeze hτ hG hbij hinj hcirc hη hη1 (hC c hc)
      (fun j s => by simp only [C, hcper s]) (hCr c fun s => (hb s).1)
      (by rwa [abs_neg, abs_of_pos hu0]) fun n => by
        simp only [C, if_true, hcper.int_mul_eq]
        exact mul_pos_of_neg_of_neg hc0 (neg_lt_zero.2 hu0))
  exact (hminus.trans hjoin).trans hplus.symm

end HandleCalculus.Cerf

end
