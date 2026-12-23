/-
Strips between two sides of a connected part of a surface.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.TurnDown
import Canon.Lemmas.FurtherProofs.LightFloer.Skein.StripGraph.Arc
import Canon.Lemmas.Skein.Wall.WallSard

/-!
# Strips through a connected part of a surface

A connected open set of a surface contains the right half of a chart, but not its centre, and is
the right half plane in a second chart.  A strip runs through this set from the axis of the first
chart to that of the second one and is straight in the charts at both ends: a diffeomorphism moves a
piece of the first axis of the first chart near the second chart; where it first crosses a parabola
of this chart it is turned down.

## Main results

* `FurtherProofs.ContactClass.exists_thinStrip`: a thin strip about an arc is embedded.
* `FurtherProofs.ContactClass.exists_connectedStrip`: the strip between the two charts.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [T2Space X]

/-- A strip that is a local diffeomorphism along its embedded middle is embedded when it is thin,
and what holds near the points of its middle holds on it. -/
theorem exists_thinStrip {F : ℝ × ℝ → X}
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ F (s, 0))
    (hi : InjOn (fun s => F (s, 0)) (Icc 0 1)) {Q : ℝ × ℝ → Prop}
    (hQ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ p in 𝓝 (s, (0 : ℝ)), Q p) :
    ∃ ε > 0, InjOn F (Icc 0 1 ×ˢ Icc (-ε) ε) ∧ ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-ε) ε,
      Q p ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ F p := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) := isCompact_Icc.prod isCompact_singleton
  have hmem : ∀ {p : ℝ × ℝ}, p ∈ Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) → p = (p.1, 0) := fun hp =>
    Prod.ext rfl hp.2
  obtain ⟨t, ht, hti⟩ := Set.InjOn.exists_mem_nhdsSet (f := F) (s := Icc (0 : ℝ) 1 ×ˢ {0})
    (fun p hp q hq h => by
      rw [hmem hp, hmem hq] at h ⊢
      rw [hi hp.1 hq.1 h])
    hK (fun p hp => hmem hp ▸ (hF p.1 hp.1).contMDiffAt.continuousAt)
    fun p hp => hmem hp ▸ (hF p.1 hp.1).exists_injOn
  have hev : ∀ᶠ p in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)), p ∈ t ∧ Q p ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ F p := by
    refine Eventually.and ht (eventually_nhdsSet_iff_forall.2 fun p hp => ?_)
    rw [hmem hp]
    obtain ⟨Φ, hx, hΦ⟩ := hF p.1 hp.1
    filter_upwards [hQ p.1 hp.1, Φ.open_source.mem_nhds hx] with q hq hq' using ⟨hq, Φ, hq', hΦ⟩
  obtain ⟨V, hV, hKV, hVt⟩ := mem_nhdsSet_iff_exists.1 hev
  obtain ⟨ε, hε, hεV⟩ := hK.exists_cthickening_subset_open hV hKV
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (-ε) ε ⊆ V := fun p hp => by
    refine hεV (Metric.mem_cthickening_of_dist_le p (p.1, 0) ε _ ⟨hp.1, rfl⟩ ?_)
    rw [Prod.dist_eq, dist_self, Real.dist_0_eq_abs]
    exact max_le hε.le (abs_le.2 hp.2)
  exact ⟨ε, hε, hti.mono fun p hp => (hVt (hsub hp)).1, fun p hp => (hVt (hsub hp)).2⟩

/-- The right half plane under a low parabola lies in a small square. -/
theorem mem_square_of_le {ρ : ℝ} (hρ : 0 < ρ) {p : ℝ × ℝ} (hp : 0 ≤ p.1)
    (hp' : p.1 + 4 / ρ * p.2 ^ 2 ≤ ρ / 4) :
    p ∈ Icc 0 (ρ / 4) ×ˢ Icc (-(ρ / 4)) (ρ / 4) ∧ p ∈ Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ := by
  have h1 : 4 / ρ * p.2 ^ 2 ≤ ρ / 4 := (le_add_of_nonneg_left hp).trans hp'
  have h2 : p.2 ^ 2 ≤ (ρ / 4) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hρ] at h1
    linarith
  have h3 : 0 ≤ 4 / ρ * p.2 ^ 2 := by positivity
  have h4 := abs_le.1 (abs_le_of_sq_le_sq h2 (div_nonneg hρ.le (by norm_num)))
  exact ⟨⟨⟨hp, (le_add_of_nonneg_right h3).trans hp'⟩, h4⟩, ⟨by linarith, by linarith⟩, by linarith
      [h4.1],
    h4.2.trans_lt (div_lt_self hρ (by norm_num))⟩

/-- **The first crossing.**  A curve that starts outside a square chart, lies in its right half
plane and comes close to its centre crosses a parabola for the first time downwards. -/
theorem exists_firstCrossing {Ψ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (ℝ × ℝ) X ∞} {ρ : ℝ}
    (hρ : 0 < ρ) (hΨ : Ψ.source = Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ) {γ : ℝ → X}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ (Ioo (-ρ) ρ)) (h0 : γ 0 ∉ Ψ.target)
    (hend : γ (ρ / 2) = Ψ (ρ / 8, 0))
    (hpos : ∀ s ∈ Ioo 0 ρ, γ s ∈ Ψ.target → 0 < (Ψ.symm (γ s)).1) :
    ∃ s₁ r : ℝ, 0 < s₁ ∧ s₁ ≤ ρ / 2 ∧ r ≤ ρ / 4 ∧ γ s₁ ∈ Ψ.target ∧
      (Ψ.symm (γ s₁)).1 + 4 / ρ * (Ψ.symm (γ s₁)).2 ^ 2 = r ∧
      deriv (fun s => (Ψ.symm (γ s)).1 + 4 / ρ * (Ψ.symm (γ s)).2 ^ 2) s₁ < 0 ∧
      ∀ s ∈ Ico 0 s₁, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 + 4 / ρ * p.2 ^ 2 ≤ r → γ s ≠ Ψ p := by
  let g : ℝ → ℝ × ℝ := fun s => Ψ.symm (γ s)
  let h : ℝ → ℝ := fun s => (g s).1 + 4 / ρ * (g s).2 ^ 2
  let O : Set ℝ := Ioo (-ρ) ρ ∩ γ ⁻¹' Ψ.target
  have hO : IsOpen O := hγ.continuousOn.isOpen_inter_preimage isOpen_Ioo Ψ.open_target
  have hg : ∀ s ∈ O, ContDiffAt ℝ ∞ g s := fun s hs =>
    contMDiffAt_iff_contDiffAt.1 ((Ψ.contMDiffOn_invFun.contMDiffAt
      (Ψ.open_target.mem_nhds hs.2)).comp s (hγ.contMDiffAt (isOpen_Ioo.mem_nhds hs.1)))
  have hh : ∀ s ∈ O, DifferentiableAt ℝ h s := fun s hs =>
    ((contDiffAt_fst.comp s (hg s hs)).add (contDiffAt_const.mul
      ((contDiffAt_snd.comp s (hg s hs)).pow 2))).differentiableAt (by simp)
  -- a regular height
  obtain ⟨r, ⟨hr8, hr4⟩, hreg⟩ : ∃ r ∈ Ioo (ρ / 8) (ρ / 4), ∀ s ∈ O, h s = r → deriv h s ≠ 0 := by
    have hae := Skein.KRel.ae_forall_deriv_add_mul_ne_zero (x := h) (f := fun _ => (-1 : ℝ))
      (O := O) hh (fun _ _ => differentiableAt_const _) fun _ _ => by norm_num
    by_contra! hno
    refine (show MeasureTheory.volume (Ioo (ρ / 8) (ρ / 4)) ≠ 0 by
      rw [Real.volume_Ioo, Ne, ENNReal.ofReal_eq_zero, not_le]
      linarith) (MeasureTheory.measure_mono_null (fun w hw => ?_) hae)
    obtain ⟨s, hs, hs0, hsd⟩ := hno w hw
    refine fun hall => hall s hs (by linarith) ?_
    rw [deriv_add_const, hsd]
  -- the region under the parabola
  let K : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 + 4 / ρ * p.2 ^ 2 ≤ r}
  have hK : ∀ p ∈ K, p ∈ Icc 0 (ρ / 4) ×ˢ Icc (-(ρ / 4)) (ρ / 4) ∧
      p ∈ Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ := fun p hp => mem_square_of_le hρ hp.1 (hp.2.trans hr4.le)
  have hKs : K ⊆ Ψ.source := fun p hp => hΨ ▸ (hK p hp).2
  have hKc : IsCompact K := by
    have h1 : Continuous fun p : ℝ × ℝ => p.1 + 4 / ρ * p.2 ^ 2 := by fun_prop
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      ((isClosed_le continuous_const continuous_fst).inter (isClosed_le h1 continuous_const))
      fun p hp => (hK p hp).1
  have hI : Icc 0 (ρ / 2) ⊆ Ioo (-ρ) ρ := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let S : Set ℝ := Icc 0 (ρ / 2) ∩ γ ⁻¹' (Ψ '' K)
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    ((hγ.continuousOn.mono hI).preimage_isClosed_of_isClosed isClosed_Icc
      (hKc.image_of_continuousOn (Ψ.contMDiffOn_toFun.continuousOn.mono hKs)).isClosed)
      inter_subset_left
  obtain ⟨s₁, ⟨hs₁, p₁, hp₁, hps₁⟩, hleast⟩ := hS.exists_isLeast ⟨ρ / 2, right_mem_Icc.2 (by
    linarith), (ρ / 8, 0), ⟨by simp; linarith, by simp; exact hr8.le⟩, hend.symm⟩
  have ht₁ : γ s₁ ∈ Ψ.target := hps₁ ▸ Ψ.map_source' (hKs hp₁)
  have hg₁ : g s₁ = p₁ := by
    simp only [g, ← hps₁]
    exact Ψ.left_inv' (hKs hp₁)
  have hs₁0 : 0 < s₁ := hs₁.1.lt_of_ne fun h => h0 (h ▸ ht₁)
  have hO₁ : s₁ ∈ O := ⟨hI hs₁, ht₁⟩
  have hbefore : ∀ᶠ s in 𝓝[<] s₁, r < h s := by
    filter_upwards [inter_mem_nhdsWithin (Iio s₁) (inter_mem (hO.mem_nhds hO₁)
      (lt_mem_nhds hs₁0))] with s hs
    by_contra! hle
    refine not_le.2 hs.1 (hleast ⟨⟨hs.2.2.le, (show s < s₁ from hs.1).le.trans hs₁.2⟩, g s,
      ⟨(hpos s ⟨hs.2.2, hs.2.1.1.2⟩ hs.2.1.2).le, hle⟩, Ψ.right_inv' hs.2.1.2⟩)
  have hle₁ : h s₁ ≤ r := by
    simp only [h, hg₁]
    exact hp₁.2
  have hd := hh s₁ hO₁
  have hr₁ : h s₁ = r := hle₁.antisymm (ge_of_tendsto
    (hd.continuousAt.mono_left nhdsWithin_le_nhds) (hbefore.mono fun s hs => hs.le))
  refine ⟨s₁, r, hs₁0, hs₁.2, hr4.le, ht₁, hr₁, lt_of_le_of_ne ?_ (hreg s₁ hO₁ hr₁),
    fun s hs p hp hp' he => not_le.2 hs.2 (hleast ⟨⟨hs.1, hs.2.le.trans hs₁.2⟩, p, ⟨hp, hp'⟩,
      he.symm⟩)⟩
  have hsl := hasDerivWithinAt_iff_tendsto_slope.1 (hd.hasDerivAt.hasDerivWithinAt (s := Iio s₁))
  rw [sdiff_singleton_eq_self (by simp : s₁ ∉ Iio s₁)] at hsl
  refine le_of_tendsto hsl ?_
  filter_upwards [hbefore, self_mem_nhdsWithin] with s hs hs'
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (by rw [hr₁]; exact sub_nonneg.2 hs.le)
    (sub_nonpos.2 (show s < s₁ from hs').le)

/-- A strip about an arc between two charts: the arc runs through the connected open set from the
axis of the first chart to that of the second one, and the strip is straight at both ends. -/
theorem exists_middleStrip [IsManifold (𝓡 2) ∞ X] {U : Set X} (hU : IsOpen U)
    (hUc : IsPreconnected U) {P R : ℝ × ℝ → X} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hP : ∀ p ∈ Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ P p)
    (hPi : InjOn P (Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ))
    (hPU : ∀ p ∈ Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ, 0 < p.1 → P p ∈ U) (hPU' : P 0 ∉ U)
    (hR : ∀ p ∈ Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ R p)
    (hRi : InjOn R (Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ))
    (hRU : ∀ p ∈ Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ, R p ∈ U ↔ 0 < p.1)
    (hPR : ∀ p ∈ Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ, ∀ q ∈ Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ, P p ≠ R q) :
    ∃ (F : ℝ × ℝ → X) (t c : ℝ), c ≠ 0 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ F (s, 0)) ∧
      InjOn (fun s => F (s, 0)) (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ p in 𝓝 (s, (0 : ℝ)), p.1 ∈ Ioo 0 1 → F p ∈ U) ∧
      (∀ᶠ p in 𝓝 0, F p = P p) ∧ ∀ᶠ s in 𝓝 1, ∀ u, F (s, u) = R ((1 - s) / 3, t + c * u) := by
  classical
  obtain ⟨Ψ, hΨs, hΨt, hΨ⟩ := Manifold.exists_partialDiffeomorph_of_injOn hR hRi
    (isOpen_Ioo.prod isOpen_Ioo)
  have hΨ' : ∀ p, Ψ p = R p := fun p => congrFun hΨ p
  have hsq : ∀ {s : ℝ}, s ∈ Ioo (-ρ) ρ → (s, (0 : ℝ)) ∈ Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ := fun hs =>
    ⟨hs, neg_lt_zero.2 hρ, hρ⟩
  -- a diffeomorphism brings a point of the first axis of the first chart to the second chart
  have hx₀ : P (ρ / 2, 0) ∈ U := hPU _ (hsq
      ⟨neg_lt_iff_pos_add.2 (add_pos (div_pos hρ zero_lt_two) hρ), half_lt_self hρ⟩) (half_pos hρ)
  have hy₀ : R (ρ / 8, 0) ∈ U :=
    (hRU _ (hsq ⟨by linarith, div_lt_self hρ (by norm_num)⟩)).2 (by simp only; linarith)
  obtain ⟨W, hWo, hWc, hxW, hyW, -, hWU⟩ := Skein.exists_connected_nhds_of_mem' hU hUc hx₀ hy₀
  obtain ⟨Φ, hΦx, hΦW, -, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected
    (I := 𝓡 2) (by rw [finrank_euclideanSpace_fin]; norm_num) hWo hWc
    (fun x _ => BoundarylessManifold.isInteriorPoint) (ι := Unit) (x := fun _ => P (ρ / 2, 0))
    (y := fun _ => R (ρ / 8, 0)) (Function.injective_of_subsingleton _)
    (Function.injective_of_subsingleton _) (fun _ => hxW) fun _ => hyW
  have hΦU : ∀ x, Φ x ∈ U ↔ x ∈ U := by
    intro x
    by_cases hxW : x ∈ W
    · refine iff_of_true ?_ (hWU (subset_closure hxW))
      by_contra h
      have h1 : Φ x ∉ W := fun hW => h (hWU (subset_closure hW))
      exact h1 (by rw [Φ.injective (hΦW (Φ x) h1)]; exact hxW)
    · rw [hΦW x hxW]
  have h00 : (0 : ℝ × ℝ) ∈ Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ := by simp [hρ]
  have hP0 : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), Φ (P p) = P p := by
    have h1 : P 0 ∉ closure W := fun h => hPU' (hWU h)
    filter_upwards [(hP 0 h00).contMDiffAt.continuousAt.preimage_mem_nhds
      (isClosed_closure.isOpen_compl.mem_nhds h1)] with p hp
    exact hΦW _ fun h => hp (subset_closure h)
  have hΦP : ∀ p ∈ Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (Φ ∘ P) p := fun p hp =>
    IsLocalDiffeomorphAt.comp (𝓡 2) X (hP p hp) (Φ.isLocalDiffeomorph _)
  -- the first crossing
  obtain ⟨s₁, r, hs₁0, hs₁, hr, ht₁, hr₁, hd₁, hbefore⟩ := exists_firstCrossing hρ hΨs
    (γ := fun s => Φ (P (s, 0)))
    (fun s hs => ((hΦP _ (hsq hs)).contMDiffAt.comp s
      (contMDiffAt_id.prodMk_space contMDiffAt_const)).contMDiffWithinAt)
    (by
      rw [show Φ (P (0, 0)) = P (0, 0) from hP0.self_of_nhds, hΨt]
      rintro ⟨q, hq, he⟩
      exact hPR _ h00 q hq he.symm)
    (by rw [hΨ']; exact hΦx ())
    (fun s hs ht => by
      have h1 : Φ (P (s, 0)) ∈ U :=
        (hΦU _).2 (hPU _ (hsq ⟨neg_lt_iff_pos_add.2 (add_pos hs.1 hρ), hs.2⟩) hs.1)
      have h2 := Ψ.map_target' ht
      refine (hRU _ (hΨs ▸ h2)).1 ?_
      rw [← hΨ']
      exact (Ψ.right_inv' ht).symm ▸ h1)
  have hs₁ρ : (s₁, (0 : ℝ)) ∈ Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ := hsq ⟨by linarith, by linarith⟩
  have hG : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (Ψ.symm ∘ (Φ ∘ P)) (s₁, 0) :=
    IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (hΦP _ hs₁ρ)
      (Ψ.symm.isLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ ht₁)
  have hpos₁ : 0 < (Ψ.symm (Φ (P (s₁, 0)))).1 := by
    refine (hRU _ (hΨs ▸ Ψ.map_target' ht₁)).1 ?_
    rw [← hΨ']
    exact (Ψ.right_inv' ht₁).symm ▸ (hΦU _).2 (hPU _ hs₁ρ hs₁0)
  obtain ⟨H, t, c, hc, hH₀, hH₁, hHl, hHa, hHp⟩ := exists_turnDown (C := 4 / ρ) (by positivity)
    (by linarith) hG hd₁ hpos₁
  -- the middle of the turned strip stays under the parabola
  have hH0 : ∀ s ∈ Icc s₁ 1, 0 ≤ (H (s, 0)).1 ∧ (H (s, 0)).1 + 4 / ρ * (H (s, 0)).2 ^ 2 ≤ r := by
    intro s hs
    refine ⟨?_, ?_⟩
    · rcases hs.2.lt_or_eq with h | rfl
      · exact (hHp s ⟨hs.1, h⟩).le
      · simp [hH₁.self_of_nhds]
    · refine (hHa.antitone hs.1).trans (le_of_eq ?_)
      simp only [hH₀.self_of_nhds]
      exact hr₁
  have hHρ : ∀ s ∈ Icc s₁ 1, H (s, 0) ∈ Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ := fun s hs =>
    (mem_square_of_le hρ (hH0 s hs).1 ((hH0 s hs).2.trans hr)).2
  let F : ℝ × ℝ → X := fun p => if p.1 < s₁ then Φ (P p) else R (H p)
  have hglue : ∀ᶠ p in 𝓝 (s₁, (0 : ℝ)), R (H p) = Φ (P p) := by
    have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₁, (0 : ℝ)), ∀ u, H (p.1, u) = (Ψ.symm ∘ (Φ ∘ P)) (p.1, u) :=
      (continuous_fst.tendsto' (s₁, (0 : ℝ)) s₁ rfl).eventually hH₀
    filter_upwards [h1, (hΦP _ hs₁ρ).contMDiffAt.continuousAt.preimage_mem_nhds
      (Ψ.open_target.mem_nhds ht₁)] with p hp hp'
    rw [hp p.2, ← hΨ']
    exact Ψ.right_inv' hp'
  have hF₀ : ∀ s ≤ s₁, F =ᶠ[𝓝 (s, (0 : ℝ))] Φ ∘ P := by
    intro s hs
    rcases hs.lt_or_eq with h | rfl
    · filter_upwards [continuousAt_fst.eventually
        (gt_mem_nhds (show (s, (0 : ℝ)).1 < s₁ from h))] with p hp using if_pos hp
    · filter_upwards [hglue] with p hp
      by_cases h : p.1 < s
      · exact if_pos h
      · exact (if_neg h).trans hp
  have hF₁ : ∀ s > s₁, F =ᶠ[𝓝 (s, (0 : ℝ))] R ∘ H := by
    intro s hs
    filter_upwards [continuousAt_fst.eventually
      (lt_mem_nhds (show s₁ < (s, (0 : ℝ)).1 from hs))] with p hp using if_neg (not_lt.2 hp.le)
  have hFU : ∀ s ∈ Ico s₁ 1, R (H (s, 0)) ∈ U := fun s hs =>
    (hRU _ (hHρ s ⟨hs.1, hs.2.le⟩)).2 (hHp s hs)
  have hloc : ∀ s ∈ Icc (0 : ℝ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ F (s, 0) := by
    intro s hs
    rcases le_or_gt s s₁ with h | h
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hΦP _ (hsq ⟨by linarith [hs.1], by linarith⟩)) (hF₀ s h).symm
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (𝓡 2) X (hHl s ⟨h.le, hs.2⟩) (hR _ (hHρ s ⟨h.le, hs.2⟩)))
        (hF₁ s h).symm
  refine ⟨F, t, c, hc, hloc, fun s hs s' hs' h => ?_, fun s hs => ?_, ?_, ?_⟩
  · -- before the crossing the arc is off the region in which it ends
    have hlt : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a < s₁ → s₁ ≤ b →
        F (a, 0) ≠ F (b, 0) := by
      intro a ha b hb has hbs he
      simp only [F, if_pos has, if_neg (not_lt.2 hbs)] at he
      refine hbefore a ⟨ha.1, has⟩ (H (b, 0)) (hH0 b ⟨hbs, hb.2⟩).1 (hH0 b ⟨hbs, hb.2⟩).2 ?_
      rw [hΨ', he]
    rcases lt_or_ge s s₁ with h1 | h1 <;> rcases lt_or_ge s' s₁ with h2 | h2
    · simp only [F, if_pos h1, if_pos h2] at h
      exact congrArg Prod.fst (hPi (hsq ⟨by linarith [hs.1], by linarith⟩)
        (hsq ⟨by linarith [hs'.1], by linarith⟩) (Φ.injective h))
    · exact absurd h (hlt s hs s' hs' h1 h2)
    · exact absurd h.symm (hlt s' hs' s hs h2 h1)
    · simp only [F, if_neg (not_lt.2 h1), if_neg (not_lt.2 h2)] at h
      have h3 := hRi (hHρ s ⟨h1, hs.2⟩) (hHρ s' ⟨h2, hs'.2⟩) h
      exact hHa.injective (by simp only [h3])
  · have hso : IsOpen (Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ) := isOpen_Ioo.prod isOpen_Ioo
    rcases lt_or_ge s s₁ with h | h
    · filter_upwards [hF₀ s h.le, hso.mem_nhds (hsq ⟨by linarith [hs.1], by linarith⟩)]
        with p hp hp' h01
      rw [hp]
      exact (hΦU _).2 (hPU p hp' h01.1)
    rcases hs.2.lt_or_eq with h1 | rfl
    · have h2 : F (s, 0) ∈ U := by
        simp only [F, if_neg (not_lt.2 h)]
        exact hFU s ⟨h, h1⟩
      filter_upwards [(hloc s hs).contMDiffAt.continuousAt.preimage_mem_nhds (hU.mem_nhds h2)]
        with p hp _ using hp
    · filter_upwards [hF₁ 1 (by linarith), (hHl 1 ⟨h, le_rfl⟩).contMDiffAt.continuousAt
        |>.preimage_mem_nhds (hso.mem_nhds (hHρ 1 ⟨h, le_rfl⟩)),
        (continuous_fst.tendsto' ((1 : ℝ), (0 : ℝ)) 1 rfl).eventually hH₁] with p hp hp' h2 h01
      rw [hp]
      refine (hRU _ hp').2 ?_
      rw [show H p = H (p.1, p.2) from rfl, h2 p.2]
      exact div_pos (sub_pos.2 h01.2) three_pos
  · filter_upwards [hP0, hF₀ 0 hs₁0.le] with p hp hp' using hp'.trans hp
  · filter_upwards [hH₁, lt_mem_nhds (by linarith : s₁ < 1)] with s hs hs' u
    simp only [F, if_neg (not_lt.2 hs'.le), hs u]

/-- **A strip between two charts.**  A connected open set of a surface contains the right half of a
chart, but not its centre, and is the right half plane in a second chart.  A strip runs through it
from the axis of the first chart to that of the second one, straight at both ends. -/
theorem exists_connectedStrip [IsManifold (𝓡 2) ∞ X] {U : Set X} (hU : IsOpen U)
    (hUc : IsPreconnected U) {P R : ℝ × ℝ → X} {η : ℝ} (hη : 0 < η)
    (hP : ∀ p ∈ Ioo (-η) η ×ˢ Ioo (-η) η, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ P p)
    (hPi : InjOn P (Ioo (-η) η ×ˢ Ioo (-η) η))
    (hPU : ∀ p ∈ Ioo (-η) η ×ˢ Ioo (-η) η, 0 < p.1 → P p ∈ U) (hPU' : P 0 ∉ U)
    (hR : ∀ p ∈ Ioo (-η) η ×ˢ Ioo (-η) η, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ R p)
    (hRi : InjOn R (Ioo (-η) η ×ˢ Ioo (-η) η))
    (hRU : ∀ p ∈ Ioo (-η) η ×ˢ Ioo (-η) η, R p ∈ U ↔ 0 < p.1) (hPR : P 0 ≠ R 0) :
    ∃ (J : ℝ × ℝ → X) (ε δ t c : ℝ), 0 < ε ∧ ε < η ∧ 0 < δ ∧ δ < η ∧ δ ≤ 1 / 4 ∧ c ≠ 0 ∧
      InjOn J (Icc 0 1 ×ˢ Icc (-1) 1) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (p.1 ∈ Ioo 0 1 → J p ∈ U) ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ J p) ∧
      (∀ s ∈ Icc 0 δ, ∀ u ∈ Icc (-1 : ℝ) 1, J (s, u) = P (s, ε * u)) ∧
      ∀ s ∈ Icc (1 - δ) 1, ∀ u, J (s, u) = R ((1 - s) / 3, t + c * u) := by
  classical
  have h00 : (0 : ℝ × ℝ) ∈ Ioo (-η) η ×ˢ Ioo (-η) η := by simp [hη]
  -- a size at which the charts see separate parts of the surface
  obtain ⟨ρ, hρ, hρη, hρ1, hdisj⟩ : ∃ ρ > 0, ρ ≤ η ∧ ρ ≤ 1 ∧
      ∀ p ∈ Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ, ∀ q ∈ Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ, P p ≠ R q := by
    obtain ⟨O, O', hO, hO', h1, h2, hOO⟩ := t2_separation hPR
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
      ((hP 0 h00).contMDiffAt.continuousAt.preimage_mem_nhds (hO.mem_nhds h1))
      ((hR 0 h00).contMDiffAt.continuousAt.preimage_mem_nhds (hO'.mem_nhds h2)))
    refine ⟨min ρ (min η 1), lt_min hρ (lt_min hη one_pos), (min_le_right _ _).trans
      (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _), fun p hp q hq h => ?_⟩
    have hsq : ∀ p ∈ Ioo (-min ρ (min η 1)) (min ρ (min η 1)) ×ˢ
        Ioo (-min ρ (min η 1)) (min ρ (min η 1)), p ∈ Metric.ball (0 : ℝ × ℝ) ρ := fun p hp => by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      exact ⟨(abs_lt.2 hp.1).trans_le (min_le_left _ _), (abs_lt.2 hp.2).trans_le (min_le_left _ _)⟩
    exact disjoint_left.1 hOO (hball (hsq p hp)).1 (h ▸ (hball (hsq q hq)).2)
  have hsq : Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ ⊆ Ioo (-η) η ×ˢ Ioo (-η) η :=
    prod_mono (Ioo_subset_Ioo (neg_le_neg hρη) hρη) (Ioo_subset_Ioo (neg_le_neg hρη) hρη)
  obtain ⟨F, t, c, hc, hFl, hFi, hFU, hF₀, hF₁⟩ := exists_middleStrip hU hUc hρ hρ1
    (fun p hp => hP p (hsq hp)) (hPi.mono hsq) (fun p hp => hPU p (hsq hp)) hPU'
    (fun p hp => hR p (hsq hp)) (hRi.mono hsq) (fun p hp => hRU p (hsq hp)) hdisj
  obtain ⟨e, he, hthin, hthin'⟩ := exists_thinStrip hFl hFi hFU
  obtain ⟨d₀, hd₀, hball⟩ := Metric.eventually_nhds_iff.1 hF₀
  obtain ⟨d₁, hd₁, hball₁⟩ := Metric.eventually_nhds_iff.1 hF₁
  obtain ⟨ε, hε, hεe, hεd, hεη⟩ : ∃ ε > 0, ε ≤ e ∧ ε < d₀ ∧ ε < η :=
    ⟨min e (min d₀ η / 2), lt_min he (half_pos (lt_min hd₀ hη)), min_le_left _ _, by
      linarith [min_le_right e (min d₀ η / 2), min_le_left d₀ η, lt_min hd₀ hη], by
      linarith [min_le_right e (min d₀ η / 2), min_le_right d₀ η, lt_min hd₀ hη]⟩
  obtain ⟨δ, hδ, hδ4, hδ₀, hδ₁, hδη⟩ : ∃ δ > 0, δ ≤ 1 / 4 ∧ δ < d₀ ∧ δ < d₁ ∧ δ < η := by
    have h := lt_min hd₀ (lt_min hd₁ hη)
    refine ⟨min (1 / 4) (min d₀ (min d₁ η) / 2), lt_min (by norm_num) (half_pos h),
      min_le_left _ _, ?_, ?_, ?_⟩
    · linarith [min_le_right (1 / 4) (min d₀ (min d₁ η) / 2), min_le_left d₀ (min d₁ η)]
    · linarith [min_le_right (1 / 4) (min d₀ (min d₁ η) / 2), min_le_right d₀ (min d₁ η),
        min_le_left d₁ η]
    · linarith [min_le_right (1 / 4) (min d₀ (min d₁ η) / 2), min_le_right d₀ (min d₁ η),
        min_le_right d₁ η]
  have hthick : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      (p.1, ε * p.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-e) e :=
    fun p hp => ⟨hp.1, by nlinarith [hp.2.1], by nlinarith [hp.2.2]⟩
  refine ⟨fun p => F (p.1, ε * p.2), ε, δ, t, c * ε, hε, hεη, hδ, hδη, hδ4,
    mul_ne_zero hc hε.ne', fun p hp q hq h => ?_, fun p hp => ⟨?_, ?_⟩, fun s hs u hu => ?_,
    fun s hs u => ?_⟩
  · have h1 := hthin (hthick p hp) (hthick q hq) h
    exact Prod.ext (Prod.ext_iff.1 h1).1 (mul_left_cancel₀ hε.ne' (Prod.ext_iff.1 h1).2)
  · exact (hthin' _ (hthick p hp)).1
  · exact IsLocalDiffeomorphAt.comp (𝓡 2) X (f := fun p : ℝ × ℝ => (p.1, ε * p.2))
      (isLocalDiffeomorphAt_of_partials (A := (1, 0)) (B := (0, ε))
        (Eventually.of_forall fun q => by fun_prop)
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 (ε * p.2)))
        ((hasDerivAt_const p.2 p.1).prodMk (by simpa using (hasDerivAt_id p.2).const_mul ε))
        (by simpa using hε.ne')) (hthin' _ (hthick p hp)).2
  · refine hball ?_
    rw [dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hs.1, abs_mul, abs_of_pos hε]
    exact ⟨hs.2.trans_lt hδ₀, (mul_le_of_le_one_right hε.le (abs_le.2 hu)).trans_lt hεd⟩
  · rw [mul_assoc]
    exact hball₁ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]) (ε * u)

end FurtherProofs.ContactClass

end
