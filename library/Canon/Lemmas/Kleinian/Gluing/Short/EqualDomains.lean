/-
Invariant subdomains that fill the limit domain.
-/
import Canon.Lemmas.Kleinian.Gluing.Short.Limit

/-!
# Subdomains filling the limit domain

Preimages in a larger domain are no farther apart than in a smaller one.  If the limit of the
subdomains is all of the limit domain, then eventually an element of the group of the domain that
moves a point near the base point boundedly keeps the subdomain, so belongs to its group, and moves
the preimage of the point in the subdomain hardly more.

## Main results

* `Kleinian.Gluing.dist_le_of_image_subset`: the Schwarz–Pick lemma for two charts.
* `Kleinian.Gluing.ShortLimit.eventually_exists_mem`: short elements of the domain.
-/

open Complex Metric Set Filter Topology Kleinian.Deformation Kleinian.Univalent
open scoped UpperHalfPlane MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- The disc coordinate is injective. -/
theorem injective_discCoord (τ : ℍ) : Function.Injective (discCoord τ) := fun a b h =>
  UpperHalfPlane.ext (by rw [← discChart_discCoord τ a, h, discChart_discCoord τ b])

/-- **The Schwarz–Pick lemma.**  Two values of the chart of a subdomain have preimages in the
chart of the domain that are no farther apart. -/
theorem dist_le_of_image_subset {k f : ℂ → ℂ} (hk : DifferentiableOn ℂ k (ball 0 1))
    (hki : InjOn k (ball 0 1)) (hf : DifferentiableOn ℂ f (ball 0 1)) (hfi : InjOn f (ball 0 1))
    (hsub : k '' ball 0 1 ⊆ f '' ball 0 1) {s t s' t' : ℍ}
    (h : k (discCoord UpperHalfPlane.I s) = f (discCoord UpperHalfPlane.I t))
    (h' : k (discCoord UpperHalfPlane.I s') = f (discCoord UpperHalfPlane.I t')) :
    dist t t' ≤ dist s s' := by
  obtain ⟨hkd, -, hkim⟩ := pointChart_spec hk hki s
  obtain ⟨hfd, hfinj, hfim⟩ := pointChart_spec hf hfi t
  obtain ⟨v, hv, e⟩ := exists_eq_of_image_subset hfd hfinj hkd
    (by rw [pointChart_zero, pointChart_zero, h]) (by rwa [hkim, hfim])
    (mem_ball_zero_iff.1 (discCoord_mem_ball s s'))
  rw [pointChart_discCoord, h', ← pointChart_discCoord f t t'] at e
  have hv1 : v ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.2 (hv.trans_lt (mem_ball_zero_iff.1 (discCoord_mem_ball s s')))
  rw [hfinj hv1 (discCoord_mem_ball t t') e, norm_discCoord, norm_discCoord,
    ← Real.artanh_le_artanh_iff ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
      ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩, Real.artanh_tanh, Real.artanh_tanh] at hv
  rw [dist_comm t, dist_comm s]
  linarith

namespace ShortLimit

variable {C : ℝ → ℝ} {η : ℕ → ℝ} {L : ℝ} {Γ G : ℕ → Subgroup SL(2, ℂ)}
  [∀ n, MulAction (G n) ℍ] {k f φ μ : ℕ → ℂ → ℂ} {K F Φ : ℂ → ℂ} {a b : ∀ n, G n}

/-- If the limit subdomain is the whole limit domain, eventually the elements of the group of the
domain that move a point near the base point boundedly belong to the group of the subdomain, and
there move the preimage of that point hardly more. -/
theorem eventually_exists_mem (h : ShortLimit C η L Γ G k f φ μ K F Φ a b)
    {H : ℕ → Subgroup SL(2, ℂ)} [∀ n, MulAction (H n) ℍ]
    (hH : ∀ n, InvariantDisc (H n) (f n)) (hle : ∀ n, H n ≤ Γ n)
    (hmem : ∀ n, ∀ g ∈ Γ n, ∀ z ∈ k n '' ball 0 1, g 1 0 * z + g 1 1 ≠ 0 →
      moebiusMap g z ∈ k n '' ball 0 1 → g ∈ G n)
    (hEq : F '' ball 0 1 ⊆ K '' ball 0 1) (R : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in atTop, ∀ (x : H n) (t : ℍ), dist UpperHalfPlane.I t ≤ R → dist t (x • t) ≤ R →
      ∃ (g : G n) (s : ℍ), (g : SL(2, ℂ)) = x ∧
        k n (discCoord UpperHalfPlane.I s) = f n (discCoord UpperHalfPlane.I t) ∧
        dist UpperHalfPlane.I s ≤ R + e ∧ dist s (g • s) ≤ dist t (x • t) + e := by
  classical
  by_contra hcon
  set P : ∀ n, H n → ℍ → Prop := fun n x t =>
    dist UpperHalfPlane.I t ≤ R ∧ dist t (x • t) ≤ R ∧ ∀ (g : G n) (s : ℍ),
      (g : SL(2, ℂ)) = x → k n (discCoord UpperHalfPlane.I s) = f n (discCoord UpperHalfPlane.I t) →
        dist UpperHalfPlane.I s ≤ R + e → ¬dist s (g • s) ≤ dist t (x • t) + e
  have hfreq : ∃ᶠ n in atTop, ∃ x t, P n x t := by
    refine (not_eventually.1 hcon).mono fun n hn => ?_
    simp only [not_forall, not_exists, not_and] at hn
    obtain ⟨x, t, h1, h2, h3⟩ := hn
    exact ⟨x, t, h1, h2, h3⟩
  choose x t hxt using fun n =>
    (show ∃ x t, (∃ x t, P n x t) → P n x t from
      if hn : ∃ x t, P n x t then ⟨_, _, fun _ => hn.choose_spec.choose_spec⟩
      else ⟨1, UpperHalfPlane.I, fun hn' => absurd hn' hn⟩)
  have hne : NeBot (atTop ⊓ 𝓟 {n | ∃ x t, P n x t}) :=
    frequently_mem_iff_neBot.1 hfreq
  set l := Ultrafilter.of (atTop ⊓ 𝓟 {n | ∃ x t, P n x t})
  have hl : (l : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hmemP : ∀ᶠ n in (l : Filter ℕ), ∃ x t, P n x t :=
    le_principal_iff.1 ((Ultrafilter.of_le _).trans inf_le_right)
  have hbad : ∀ᶠ n in (l : Filter ℕ), P n (x n) (t n) := hmemP.mono fun n hn => hxt n hn
  -- the limit of the points and of their images
  obtain ⟨t₀, ht₀, htlim⟩ := exists_tendsto_of_dist_le l (σ := t) (τ := UpperHalfPlane.I)
    (hbad.mono fun n hn => (dist_comm _ _).trans_le hn.1)
  obtain ⟨t₁, -, ht₁lim⟩ := exists_tendsto_of_dist_le l (σ := fun n => x n • t n)
    (τ := UpperHalfPlane.I) (R := R + R) (hbad.mono fun n hn => by
      rw [dist_comm]; exact (dist_triangle _ (t n) _).trans (add_le_add hn.1 hn.2.1))
  obtain ⟨u₀, hu₀, e₀⟩ :=
    hEq (mem_image_of_mem F (discCoord_mem_ball UpperHalfPlane.I t₀))
  obtain ⟨u₁, hu₁, e₁⟩ :=
    hEq (mem_image_of_mem F (discCoord_mem_ball UpperHalfPlane.I t₁))
  obtain ⟨s₀, rfl⟩ := exists_discCoord_eq UpperHalfPlane.I hu₀
  obtain ⟨s₁, rfl⟩ := exists_discCoord_eq UpperHalfPlane.I hu₁
  have hk := tendstoLocallyUniformlyOn_mono_filter h.tendsto_chart hl
  have hf := tendstoLocallyUniformlyOn_mono_filter h.tendsto_domain hl
  have hfd := fun n => (h.frame n).differentiableOn_chart
  obtain ⟨σ, hσ, hσlim⟩ := exists_tendsto_preimage (fun n => (h.disc n).differentiableOn)
    (fun n => (h.disc n).injOn) hk h.injOn_chart
    (e₀ ▸ tendsto_chart_discCoord hfd hf htlim)
  obtain ⟨σ', hσ', hσ'lim⟩ := exists_tendsto_preimage (fun n => (h.disc n).differentiableOn)
    (fun n => (h.disc n).injOn) hk h.injOn_chart
    (e₁ ▸ tendsto_chart_discCoord hfd hf ht₁lim)
  -- distances in the limit
  have hpick := fun {s t s' t' : ℍ} => dist_le_of_image_subset h.differentiableOn_domain
    h.injOn_domain h.differentiableOn_chart h.injOn_chart hEq (s := s) (t := t) (s' := s')
    (t' := t')
  have hI : F (discCoord UpperHalfPlane.I UpperHalfPlane.I) =
      K (discCoord UpperHalfPlane.I UpperHalfPlane.I) := by
    simp [discCoord, h.chart_zero_eq]
  have hd₀ : dist UpperHalfPlane.I s₀ ≤ dist UpperHalfPlane.I t₀ := hpick hI e₀.symm
  have hd₁ : dist s₀ s₁ ≤ dist t₀ t₁ := hpick e₀.symm e₁.symm
  have h0 : ∀ᶠ n in (l : Filter ℕ), dist UpperHalfPlane.I (σ n) ≤ R + e :=
    ((tendsto_const_nhds.dist hσlim).eventually (ge_mem_nhds (by
      linarith [mem_closedBall'.1 ht₀])))
  have h1 : ∀ᶠ n in (l : Filter ℕ), dist (σ n) (σ' n) - dist (t n) (x n • t n) < e :=
    ((hσlim.dist hσ'lim).sub (htlim.dist ht₁lim)).eventually (gt_mem_nhds (by linarith))
  obtain ⟨n, hn, hz, hz', hn0, hn1⟩ :=
    (hbad.and (hσ.and (hσ'.and (h0.and h1)))).exists
  -- the element keeps the subdomain
  have hmap : moebiusMap (x n : SL(2, ℂ)) (k n (discCoord UpperHalfPlane.I (σ n))) =
      k n (discCoord UpperHalfPlane.I (σ' n)) := by rw [hz, hz', (hH n).apply_smul]
  have hxG : (x n : SL(2, ℂ)) ∈ G n := hmem n _ (hle n (x n).2) _
    (mem_image_of_mem _ (discCoord_mem_ball _ (σ n)))
    (hz ▸ (hH n).den_ne_zero (x n) _ (discCoord_mem_ball _ _))
    (hmap ▸ mem_image_of_mem _ (discCoord_mem_ball _ _))
  have hg : (⟨_, hxG⟩ : G n) • σ n = σ' n := injective_discCoord _
    ((h.disc n).injOn (discCoord_mem_ball _ _) (discCoord_mem_ball _ _)
      (((h.disc n).apply_smul _ _).trans hmap))
  exact hn.2.2 ⟨_, hxG⟩ (σ n) rfl hz hn0 (by rw [hg]; linarith)

end ShortLimit

end Kleinian.Gluing
