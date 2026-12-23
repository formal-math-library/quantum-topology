/-
Short elements in the thick case.
-/
import Canon.Lemmas.Kleinian.Gluing.Short.BoundedFamily
import Canon.Lemmas.Kleinian.Gluing.Short.BoundedPair
import Canon.Lemmas.Kleinian.Gluing.Short.EqualDomains
import Canon.Lemmas.Kleinian.Gluing.Short.Frontier
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Short elements in the thick case

At a typical point with small loss, in the thick part of an invariant subdomain whose group is a
proper subgroup, some element with positive least displacement moves a point near the typical point
a short way.  Otherwise, along a sequence with loss tending to zero and growing radii, the
subdomains and the domains have a common limit, so that eventually the bounded generators of the
group of the domain belong to that of the subdomain.

## Main results

* `Kleinian.Gluing.ShortLimit.eventually_le`: the two groups are eventually equal.
* `Kleinian.Gluing.exists_short`: the short element.
-/

open Complex Metric Set Filter Topology Kleinian.Deformation Kleinian.Univalent
open scoped UpperHalfPlane MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- If, near the base point and ever farther from it, only elements with infimum of displacement
zero move points little, and those move the base point not too little, then eventually the group
of the domain is contained in that of the subdomain. -/
theorem ShortLimit.eventually_le {C : ℝ → ℝ} {η : ℕ → ℝ} {L : ℝ}
    {Γ G : ℕ → Subgroup SL(2, ℂ)} [∀ n, MulAction (G n) ℍ] {k f φ μ : ℕ → ℂ → ℂ}
    {K F Φ : ℂ → ℂ} {a b : ∀ n, G n} (h : ShortLimit C η L Γ G k f φ μ K F Φ a b)
    {H : ℕ → Subgroup SL(2, ℂ)} [∀ n, MulAction (H n) ℍ]
    (hH : ∀ n, InvariantDisc (H n) (f n)) (hle : ∀ n, H n ≤ Γ n)
    (hmem : ∀ n, ∀ g ∈ Γ n, ∀ z ∈ k n '' ball 0 1, g 1 0 * z + g 1 1 ≠ 0 →
      moebiusMap g z ∈ k n '' ball 0 1 → g ∈ G n)
    {d : ℝ} (hd : 0 < d) {N N' : ℕ}
    (hmarg : ∀ n (τ : ℍ) (g g' : G n), dist τ (g • τ) < 2 * d → dist τ (g' • τ) < 2 * d →
      Commute g g')
    (hmarg' : ∀ n (τ : ℍ) (g g' : H n), dist τ (g • τ) < 2 * d → dist τ (g' • τ) < 2 * d →
      Commute g g')
    (hpack : ∀ n, ∀ s : Finset ℍ, (∀ x ∈ s, ∀ g : G n, g ≠ 1 → d ≤ dist x (g • x)) →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ g : G n, d ≤ dist x (g • y)) → s.card ≤ N)
    (hpack' : ∀ n, ∀ s : Finset ℍ, (∀ x ∈ s, ∀ g : H n, g ≠ 1 → d / 2 ≤ dist x (g • x)) →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ g : H n, d / 2 ≤ dist x (g • y)) → s.card ≤ N')
    (hthick : ∀ n (g : G n), g ≠ 1 → d ≤ dist UpperHalfPlane.I (g • UpperHalfPlane.I))
    (hinf : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ g : G n, g ≠ 1 → ∀ τ : ℍ,
      dist UpperHalfPlane.I τ ≤ R → dist τ (g • τ) ≤ d → ∀ c > 0, ∃ σ : ℍ, dist σ (g • σ) < c) :
    ∀ᶠ n in atTop, H n ≤ G n := by
  set R := (6 * (N' : ℝ) + 3) * (d / 2)
  have hN' : (0 : ℝ) ≤ N' := N'.cast_nonneg
  have hRd : d / 2 ≤ R := by simp only [R]; nlinarith
  filter_upwards [h.eventually_exists_mem hH hle hmem (h.image_domain_subset hd hmarg hpack) R
    (half_pos hd), hinf (R + d / 2)] with n hn hn'
  -- an element of the domain that moves the base point little is one
  have hthick' : ∀ x : H n, x ≠ 1 →
      d / 2 ≤ dist UpperHalfPlane.I (x • UpperHalfPlane.I) := by
    intro x hx
    by_contra! hlt
    obtain ⟨g, s, hgx, hs, -, hgs⟩ :=
      hn x UpperHalfPlane.I (by rw [dist_self]; linarith) (hlt.le.trans hRd)
    have hs0 : s = UpperHalfPlane.I := injective_discCoord _ ((h.disc n).injOn
      (discCoord_mem_ball _ _) (discCoord_mem_ball _ _) (hs.trans (by
        simp [discCoord, (h.frame n).chart_zero, h.chart_zero n])))
    subst hs0
    have := hthick n g fun e => hx (Subtype.ext (by rw [← hgx, e]; rfl))
    linarith
  -- near the base point small displacements belong to elements of infimum zero
  have hinf' : ∀ x : H n, x ≠ 1 → ∀ τ : ℍ, dist UpperHalfPlane.I τ ≤ (3 * N' + 1) * (d / 2) →
      dist τ (x • τ) ≤ d / 2 → ∀ c > 0, ∃ σ : ℍ, dist σ (x • σ) < c := by
    intro x hx τ hτ hxτ c hc
    obtain ⟨g, s, hgx, -, hIs, hgs⟩ := hn x τ
      (hτ.trans (by simp only [R]; nlinarith)) (hxτ.trans hRd)
    obtain ⟨σ, hσ⟩ := hn' g (fun e => hx (Subtype.ext (by rw [← hgx, e]; rfl))) s hIs
      (by linarith) c hc
    obtain ⟨u, hu, e⟩ := h.image_subset n (mem_image_of_mem _
      (discCoord_mem_ball UpperHalfPlane.I σ))
    obtain ⟨t, rfl⟩ := exists_discCoord_eq UpperHalfPlane.I hu
    refine ⟨t, (dist_le_of_image_subset (h.disc n).differentiableOn (h.disc n).injOn
      (hH n).differentiableOn (hH n).injOn (h.image_subset n) e.symm ?_).trans_lt hσ⟩
    rw [(h.disc n).apply_smul, (hH n).apply_smul, hgx, e]
  have := h.discrete n
  have htop := (hH n).closure_eq_top (h.torsionFree n) (hle n) (half_pos hd)
    (fun τ g g' hg hg' => hmarg' n τ g g' (by linarith) (by linarith)) (hpack' n) hthick' hinf'
  intro x hx
  have hsub : Subgroup.closure
      {y : H n | dist UpperHalfPlane.I (y • UpperHalfPlane.I) ≤ R} ≤
      (G n).comap (H n).subtype := (Subgroup.closure_le _).2 fun y hy => by
    obtain ⟨g, -, hgy, -⟩ := hn y UpperHalfPlane.I
      (by rw [dist_self]; linarith) hy
    show (y : SL(2, ℂ)) ∈ G n
    exact hgy ▸ g.2
  exact hsub (htop ▸ Subgroup.mem_top (⟨x, hx⟩ : H n))

/-- **A short element in the thick case.**  There are a radius and a bound on the loss such that
at a typical point, if the group of an invariant subdomain is not all of that of the domain and
its elements of infimum zero move the point at least `δ₀`, one of positive least displacement
moves a point within the radius at most `δ`. -/
theorem exists_short {δ δ₀ : ℝ} (hδ : 0 < δ) (hδ₀ : 0 < δ₀) (C : ℝ → ℝ) (N : ℝ → ℕ) :
    ∃ R : ℝ, ∃ η > 0, ∀ (Γ : Subgroup SL(2, ℂ)), DiscreteTopology Γ →
      (∀ g ∈ Γ, ∀ m : ℕ, 0 < m → g ^ m = 1 → g = 1) →
      ∀ (H G : Subgroup SL(2, ℂ)) [MulAction H ℍ] [MulAction G ℍ] (f k φ μ : ℂ → ℂ),
      H ≤ Γ → G ≤ Γ → InvariantDisc H f → InvariantDisc G k → k 0 = 0 →
      k '' ball 0 1 ⊆ f '' ball 0 1 → TypicalFrame C η Γ f φ μ →
      (∀ g ∈ Γ, ∀ z ∈ k '' ball 0 1, g 1 0 * z + g 1 1 ≠ 0 →
        moebiusMap g z ∈ k '' ball 0 1 → g ∈ G) →
      (∃ b ∈ H, b ∉ G) → (∃ a b : G, ¬Commute a b) →
      (∀ e > 0, ∀ s : Finset ℍ, (∀ x ∈ s, ∀ g : H, g ≠ 1 → e ≤ dist x (g • x)) →
        (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ g : H, e ≤ dist x (g • y)) → s.card ≤ N e) →
      (∀ e > 0, ∀ s : Finset ℍ, (∀ x ∈ s, ∀ g : G, g ≠ 1 → e ≤ dist x (g • x)) →
        (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ g : G, e ≤ dist x (g • y)) → s.card ≤ N e) →
      (∀ g : G, g ≠ 1 → (∀ c > 0, ∃ w : ℍ, dist w (g • w) < c) →
        δ₀ ≤ dist UpperHalfPlane.I (g • UpperHalfPlane.I)) →
      ∃ g : G, (∃ c > 0, ∀ w : ℍ, c ≤ dist w (g • w)) ∧
        ∃ w : ℍ, dist UpperHalfPlane.I w ≤ R ∧ dist w (g • w) ≤ δ := by
  obtain ⟨δm, hδm, hM⟩ := InvariantDisc.exists_commute_of_dist_lt
  set d := min (δ / 3) (min (δ₀ / 3) (δm / 3)) with hd_def
  have hd : 0 < d := by positivity
  have hdδ : d ≤ δ / 3 := min_le_left _ _
  have hdδ₀ : d ≤ δ₀ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hdm : d ≤ δm / 3 := (min_le_right _ _).trans (min_le_right _ _)
  by_contra! hcon
  set R : ℕ → ℝ := fun n => n + (3 * (N d : ℝ) + 1) * d
  set E : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hE_def
  have hE0 : ∀ n, 0 < E n := fun n => by positivity
  choose Γ hdisc htf H G aH aG f k φ μ hHΓ hGΓ hH hG hk0 hsub hfr hmem hproper hnc hpackH hpackG
    hpar hshort using fun n => hcon (R n) (E n) (hE0 n)
  let := fun n => aH n
  let := fun n => aG n
  have hinf : ∀ n (g : G n), g ≠ 1 → ∀ τ : ℍ, dist UpperHalfPlane.I τ ≤ R n →
      dist τ (g • τ) ≤ δ → ∀ c > 0, ∃ σ : ℍ, dist σ (g • σ) < c := by
    intro n g _ τ hτ hgτ c hc
    by_contra! hall
    exact (hshort n g ⟨c, hc, hall⟩ τ hτ).not_ge hgτ
  have hR0 : ∀ n, dist UpperHalfPlane.I UpperHalfPlane.I ≤ R n := fun n => by
    rw [dist_self]; simp only [R]; positivity
  have hthick : ∀ n (g : G n), g ≠ 1 →
      d ≤ dist UpperHalfPlane.I (g • UpperHalfPlane.I) := fun n g hg => by
    by_contra! hlt
    have := hpar n g hg (hinf n g hg _ (hR0 n) (by linarith))
    linarith
  have hmargG : ∀ n (τ : ℍ) (g g' : G n), dist τ (g • τ) < 2 * d → dist τ (g' • τ) < 2 * d →
      Commute g g' := fun n τ g g' h h' =>
    let := hdisc n
    hM (Γ n) (G n) (htf n) (hGΓ n) (k n) (hG n) τ g g' (by linarith) (by linarith)
  have hmargH : ∀ n (τ : ℍ) (g g' : H n), dist τ (g • τ) < 2 * d → dist τ (g' • τ) < 2 * d →
      Commute g g' := fun n τ g g' h h' =>
    let := hdisc n
    hM (Γ n) (H n) (htf n) (hHΓ n) (f n) (hH n) τ g g' (by linarith) (by linarith)
  set L := (6 * (N d : ℝ) + 3) * d
  have hpair : ∀ n, ∃ a b : G n, dist UpperHalfPlane.I (a • UpperHalfPlane.I) ≤ L ∧
      dist UpperHalfPlane.I (b • UpperHalfPlane.I) ≤ L ∧ ¬Commute a b := fun n =>
    let := hdisc n
    (hG n).exists_bounded_pair (htf n) (hGΓ n) hd (hmargG n) (hpackG n d hd) (hthick n)
      (fun g hg τ hτ hgτ => hinf n g hg τ
        (hτ.trans (le_add_of_nonneg_left n.cast_nonneg)) (by linarith)) (hnc n)
  choose a b hab using hpair
  have hE : Tendsto E atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨s, hs, hscale⟩ := exists_scale_le hdisc htf hGΓ hG hk0 hsub hfr (fun n => (hE0 n).le) hE
    (.of_forall hab)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hscale
  -- converging charts and differentials
  obtain ⟨K, ns₁, hns₁, -, hKi, hklim⟩ := exists_subseq_tendstoLocallyUniformlyOn
    (f := fun n => k (n + n₀)) (M := 0) (a := s) (b := 320)
    (fun n => (hG _).differentiableOn) (fun n => (hG _).injOn) (fun n => by simp [hk0])
    hs (fun n => hn₀ _ (Nat.le_add_left _ _)) fun n => by
      have := norm_deriv_le_of_image_subset (hfr _).differentiableOn_chart (hfr _).injOn_chart
        (hG (n + n₀)).differentiableOn (hG _).injOn ((hk0 _).trans (hfr _).chart_zero.symm) (hsub _)
      simpa [(hfr _).deriv_chart_zero] using this
  obtain ⟨F, ns₂, hns₂, hFd, hFi, hflim⟩ := exists_subseq_tendstoLocallyUniformlyOn
    (f := fun n => f (ns₁ n + n₀)) (M := 0) (a := 1) (b := 1)
    (fun n => (hfr _).differentiableOn_chart) (fun n => (hfr _).injOn_chart)
    (fun n => by simp [(hfr _).chart_zero]) one_pos (fun n => by simp [(hfr _).deriv_chart_zero])
    (fun n => by simp [(hfr _).deriv_chart_zero])
  obtain ⟨Φ, ns₃, hns₃, hΦd, hφlim⟩ := exists_subseq_tendsto_of_bounded
    (fun n u => φ (ns₁ (ns₂ n) + n₀) (f (ns₁ (ns₂ n) + n₀) u)) C
    (fun n => (hfr _).differentiableOn.comp (hfr _).differentiableOn_chart (mapsTo_image _ _))
    (fun r hr n u hu => (hfr _).norm_le r hr u hu)
  set σ : ℕ → ℕ := fun n => ns₁ (ns₂ (ns₃ n)) + n₀
  have hσ : Tendsto σ atTop atTop :=
    (tendsto_add_atTop_nat n₀).comp ((hns₁.comp (hns₂.comp hns₃)).tendsto_atTop)
  have hre : ∀ {h : ℕ → ℂ → ℂ} {h₀ : ℂ → ℂ} {m : ℕ → ℕ}, Tendsto m atTop atTop →
      TendstoLocallyUniformlyOn h h₀ atTop (ball 0 1) →
      TendstoLocallyUniformlyOn (fun n => h (m n)) h₀ atTop (ball 0 1) :=
    fun hm hh U hU x hx => let ⟨t, ht, he⟩ := hh U hU x hx; ⟨t, ht, hm.eventually he⟩
  have hFlim := hre hns₃.tendsto_atTop hflim
  have hlimit : ShortLimit C (fun n => E (σ n)) L (fun n => Γ (σ n)) (fun n => G (σ n))
      (fun n => k (σ n)) (fun n => f (σ n)) (fun n => φ (σ n)) (fun n => μ (σ n)) K F
      (Φ ∘ Function.invFunOn F (ball 0 1)) (fun n => a (σ n)) (fun n => b (σ n)) := by
    refine ⟨fun n => hdisc _, fun n => htf _, fun n => hGΓ _, fun n => hG _, fun n => hk0 _,
      fun n => hsub _, fun n => hfr _, fun n => (hE0 _).le, hE.comp hσ,
      hre (m := ns₂ ∘ ns₃) (hns₂.comp hns₃).tendsto_atTop hklim, hKi, hFlim, hFi,
      hΦd.comp (Kleinian.Uniformisation.differentiableOn_invFunOn isOpen_ball hFd hFi)
        (fun z hz => Function.invFunOn_mem hz), ?_, fun n => hab _⟩
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨τ, rfl⟩ := exists_discCoord_eq UpperHalfPlane.I hu
    rw [Function.comp_apply, hFi.leftInvOn_invFunOn hu]
    refine tendsto_iff_seq_tendsto.2 fun p hp => ?_
    obtain ⟨hm, hw⟩ := tendsto_prod_iff'.1 hp
    obtain ⟨t, ht, htlim⟩ := exists_tendsto_preimage
      (fun j => (hfr (σ (p j).1)).differentiableOn_chart) (fun j => (hfr (σ (p j).1)).injOn_chart)
      (hre (m := fun j => (p j).1) hm hFlim) hFi hw
    refine (tendsto_chart_discCoord (fun j => (hfr (σ (p j).1)).differentiableOn.comp
      (hfr _).differentiableOn_chart (mapsTo_image _ _)) (hre (m := fun j => (p j).1) hm hφlim) htlim).congr' ?_
    filter_upwards [ht] with j hj
    exact congrArg (φ (σ (p j).1)) hj
  -- the groups are then equal
  obtain ⟨n, hn⟩ := (hlimit.eventually_le (fun n => hH (σ n)) (fun n => hHΓ _) (fun n => hmem _) hd
    (N := N d) (N' := N (d / 2)) (fun n => hmargG _) (fun n => hmargH _) (fun n => hpackG _ d hd)
    (fun n => hpackH _ _ (half_pos hd)) (fun n => hthick _) fun r => by
      filter_upwards [(tendsto_natCast_atTop_atTop.comp hσ).eventually (eventually_ge_atTop r)]
        with n hn g hg τ hτ hgτ
      exact hinf _ g hg τ (hτ.trans (hn.trans (le_add_of_nonneg_right (by positivity))))
        (by linarith)).exists
  obtain ⟨x, hxH, hxG⟩ := hproper (σ n)
  exact hxG (hn hxH)

end Kleinian.Gluing
