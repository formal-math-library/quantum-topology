/-
The periodic classes of two graphs that cross twice in the band of the meridian.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductEnds

/-!
# Periodic classes at the meridian

Two graphs that cross twice in the band of the meridian are two waves in changed band coordinates,
with the same circles at another speed.  So the periodic classes of waves give, for every number,
a class of index zero with that jump across the first graph which vanishes outside the band, and
above or below both graphs.  In the two lenses it takes the number with opposite signs.

## Main results

* `KnotFloer.SurgeryFormula.hasJump_of_rescaled`: a jump read at another speed.
* `KnotFloer.SurgeryFormula.hasMeridianClasses_of_graphs`: the classes.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (IsBand IsBandFamily IsTwoCrossing bandCurve bandDeriv wave)
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **A jump read at another speed**: the sides of two curves through a point with velocities in
the same direction agree. -/
theorem hasJump_of_rescaled {c c' : Circle → S} {θ u r : ℝ} (hr : 0 < r)
    (hp : c' (Circle.exp u) = c (Circle.exp θ))
    (hv : velocity c' (Circle.exp u) = r • velocity c (Circle.exp θ)) {f : S → ℤ} {n : ℤ}
    (h : HasJump f c' u n) : HasJump f c θ n := by
  have hside : ∀ ε : ℝ, FloerAnalysis.sidePoint c' u ε =
      FloerAnalysis.sidePoint c θ (r * ε) := fun ε => by
    rw [FloerAnalysis.sidePoint, FloerAnalysis.sidePoint, hv, hp, Complex.real_smul,
      Complex.ofReal_mul]
    ring_nf
  have ht : Tendsto (fun ε : ℝ => ε / r) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨((continuous_id.div_const r).tendsto' 0 0 (zero_div r)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun ε hε => div_pos hε hr⟩
  filter_upwards [ht.eventually h] with ε hε
  rwa [hside, hside, mul_div_cancel₀ _ hr.ne', mul_neg, mul_div_cancel₀ _ hr.ne'] at hε

/-- Families with the same points at other positive speeds are transverse together. -/
theorem crosses_of_rescaled {d : ℕ} {a b a' b' : Fin d → Circle → S} (h : Crosses a b)
    (ha : ∀ k u, ∃ θ, ∃ r : ℝ, 0 < r ∧ a' k u = a k θ ∧ velocity (a' k) u = r • velocity (a k) θ)
    (hb : ∀ k u, ∃ θ, ∃ r : ℝ, 0 < r ∧ b' k u = b k θ ∧ velocity (b' k) u = r • velocity (b k) θ) :
    Crosses a' b' := by
  intro i j u w he
  obtain ⟨θ, r, hr, hp, hv⟩ := ha i u
  obtain ⟨ψ, s, hs, hq, hw⟩ := hb j w
  rw [hv, hw]
  have := h i j θ ψ (by rw [← hp, ← hq, he])
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, ne_eq]
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, Complex.im_ofReal_mul]
  exact mul_ne_zero (mul_pos hr hs).ne' this

variable [RiemannSurface S] {t : ℕ} {F : WindingFrame S (t + 1)}

/-- **The velocity of a graph at another speed.** -/
theorem velocity_graph_comp (j : Fin (t + 1)) {f Φ : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hper : Periodic f (2 * π)) (hsmall : ∀ s, |f s| < 1) (hΦ : ContDiff ℝ ∞ Φ) {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun u : ℝ => c (Circle.exp u))
    (he : ∀ u, c (Circle.exp u) = F.band j (Φ u, f (Φ u))) (u : ℝ) :
    velocity c (Circle.exp u) =
      deriv Φ u • velocity (graphCircle (F.band j) f) (Circle.exp (Φ u)) := by
  have hd := ((hΦ.differentiable (by simp)) u).hasDerivAt
  rw [F.velocity_graph j hf hper hsmall, ← map_smul, (F.isBand j).velocity_eq hc
    (hd.prodMk (((hf.differentiable (by simp)) (Φ u)).hasDerivAt.comp u hd))
    (Eventually.of_forall he)]
  simp [Prod.smul_mk, mul_comm]

variable [Nonempty S] [PreconnectedSpace S] {B C : Fin (t + 1) → Circle → S} {f g : ℝ → ℝ}
  {a b s₁ s₂ : ℝ}

set_option maxHeartbeats 1000000 in
/-- **The periodic classes at the meridian** of two graphs that cross twice there.  They vanish at
a point that is not between the graphs, and if they are non-positive in both lenses they vanish. -/
theorem hasMeridianClasses_of_graphs (hB : IsCurveFamily B) (hC : IsCurveFamily C)
    (hBC : Crosses B C) (hBμ : B F.μ = graphCircle (F.band F.μ) f)
    (hCμ : C F.μ = graphCircle (F.band F.μ) g)
    (hoff : ∀ k, k ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| < 1 →
      F.band F.μ p ∉ range (B k) ∪ range (C k))
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfp : Periodic f (2 * π))
    (hgp : Periodic g (2 * π)) (hfb : ∀ s, |f s| < 1 / 2) (hgb : ∀ s, |g s| < 1 / 2)
    (hX : IsTwoCrossing (fun θ => g θ - f θ) a b) (h₁ : f s₁ < g s₁) (h₂ : g s₂ < f s₂)
    {p₀ : S} (hp₀off : p₀ ∉ circleSet B ∪ circleSet C)
    (hp₀ : ∀ s r, |r| < 1 / 2 → F.band F.μ (s, r) = p₀ → r ∉ uIcc (f s) (g s)) (y : Gen B C) :
    HasMeridianClasses F B C p₀
      {F.band F.μ (s₁, (f s₁ + g s₁) / 2), F.band F.μ (s₂, (f s₂ + g s₂) / 2)} y := by
  classical
  intro n
  -- the coordinates in which the two graphs are waves
  have hf2 : ∀ s, |2 * f s| < 1 := fun s => by rw [abs_mul, abs_two]; linarith [hfb s]
  have hg2 : ∀ s, |2 * g s| < 1 := fun s => by rw [abs_mul, abs_two]; linarith [hgb s]
  have hd2 : ∀ θ, deriv (fun s => 2 * g s - 2 * f s) θ = 2 * deriv (fun s => g s - f s) θ :=
    fun θ => by
      rw [← deriv_const_mul _ ((hX.contDiff.differentiable (by simp)) θ)]
      simp [mul_sub]
  have hX2 : IsTwoCrossing (fun θ => 2 * g θ - 2 * f θ) a b :=
    { contDiff := (contDiff_const.mul hg).sub (contDiff_const.mul hf)
      periodic := fun θ => by simp [hfp θ, hgp θ]
      lt := hX.lt
      lt_add := hX.lt_add
      eq_zero_left := by simpa [sub_eq_zero] using hX.eq_zero_left
      eq_zero_right := by simpa [sub_eq_zero] using hX.eq_zero_right
      deriv_left := by rw [hd2]; exact mul_ne_zero two_ne_zero hX.deriv_left
      deriv_right := by rw [hd2]; exact mul_ne_zero two_ne_zero hX.deriv_right
      pos := fun θ hθ => by linarith [hX.pos θ hθ]
      neg := fun θ hθ => by linarith [hX.neg θ hθ] }
  obtain ⟨Φ, A, hΦ, -, hsurj, hΦd, hshift, -, -, hA, -, hAb, hAp, hAi, -, hAd, hA0, hAs⟩ :=
    Isotopy.exists_sineCoordinates (c := 1 / 4) (contDiff_const.mul hf) (contDiff_const.mul hg)
      (fun s => by simp [hfp s]) (fun s => by simp [hgp s]) hf2 hg2 hX2 (by norm_num)
  set L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (1 / 2) (by norm_num))) with hL
  have hLa : ∀ p : ℝ × ℝ, L p = (p.1, p.2 / 2) := fun p => by
    rw [hL]
    exact Prod.ext (by simp) (by simp [div_eq_mul_inv])
  have hhalf : ∀ p, |(L (A p)).2| < 1 / 2 := fun p => by
    rw [hLa, abs_div, abs_two]
    exact div_lt_div_of_pos_right (hAb p) two_pos
  set G : ℝ × ℝ → S := F.band F.μ ∘ (fun p => L (A p)) with hG
  have hGband : IsBand G := (F.isBand F.μ).comp (L.contDiff.comp hA)
    (fun p => (hhalf p).trans (by norm_num))
    (fun u s => by simp only [hAp u s, hLa]; exact Prod.ext (by simp) (by simp))
    (L.injective.comp hAi) fun p => by
      rw [show (fun q => L (A q)) = L ∘ A from rfl,
        (L.hasFDerivAt.comp p ((hA.differentiable (by simp)) p).hasFDerivAt).fderiv]
      exact L.bijective.comp (hAd p)
  set Gs : Unit → ℝ × ℝ → S := fun _ => G
  have hGs : IsBandFamily (∅ : Set S) Gs :=
    ⟨fun _ => hGband, fun _ _ _ _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ => notMem_empty _⟩
  have hw0 : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  have hw1 : |((1 / 4 : ℝ), (0 : ℝ)).1| + |((1 / 4 : ℝ), (0 : ℝ)).2| < 1 := by norm_num
  set b' := update B F.μ (bandCurve Gs 0 ())
  set c' := update C F.μ (bandCurve Gs (1 / 4, 0) ())
  have hb0 : ∀ u, b' F.μ (Circle.exp u) = F.band F.μ (Φ u, f (Φ u)) := fun u => by
    simp only [b', update_self]
    rw [hGs.bandCurve_exp hw0]
    simp [Gs, hG, wave, hA0, hLa]
  have hc0 : ∀ u, c' F.μ (Circle.exp u) = F.band F.μ (Φ u, g (Φ u)) := fun u => by
    have e : wave (1 / 4, 0) u = 1 / 4 * Real.sin u := by simp [wave]
    simp only [c', update_self]
    rw [hGs.bandCurve_exp hw1, e]
    simp only [Gs, hG, comp_apply, hAs, hLa]
    ring_nf
  have hexp : ∀ (h : ℝ → ℝ), Periodic h (2 * π) → ∀ s,
      graphCircle (F.band F.μ) h (Circle.exp s) = F.band F.μ (s, h s) := fun h hp s =>
    Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hp) s
  -- the same circles
  have hrange : ∀ {h : ℝ → ℝ}, Periodic h (2 * π) → ∀ {D : Circle → S},
      (∀ u, D (Circle.exp u) = F.band F.μ (Φ u, h (Φ u))) →
      range D = range (graphCircle (F.band F.μ) h) := fun {h} hp {D} hD => by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨u, rfl⟩ := Circle.exp_surjective u
      exact ⟨Circle.exp (Φ u), by rw [hexp h hp, hD]⟩
    · rintro ⟨s, rfl⟩
      obtain ⟨s, rfl⟩ := Circle.exp_surjective s
      obtain ⟨u, rfl⟩ := hsurj s
      exact ⟨Circle.exp u, by rw [hexp h hp, hD]⟩
  have hrb : range ∘ b' = range ∘ B := funext fun k => by
    rcases eq_or_ne k F.μ with rfl | hk
    · exact (hrange hfp hb0).trans (congrArg range hBμ).symm
    · simp [b', hk]
  have hrc : range ∘ c' = range ∘ C := funext fun k => by
    rcases eq_or_ne k F.μ with rfl | hk
    · exact (hrange hgp hc0).trans (congrArg range hCμ).symm
    · simp [c', hk]
  have hfam : ∀ {D D' : Fin (t + 1) → Circle → S}, IsCurveFamily D → range ∘ D' = range ∘ D →
      (∀ k, k ≠ F.μ → D' k = D k) → Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (D' F.μ) →
      IsCurveFamily D' := fun {D D'} hD hr hne hμ => by
    have h1 := Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => D' F.μ)
      (fun _ => hμ) fun i j hij => absurd (Subsingleton.elim i j) hij
    refine ⟨fun k => ?_, by rw [hr]; exact hD.disjoint, fun k => ?_, fun k => ?_⟩ <;>
      rcases eq_or_ne k F.μ with rfl | hk
    exacts [h1.injective 0, hne k hk ▸ hD.injective k, h1.contMDiff 0, hne k hk ▸ hD.contMDiff k,
      h1.velocity_ne_zero 0, hne k hk ▸ hD.velocity_ne_zero k]
  have hwave := fun {v : ℝ × ℝ} (hv : |v.1| + |v.2| < 1) =>
    (hGs.isCircleSystem_waveGraph hv).isSmoothEmbedding_circleDescent ()
  have hb' : IsCurveFamily b' := hfam hB hrb (fun k hk => by simp [b', hk])
    (by simp only [b', update_self]; exact hwave hw0)
  have hc' : IsCurveFamily c' := hfam hC hrc (fun k hk => by simp [c', hk])
    (by simp only [c', update_self]; exact hwave hw1)
  have hfb1 : ∀ s, |f s| < 1 := fun s => (hfb s).trans (by norm_num)
  have hgb1 : ∀ s, |g s| < 1 := fun s => (hgb s).trans (by norm_num)
  have hvb := velocity_graph_comp F.μ hf hfp hfb1 hΦ (hb'.contMDiff F.μ) hb0
  have hvc := velocity_graph_comp F.μ hg hgp hgb1 hΦ (hc'.contMDiff F.μ) hc0
  have hpb : ∀ u, b' F.μ (Circle.exp u) = B F.μ (Circle.exp (Φ u)) := fun u => by
    rw [hb0, hBμ, hexp f hfp]
  have hpc : ∀ u, c' F.μ (Circle.exp u) = C F.μ (Circle.exp (Φ u)) := fun u => by
    rw [hc0, hCμ, hexp g hgp]
  have hcross : Crosses b' c' := by
    refine crosses_of_rescaled hBC (fun k w => ?_) fun k w => ?_
    · obtain ⟨u, rfl⟩ := Circle.exp_surjective w
      rcases eq_or_ne k F.μ with rfl | hk
      · exact ⟨_, _, hΦd u, hpb u, by rw [hBμ]; exact hvb u⟩
      · exact ⟨Circle.exp u, 1, one_pos, by simp [b', hk], by simp [b', hk]⟩
    · obtain ⟨u, rfl⟩ := Circle.exp_surjective w
      rcases eq_or_ne k F.μ with rfl | hk
      · exact ⟨_, _, hΦd u, hpc u, by rw [hCμ]; exact hvc u⟩
      · exact ⟨Circle.exp u, 1, one_pos, by simp [c', hk], by simp [c', hk]⟩
  have hy : y.1 ∈ torus (range ∘ b') := by rw [hrb]; exact y.2.1
  have hy' : y.1 ∈ torus (range ∘ c') := by rw [hrc]; exact y.2.2
  have key := hGs.exists_periodicClass_of_bands hw0 hw1 hb' hc' hcross
    (e := fun _ => F.μ) (fun _ _ _ => rfl) (fun _ => by simp [b']) (fun _ => by simp [c'])
    (fun k hk i q _ => by
      have hk' : k ≠ F.μ := fun e => hk ⟨(), e.symm⟩
      simpa [b', c', hk', Gs, hG] using hoff k hk' (L (A q)) ((hhalf q).trans (by norm_num)))
    hy hy' (fun k => if k = F.μ then n else 0) fun k hk => if_neg fun e => hk ⟨(), e.symm⟩
  rw [hrb, hrc] at key
  obtain ⟨πm, gD, hgD, hμ, hzero, hjb, hjc⟩ := key
  -- the jumps at the original speeds
  have hmb : ∀ {k θ}, (∀ j, B k (Circle.exp θ) ∉ range (C j)) →
      HasJump gD (B k) θ (if k = F.μ then n else 0) := fun {k θ} h => by
    rcases eq_or_ne k F.μ with rfl | hk
    · obtain ⟨u, rfl⟩ := hsurj θ
      refine hasJump_of_rescaled (hΦd u) (hpb u) (by rw [hBμ]; exact hvb u)
        (hjb F.μ u fun j hj => h j ?_)
      rwa [hpb, ← comp_apply (f := range) (g := c'), hrc, comp_apply] at hj
    · simpa [b', hk] using hjb k θ fun j hj => h j (by
        rwa [← comp_apply (f := range) (g := c'), hrc, comp_apply,
          show b' k = B k by simp [b', hk]] at hj)
  have hmc : ∀ {k θ}, (∀ j, C k (Circle.exp θ) ∉ range (B j)) →
      HasJump gD (C k) θ (-if k = F.μ then n else 0) := fun {k θ} h => by
    rcases eq_or_ne k F.μ with rfl | hk
    · obtain ⟨u, rfl⟩ := hsurj θ
      refine hasJump_of_rescaled (hΦd u) (hpc u) (by rw [hCμ]; exact hvc u)
        (hjc F.μ u fun j hj => h j ?_)
      rwa [hpc, ← comp_apply (f := range) (g := b'), hrb, comp_apply] at hj
    · simpa [c', hk] using hjc k θ fun j hj => h j (by
        rwa [← comp_apply (f := range) (g := b'), hrb, comp_apply,
          show c' k = C k by simp [c', hk]] at hj)
  -- the fibres of the band
  have hinj : ∀ {s r : ℝ}, |r| < 1 → ∀ {h : ℝ → ℝ}, Periodic h (2 * π) → (∀ s, |h s| < 1) →
      F.band F.μ (s, r) ∈ range (graphCircle (F.band F.μ) h) → r = h s := by
    rintro s r hr h hp hb ⟨w, hw⟩
    obtain ⟨w, rfl⟩ := Circle.exp_surjective w
    rw [hexp h hp] at hw
    obtain ⟨h3, k, hk⟩ := (F.isBand F.μ).injective (w, h w) (s, r) (hb w) hr hw
    simp only at h3 hk
    rw [← h3, show w = s + k * (2 * π) by linarith, hp.int_mul k s]
  have hfree : ∀ {s r : ℝ}, |r| < 1 → r ≠ f s → r ≠ g s →
      F.band F.μ (s, r) ∉ circleSet B ∪ circleSet C := by
    rintro s r hr h1 h2 (hm | hm) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 hm <;>
      rcases eq_or_ne k F.μ with rfl | hkμ
    · exact h1 (hinj hr hfp hfb1 (hBμ ▸ hk))
    · exact hoff k hkμ (s, r) hr (Or.inl hk)
    · exact h2 (hinj hr hgp hgb1 (hCμ ▸ hk))
    · exact hoff k hkμ (s, r) hr (Or.inr hk)
  have hout : ∀ p ∉ circleSet B ∪ circleSet C,
      (∀ q : ℝ × ℝ, |q.2| < 1 / 2 → F.band F.μ q ≠ p) → gD p = 0 := fun p hp hq =>
    hzero p (by simpa [offCurves, curveUnion, circleSet] using hp) fun _ q _ => hq _ (hhalf q)
  have hend : ∀ s r : ℝ, |r| = 3 / 4 → gD (F.band F.μ (s, r)) = 0 := fun s r hr => by
    have hr1 : |r| < 1 := by rw [hr]; norm_num
    refine hout _ (hfree hr1 (fun e => ?_) fun e => ?_) fun q hq e => ?_
    · rw [e] at hr; linarith [hfb s]
    · rw [e] at hr; linarith [hgb s]
    · rw [((F.isBand F.μ).injective q (s, r) (hq.trans (by norm_num)) hr1 e).1] at hq
      simp only at hq
      rw [hr] at hq
      norm_num at hq
  have hconst := eq_of_domain_component hB hC hgD
  have hseg : ∀ {s r r' : ℝ}, -1 < r → r' < 1 → r ≤ r' → f s ∉ Icc r r' → g s ∉ Icc r r' →
      gD (F.band F.μ (s, r')) = gD (F.band F.μ (s, r)) := fun {s r r'} h0 h1 hle hnf hng => by
    have hsub : (fun x => F.band F.μ (s, x)) '' Icc r r' ⊆ (circleSet B ∪ circleSet C)ᶜ := by
      rintro _ ⟨x, hx, rfl⟩
      exact hfree (abs_lt.2 ⟨h0.trans_le hx.1, hx.2.trans_lt h1⟩) (fun e => hnf (e ▸ hx))
        fun e => hng (e ▸ hx)
    exact hconst _ (hsub (mem_image_of_mem _ (left_mem_Icc.2 hle))) _
      ((isPreconnected_Icc.image _ ((F.isBand F.μ).contMDiff.continuous.comp
        (by fun_prop)).continuousOn).subset_connectedComponentIn
          (mem_image_of_mem _ (left_mem_Icc.2 hle)) hsub (mem_image_of_mem _ (right_mem_Icc.2 hle)))
  have h₀ : gD p₀ = 0 := by
    by_cases h : ∀ q : ℝ × ℝ, |q.2| < 1 / 2 → F.band F.μ q ≠ p₀
    · exact hout p₀ hp₀off h
    push Not at h
    obtain ⟨⟨s, r⟩, hr, rfl⟩ := h
    obtain ⟨hr1, hr2⟩ := abs_lt.1 hr
    have hnot := hp₀ s r hr rfl
    obtain ⟨hf1, hf2⟩ := abs_lt.1 (hfb s)
    obtain ⟨hg1, hg2⟩ := abs_lt.1 (hgb s)
    rcases not_and_or.1 hnot with hlt | hlt <;> simp only [not_le] at hlt
    · rw [hseg (r := -(3 / 4)) (by norm_num) (by linarith) (by linarith)
        (fun e => by linarith [e.2, min_le_left (f s) (g s)])
        (fun e => by linarith [e.2, min_le_right (f s) (g s)])]
      exact hend s _ (by norm_num)
    · rw [← hseg (r' := 3 / 4) (by linarith) (by norm_num) (by linarith)
        (fun e => by linarith [e.1, le_max_left (f s) (g s)])
        (fun e => by linarith [e.1, le_max_right (f s) (g s)])]
      exact hend s _ (by norm_num)
  refine ⟨πm, gD, hgD, by rwa [h₀, mul_zero], fun θ h => by simpa using hmb h, fun hT => ?_⟩
  rw [h₀] at hT
  -- the two lenses
  have hcl : ∀ {D : Fin (t + 1) → Circle → S}, IsCurveFamily D → ∀ i, IsClosed (range (D i)) :=
    fun hD i => (isCompact_range (hD.continuous i)).isClosed
  have hjump : ∀ {s r₁ r₂ : ℝ}, f s ≠ g s → -1 < r₁ → r₁ < f s → f s < r₂ → r₂ < 1 →
      g s ∉ Icc r₁ r₂ → gD (F.band F.μ (s, r₂)) - gD (F.band F.μ (s, r₁)) = n := by
    intro s r₁ r₂ hne h0 h0' h1' h1 hg'
    have hnotC : F.band F.μ (s, f s) ∉ circleSet C := fun hm => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hm
      rcases eq_or_ne k F.μ with rfl | hkμ
      · exact hne (hinj (hfb1 s) hgp hgb1 (hCμ ▸ hk))
      · exact hoff k hkμ _ (hfb1 s) (Or.inr hk)
    refine (F.isBand F.μ).sub_eq_of_segment (F.isPositiveAt_band F.μ)
      (C := circleSet B ∪ circleSet C)
      ((isClosed_iUnion_of_finite (hcl hB)).union (isClosed_iUnion_of_finite (hcl hC))) hconst
      hB (k := F.μ) (φ := s) (w := f) ((hf.differentiable (by simp)) s)
      (Eventually.of_forall fun x => by rw [hBμ, hexp f hfp])
      (by simpa using hmb (k := F.μ) (θ := s) fun j hj => hnotC (mem_iUnion.2 ⟨j, by
        rwa [hBμ, hexp f hfp] at hj⟩))
      (C' := circleSet C ∪ ⋃ (i : Fin (t + 1)) (_ : i ≠ F.μ), range (B i))
      ((isClosed_iUnion_of_finite (hcl hC)).union (isClosed_iUnion_of_finite fun i =>
        isClosed_iUnion_of_finite fun _ => hcl hB i)) ?_ ?_ h0 h0' h1' h1
      fun x hx hxne => hfree (abs_lt.2 ⟨h0.trans_le hx.1, hx.2.trans_lt h1⟩) hxne
        fun e => hg' (e ▸ hx)
    · rintro x (hx | hx)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        by_cases hik : i = F.μ
        · exact Or.inl (hik ▸ hi)
        · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨i, hik, hi⟩))
      · exact Or.inr (Or.inl hx)
    · rintro (hm | hm)
      · exact hnotC hm
      · obtain ⟨i, hik, hi⟩ := mem_iUnion₂.1 hm
        exact hoff i hik _ (hfb1 s) (Or.inl hi)
  obtain ⟨hf1, hf2⟩ := abs_lt.1 (hfb s₁)
  obtain ⟨hg1, hg2⟩ := abs_lt.1 (hgb s₁)
  have e₁ := hjump h₁.ne (r₁ := -(3 / 4)) (r₂ := (f s₁ + g s₁) / 2) (by norm_num) (by linarith)
    (by linarith) (by linarith) fun e => by linarith [e.2]
  rw [hend s₁ (-(3 / 4)) (by norm_num), sub_zero] at e₁
  obtain ⟨hf3, hf4⟩ := abs_lt.1 (hfb s₂)
  obtain ⟨hg3, hg4⟩ := abs_lt.1 (hgb s₂)
  have e₂ := hjump h₂.ne' (r₁ := (f s₂ + g s₂) / 2) (r₂ := 3 / 4) (by linarith) (by linarith)
    (by linarith) (by norm_num) fun e => by linarith [e.1]
  rw [hend s₂ (3 / 4) (by norm_num), zero_sub] at e₂
  have hn : n = 0 := by
    have := hT _ (mem_insert _ _)
    have := hT _ (mem_insert_of_mem _ rfl)
    omega
  subst hn
  intro p hp
  have hz := hout (F.band F.μ (s₁, 3 / 4)) (hfree (by norm_num) (by linarith) (by linarith))
    fun q hq e => by
      have := ((F.isBand F.μ).injective q (s₁, 3 / 4) (hq.trans (by norm_num)) (by norm_num) e).1
      simp only at this
      rw [this] at hq
      norm_num at hq
  exact eq_zero_of_jumps hB hC hBC hgD (fun k θ h => by simpa using hmb (k := k) h)
    (fun k θ h => by simpa using hmc (k := k) h)
    (hfree (by norm_num) (by linarith) (by linarith)) hz p hp

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
