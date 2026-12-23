import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.EdgeSmooth
import Canon.Lemmas.FloerAnalysis.TR.InjectivePoints

/-!
# Solutions on a part of the strip

A continuous solution of a linear Cauchy-Riemann system on a part of the strip, with values in `ℝ^d`
on the edges, is smooth up to the edges. If it is bounded near an end, where the coefficients and
the right-hand side have bounded derivatives, so does it.

## Main results

* `Published2.Links.HolomorphicPolygon.contDiffOn_of_equation`: smoothness up to the edges.
* `Published2.Links.HolomorphicPolygon.exists_hasBoundedDerivs`: bounded derivatives at an end.
-/

open Filter FloerAnalysis HeegaardFloer Set Topology
open FloerAnalysis.Orientation (endRegion)
open FloerAnalysis.Transverse (endMap endMap_apply)
open scoped ContDiff

noncomputable section

namespace Published2.Links.HolomorphicPolygon

variable {d : ℕ} {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {g u : ℝ × ℝ → Fin d → ℂ}

/-- **Smoothness up to the edges.** A continuous solution on an open part of the strip that is
smooth inside and has values in `ℝ^d` on the edges is smooth. -/
theorem contDiffOn_of_equation {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hA : ContDiffOn ℝ ∞ A (strip ∩ O)) (hB : ContDiffOn ℝ ∞ B (strip ∩ O))
    (hg : ContDiffOn ℝ ∞ g (strip ∩ O)) (hsq : ∀ x ∈ strip ∩ O, ∀ v, A x (A x v) = -v) {k : ℝ}
    (hinj : ∀ x ∈ strip ∩ O, x.1 = 0 ∨ x.1 = 1 → ∀ v,
      ‖v‖ ≤ k * (‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d (A x v)‖))
    (hu : ContinuousOn u (strip ∩ O)) (hsm : ContDiffOn ℝ ∞ u (openStrip ∩ O))
    (heq : ∀ z ∈ openStrip ∩ O,
      fderiv ℝ u z (1, 0) + A z (fderiv ℝ u z (0, 1)) + B z (u z) = g z)
    (hedge : ∀ x ∈ strip ∩ O, x.1 = 0 ∨ x.1 = 1 → TorusChart.coordIm d (u x) = 0) :
    ContDiffOn ℝ ∞ u (strip ∩ O) := by
  intro x hx
  by_cases hxe : x.1 = 0 ∨ x.1 = 1
  swap
  · push Not at hxe
    have hxo : x ∈ openStrip ∩ O :=
      ⟨⟨⟨lt_of_le_of_ne hx.1.1.1 hxe.1.symm, lt_of_le_of_ne hx.1.1.2 hxe.2⟩, mem_univ _⟩, hx.2⟩
    exact (hsm.contDiffAt ((isOpen_openStrip.inter hO).mem_nhds hxo)).contDiffWithinAt
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO x hx.2
  set r₀ := min (ε / 2) (1 / 2)
  have hr₀ : 0 < r₀ := by positivity
  have hr12 : r₀ ≤ 1 / 2 := min_le_right _ _
  set η : ℝ := 1 - 2 * x.1 with hη
  have hηη : η * η = 1 := by rcases hxe with h | h <;> rw [hη, h] <;> norm_num
  have hηa : |η| = 1 := by rcases hxe with h | h <;> rw [hη, h] <;> norm_num
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (η • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : ∀ z, L z = (η * z.1, z.2) := fun z => rfl
  have hLL : ∀ z, L (L z) = z := fun z => by simp [hL, ← mul_assoc, hηη]
  set e : ℝ × ℝ → ℝ × ℝ := fun z => x + L z with he
  have hes : ContDiff ℝ ∞ e := contDiff_const.add L.contDiff
  have hfst : ∀ s : ℝ, 0 ≤ s → s ≤ r₀ → x.1 + η * s ∈ Icc (0 : ℝ) 1 ∧
      (0 < s → x.1 + η * s ∈ Ioo (0 : ℝ) 1) := fun s h0 h1 => by
    rcases hxe with h | h <;> rw [hη, h] <;> constructor <;> (try intro) <;> constructor <;> linarith
  have hO' : ∀ z ∈ closedRect r₀ r₀, e z ∈ O := fun z hz => hball (by
    have h1 : |η * z.1| ≤ r₀ := by
      rw [abs_mul, hηa, one_mul]
      exact abs_le.2 ⟨by linarith [hz.1.1], hz.1.2⟩
    rw [he, mem_ball_iff_norm, add_sub_cancel_left, hL, Prod.norm_def]
    exact (max_le h1 (abs_le.2 hz.2)).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hε)))
  have hmaps : ∀ z ∈ closedRect r₀ r₀, e z ∈ strip ∩ O := fun z hz =>
    ⟨⟨(hfst z.1 hz.1.1 hz.1.2).1, mem_univ _⟩, hO' z hz⟩
  have hopen : ∀ z ∈ openRect r₀ r₀, e z ∈ openStrip ∩ O := fun z hz =>
    ⟨⟨(hfst z.1 hz.1.1.le hz.1.2.le).2 hz.1.1, mem_univ _⟩,
      hO' z (openRect_subset_closedRect hz)⟩
  have h00 : e (0, 0) = x := by simp [he, Prod.mk_zero_zero]
  have hR : MapsTo (fun q : (ℝ × ℝ) × (Fin d → ℂ) => e q.1) (closedRect r₀ r₀ ×ˢ univ)
      (strip ∩ O) := fun q hq => hmaps q.1 hq.1
  have hpull : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F},
      ContDiffOn ℝ ∞ f (strip ∩ O) → ContDiffOn ℝ ∞
        (fun q : (ℝ × ℝ) × (Fin d → ℂ) => f (e q.1)) (closedRect r₀ r₀ ×ˢ univ) := fun hf =>
    hf.comp (hes.comp contDiff_fst).contDiffOn hR
  obtain ⟨r, hr, hsmooth⟩ := exists_contDiffOn_closedRect (P := TorusChart.coordIm d)
    (A := fun q => η • A (e q.1)) (B := fun q => η • (g (e q.1) - B (e q.1) q.2))
    (u := u ∘ e) isOpen_univ hr₀ hr₀ ((hpull hA).const_smul η)
    (((hpull hg).sub ((hpull hB).clm_apply contDiffOn_snd)).const_smul η)
    (fun q hq v => by
      simp only [smul_apply, map_smul, smul_smul, hηη, one_smul]
      exact hsq _ (hR hq) v)
    (fun v h₁ h₂ => by
      have h₃ : TorusChart.coordIm d (A x v) = 0 := by
        rw [show η • A (e (0, 0)) = η • A x by rw [h00], smul_apply, map_smul] at h₂
        exact (smul_eq_zero.1 h₂).resolve_left fun h => by simp [h] at hηη
      have h := hinj _ hx hxe v
      simp only [h₁, h₃, norm_zero, add_zero, mul_zero] at h
      exact norm_le_zero_iff.1 h)
    (hu.comp hes.continuous.continuousOn fun z hz => hmaps z hz) (mapsTo_univ _ _)
    (hsm.comp hes.contDiffOn fun z hz => hopen z hz)
    (fun z hz => by
      have hd : DifferentiableAt ℝ u (e z) := (hsm.differentiableOn (by simp)).differentiableAt
        ((isOpen_openStrip.inter hO).mem_nhds (hopen z hz))
      have h1 : fderiv ℝ (u ∘ e) z = (fderiv ℝ u (e z)).comp L :=
        (hd.hasFDerivAt.comp z (L.hasFDerivAt.const_add x)).fderiv
      have hη' : L (1, 0) = η • ((1 : ℝ), (0 : ℝ)) := by simp [hL]
      have hη'' : L (0, 1) = ((0 : ℝ), (1 : ℝ)) := by simp [hL]
      simp only [dirDeriv, h1, ContinuousLinearMap.comp_apply, hη', hη'', Function.comp_apply,
        map_smul, smul_apply]
      rw [← heq (e z) (hopen z hz), add_sub_cancel_right, smul_add])
    (fun t ht => hedge _ (hmaps (0, t) ⟨⟨le_rfl, hr₀.le⟩, ht⟩) (by simpa [he, hL] using hxe))
  set e' : ℝ × ℝ → ℝ × ℝ := fun y => L (y - x) with he'
  have hes' : ContDiff ℝ ∞ e' := L.contDiff.comp (contDiff_id.sub contDiff_const)
  have h0' : e' x = 0 := by simp [he']
  have hnhds : e' ⁻¹' (Ioo (-r) r ×ˢ Ioo (-r) r) ∈ 𝓝 x :=
    hes'.continuous.continuousAt.preimage_mem_nhds (by
      rw [h0']
      exact prod_mem_nhds (Ioo_mem_nhds (neg_neg_of_pos hr) hr)
        (Ioo_mem_nhds (neg_neg_of_pos hr) hr))
  have hback : ∀ y ∈ strip, 0 ≤ (e' y).1 := fun y hy => by
    simp only [he', hL, Prod.fst_sub]
    rcases hxe with h | h <;> rw [hη, h] <;> linarith [hy.1.1, hy.1.2]
  have hfin : ContDiffWithinAt ℝ ∞ ((u ∘ e) ∘ e')
      (e' ⁻¹' (Ioo (-r) r ×ˢ Ioo (-r) r) ∩ (strip ∩ O)) x :=
    (hsmooth (e' x) (by rw [h0']; exact ⟨⟨le_rfl, hr.le⟩, by simp [hr.le]⟩)).comp
      x hes'.contDiffAt.contDiffWithinAt fun y hy =>
        ⟨⟨hback y hy.2.1, hy.1.1.2.le⟩, hy.1.2.1.le, hy.1.2.2.le⟩
  refine (hfin.mono_of_mem_nhdsWithin (inter_mem (mem_nhdsWithin_of_mem_nhds hnhds)
    self_mem_nhdsWithin)).congr (fun y _ => ?_) ?_ <;> simp [he, he', hLL]

/-- Bounded derivatives after a translation in time. -/
theorem hasBoundedDerivs_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F}
    {T : ℝ} (h : HasBoundedDerivs f T) (a : ℝ) :
    HasBoundedDerivs (fun p => f ((0, a) + p)) (T - a) := by
  have key := fun (p : ℝ × ℝ) (hp : p ∈ halfStrip (T - a)) =>
    contDiffWithinAt_and_norm_le_of_affine (u := fun p => f ((0, a) + p)) (g := f)
      (s := halfStrip (T - a)) (t := halfStrip T) (uniqueDiffOn_halfStrip _) isOpen_univ
      ⟨hp, mem_univ p⟩ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) ContinuousLinearMap.norm_id_le (0, a)
      (fun q hq => ⟨by simpa using hq.1.1, show T ≤ a + q.2 by linarith [show T - a ≤ q.2 from hq.1.2]⟩)
      (uniqueDiffOn_halfStrip _) (fun _ _ => rfl) h.1
  refine ⟨fun p hp => (key p hp).1, fun n => ?_⟩
  obtain ⟨C, -, hC⟩ := (Orientation.uniformBounds_of_hasBoundedDerivs h).exists_forall_le n le_top
  exact ⟨n.factorial * C, fun p hp => (key p hp).2 n C fun i hi => hC i hi () _
    ⟨by simpa using hp.1, show T ≤ a + p.2 by linarith [show T - a ≤ p.2 from hp.2]⟩⟩

/-- **Bounded derivatives at an end.** A solution that is smooth and bounded near an end, with
values in `ℝ^d` on the edges, has bounded derivatives there when the coefficients and the right-hand
side do. -/
theorem exists_hasBoundedDerivs {σ : ℤˣ} {R : ℝ} (hA : ContDiffOn ℝ ∞ A (endRegion σ R))
    (hB : ContDiffOn ℝ ∞ B (endRegion σ R)) (hg : ContDiffOn ℝ ∞ g (endRegion σ R)) {T : ℝ}
    (hAb : HasBoundedDerivs (A ∘ endMap σ) T) (hBb : HasBoundedDerivs (B ∘ endMap σ) T)
    (hgb : HasBoundedDerivs (g ∘ endMap σ) T)
    (hsq : ∀ x ∈ endRegion σ R, ∀ v, A x (A x v) = -v) {k : ℝ}
    (hinj : ∀ x ∈ endRegion σ R, x.1 = 0 ∨ x.1 = 1 → ∀ v,
      ‖v‖ ≤ k * (‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d (A x v)‖))
    (hu : ContDiffOn ℝ ∞ u (endRegion σ R)) {M : ℝ} (hM : ∀ x ∈ endRegion σ R, ‖u x‖ ≤ M)
    (heq : ∀ z ∈ openStrip ∩ endRegion σ R,
      fderiv ℝ u z (1, 0) + A z (fderiv ℝ u z (0, 1)) + B z (u z) = g z)
    (hedge : ∀ x ∈ endRegion σ R, x.1 = 0 ∨ x.1 = 1 → TorusChart.coordIm d (u x) = 0) :
    ∃ T', HasBoundedDerivs (u ∘ endMap σ) T' := by
  set ε : ℝ := ((σ : ℤ) : ℝ) with hε
  have hεε : ε * ε = 1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [hε]
  set τ : ℝ × ℝ → ℝ × ℝ := fun p => p + (0, ε * R) with hτ
  have hτs : ContDiff ℝ ∞ τ := contDiff_id.add contDiff_const
  have hτm : MapsTo τ (endRegion σ 0) (endRegion σ R) := fun p hp => by
    refine ⟨⟨by simpa [hτ] using hp.1.1, mem_univ _⟩, ?_⟩
    have h : 0 < ε * p.2 := hp.2
    show R < ε * (p.2 + ε * R)
    rw [mul_add, ← mul_assoc, hεε]
    linarith
  have hτe : ∀ p, τ (endMap σ p) = endMap σ ((0, R) + p) := fun p =>
    Prod.ext (by simp [hτ, endMap_apply]) (by simp [hτ, endMap_apply, ← hε]; ring)
  have hb : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F},
      HasBoundedDerivs (f ∘ endMap σ) T → HasBoundedDerivs ((f ∘ τ) ∘ endMap σ) (T - R) :=
    fun h => Transverse.hasBoundedDerivs_congr (hasBoundedDerivs_shift h R) fun p _ => by
      simp [hτe]
  have he : ∀ x : ℝ × ℝ, (τ x).1 = x.1 := fun x => by simp [hτ]
  have h := hasBoundedDerivs_shift (FarFloer.Signs.hasBoundedDerivs_of_equation (σ := σ)
    (A := A ∘ τ) (B := B ∘ τ) (g := g ∘ τ) (u := u ∘ τ) (k := k) (M := M)
    (hA.comp hτs.contDiffOn hτm) (hB.comp hτs.contDiffOn hτm) (hg.comp hτs.contDiffOn hτm)
    (hb hAb) (hb hBb) (hb hgb) (fun x hx => hsq _ (hτm hx))
    (fun x hx hxe => hinj _ (hτm hx) (by rwa [he])) (hu.comp hτs.contDiffOn hτm)
    (fun x hx => hM _ (hτm hx)) (fun z hz => by
      have h1 : fderiv ℝ (u ∘ τ) z = fderiv ℝ u (τ z) := fderiv_comp_add_right _
      rw [h1]
      exact heq _ ⟨⟨by rw [he]; exact hz.1.1, mem_univ _⟩, hτm hz.2⟩)
    (fun x hx hxe => hedge _ (hτm hx) (by rwa [he]))) (-R)
  refine ⟨_, Transverse.hasBoundedDerivs_congr h fun p _ => ?_⟩
  simp only [Function.comp_apply, hτe, ← add_assoc]
  simp [Prod.mk_zero_zero]

end Published2.Links.HolomorphicPolygon
