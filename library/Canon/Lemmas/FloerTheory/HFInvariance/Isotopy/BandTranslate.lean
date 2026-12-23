/-
Small translates as the images of the cores under isotopies that keep transverse circles.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.BandGraph
import Canon.Lemmas.FloerTheory.HFInvariance.Isotopy.BandPushIsotopy
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.SURG.BandStraighten

/-!
# Translates by isotopies of the surface

Let circles cross the cores of disjoint bands transversally.  For a small multiple of waves over
the cores there is an isotopy of the surface that keeps each of those circles, fixes the points
off the bands and carries every core to the graph over it: in coordinates of the bands in which
the circles are radii, the points move along the radii.  So a small translate gives a diagram
diffeomorphic to the old one by a diffeomorphism isotopic to the identity.

## Main results

* `FloerAnalysis.SmallTranslate.eventually_exists_bandTranslate`: one band.
* `FloerAnalysis.SmallTranslate.eventually_exists_translateIsotopy`: finitely many bands.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.SmallTranslate

open Isotopy (IsBand IsBandFamily IsCircleSystem IsTransverse bandDeriv)

/-- A smooth function of the strip that is periodic in the angle and vanishes outside a middle
strip has a bounded derivative in the height. -/
theorem exists_bound_deriv {Ψ : ℝ × ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hp : ∀ s t, Ψ (s + 2 * π, t) = Ψ (s, t)) {r : ℝ}
    (h0 : ∀ s t, r < |t| → Ψ (s, t) = 0) :
    ∃ M, 0 ≤ M ∧ ∀ s t, |deriv (fun u => Ψ (s, u)) t| ≤ M := by
  have hd : ∀ s t, deriv (fun u => Ψ (s, u)) t = fderiv ℝ Ψ (s, t) (0, 1) := fun s t =>
    (((hΨ.differentiable (by simp)) (s, t)).hasFDerivAt.comp_hasDerivAt_of_eq t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t)) rfl).deriv
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * π) ×ˢ Icc (-r) r)
    (((hΨ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
      (f := fun p => fderiv ℝ Ψ p ((0 : ℝ), (1 : ℝ))))
  refine ⟨max M 0, le_max_right _ _, fun s t => ?_⟩
  by_cases ht : |t| ≤ r
  · have hper : Periodic (fun s => deriv (fun u => Ψ (s, u)) t) (2 * π) := fun s => by
      simp only [hp]
    obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos s
    rw [show deriv (fun u => Ψ (s, u)) t = deriv (fun u => Ψ (y, u)) t from e, hd]
    exact (hM (y, t) ⟨Ico_subset_Icc_self hy, abs_le.1 ht⟩).trans (le_max_left _ _)
  · rw [EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ?_, deriv_const, abs_zero]
    · exact le_max_right _ _
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (not_le.1 ht)] with u hu
    exact h0 s u hu

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]

/-- **The translate in one band.**  For a small multiple of a wave some isotopy of the surface
that keeps the circles crossing the core transversally and fixes the points off the band carries
the core to the graph. -/
theorem eventually_exists_bandTranslate {G : ℝ × ℝ → S} (hG : IsBand G) {ι : Type*} [Finite ι]
    {c : ι → Circle → S} (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (huniq : ∀ i j s, G (s, 0) ∈ range (c i) → G (s, 0) ∈ range (c j) → i = j)
    (htr : ∀ i u s, c i u = G (s, 0) →
      ((starRingEnd ℂ) (velocity (c i) u) * bandDeriv G (s, 0) (1, 0)).im ≠ 0)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hp : Periodic h (2 * π)) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∃ F : ℝ → S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × S => F p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × S => (F p.1).symm p.2) ∧
      F 0 = Diffeomorph.refl 𝓘(ℝ, ℂ) S ∞ ∧
      (∀ τ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F τ) x : ℂ →L[ℝ] ℂ).det) ∧
      (∀ τ x, (∀ p : ℝ × ℝ, |p.2| < 1 → G p ≠ x) → F τ x = x) ∧
      (∀ τ i, F τ '' range (c i) = range (c i)) ∧
      F 1 '' range (fun u => G (u, 0)) = range fun u => G (u, a * h u) := by
  obtain ⟨η, hη, hη1, G', hG', hG0, ⟨σ, hσ, hσ2, -, hσG⟩, hrad⟩ :=
    hG.exists_straighten hc huniq htr
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  set Ψ : ℝ × ℝ → ℝ := fun p => χ p.2 * h (σ p) with hΨ
  have hΨd : ContDiff ℝ ∞ Ψ := (χ.contDiff.comp contDiff_snd).mul (hh.comp hσ)
  have hΨp : ∀ s t, Ψ (s + 2 * π, t) = Ψ (s, t) := fun s t => by simp only [hΨ, hσ2, hp (σ (s, t))]
  have hΨ0 : ∀ s t, 1 / 2 ≤ |t| → Ψ (s, t) = 0 := fun s t ht => by
    simp [hΨ, χ.zero_of_le_dist (x := t) (by simpa [Real.dist_eq, χ] using ht)]
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv hΨd hΨp fun s t ht => hΨ0 s t ht.le
  filter_upwards [(show Continuous fun a : ℝ => |a / η| * M by fun_prop).continuousAt.eventually_lt
      continuousAt_const (show |(0 : ℝ) / η| * M < 1 by simp),
    FarFloer.Signs.eventually_abs_mul_lt hh.continuous hp (show 0 < η / 4 by positivity)]
    with a haM hah
  set f : ℝ → ℝ × ℝ → ℝ := fun τ p => p.2 - Real.smoothTransition τ * (a / η) * Ψ p with hf
  have hfd : ContDiff ℝ ∞ (uncurry f) :=
    (contDiff_snd.comp contDiff_snd).sub (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      contDiff_const).mul (hΨd.comp contDiff_snd))
  have hpush : ∀ τ, IsPush (1 / 2) (f τ) := fun τ => by
    refine ⟨by norm_num, contDiff_snd.sub (contDiff_const.mul hΨd), fun s t => by simp [hf, hΨp],
      fun s t ht => by simp [hf, hΨ0 s t ht], fun s t => ?_⟩
    have hd : HasDerivAt (fun u => f τ (s, u))
        (1 - Real.smoothTransition τ * (a / η) * deriv (fun u => Ψ (s, u)) t) t :=
      (hasDerivAt_id' t).sub (((hΨd.differentiable (by simp)).comp
        ((differentiable_const s).prodMk differentiable_id) t).hasDerivAt.const_mul _)
    rw [hd.deriv, sub_pos]
    refine (le_abs_self _).trans_lt (lt_of_le_of_lt ?_ haM)
    rw [abs_mul, abs_mul]
    refine mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) ?_) (hM s t) (abs_nonneg _)
      (abs_nonneg _)
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  obtain ⟨g, hgd, hg, hgf, hfg⟩ := exists_inverse_family hfd hpush
  have hfam : IsBandFamily (∅ : Set S) fun _ : Unit => G' :=
    ⟨fun _ => hG', fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => notMem_empty _⟩
  obtain ⟨F, hF, hFs, hFs', hdet⟩ := exists_pushIsotopy hfam hgd hg
  have hstrip : ∀ p : ℝ × ℝ, |p.2| < 1 → |η * p.2| < 1 := fun p hp1 => by
    rw [abs_mul, abs_of_pos hη]
    nlinarith [abs_nonneg p.2]
  have hFp : ∀ τ (p : ℝ × ℝ), |p.2| < 1 → F τ (G' p) = G' (p.1, g τ p) := fun τ p hp1 =>
    (hF τ _).trans (bandPush_apply hfam (hg τ) () hp1)
  have hFfix : ∀ τ x, (∀ p : ℝ × ℝ, |p.2| < 1 → G p ≠ x) → F τ x = x := fun τ x hx =>
    (hF τ x).trans <| bandPush_of_notMem fun _ p hp1 he =>
      hx (σ p, η * p.2) (hstrip p hp1) ((hσG p hp1).symm.trans he)
  have hpres : ∀ τ i x, F τ x ∈ range (c i) ↔ x ∈ range (c i) := fun τ i x => by
    by_cases hx : ∀ p : ℝ × ℝ, |p.2| < 1 → G' p ≠ x
    · rw [hF, bandPush_of_notMem fun _ => hx]
    push Not at hx
    obtain ⟨p, hp1, rfl⟩ := hx
    rw [hFp τ p hp1, hrad.mem_iff i _ ((hg τ).abs_lt_one hp1), hrad.mem_iff i _ hp1]
  -- the height of a point of the graph over a point of the core
  have hgraph : ∀ v, |a / η * h v| < 1 / 4 := fun v => by
    rw [div_mul_eq_mul_div, abs_div, abs_of_pos hη, div_lt_iff₀ hη]
    linarith [hah v]
  have hkey : ∀ s, F 1 (G (s, 0)) = G (σ (s, g 1 (s, 0)), a * h (σ (s, g 1 (s, 0)))) := fun s => by
    have ht := hfg 1 (s, 0)
    set t := g 1 (s, 0)
    simp only [hf, hΨ, Real.smoothTransition.one, one_mul, sub_eq_zero] at ht
    have ht4 : |t| < 1 / 4 := by
      rw [ht, mul_left_comm, abs_mul, abs_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans_lt (hgraph _)
    rw [χ.one_of_mem_closedBall (x := t) (by simpa [Real.dist_eq, χ] using ht4.le), one_mul] at ht
    rw [← hG0, hFp 1 (s, 0) (by simp), hσG (s, t) (ht4.trans (by norm_num))]
    simp only
    conv_lhs => enter [1, 2]; rw [ht]
    field_simp
  refine ⟨F, hFs, hFs', Diffeomorph.ext fun x => ?_, hdet, hFfix, fun τ i => ?_, ?_⟩
  · by_cases hx : ∀ p : ℝ × ℝ, |p.2| < 1 → G' p ≠ x
    · exact (hF 0 x).trans (bandPush_of_notMem fun _ => hx)
    push Not at hx
    obtain ⟨p, hp1, rfl⟩ := hx
    have h0 : g 0 p = p.2 := by simpa [hf] using hfg 0 p
    rw [hFp 0 p hp1, h0]
    rfl
  · ext y
    refine ⟨fun ⟨x, hx, he⟩ => he ▸ (hpres τ i x).2 hx, fun hy => ⟨(F τ).symm y, ?_, ?_⟩⟩
    · exact (hpres τ i _).1 (by rwa [(F τ).apply_symm_apply])
    · exact (F τ).apply_symm_apply y
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨_, (hkey s).symm⟩
    rintro _ ⟨u, rfl⟩
    obtain ⟨s, hs⟩ := Isotopy.surjective_of_add_period (h := fun s => σ (s, a / η * h u))
      (hσ.continuous.comp (continuous_id.prodMk continuous_const)) (fun s => hσ2 s _) u
    simp only at hs
    refine ⟨G (s, 0), mem_range_self s, ?_⟩
    have ht : g 1 (s, 0) = a / η * h u := by
      have h1 : f 1 (s, a / η * h u) = 0 := by
        simp [hf, hΨ, hs, χ.one_of_mem_closedBall (x := a / η * h u)
          (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact (hgraph u).le)]
      simpa [h1] using hgf 1 (s, a / η * h u)
    rw [hkey, ht, hs]

variable {n m : Type*} {K L : Set S} {G : n → ℝ × ℝ → S} {α : m → ℝ → S}

/-- **The translate.**  For a small multiple of waves over cores transverse to a circle system
some isotopy of the surface that keeps each circle of the system and fixes the points off the
bands carries every core to the graph over it. -/
theorem eventually_exists_translateIsotopy [Finite n] [Finite m] (hG : IsBandFamily K G)
    (hα : IsCircleSystem L α) (hT : IsTransverse α fun i u => G i (u, 0)) {h : n → ℝ → ℝ}
    (hh : ∀ i, ContDiff ℝ ∞ (h i)) (hp : ∀ i, Periodic (h i) (2 * π)) :
    ∀ᶠ c in 𝓝 (0 : ℝ), ∃ F : ℝ → S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × S => F p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × S => (F p.1).symm p.2) ∧
      F 0 = Diffeomorph.refl 𝓘(ℝ, ℂ) S ∞ ∧
      (∀ τ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F τ) x : ℂ →L[ℝ] ℂ).det) ∧
      (∀ τ x, (∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ≠ x) → F τ x = x) ∧
      (∀ τ, EqOn (F τ) id K) ∧
      (∀ τ j, F τ '' range (α j) = range (α j)) ∧
      ∀ i, F 1 '' range (fun u => G i (u, 0)) = range (FarFloer.Signs.bandGraph G h c i) := by
  classical
  have hαr : ∀ j, range (Manifold.circleDescent (α j)) = range (α j) := fun j =>
    Manifold.range_circleDescent (hα.periodic j)
  have hone : ∀ i, ∀ᶠ c in 𝓝 (0 : ℝ), ∃ F : ℝ → S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × S => F p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × S => (F p.1).symm p.2) ∧
      F 0 = Diffeomorph.refl 𝓘(ℝ, ℂ) S ∞ ∧
      (∀ τ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F τ) x : ℂ →L[ℝ] ℂ).det) ∧
      (∀ τ x, (∀ p : ℝ × ℝ, |p.2| < 1 → G i p ≠ x) → F τ x = x) ∧
      (∀ τ j, F τ '' range (α j) = range (α j)) ∧
      F 1 '' range (fun u => G i (u, 0)) = range fun u => G i (u, c * h i u) := fun i => by
    refine (eventually_exists_bandTranslate (hG.isBand i) (hα.isSmoothEmbedding_circleDescent)
      (fun j k s hj hk => ?_) (fun j v s hv => ?_) (hh i) (hp i)).mono fun c hF => ?_
    · simp only [hαr] at hj hk
      exact by_contra fun hjk => disjoint_left.1 (hα.disjoint hjk) hj hk
    · obtain ⟨φ, rfl⟩ := Circle.exp_surjective v
      have e := funext fun u => Manifold.circleDescent_exp (hα.periodic j) u
      have d : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1
          fun u : ℝ => Manifold.circleDescent (α j) (Circle.exp u) := by
        rw [e]; exact (hα.contMDiff j).of_le (by simp)
      rw [Manifold.circleDescent_exp (hα.periodic j)] at hv
      have h1 := hT j i φ s hv
      rw [(hG.isBand i).curveVelocity_eq (γ := fun u => G i (u, 0)) (q := fun u => (u, (0 : ℝ)))
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s 0)) EventuallyEq.rfl] at h1
      rw [← RegionIndex.curveVelocity_comp_exp d, e]
      simpa [signedArea, mul_comm, sub_eq_add_neg, add_comm] using h1
    · simpa only [hαr] using hF
  have hlt : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ i v, |c * h i v| < 1 :=
    eventually_all.2 fun i => FarFloer.Signs.eventually_abs_mul_lt (hh i).continuous (hp i) one_pos
  filter_upwards [eventually_all.2 hone, hlt] with c hF hc1
  choose E hEs hEs' hE0 hEdet hEfix hEα hE1 using hF
  have : Fintype n := Fintype.ofFinite n
  suffices ∀ s : Finset n, ∃ F : ℝ → S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × S => F p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × S => (F p.1).symm p.2) ∧
      F 0 = Diffeomorph.refl 𝓘(ℝ, ℂ) S ∞ ∧
      (∀ τ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F τ) x : ℂ →L[ℝ] ℂ).det) ∧
      (∀ τ x, (∀ i ∈ s, ∀ p : ℝ × ℝ, |p.2| < 1 → G i p ≠ x) → F τ x = x) ∧
      (∀ τ j, F τ '' range (α j) = range (α j)) ∧
      ∀ i ∈ s, F 1 '' range (fun u => G i (u, 0)) = range fun u => G i (u, c * h i u) by
    obtain ⟨F, hs, hs', h0, hdet, hfix, hα', h1⟩ := this Finset.univ
    exact ⟨F, hs, hs', h0, hdet, fun τ x hx => hfix τ x fun i _ => hx i,
      fun τ x hx => hfix τ x fun i _ p hp1 he => hG.notMem i p hp1 (he ▸ hx), hα',
      fun i => h1 i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) S ∞, contMDiff_snd, contMDiff_snd, rfl,
      fun τ x => ?_, fun _ _ _ => rfl, fun τ j => image_id _, by simp⟩
    rw [show ⇑(Diffeomorph.refl 𝓘(ℝ, ℂ) S ∞) = id from rfl, mfderiv_id]
    show 0 < (ContinuousLinearMap.id ℝ ℂ).det
    simp [ContinuousLinearMap.det]
  | @insert i₀ s hi₀ ih =>
    obtain ⟨F, hs, hs', h0, hdet, hfix, hα', h1⟩ := ih
    refine ⟨fun τ => (E i₀ τ).trans (F τ), hs.comp (contMDiff_fst.prodMk (hEs i₀)),
      (hEs' i₀).comp (contMDiff_fst.prodMk hs'), by simp [h0, hE0],
      fun τ x => BP.det_mfderiv_comp_pos (f := E i₀ τ) (g := F τ)
        ((E i₀ τ).contMDiff.mdifferentiableAt (by simp))
        ((F τ).contMDiff.mdifferentiableAt (by simp)) (hEdet i₀ τ x) (hdet τ _),
      fun τ x hx => ?_, fun τ j => ?_, fun i hi => ?_⟩
    · show F τ (E i₀ τ x) = x
      rw [hEfix i₀ τ x (hx i₀ (Finset.mem_insert_self _ _)),
        hfix τ x fun i hi => hx i (Finset.mem_insert_of_mem hi)]
    · rw [Diffeomorph.coe_trans, image_comp, hEα, hα']
    rw [Diffeomorph.coe_trans, image_comp]
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [hE1]
      refine (image_congr fun x hx => hfix 1 x ?_).trans (image_id _)
      rintro k hk p hp1 rfl
      obtain ⟨u, hu⟩ := hx
      exact hi₀ (hG.eq_of_apply_eq i k (u, _) p (hc1 i u) hp1 hu ▸ hk)
    · rw [← h1 i hi]
      congr 1
      refine (image_congr fun x hx => hEfix i₀ 1 x ?_).trans (image_id _)
      rintro p hp1 rfl
      obtain ⟨u, hu⟩ := hx
      exact hi₀ (hG.eq_of_apply_eq i i₀ (u, 0) p (by simp) hp1 hu ▸ hi)

end FloerAnalysis.SmallTranslate

end
