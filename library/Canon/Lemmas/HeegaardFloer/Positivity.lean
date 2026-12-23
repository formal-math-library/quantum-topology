/-
A class with a holomorphic representative has non-negative multiplicities.
-/
import Canon.Lemmas.HeegaardFloer.ClassMultiplicity
import Canon.Lemmas.HeegaardFloer.MultiplicityPositive
import Canon.Lemmas.HeegaardFloer.SphereTurns
import Canon.Lemmas.HeegaardFloer.StandardDisk
import Canon.Lemmas.SymmetricProduct.Holomorphic

/-!
# Positivity of intersections with the divisor of a point

A disk in the symmetric product that is holomorphic for a path of almost complex structures which
is the complex structure on an open set around the divisor of a point `w` meets this divisor at
the zeros of a holomorphic function, the value at `w` of the monic polynomial of the unordered
tuple in a chart.  So the section that cuts out the divisor winds non-negatively, and so does the
multiplicity of the class of the disk (Ozsváth and Szabó, Lemma 3.2; Sarkar and Wang use it as
the positivity of domains).

## Main result

* `HeegaardFloer.Positivity.nonneg_of_nonempty_unparametrizedModuli`: the positivity.
-/

noncomputable section

namespace HeegaardFloer

namespace Positivity

open Complex Metric Set Filter DivisorLift ModelDisk
open scoped Manifold ContDiff Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {w : S}

omit [Nonempty S] in
/-- **The section and the value of the polynomial.**  Near a time at which a continuous map sends
a tuple into the divisor of `w`, if the value at `w` of the polynomial of the tuples in a chart is
`h` times a function of the ordered tuple that is continuous and not zero there, then the section
is `h` times a continuous function without a zero. -/
theorem exists_factor_of_prod_eq {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {G : ℂ → Fin (d + 1) → ℂ} (hG : ContinuousOn G (closedBall 0 1))
    (hGl : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ p, SymmetricProductSpace.mk p = diskExtension u z →
      ∃ a : ℂ, a ≠ 0 ∧ G z = a • coordVec w p)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (h0 : G z₀ 0 = 0)
    {φ : OpenPartialHomeomorph S ℂ} (hφm : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    {p₀ : Fin d → S} (hp₀ : SymmetricProductSpace.mk p₀ = diskExtension u z₀)
    (hp₀φ : ∀ k, p₀ k ∈ φ.source) (hwφ : w ∈ φ.source) {R : (Fin d → S) → ℂ}
    (hR : ContinuousAt R p₀) (hR0 : R p₀ ≠ 0) {h : ℂ → ℂ}
    (hprod : ∀ᶠ a in 𝓝 (p₀, z₀), SymmetricProductSpace.mk a.1 = diskExtension u a.2 →
      ∏ k, (φ w - φ (a.1 k)) = h a.2 * R a.1) :
    h z₀ = 0 ∧ ∃ c : ℂ → ℂ, ContinuousAt c z₀ ∧ c z₀ ≠ 0 ∧ ∀ᶠ z in 𝓝 z₀, G z 0 = h z * c z := by
  classical
  have hz₀c : z₀ ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz₀
  have hprod₀ := hprod.self_of_nhds hp₀
  have hcu : ContinuousAt (diskExtension u) z₀ :=
    (MultiplicityUnique.continuousOn_diskExtension u).continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds hz₀) ball_subset_closedBall)
  -- the ratios of the local coordinates of the lines to the factors of the polynomial
  obtain ⟨N, L, hN, hp₀N, hLw, hLc, hLp⟩ := exists_coordVec_local w p₀
  set T : ℂ → ℂ := chartAt ℂ w ∘ φ.symm with hT
  obtain ⟨hTd, hT0⟩ := SymmetricProductSpace.differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
    hφm (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) w) hwφ (mem_chart_source ℂ w)
  set r : Fin d → S → ℂ := fun k y =>
    if p₀ k = w then -dslope T (φ w) (φ y) else (L k y).1 / (φ w - φ y) with hr
  have hne : ∀ k, p₀ k ≠ w → φ w - φ (p₀ k) ≠ 0 := fun k hk e =>
    hk (φ.injOn (hp₀φ k) hwφ (sub_eq_zero.1 e).symm)
  have hloc : ∀ᶠ p in 𝓝 p₀, p ∈ N ∧ ∀ k, (L k (p k)).1 = r k (p k) * (φ w - φ (p k)) := by
    refine (show ∀ᶠ p in 𝓝 p₀, p ∈ N from hN.mem_nhds hp₀N).and (eventually_all.2 fun k => ?_)
    by_cases hk : p₀ k = w
    · filter_upwards [(continuous_apply k).continuousAt.preimage_mem_nhds
        ((φ.open_source.inter (chartAt ℂ w).open_source).mem_nhds
          (show p₀ k ∈ φ.source ∩ (chartAt ℂ w).source from ⟨hp₀φ k, hk ▸ mem_chart_source ℂ _⟩))]
        with p hp
      have hs := sub_smul_dslope T (φ w) (φ (p k))
      simp only [smul_eq_mul, hT, Function.comp_apply, φ.left_inv hp.1, φ.left_inv hwφ] at hs
      simp only [hr, if_pos hk, hLw k hk, pointPair, if_pos hp.2]
      linear_combination -hs
    · have hc : ContinuousAt (fun p : Fin d → S => φ w - φ (p k)) p₀ :=
        continuousAt_const.sub (ContinuousAt.comp (g := φ) (f := fun p : Fin d → S => p k)
          (φ.continuousAt (hp₀φ k))
          (continuous_apply k).continuousAt)
      filter_upwards [hc.eventually_ne (hne k hk)] with p hp
      simp only [hr, if_neg hk, div_mul_cancel₀ _ hp]
  have hrc : ∀ k, ContinuousAt (fun p : Fin d → S => r k (p k)) p₀ := fun k => by
    have hφk : ContinuousAt (fun p : Fin d → S => φ (p k)) p₀ :=
      ContinuousAt.comp (g := φ) (f := fun p : Fin d → S => p k) (φ.continuousAt (hp₀φ k))
        (continuous_apply k).continuousAt
    by_cases hk : p₀ k = w
    · simp only [hr, if_pos hk]
      exact ((continuousAt_dslope_same.2 hTd).comp_of_eq hφk (by rw [hk])).neg
    · simp only [hr, if_neg hk]
      exact ((continuous_fst.continuousAt.comp ((hLc k).continuousAt (hN.mem_nhds hp₀N)))).div
        (continuousAt_const.sub hφk) (hne k hk)
  set tv : (Fin d → S) → Fin (d + 1) → ℂ := fun p => tupleVec fun k => L k (p k) with htv
  set Φ : (Fin d → S) × ℂ → ℂ := fun a =>
    pairing (tv a.1) (G a.2) / pairing (tv a.1) (tv a.1) * (∏ k, r k (a.1 k)) * R a.1 with hΦ
  have hsect : ∀ p ∈ N, (∀ k, (L k (p k)).1 = r k (p k) * (φ w - φ (p k))) →
      ∀ z ∈ closedBall (0 : ℂ) 1, SymmetricProductSpace.mk p = diskExtension u z →
      (∏ k, (φ w - φ (p k))) = h z * R p →
      G z 0 = h z * Φ (p, z) ∧ pairing (tv p) (G z) ≠ 0 := by
    intro p hpN hpr z hz hpz hval
    obtain ⟨a, ha, hGa⟩ := hGl z hz p hpz
    obtain ⟨hne', e, he, hep⟩ := hLp p hpN
    have htp : tv p ≠ 0 := tupleVec_ne_zero fun k => (hne' k).1
    have hpg : pairing (tv p) (G z) = a * e * pairing (tv p) (tv p) := by
      rw [hGa, hep]
      simp only [pairing, htv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    refine ⟨?_, ?_⟩
    · have h1 : pairing (tv p) (G z) / pairing (tv p) (tv p) = a * e := by
        rw [hpg, mul_div_assoc, div_self (pairing_self_ne_zero htp), mul_one]
      simp only [hΦ]
      rw [h1, hGa, hep, Pi.smul_apply, Pi.smul_apply, tupleVec_zero, Finset.prod_congr rfl fun k _ => hpr k, Finset.prod_mul_distrib, hval]
      simp only [smul_eq_mul]
      ring
    · rw [hpg]
      exact mul_ne_zero (mul_ne_zero ha he) (pairing_self_ne_zero htp)
  have hΦc : ContinuousAt Φ (p₀, z₀) := by
    have hGc : ContinuousAt (fun a : (Fin d → S) × ℂ => G a.2) (p₀, z₀) :=
      (hG.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hz₀) ball_subset_closedBall)).comp
        continuous_snd.continuousAt
    have htvc : ContinuousAt (fun a : (Fin d → S) × ℂ => tv a.1) (p₀, z₀) :=
      (continuous_tupleVec.continuousAt.comp (continuousAt_pi.2 fun k =>
        ContinuousAt.comp (g := fun p : Fin d → S => L k (p k))
          (f := fun a : (Fin d → S) × ℂ => a.1) ((hLc k).continuousAt (hN.mem_nhds hp₀N))
          continuous_fst.continuousAt))
    have hpair : ∀ f : (Fin d → S) × ℂ → Fin (d + 1) → ℂ, ContinuousAt f (p₀, z₀) →
        ContinuousAt (fun a => pairing (tv a.1) (f a)) (p₀, z₀) := fun f hf =>
      tendsto_finsetSum _ fun i _ => (continuous_conj.continuousAt.comp
        ((continuous_apply i).continuousAt.comp htvc)).mul
          ((continuous_apply i).continuousAt.comp hf)
    exact (((hpair _ hGc).div (hpair _ htvc) (pairing_self_ne_zero (tupleVec_ne_zero fun k =>
      ((hLp p₀ hp₀N).1 k).1))).mul (tendsto_finsetProd _ fun k _ =>
        ContinuousAt.comp (g := fun p : Fin d → S => r k (p k))
          (f := fun a : (Fin d → S) × ℂ => a.1) (hrc k) continuous_fst.continuousAt)).mul
      (ContinuousAt.comp (g := R) (f := fun a : (Fin d → S) × ℂ => a.1) hR
        continuous_fst.continuousAt)
  set c₀ := Φ (p₀, z₀) with hc₀
  have hc₀0 : c₀ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero
      (div_ne_zero (hsect p₀ hp₀N hloc.self_of_nhds.2 z₀ hz₀c hp₀ hprod₀).2
        (pairing_self_ne_zero (tupleVec_ne_zero fun k => ((hLp p₀ hp₀N).1 k).1)))
      (Finset.prod_ne_zero_iff.2 fun k _ => ?_)) hR0
    by_cases hk : p₀ k = w
    · simp only [hr, if_pos hk, hk, dslope_same, neg_ne_zero]
      exact hT0
    · simp only [hr, if_neg hk]
      exact div_ne_zero (fun e => hk (((hLp p₀ hp₀N).1 k).2 e)) (hne k hk)
  have hopen := MultiplicityUnique.isOpenMap_of_fibres
    (SymmetricProductSpace.isQuotientMap_mk (S := S) (d := d)) SymmetricProductSpace.mk_eq_mk_iff
  have hnear : ∀ e > 0, ∀ᶠ z in 𝓝 z₀, ∃ p, G z 0 = h z * Φ (p, z) ∧ ‖Φ (p, z) - c₀‖ < e := by
    intro e he
    have hΦe : {a | ‖Φ a - c₀‖ < e} ∈ 𝓝 (p₀, z₀) := by
      have := Metric.continuousAt_iff'.1 hΦc e he
      simp only [dist_eq_norm] at this
      exact this
    have hΦv := inter_mem hΦe hprod
    rw [nhds_prod_eq, mem_prod_iff] at hΦv
    obtain ⟨N₁, hN₁, Z₁, hZ₁, hsub⟩ := hΦv
    have hmem : SymmetricProductSpace.mk '' ({p | p ∈ N ∧ ∀ k, (L k (p k)).1 =
        r k (p k) * (φ w - φ (p k))} ∩ N₁) ∈ 𝓝 (diskExtension u z₀) := by
      rw [← hp₀]
      exact hopen.image_mem_nhds (inter_mem hloc hN₁)
    filter_upwards [hcu hmem, hZ₁, isOpen_ball.mem_nhds hz₀] with z hz1 hz2 hzb
    obtain ⟨p, ⟨⟨hpN, hpr⟩, hp1⟩, hqp⟩ := hz1
    obtain ⟨hlt, hpv⟩ := hsub (mk_mem_prod hp1 hz2)
    exact ⟨p, (hsect p hpN hpr z (ball_subset_closedBall hzb) hqp (hpv hqp)).1, hlt⟩
  have hh0 : h z₀ = 0 := by
    have := (hsect p₀ hp₀N hloc.self_of_nhds.2 z₀ hz₀c hp₀ hprod₀).1
    rw [h0] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hc₀0
  refine ⟨hh0, fun z => if h z = 0 then c₀ else G z 0 / h z, ?_, by simp [hh0, hc₀0], ?_⟩
  · rw [Metric.continuousAt_iff']
    intro e he
    filter_upwards [hnear e he] with z hz'
    obtain ⟨p, hp, hlt⟩ := hz'
    rw [dist_eq_norm, if_pos hh0]
    split_ifs with hz
    · simpa using he
    · rwa [hp, mul_div_cancel_left₀ _ hz]
  · filter_upwards [hnear 1 one_pos] with z hz'
    obtain ⟨p, hp, -⟩ := hz'
    split_ifs with hz
    · rw [hp, hz, zero_mul, zero_mul]
    · rw [mul_div_cancel₀ _ hz]


/-- At a point of the divisor of `w`, the section is, near the point of the disk, a function
complex differentiable there times a continuous function without a zero. -/
theorem exists_differentiable_factor
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {O : Set (SymmetricProductSpace S d)} (hO : IsOpen O)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ O, ∀ v : Fin d → ℂ, J s x v = Complex.I • v)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u) {G : ℂ → Fin (d + 1) → ℂ}
    (hG : ContinuousOn G (closedBall 0 1))
    (hGl : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ p, SymmetricProductSpace.mk p = diskExtension u z →
      ∃ a : ℂ, a ≠ 0 ∧ G z = a • coordVec w p)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (h0 : G z₀ 0 = 0) (hzO : diskExtension u z₀ ∈ O) :
    ∃ h c : ℂ → ℂ, AnalyticAt ℂ h z₀ ∧ h z₀ = 0 ∧ ContinuousAt c z₀ ∧ c z₀ ≠ 0 ∧
      ∀ᶠ z in 𝓝 z₀, G z 0 = h z * c z := by
  classical
  set x := diskExtension u z₀ with hx
  obtain ⟨hφm, hsrc⟩ := Classical.choose_spec
    (SymmetricProductSpace.exists_mem_maximalAtlas_forall_mem_source x)
  set φ := Classical.choose (SymmetricProductSpace.exists_mem_maximalAtlas_forall_mem_source x)
    with hφdef
  have hchart : ∀ s, chartAt (Fin d → ℂ) x s = SymmetricProductSpace.coefficients φ s :=
    fun s => rfl
  obtain ⟨p₀, hp₀⟩ := SymmetricProductSpace.mk_surjective x
  have hz₀c : z₀ ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz₀
  obtain ⟨p', hp', hk'⟩ : ∃ p, SymmetricProductSpace.mk p = x ∧ ∃ k, p k = w :=
    (apply_zero_eq_zero_iff w SymmetricProductSpace.mk_surjective (hGl z₀ hz₀c)).1 h0
  have hwφ : w ∈ φ.source := by
    obtain ⟨k, hk⟩ := hk'
    exact hsrc w (hp' ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, hk⟩)
  have hp₀φ : ∀ k, p₀ k ∈ φ.source := fun k =>
    hsrc _ (hp₀ ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩)
  -- the value at `w` of the polynomial of the tuple
  set h : ℂ → ℂ := fun z => (φ w) ^ d + ∑ i : Fin d,
    chartAt (Fin d → ℂ) x (diskExtension u z) i * (φ w) ^ (i : ℕ) with hh
  have hval : ∀ z p, SymmetricProductSpace.mk p = diskExtension u z →
      h z = ∏ k, (φ w - φ (p k)) := fun z p hp => by
    have he := SymmetricProductSpace.prod_sub_eq (fun k => φ (p k)) (φ w)
    rw [he]
    simp only [hh, hchart, ← hp]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [show (fun k => φ (p k)) = φ ∘ p from rfl, ← SymmetricProductSpace.map_mk,
      SymmetricProductSpace.coefficients_map]
    rfl
  have hcu : ContinuousAt (diskExtension u) z₀ :=
    (MultiplicityUnique.continuousOn_diskExtension u).continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds hz₀) ball_subset_closedBall)
  have han : AnalyticAt ℂ h z₀ := by
    have hev : ∀ᶠ z in 𝓝 z₀, z ∈ ball (0 : ℂ) 1 ∧ diskExtension u z ∈ O ∧
        diskExtension u z ∈ (chartAt (Fin d → ℂ) x).source :=
      (Filter.Eventually.and (isOpen_ball.mem_nhds hz₀) ((hcu.eventually (hO.mem_nhds hzO)).and
        (hcu.eventually ((chartAt (Fin d → ℂ) x).open_source.mem_nhds (mem_chart_source _ x)))))
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hev] with z hz
    have hd := StandardDisk.differentiableAt_chartAt_comp_of_eq hu hz.1
      (fun v => hJ _ (MultiplicityPositive.stripCoordinate_mem_Icc hz.1) _ hz.2.1 v) hz.2.2
    exact (differentiableAt_const _).add (DifferentiableAt.fun_sum fun i _ =>
      (differentiableAt_pi.1 hd i).mul_const _)
  obtain ⟨hh0, c, hc, hc0, heq⟩ := exists_factor_of_prod_eq hG hGl hz₀ h0 hφm hp₀ hp₀φ hwφ
    (R := fun _ => 1) continuousAt_const one_ne_zero (h := h)
    (Eventually.of_forall fun a ha => by rw [mul_one, hval a.2 a.1 ha])
  exact ⟨h, c, han, hh0, hc, hc0, heq⟩

/-- **Positivity.** If some holomorphic disk represents a class, for a path of almost complex
structures that is the complex structure on an open set containing the divisor of a point `w` off
the curves, then no multiplicity of the class at `w` is negative. -/
theorem nonneg_of_nonempty_unparametrizedModuli {a b : Fin d → Set S} (hwa : ∀ k, w ∉ a k)
    (hwb : ∀ k, w ∉ b k)
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {O : Set (SymmetricProductSpace S d)} (hO : IsOpen O)
    (hsub : SymmetricProductSpace.mk '' {p | ∃ k, p k = w} ⊆ O)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ O, ∀ v : Fin d → ℂ, J s x v = Complex.I • v)
    {x y : SymmetricProductSpace S d} {φ : WhitneyClass (torus a) (torus b) x y}
    (hne : (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ).Nonempty)
    {n : ℤ} (hn : HasClassMultiplicity SymmetricProductSpace.mk a b w φ n) : 0 ≤ n := by
  obtain ⟨O', u, ⟨-, hu, rfl, hol⟩, -⟩ := hne
  obtain ⟨v, hv, he, hvn⟩ := hn
  obtain ⟨G, hG, hGl, hwind⟩ := ClassMultiplicity.exists_section_hasWinding
    SymmetricProductSpace.isQuotientMap_mk SymmetricProductSpace.mk_eq_mk_iff hwa hwb
    ((WhitneyClass.mk_eq_mk_iff ⟨v, hv⟩ ⟨u, hu⟩).1 he) hvn
  have hzero : ∀ z ∈ closedBall (0 : ℂ) 1, G z 0 = 0 ↔
      diskExtension u z ∈ SymmetricProductSpace.mk '' {p | ∃ k, p k = w} := fun z hz => by
    rw [apply_zero_eq_zero_iff w SymmetricProductSpace.mk_surjective (hGl z hz)]
    exact ⟨fun ⟨p, hp, hk⟩ => ⟨p, hk, hp⟩, fun ⟨p, hk, hp⟩ => ⟨p, hp, hk⟩⟩
  have hbdry : ∀ z : ℂ, ‖z‖ = 1 → G z 0 ≠ 0 := fun z hz h => by
    have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    obtain ⟨p, ⟨k, hk⟩, hp⟩ := (hzero z hzb).1 h
    have hoff : ∀ {c : Fin d → Set S}, (∀ k, w ∉ c k) →
        diskExtension u z ∈ torus c → False := by
      rintro c hc ⟨p', hp', hq'⟩
      obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p' p).1 (hq'.trans hp.symm)
      exact hc (σ k) (hk ▸ hp' (σ k))
    rw [diskExtension, dif_pos hzb] at hoff
    rcases le_total 0 z.re with hre | hre
    · exact hoff hwa (hu.2.2.1 ⟨z, hzb⟩ hz hre)
    · exact hoff hwb (hu.2.2.2 ⟨z, hzb⟩ hz hre)
  have hzball : ∀ z ∈ closedBall (0 : ℂ) 1, G z 0 = 0 → z ∈ ball (0 : ℂ) 1 := fun z hz h =>
    mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun e => hbdry z e h)
  have hfac : ∀ z ∈ ball (0 : ℂ) 1, G z 0 = 0 → ∃ h c : ℂ → ℂ, AnalyticAt ℂ h z ∧ h z = 0 ∧
      ContinuousAt c z ∧ c z ≠ 0 ∧ ∀ᶠ w in 𝓝 z, G w 0 = h w * c w := fun z hz h =>
    exists_differentiable_factor hO hJ hol hG hGl hz h
      (hsub ((hzero z (ball_subset_closedBall hz)).1 h))
  have hgc : ContinuousOn (fun z => G z 0) (closedBall 0 1) :=
    (continuous_apply 0).comp_continuousOn hG
  -- the zeros are isolated
  have hisol : ∀ z ∈ ball (0 : ℂ) 1, G z 0 = 0 → ¬ ∀ᶠ w in 𝓝 z, G w 0 = 0 := by
    set U : Set ℂ := {z | ∀ᶠ w in 𝓝 z, G w 0 = 0} with hU
    intro z₀ hz₀ hz hz₀U
    have hball : ball (0 : ℂ) 1 ⊆ U := by
      refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset
        (isOpen_setOfPred_eventually_nhds) ⟨z₀, hz₀, hz₀U⟩ ?_
      rintro z ⟨hzcl, hzb⟩
      have hgz : G z 0 = 0 := by
        by_contra hne
        have h1 := (hgc.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hzb)
          ball_subset_closedBall)).eventually_ne hne
        obtain ⟨z', hz', hzU'⟩ := mem_closure_iff_nhds.1 hzcl _ h1
        exact hz' (show ∀ᶠ w in 𝓝 z', G w 0 = 0 from hzU').self_of_nhds
      obtain ⟨h, c, han, -, hc, hc0, heq⟩ := hfac z hzb hgz
      rcases han.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
      · filter_upwards [h0, heq] with w hw hw'
        rw [hw', hw, zero_mul]
      · exfalso
        have h1 : ∀ᶠ w in 𝓝 z, w ≠ z → G w 0 ≠ 0 := by
          filter_upwards [eventually_nhdsWithin_iff.1 h0, heq, hc.eventually_ne hc0]
            with w hw hw' hcw hne
          rw [hw']
          exact mul_ne_zero (hw hne) hcw
        obtain ⟨z', hz', hzU'⟩ := mem_closure_iff_nhds.1 hzcl _ h1
        rcases eq_or_ne z' z with rfl | hne
        · obtain ⟨z'', hz''1, hz''2, hz''3⟩ :=
            (((show ∀ᶠ w in 𝓝 z', G w 0 = 0 from hzU').filter_mono
                (nhdsWithin_le_nhds (s := {z'}ᶜ))).and
              (((show ∀ᶠ w in 𝓝 z', w ≠ z' → G w 0 ≠ 0 from h1).filter_mono
                (nhdsWithin_le_nhds (s := {z'}ᶜ))).and eventually_mem_nhdsWithin)).exists
          exact hz''2 hz''3 hz''1
        · exact hz' hne (show ∀ᶠ w in 𝓝 z', G w 0 = 0 from hzU').self_of_nhds
    have h1 : G 1 0 = 0 := by
      refine Set.EqOn.of_subset_closure (g := fun _ => (0 : ℂ))
        (fun z hz => (hball hz).self_of_nhds) hgc continuousOn_const ball_subset_closedBall
        (by rw [closure_ball _ one_ne_zero]) (mem_closedBall_zero_iff.2 (by simp))
    exact hbdry 1 (by simp) h1
  have hfin : {z ∈ closedBall (0 : ℂ) 1 | G z 0 = 0}.Finite := by
    refine (IsCompact.finite (isCompact_closedBall (0 : ℂ) 1 |>.of_isClosed_subset
      (hgc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton)
      inter_subset_left) ?_)
    rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
    rintro z ⟨hzc, hz⟩
    obtain ⟨h, c, han, -, hc, hc0, heq⟩ := hfac z (hzball z hzc hz) hz
    rcases han.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
    · refine absurd ?_ (hisol z (hzball z hzc hz) hz)
      filter_upwards [h0, heq] with w hw hw'
      rw [hw', hw, zero_mul]
    · rw [inf_principal_eq_bot]
      filter_upwards [h0, heq.filter_mono nhdsWithin_le_nhds,
        (hc.eventually_ne hc0).filter_mono nhdsWithin_le_nhds] with w hw hw' hcw hmem
      exact mul_ne_zero hw hcw (hw' ▸ hmem.2)
  have hcard := ModelDisk.card_le_of_hasWinding (G := fun z => G z 0) (Z := hfin.toFinset) hgc
    (fun z hz => by simp [mem_closedBall_zero_iff.1 hz]) (fun z hz => ?_) hwind
  · exact le_trans (Int.natCast_nonneg _) hcard
  · obtain ⟨hzc, hz0⟩ := hfin.mem_toFinset.1 hz
    refine ⟨mem_ball_zero_iff.1 (hzball z hzc hz0), ?_⟩
    obtain ⟨h, c, han, hh0, hc, hc0, heq⟩ := hfac z (hzball z hzc hz0) hz0
    have hord : ¬ ∀ᶠ w in 𝓝 z, h w = 0 := fun h0 => hisol z (hzball z hzc hz0) hz0 (by
      filter_upwards [h0, heq] with w hw hw'
      rw [hw', hw, zero_mul])
    obtain ⟨k, e, he, he0, hpow⟩ := han.exists_eventuallyEq_pow_smul_nonzero_iff.2 hord
    refine ⟨k, fun w => e w * c w, ?_, he.continuousAt.mul hc, mul_ne_zero he0 hc0, ?_⟩
    · refine Nat.pos_of_ne_zero fun hk => he0 ?_
      have := hpow.self_of_nhds
      simpa [hk, hh0] using this.symm
    · filter_upwards [hpow, heq] with w hw hw'
      rw [hw', hw, smul_eq_mul, mul_assoc]

end Positivity

end HeegaardFloer
