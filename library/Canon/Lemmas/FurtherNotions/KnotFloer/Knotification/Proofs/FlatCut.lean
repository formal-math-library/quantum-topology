/-
Splittings of three-manifolds which are a coordinate in given balls.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Germ
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Scaling
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Swept.Normalise

/-!
# Splittings which are a coordinate in given balls

If a splitting set of a Morse function on a closed three-manifold is a half-space in two balls, the
function and the cut may be chosen as the first coordinate near the centres of both.  So a
one-handle can be attached there.

## Main results

* `FurtherNotions.KnotFloer.exists_isSplitting_eq_coord_balls`: the splitting.
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherNotions.KnotFloer

open Canon HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A regular function whose negative side is that of the first coordinate has the sign of the
coordinate, and increases with it where it vanishes. -/
private theorem pos_iff_of_side {F : E3 → ℝ} {p : E3} (hF : DifferentiableAt ℝ F p)
    (hreg : F p = 0 → fderiv ℝ F p ≠ 0) (hside : ∀ᶠ q in 𝓝 p, F q < 0 ↔ q 0 < 0) :
    (0 < F p ↔ 0 < p 0) ∧ (p 0 = 0 → 0 < fderiv ℝ F p (EuclideanSpace.single 0 1)) := by
  set v₀ : E3 := EuclideanSpace.single 0 1
  have hv₀ : v₀ 0 = 1 := by simp [v₀]
  have hp := hside.self_of_nhds
  have htend : ∀ v : E3, Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) := fun v =>
    (by fun_prop : Continuous fun t : ℝ => p + t • v).tendsto' 0 p (by simp)
  have hzero : p 0 = 0 → F p = 0 := fun h0 => by
    refine le_antisymm ?_ (not_lt.1 fun h => (hp.1 h).ne h0)
    refine le_of_tendsto ((hF.continuousAt.tendsto.comp (htend v₀)).mono_left
      (nhdsWithin_le_nhds (s := Iio 0))) ?_
    filter_upwards [((htend v₀).eventually hside).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht (ht0 : t < 0)
    exact (ht.2 (by simpa [h0, hv₀] using ht0)).le
  have hiff : F p = 0 → p 0 = 0 := fun h0 => by
    refine le_antisymm (not_lt.1 fun h => hreg h0 (IsLocalMin.fderiv_eq_zero ?_))
      (not_lt.1 fun h => (hp.2 h).ne h0)
    filter_upwards [hside, ((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).continuous.tendsto p).eventually
      (lt_mem_nhds h)] with q hq hq0
    exact h0.trans_le (not_lt.1 fun h' => (hq.1 h').not_gt hq0)
  refine ⟨⟨fun h => lt_of_le_of_ne (not_lt.1 fun h' => (hp.2 h').not_gt h) fun h' =>
    h.ne' (hzero h'.symm), fun h => lt_of_le_of_ne (not_lt.1 fun h' => (hp.1 h').not_gt h) fun h' =>
    h.ne' (hiff h'.symm)⟩, fun h0 => ?_⟩
  have hF0 := hzero h0
  have hnn : ∀ v : E3, 0 ≤ v 0 → 0 ≤ fderiv ℝ F p v := fun v hv => by
    have hd : HasDerivAt (fun t : ℝ => F (p + t • v)) (fderiv ℝ F p v) 0 :=
      hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p) (by simp)
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono (s := Ioi (0 : ℝ)) 0 fun t ht => ne_of_gt ht)) ?_
    filter_upwards [((htend v).eventually hside).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    have h1 : 0 ≤ F (p + t • v) := not_lt.1 fun h => (ht.1 h).not_ge (by
      simpa [h0] using mul_nonneg ht0.le hv)
    rw [slope_def_field, zero_smul, add_zero, hF0, sub_zero, sub_zero]
    exact div_nonneg h1 ht0.le
  refine lt_of_le_of_ne (hnn v₀ (by simp [hv₀])) fun he => hreg hF0 (ContinuousLinearMap.ext
    fun v => ?_)
  have h1 : ∀ u : E3, u 0 = 0 → fderiv ℝ F p u = 0 := fun u hu =>
    le_antisymm (by simpa using hnn (-u) (by simp [hu])) (hnn u hu.ge)
  have h2 := h1 (v - v 0 • v₀) (by simp [hv₀])
  rwa [map_sub, map_smul, ← he, smul_zero, sub_zero] at h2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- A regular function whose negative side is a half-space in a ball may be chosen as the first
coordinate near the centre. -/
private theorem exists_eq_coord_ball {k : M → ℝ} (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hreg : ∀ x, k x = 0 → ¬IsCriticalPoint (𝓡 3) k x) {b : E3 → M}
    (hb : ContMDiffOn (𝓡 3) (𝓡 3) ∞ b (ball 0 1)) (hinj : InjOn b (ball 0 1))
    (hbij : ∀ y ∈ ball 0 1, Bijective (mfderiv (𝓡 3) (𝓡 3) b y))
    (hside : ∀ y ∈ ball 0 1, k (b y) < 0 ↔ y 0 < 0) :
    ∃ k' : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k' ∧ (∀ x, k' x < 0 ↔ k x < 0) ∧
      (∀ x, k' x = 0 → ¬IsCriticalPoint (𝓡 3) k' x) ∧ (∀ y ∈ ball 0 (1 / 4), k' (b y) = y 0) ∧
        ∀ x ∉ b '' ball 0 1, k' x = k x := by
  obtain ⟨ψ, hψ, hsrc, htgt, hval, hsymm⟩ := exists_chart_of_injOn isOpen_ball hb hinj hbij
  let β : ContDiffBump (0 : E3) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hβs : ∀ y ∉ closedBall (0 : E3) (1 / 2), β y = 0 := fun y hy =>
    notMem_support.1 fun h => hy (ball_subset_closedBall (β.support_eq ▸ h))
  set F : E3 → ℝ := k ∘ b
  have hF : ContDiffOn ℝ ∞ F (ball 0 1) :=
    contMDiffOn_iff_contDiffOn.1 (hk.comp_contMDiffOn hb)
  have hFd : ∀ y ∈ ball (0 : E3) 1, DifferentiableAt ℝ F y := fun y hy =>
    (hF.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hy)
  set E : E3 → ℝ := fun y => β y * (y 0 - F y)
  have hE : ContDiffOn ℝ ∞ E (ball 0 1) :=
    β.contDiff.contDiffOn.mul (((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).contDiff.contDiffOn).sub hF)
  set D : M → ℝ := ψ.source.indicator fun x => E (ψ x)
  have hsub : closedBall (0 : E3) (1 / 2) ⊆ ψ.target := by
    rw [htgt]
    exact closedBall_subset_ball (by norm_num)
  have hD : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ D :=
    (contMDiff_indicator_chart (n := 2) hψ (X := fun q => E q.2)
      (hE.comp contDiff_snd.contDiffOn fun q hq => htgt ▸ hq.2) (isCompact_closedBall 0 (1 / 2))
      hsub fun _ y _ hy => by simp only [E, hβs y hy, zero_mul]).comp
        ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  have hDb : ∀ y ∈ ball (0 : E3) 1, D (b y) = E y := fun y hy => by
    rw [show D (b y) = E (ψ (b y)) from indicator_of_mem (hsrc ▸ mem_image_of_mem b hy) _,
      hval y hy]
  have hD0 : ∀ x ∉ b '' ball 0 1, D x = 0 := fun x hx => indicator_of_notMem (hsrc ▸ hx) _
  have hev : ∀ x ∉ b '' ball 0 1, (fun z => k z + D z) =ᶠ[𝓝 x] k := fun x hx => by
    have hc : IsClosed (b '' closedBall 0 (1 / 2)) :=
      ((isCompact_closedBall _ _).image_of_continuousOn
        (hb.continuousOn.mono (htgt ▸ hsub))).isClosed
    filter_upwards [hc.isOpen_compl.mem_nhds fun h => hx (image_mono (htgt ▸ hsub) h)] with z hz
    by_cases hzs : z ∈ b '' ball 0 1
    · obtain ⟨y, hy, rfl⟩ := hzs
      simp only [hDb y hy, E, hβs y fun h => hz (mem_image_of_mem b h), zero_mul, add_zero]
    · rw [hD0 z hzs, add_zero]
  have hFs : ∀ y ∈ ball (0 : E3) 1, (0 < F y ↔ 0 < y 0) ∧
      (y 0 = 0 → 0 < fderiv ℝ F y (EuclideanSpace.single 0 1)) := fun y hy =>
    pos_iff_of_side (hFd y hy) (fun h0 h => hreg _ h0
      ((isCriticalPoint_iff_of_param isOpen_ball hb hinj hbij hk hy).2 h))
      (eventually_of_mem (isOpen_ball.mem_nhds hy) hside)
  have hsign : ∀ y ∈ ball (0 : E3) 1, (k (b y) + D (b y) < 0 ↔ y 0 < 0) ∧
      (k (b y) + D (b y) = 0 → y 0 = 0) := fun y hy => by
    have h1 : 0 ≤ β y := β.nonneg
    have h2 : β y ≤ 1 := β.le_one
    have h3 := (hFs y hy).1
    have h4 : F y < 0 ↔ y 0 < 0 := hside y hy
    rw [hDb y hy, show k (b y) + E y = (1 - β y) * F y + β y * y 0 by
      simp only [E, F, comp_apply]; ring]
    rcases lt_trichotomy (y 0) 0 with h | h | h
    · have : (1 - β y) * F y + β y * y 0 < 0 := convex_Iio (0 : ℝ) (mem_Iio.2 (h4.2 h))
        (mem_Iio.2 h) (sub_nonneg.2 h2) h1 (by ring)
      exact ⟨iff_of_true this h, fun h' => absurd h' this.ne⟩
    · have h5 : F y = 0 := le_antisymm (not_lt.1 fun h' => (h3.1 h').ne' h)
        (not_lt.1 fun h' => (h4.1 h').ne h)
      simp [h, h5]
    · have : 0 < (1 - β y) * F y + β y * y 0 := convex_Ioi (0 : ℝ) (mem_Ioi.2 (h3.2 h))
        (mem_Ioi.2 h) (sub_nonneg.2 h2) h1 (by ring)
      exact ⟨iff_of_false this.not_gt h.not_gt, fun h' => absurd h' this.ne'⟩
  refine ⟨k + D, hk.add hD, fun x => ?_, fun x hx => ?_, fun y hy => ?_,
    fun x hx => by rw [Pi.add_apply, hD0 x hx, add_zero]⟩
  · by_cases hx : x ∈ b '' ball 0 1
    · obtain ⟨y, hy, rfl⟩ := hx
      exact (hsign y hy).1.trans (hside y hy).symm
    · rw [Pi.add_apply, hD0 x hx, add_zero]
  · by_cases hxs : x ∈ b '' ball 0 1
    · obtain ⟨y, hy, rfl⟩ := hxs
      have hy0 := (hsign y hy).2 hx
      have hF0 : F y = 0 := le_antisymm (not_lt.1 fun h' => ((hFs y hy).1.1 h').ne' hy0)
        (not_lt.1 fun h' => ((hside y hy).1 h').ne hy0)
      rw [isCriticalPoint_iff_of_param isOpen_ball hb hinj hbij (hk.add hD) hy]
      intro hc
      have hev' : (k + D) ∘ b =ᶠ[𝓝 y] fun q => F q + β q * (q 0 - F q) :=
        eventually_of_mem (isOpen_ball.mem_nhds hy) fun q hq => congrArg (F q + ·) (hDb q hq)
      have hd := (hFd y hy).hasFDerivAt
      have hp : HasFDerivAt (fun q : E3 => q 0) (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) y :=
        (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).hasFDerivAt
      have hβd := (β.contDiff (n := 1)).differentiable one_ne_zero y |>.hasFDerivAt
      have h1 := DFunLike.congr_fun (((hd.add (hβd.mul (hp.sub hd))).congr_of_eventuallyEq
        hev').fderiv.symm.trans hc) (EuclideanSpace.single 0 1)
      have h2 : 0 < (1 - β y) * fderiv ℝ F y (EuclideanSpace.single 0 1) + β y * 1 :=
        convex_Ioi (0 : ℝ) (mem_Ioi.2 ((hFs y hy).2 hy0)) (mem_Ioi.2 one_pos)
          (sub_nonneg.2 β.le_one) β.nonneg (by ring)
      simp [hy0, hF0] at h1
      linarith
    · rw [Pi.add_apply, hD0 x hxs, add_zero] at hx
      exact fun hc => hreg x hx ((isCriticalPoint_iff_of_eventuallyEq (hev x hxs)).1 hc)
  · have hy1 : y ∈ ball (0 : E3) 1 := ball_subset_ball (by norm_num) hy
    have h1 : β y = 1 := β.one_of_mem_closedBall (ball_subset_closedBall hy)
    simp only [Pi.add_apply, hDb y hy1, E, h1, F, comp_apply]
    ring

variable [CompactSpace M]

/-- **Splittings which are a coordinate in two balls.**  If a splitting set is a half-space in two
disjoint balls, it is that of a Morse function which, as its cut, is the first coordinate near the
centres of both, up to a constant. -/
theorem exists_isSplitting_eq_coord_balls {f₀ : M → ℝ} {U : Set M}
    (hf₀ : IsMorseFunction (𝓡 3) f₀) (hU : IsSplittingSet f₀ U)
    {b : Bool → EuclideanSpace ℝ (Fin 3) → M}
    (hb : ∀ j, ContMDiffOn (𝓡 3) (𝓡 3) ∞ (b j) (ball 0 1)) (hinj : ∀ j, InjOn (b j) (ball 0 1))
    (hbij : ∀ j, ∀ y ∈ ball 0 1, Bijective (mfderiv (𝓡 3) (𝓡 3) (b j) y))
    (hdis : Disjoint (b true '' ball 0 1) (b false '' ball 0 1))
    (hside : ∀ j, ∀ y ∈ ball 0 1, b j y ∈ U ↔ y 0 < 0) :
    ∃ (f k : M → ℝ) (X : M → EuclideanSpace ℝ (Fin 3)) (c : ℝ), ∃ r ∈ Ioc (0 : ℝ) 1,
      IsMorseFunction (𝓡 3) f ∧ IsSplitting f X k ∧ {x | k x < 0} = U ∧
        ∀ j, ∀ y ∈ ball 0 r, f (b j y) = y 0 + c ∧ k (b j y) = y 0 := by
  have hU' := hU
  obtain ⟨X₀, h₀, hs₀, rfl⟩ := hU'
  obtain ⟨k₁, hk₁, hneg₁, hreg₁, hlin₁, -⟩ := exists_eq_coord_ball hs₀.cut.contMDiff
    (fun x hx hc => (hs₀.cut.pos x hx).ne' (DFunLike.congr_fun hc.2 (X₀ x))) (hb true) (hinj true)
    (hbij true) (hside true)
  obtain ⟨k, hk, hneg, hreg, hlin, hfix⟩ := exists_eq_coord_ball hk₁ hreg₁ (hb false) (hinj false)
    (hbij false) fun y hy => (hneg₁ _).trans (hside false y hy)
  have hset : {x | k x < 0} = {x | h₀ x < 0} := Set.ext fun x => (hneg x).trans (hneg₁ x)
  have hkb : ∀ j, ∀ y ∈ ball (0 : E3) (1 / 4), k (b j y) = y 0 := fun j y hy => by
    cases j
    · exact hlin y hy
    · rw [hfix _ fun h => disjoint_left.1 hdis
        (mem_image_of_mem _ (ball_subset_ball (by norm_num) hy)) h, hlin₁ y hy]
  obtain ⟨d, hd⟩ := exists_isSplittingSet_eq_add hf₀ hU hk hset hreg isClosed_empty
    (empty_subset _)
  obtain ⟨f, hf, ⟨X, h, hs, hh⟩, -, hfk⟩ := hd d le_rfl
  have hsplit : IsSplitting f X k := ⟨hs.pseudoGradient, ⟨hk, fun x hx => ?_⟩, fun p hp =>
    (Set.ext_iff.1 (hset.trans hh.symm) p).trans (hs.neg_iff p hp)⟩
  · have hball : ∀ j, ∀ᶠ y in 𝓝 (0 : E3), f (b j y) = k (b j y) + d := fun j =>
      ((hb j).continuousOn.continuousAt (ball_mem_nhds 0 one_pos)).eventually
        (hfk _ (hkb j 0 (mem_ball_self (by norm_num))))
    obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1 ((hball true).and (hball false))
    refine ⟨f, k, X, d, min r (1 / 4), ⟨lt_min hr (by norm_num),
      (min_le_right _ _).trans (by norm_num)⟩, hf, hsplit, hset, fun j y hy => ?_⟩
    have h1 := hkb j y (ball_subset_ball (min_le_right _ _) hy)
    have h2 := hrs y (ball_subset_ball (min_le_left _ _) hy)
    refine ⟨?_, h1⟩
    rw [← h1]
    cases j
    exacts [h2.2, h2.1]
  · have hdf : differential (𝓡 3) 𝓘(ℝ, ℝ) f x = differential (𝓡 3) 𝓘(ℝ, ℝ) k x :=
      (hfk x hx).mfderiv_eq.trans (((hk.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.add
        (hasMFDerivAt_const d x)).mfderiv.trans (add_zero _))
    rw [← hdf]
    exact hs.pseudoGradient.pos x fun hc => hreg x hx
      ⟨hk.mdifferentiableAt (by simp), hdf.symm.trans hc.2⟩

end FurtherNotions.KnotFloer

end
