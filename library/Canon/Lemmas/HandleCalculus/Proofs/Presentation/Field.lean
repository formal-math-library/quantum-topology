/-
The field of a presentation.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.BaseField
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Coefficient
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Side
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits

/-!
# The field of a presentation

The base field, changed below a cut near the boundary of the hollow ball and above one near that
of the second, with a large multiple of the closing field added on the closing set between them,
has in every piece of the presentation the rates from which its orbits can be followed.

## Main definitions

* `HandleCalculus.Presentation.Data.Model`.

## Main results

* `HandleCalculus.Presentation.Data.exists_model`.
-/

noncomputable section

open Set Metric Filter Function Canon
open scoped Manifold ContDiff Topology
open Kirby (secondCoord hollowBall IsDotConfiguration)
open HandleCalculus.HollowModel (hollowFun mem_hollowBall_iff openHollow barrier
  contDiff_hollowFun)
open HandleCalculus.HollowCut (cutFun IsCutData)

namespace HandleCalculus.Presentation

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {o : Manifold.Orientation (𝓡 4) M} {m k : ℕ}
  {t : Fin m → Circle × closedBall (0 : ℂ) 1 → S3} {c : Fin k → ℂ} {ε : ℝ}

/-- The radii, the field with its flow, the two cuts and the functions below and above them, with
the rates of the field in the pieces of the presentation. -/
structure Data.Model (D : Data M o t c ε) where
  /-- The first radius of a bump. -/
  μ : ℝ
  /-- The second radius of a bump. -/
  ν : ℝ
  /-- The radius of the sphere. -/
  ρ : ℝ
  /-- The linear term of the barrier. -/
  ℓ : E4 →L[ℝ] ℝ
  /-- The first radius of a bump at the top. -/
  μ' : ℝ
  /-- The second radius of a bump at the top. -/
  ν' : ℝ
  /-- The radius of the sphere at the top. -/
  ρ' : ℝ
  /-- The linear term of the barrier at the top. -/
  ℓ' : E4 →L[ℝ] ℝ
  /-- The field. -/
  X : M → E4
  /-- Its flow. -/
  φ : ℝ → M → M
  /-- The lower cut. -/
  low : M → ℝ
  /-- The function below the lower cut. -/
  lowFun : M → ℝ
  /-- The upper cut. -/
  high : M → ℝ
  /-- The function above the upper cut. -/
  highFun : M → ℝ
  /-- A neighbourhood of the middle. -/
  timeNhds : Set M
  /-- A function rising on the middle. -/
  time : M → ℝ
  isCutData : IsCutData c ε μ ν ρ
  isCutData' : IsCutData D.c' D.ε' μ' ν' ρ'
  near : ∀ l, ‖c l / ρ - c l‖ < ε
  contMDiff_X : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M)
  isFlow : IsFlowOf φ X
  isFlowCut_low : IsFlowCut X low
  isFlowCut_high : IsFlowCut X high
  contMDiff_lowFun : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ lowFun
  contMDiff_highFun : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ highFun
  low_set : {x | low x ≤ 0} = D.g '' {q | cutFun c μ ν ρ q ≤ 0}
  low_level : {x | low x = 0} = D.g '' {q | cutFun c μ ν ρ q = 0}
  low_eventuallyEq : ∀ q, cutFun c μ ν ρ q ≤ 0 →
    (fun p => low (D.g p)) =ᶠ[𝓝 q] cutFun c μ ν ρ
  high_set : {x | 0 ≤ high x} = D.k '' {q | cutFun D.c' μ' ν' ρ' q ≤ 0}
  high_level : {x | high x = 0} = D.k '' {q | cutFun D.c' μ' ν' ρ' q = 0}
  lowFun_zero : ∀ x ∉ D.g '' openHollow c ε, lowFun x = 0
  highFun_zero : ∀ x ∉ D.k '' openHollow D.c' D.ε', highFun x = 0
  low_pos : ∀ x, low x ≤ 0 → ¬IsCriticalPoint (𝓡 4) lowFun x →
    0 < differential (𝓡 4) 𝓘(ℝ, ℝ) lowFun x (X x)
  low_crit : ∀ x, low x ≤ 0 → IsCriticalPoint (𝓡 4) lowFun x →
    low x < 0 ∧ X x = 0 ∧ IsNondegenerateCriticalPoint (𝓡 4) lowFun x ∧
      (∃ i, i ≤ 1 ∧ IsLinearZero X x i) ∧
      ∀ᶠ y in 𝓝[≠] x, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) lowFun y (X y)
  high_pos : ∀ x, 0 ≤ high x → ¬IsCriticalPoint (𝓡 4) highFun x →
    0 < differential (𝓡 4) 𝓘(ℝ, ℝ) highFun x (X x)
  high_crit : ∀ x, 0 ≤ high x → IsCriticalPoint (𝓡 4) highFun x →
    0 < high x ∧ X x = 0 ∧ IsNondegenerateCriticalPoint (𝓡 4) highFun x ∧
      (∃ i, 3 ≤ i ∧ IsLinearZero X x i) ∧
      ∀ᶠ y in 𝓝[≠] x, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) highFun y (X y)
  ball_pos : ∀ p ∈ hollowBall (range c) ε, ∀ a, hollowFun c ε a p = 0 →
    0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (D.ballFun a) (D.g p) (X (D.g p))
  top_neg : ∀ p ∈ hollowBall (range D.c') D.ε', ∀ a, hollowFun D.c' D.ε' a p = 0 →
    differential (𝓡 4) 𝓘(ℝ, ℝ) (D.topFun a) (D.k p) (X (D.k p)) < 0
  barrier_pos : ∀ q ∈ openHollow c ε, 0 ≤ cutFun c μ ν ρ q →
    0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (barrier c ε ℓ ∘ D.ginv) (D.g q) (X (D.g q))
  barrier_neg : ∀ q ∈ openHollow D.c' D.ε', 0 ≤ cutFun D.c' μ' ν' ρ' q →
    differential (𝓡 4) 𝓘(ℝ, ℝ) (barrier D.c' D.ε' ℓ' ∘ D.kinv) (D.k q) (X (D.k q)) < 0
  eq_pure : ∀ j, ∀ q ∈ Data.pureBox,
    X (D.η j q) = differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (D.η j) q (-q.1, q.2)
  core_neg : ∀ j, ∀ q ∈ bidisc, 1 / 2 ≤ ‖q.1‖ → ‖q.2‖ ≤ 1 / 2 →
    differential (𝓡 4) 𝓘(ℝ, ℝ) (D.coreFun j) (D.η j q) (X (D.η j q)) < 0
  side_pos : ∀ j, ∀ q ∈ bidisc, 1 / 4 ≤ ‖q.2‖ →
    0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (D.sideFun j) (D.η j q) (X (D.η j q))
  shell_pos : ∀ q ∈ hollowBall (range c) ε, ρ ≤ ‖q‖ → (∀ l, ν ≤ ‖secondCoord q - c l‖ ^ 2) →
    0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (D.ballFun none) (D.g q) (X (D.g q))
  exists_clearance : ∃ σ, ν ≤ σ ∧ (∀ l, ε + (1 - ρ) * ‖c l‖ < √σ) ∧
    (∀ j p l, σ ≤ ‖secondCoord (t j p : E4) - c l‖ ^ 2) ∧
    ∀ q ∈ hollowBall (range c) ε, ρ ≤ ‖q‖ → ∀ l, ‖secondCoord q - c l‖ ^ 2 = σ →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (D.ballFun (some l)) (D.g q) (X (D.g q))
  isOpen_timeNhds : IsOpen timeNhds
  middle_subset : D.middle ⊆ timeNhds
  contMDiffOn_time : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) 1 time timeNhds
  time_pos : ∀ x ∈ D.middle, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) time x (X x)

/-- Between two positive rates every mixture is positive. -/
private theorem mix_pos {a b N s : ℝ} (ha : 0 < a) (hb : 0 < a + N * b) (h0 : 0 ≤ s)
    (h1 : s ≤ 1) : 0 < a + N * s * b := by
  rcases le_total 0 (N * b) with h | h
  · nlinarith [mul_nonneg h0 h]
  · nlinarith [mul_le_mul_of_nonpos_right h1 h]

/-- Near every point a rate is positive on a closed set, if it is there at the point. -/
private theorem eventually_rate_pos {V : M → E4}
    (hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) M))
    {O S : Set M} {f : M → ℝ} (hO : IsOpen O) (hS : IsClosed S) (hSO : S ⊆ O)
    (hf : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) 1 f O) {x : M}
    (hx : x ∈ S → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) f x (V x)) :
    ∀ᶠ y in 𝓝 x, y ∈ S → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) f y (V y) := by
  by_cases h : x ∈ S
  · exact (continuousAt_const.eventually_lt ((continuousOn_rate hV hO hf).continuousAt
      (hO.mem_nhds (hSO h))) (hx h)).mono fun y hy _ => hy
  · exact (hS.isOpen_compl.eventually_mem h).mono fun y hy hy' => absurd hy' hy

/-- Off the open ball of the radius of the sphere the cut is not negative. -/
private theorem cutFun_nonneg_of_le {μ ν ρ : ℝ} (h : IsCutData c ε μ ν ρ) {q : E4}
    (hq : ρ ≤ ‖q‖) : 0 ≤ cutFun c μ ν ρ q := not_lt.1 fun hlt => by
  have hcont : Continuous fun s : ℝ => cutFun c μ ν ρ ((1 + s) • q) :=
    HollowCut.contDiff_cutFun.continuous.comp (by fun_prop)
  obtain ⟨s, hs, hs0⟩ := (((hcont.continuousAt (x := 0)).eventually_lt continuousAt_const
    (by simpa using hlt)).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) |>.and
      self_mem_nhdsWithin).exists
  have h1 := (h.norm_le_of_le hs.le).1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [show (0 : ℝ) < s from hs0])] at h1
  have hs0 : (0 : ℝ) < s := hs0
  have hmul : 0 < s * ρ := mul_pos hs0 h.pos
  nlinarith [mul_le_mul_of_nonneg_left hq hs0.le]

variable [T2Space M]

/-- Near a point every shell point of a hollow ball has positive barrier rate, if at the point
itself the active defining functions of the boundary have. -/
private theorem eventually_barrier_pos {k : ℕ} {c : Fin k → ℂ} {ε : ℝ} (hε : 0 < ε)
    {g : E4 → M} {U : Set E4} {e : M → E4}
    (hg : IsInverseNhds 4 g (hollowBall (range c) ε) U e) (ℓ : E4 →L[ℝ] ℝ) {V : M → E4}
    (hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) M))
    {x : M} (hx : ∀ p ∈ hollowBall (range c) ε, g p = x → p ∉ openHollow c ε ∧
      ∀ a, hollowFun c ε a p = 0 → 0 < fderiv ℝ (hollowFun c ε a) p (hg.pull V p)) :
    ∀ᶠ y in 𝓝 x, ∀ q ∈ openHollow c ε, g q = y →
      0 < fderiv ℝ (barrier c ε ℓ) q (hg.pull V q) := by
  have hWH : openHollow c ε ⊆ hollowBall (range c) ε := fun q hq =>
    (mem_hollowBall_iff hε).2 fun a => (hq a).le
  have hK : IsCompact (g '' hollowBall (range c) ε) :=
    (Kirby.isCompact_hollowBall _ _).image_of_continuousOn
      (hg.contMDiffOn.continuousOn.mono hg.subset)
  by_cases hxH : x ∈ g '' hollowBall (range c) ε
  · obtain ⟨p, hp, rfl⟩ := hxH
    obtain ⟨hno, hact⟩ := hx p hp rfl
    obtain ⟨a, ha⟩ : ∃ a, hollowFun c ε a p = 0 := by
      by_contra hne
      push Not at hne
      exact hno fun a => ((mem_hollowBall_iff hε).1 hp a).lt_of_ne (hne a)
    have hev := HollowModel.eventually_barrier_rate_pos (ℓ := ℓ) hε
      ((hg.continuousOn_pull hV).mono hg.subset) hp ha hact
    rw [eventually_nhdsWithin_iff] at hev
    have hpU := hg.subset hp
    have he : ContinuousAt e (g p) :=
      (hg.contMDiffOn_inv.continuousOn _ (mem_image_of_mem g hpU)).continuousAt
        (hg.isOpen_image.mem_nhds (mem_image_of_mem g hpU))
    filter_upwards [he.eventually (by rw [hg.leftInvOn hpU]; exact hev)] with y hy q hq hqy
    rw [← hqy, hg.leftInvOn (hg.subset (hWH hq))] at hy
    exact hy hq
  · filter_upwards [hK.isClosed.isOpen_compl.eventually_mem hxH] with y hy q hq hqy
    exact absurd ⟨q, hWH hq, hqy⟩ hy

namespace Data

variable [CompactSpace M] (D : Data M o t c ε)

/-- The field of a presentation. -/
theorem exists_model : Nonempty D.Model := by
  classical
  obtain ⟨V, hV⟩ := D.exists_baseField
  obtain ⟨N, Oτ, τ, hN, hOτ, hmidτ, hτ, hτpos⟩ := D.exists_coefficient hV.contMDiff
  set V₁ : M → E4 := fun x => V x + N • D.Θ x
  have hV₁ : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      fun x => (⟨x, V₁ x⟩ : TangentBundle (𝓡 4) M) :=
    hV.contMDiff.add_section D.contMDiff_Θ.const_smul_section
  set H := hollowBall (range c) ε
  set H' := hollowBall (range D.c') D.ε'
  set g := D.ginv_spec
  set k' := D.kinv_spec
  have hε := D.config.2.1
  have hε' := D.config'.2.1
  have hgc : ContinuousOn D.g H := g.contMDiffOn.continuousOn.mono g.subset
  have hkc : ContinuousOn D.k H' := k'.contMDiffOn.continuousOn.mono k'.subset
  have hneg : ∀ (u : M → ℝ) x (v : E4), differential (𝓡 4) 𝓘(ℝ, ℝ) (-u) x v =
      -differential (𝓡 4) 𝓘(ℝ, ℝ) u x v := fun u x v => DFunLike.congr_fun mfderiv_neg v
  have hballd : ∀ p ∈ H, ∀ a (W : M → E4),
      differential (𝓡 4) 𝓘(ℝ, ℝ) (D.ballFun a) (D.g p) (W (D.g p)) =
        fderiv ℝ (hollowFun c ε a) p (g.pull W p) := fun p hp a W => D.differential_ballFun hp a _
  have htopd : ∀ p ∈ H', ∀ a (W : M → E4),
      differential (𝓡 4) 𝓘(ℝ, ℝ) (D.topFun a) (D.k p) (W (D.k p)) =
        fderiv ℝ (hollowFun D.c' D.ε' a) p (k'.pull W p) := fun p hp a W =>
    k'.differential_comp (k'.subset hp) ((contDiff_hollowFun a).differentiable (by simp) _) _
  have hadd : ∀ (f : M → ℝ) x, differential (𝓡 4) 𝓘(ℝ, ℝ) f x (V₁ x) =
      differential (𝓡 4) 𝓘(ℝ, ℝ) f x (V x) + N * differential (𝓡 4) 𝓘(ℝ, ℝ) f x (D.Θ x) :=
    fun f x => by simp [V₁]
  -- on the discs both fields point into them
  have hdisc : ∀ l, ∀ p ∈ H, hollowFun c ε (some l) p = 0 →
      0 < fderiv ℝ (hollowFun c ε (some l)) p (g.pull V p) ∧
        0 < fderiv ℝ (hollowFun c ε (some l)) p (g.pull V₁ p) := fun l p hp hl => by
    have h1 := hV.ball_pos p hp _ hl
    have h2 := D.ball_rate_nonneg hp hl (D.disc_mem_C hp
      (((sq_eq_sq₀ (norm_nonneg _) hε.le).1 (sub_eq_zero.1 hl).symm)))
    rw [← hballd p hp _ V, ← hballd p hp _ V₁, hadd]
    exact ⟨h1, add_pos_of_pos_of_nonneg h1 (mul_nonneg hN.le h2)⟩
  -- margins
  obtain ⟨r₀, hr₀, hr₀V⟩ : ∃ r₀ < 1, ∀ p ∈ H, r₀ < ‖p‖ →
      0 < fderiv ℝ (hollowFun c ε none) p (g.pull V p) := by
    have hB : IsCompact {p | p ∈ H ∧ fderiv ℝ (hollowFun c ε none) p (g.pull V p) ≤ 0} :=
      (Kirby.isCompact_hollowBall _ _).of_isClosed_subset
        ((Kirby.isClosed_hollowBall _ _).isClosed_le (HollowModel.continuousOn_hollowFun_rate
          ((g.continuousOn_pull hV.contMDiff).mono g.subset) none) continuousOn_const)
        fun p hp => hp.1
    obtain ⟨b, hb, hbB⟩ := hB.exists_forall_le' (f := fun p : E4 => -‖p‖) (a := -1)
      (by fun_prop) fun p hp => by
        refine neg_lt_neg (hp.1.1.lt_of_ne fun h => ?_)
        have h1 := hV.ball_pos p hp.1 none (by simp [hollowFun, h])
        rw [hballd p hp.1] at h1
        linarith [hp.2]
    exact ⟨-b, by linarith, fun p hp hpb => not_le.1 fun hle => by
      linarith [hbB p ⟨hp, hle⟩]⟩
  obtain ⟨ν₀, hν₀, hν₀disc, hν₀t⟩ : ∃ ν₀ > ε ^ 2,
      (∀ l, ∀ p ∈ H, ‖secondCoord p - c l‖ ^ 2 < ν₀ →
        0 < fderiv ℝ (hollowFun c ε (some l)) p (g.pull V p) ∧
          0 < fderiv ℝ (hollowFun c ε (some l)) p (g.pull V₁ p)) ∧
      ∀ j p l, ν₀ ≤ ‖secondCoord (t j p : E4) - c l‖ ^ 2 := by
    set f : Fin k → E4 → ℝ := fun l p => ‖secondCoord p - c l‖ ^ 2
    have hfc : ∀ l, Continuous (f l) := fun l =>
      ((Kirby.DottedCircle.contDiff_secondCoord.continuous.sub continuous_const).norm).pow 2
    set B : Fin k → Set E4 := fun l =>
      ({p | p ∈ H ∧ fderiv ℝ (hollowFun c ε (some l)) p (g.pull V p) ≤ 0} ∪
        {p | p ∈ H ∧ fderiv ℝ (hollowFun c ε (some l)) p (g.pull V₁ p) ≤ 0}) ∪
        ⋃ j, range fun u => (t j u : E4)
    have hB : ∀ l, IsCompact (B l) := fun l => by
      have hc : ∀ {W : M → E4}, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
          (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 4) M)) →
          IsCompact {p | p ∈ H ∧ fderiv ℝ (hollowFun c ε (some l)) p (g.pull W p) ≤ 0} :=
        fun hW => (Kirby.isCompact_hollowBall _ _).of_isClosed_subset
          ((Kirby.isClosed_hollowBall _ _).isClosed_le (HollowModel.continuousOn_hollowFun_rate
            ((g.continuousOn_pull hW).mono g.subset) _) continuousOn_const) fun p hp => hp.1
      exact ((hc hV.contMDiff).union (hc hV₁)).union (isCompact_iUnion fun j =>
        isCompact_range (continuous_subtype_val.comp (D.copy.continuous_attach j)))
    have hlt : ∀ l, ∀ p ∈ B l, ε ^ 2 < f l p := by
      intro l p hp
      rcases hp with hp | hp
      · have hpH : p ∈ H := hp.elim And.left And.left
        refine lt_of_le_of_ne (pow_le_pow_left₀ hε.le (hpH.2 _ (mem_range_self l)) 2) fun he => ?_
        have hd := hdisc l p hpH (sub_eq_zero.2 he)
        exact hp.elim (fun h => hd.1.not_ge h.2) fun h => hd.2.not_ge h.2
      · obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hp
        exact pow_lt_pow_left₀ (D.offDiscs j u l) hε.le two_ne_zero
    choose b hb hbB using fun l => (hB l).exists_forall_le' (hfc l).continuousOn (hlt l)
    obtain ⟨ν₀, hν₀⟩ := (((eventually_all (ι := Fin k)).2 fun l => (eventually_lt_nhds (hb l)
      ).filter_mono (nhdsWithin_le_nhds (s := Ioi (ε ^ 2)))).and self_mem_nhdsWithin).exists
    refine ⟨ν₀, hν₀.2, fun l p hp hlt' => ?_, fun j u l => (hν₀.1 l).le.trans
      (hbB l _ (Or.inr (mem_iUnion.2 ⟨j, u, rfl⟩)))⟩
    by_contra hnot
    have hpB : p ∈ B l := Or.inl <| by
      rcases not_and_or.1 hnot with h | h
      exacts [Or.inl ⟨hp, not_lt.1 h⟩, Or.inr ⟨hp, not_lt.1 h⟩]
    exact (hlt'.trans (hν₀.1 l)).not_ge (hbB l p hpB)
  -- the clearance
  obtain ⟨σ, hσ, hσν⟩ : ∃ σ, ε ^ 2 < σ ∧ σ < ν₀ := exists_between hν₀
  have hσε : ε < √σ := (Real.lt_sqrt hε.le).2 hσ
  -- the two sides
  obtain ⟨μ, ν, ρ, ℓ, h₁, F₁, Y₁, hcut, hρ, hν, hh₁, hF₁, hY₁, hset₁, hlev₁, heq₁, hF₁0, hY₁V,
      hpos₁, hΦ₁, hYpos₁, hYcrit₁⟩ :=
    exists_sideModel D.config D.injective g hV.contMDiff
      (fun p hp a ha => by rw [← hballd p hp]; exact hV.ball_pos p hp a ha)
      (ρ₀ := max r₀ (max (1 / (1 + ε)) (1 - (√σ - ε))))
      (max_lt hr₀ (max_lt ((div_lt_one (by linarith)).2 (by linarith)) (by linarith))) hσ
  obtain ⟨μ', ν', ρ', ℓ', h₂, F₂, Y₂, hcut', -, -, hh₂, hF₂, hY₂, hset₂, hlev₂, -, hF₂0, hY₂V,
      hpos₂, hΦ₂, hYpos₂, hYcrit₂⟩ :=
    exists_sideModel D.config' D.injective' k' (V := fun x => -V x) hV.contMDiff.neg_section
      (fun p hp a ha => by
        rw [← htopd p hp a fun x => -V x, map_neg, neg_pos]
        exact hV.top_neg p hp a ha)
      zero_lt_one (lt_add_one (D.ε' ^ 2))
  set cut := cutFun c μ ν ρ
  set cut' := cutFun D.c' μ' ν' ρ'
  have hWH : openHollow c ε ⊆ H := fun q hq => (mem_hollowBall_iff hε).2 fun a => (hq a).le
  have hWH' : openHollow D.c' D.ε' ⊆ H' := fun q hq =>
    (mem_hollowBall_iff hε').2 fun a => (hq a).le
  have hsub₁ : {q | cut q ≤ 0} ⊆ openHollow c ε := fun q hq a => by
    have h := hcut.setOf_le_subset hq
    rcases a with _ | i
    · exact sub_neg.2 ((sq_lt_one_iff₀ (norm_nonneg _)).2 h.1)
    · exact sub_neg.2 (pow_lt_pow_left₀ (h.2 i) hε.le two_ne_zero)
  have hsub₂ : {q | cut' q ≤ 0} ⊆ openHollow D.c' D.ε' := fun q hq a => by
    have h := hcut'.setOf_le_subset hq
    rcases a with _ | i
    · exact sub_neg.2 ((sq_lt_one_iff₀ (norm_nonneg _)).2 h.1)
    · exact sub_neg.2 (pow_lt_pow_left₀ (h.2 i) hε'.le two_ne_zero)
  -- where the points below and above the cuts are
  have hlow : ∀ x, h₁ x ≤ 0 → x ∈ D.g '' openHollow c ε ∧ x ∉ D.C := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := hset₁.subset hx
    exact ⟨mem_image_of_mem _ (hsub₁ hq), D.notMem_C (hsub₁ hq)⟩
  have hhigh : ∀ x, h₂ x ≤ 0 → x ∈ interior (D.k '' H') ∧ x ∈ interior D.C := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := hset₂.subset hx
    have hopen : IsOpen (D.k '' openHollow D.c' D.ε') := by
      have : D.k '' openHollow D.c' D.ε' =
          D.k '' D.topNhds ∩ D.kinv ⁻¹' openHollow D.c' D.ε' := by
        ext y
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨mem_image_of_mem _ (k'.subset (hWH' hp)),
            show D.kinv (D.k p) ∈ openHollow D.c' D.ε' by
              rwa [k'.leftInvOn (k'.subset (hWH' hp))]⟩
        · rintro ⟨⟨p, hp, rfl⟩, hy⟩
          rw [mem_preimage, k'.leftInvOn hp] at hy
          exact ⟨p, hy, rfl⟩
      rw [this]
      exact k'.contMDiffOn_inv.continuousOn.isOpen_inter_preimage k'.isOpen_image
        HollowModel.isOpen_openHollow
    exact ⟨interior_maximal (image_mono hWH') hopen (mem_image_of_mem _ (hsub₂ hq)),
      D.top_subset (mem_image_of_mem _ (hWH' (hsub₂ hq)))⟩
  have hdisj : ∀ x, h₁ x ≤ 0 → 0 < h₂ x := fun x hx => not_le.1 fun h =>
    (hlow x hx).2 (interior_subset (hhigh x h).2)
  -- where the closing field may be added
  set good : (M → E4) → M → Prop := fun W x =>
    (∀ a, x ∈ D.g '' (H ∩ {p | hollowFun c ε a p = 0}) →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (D.ballFun a) x (W x)) ∧
    (∀ a, x ∈ D.k '' (H' ∩ {p | hollowFun D.c' D.ε' a p = 0}) →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (-D.topFun a) x (W x)) ∧
    (∀ j, x ∈ D.η j '' (bidisc ∩ {q | 1 / 4 ≤ ‖q.2‖}) →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (D.sideFun j) x (W x)) ∧
    (x ∈ D.g '' (H ∩ {p | ρ ≤ ‖p‖ ∧ ∀ l, ν ≤ ‖secondCoord p - c l‖ ^ 2}) →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (D.ballFun none) x (W x)) ∧
    (∀ q ∈ openHollow c ε, D.g q = x → 0 < fderiv ℝ (barrier c ε ℓ) q (g.pull W q)) ∧
    ∀ q ∈ openHollow D.c' D.ε', D.k q = x →
      0 < fderiv ℝ (barrier D.c' D.ε' ℓ') q (k'.pull (fun y => -W y) q)
  have hmidgood : ∀ x ∈ D.middle, ∀ᶠ y in 𝓝 x, good V₁ y := by
    intro x hx
    have hball : ∀ p ∈ H, D.g p = x → ∀ a, hollowFun c ε a p = 0 →
        0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (D.ballFun a) (D.g p) (V₁ (D.g p)) := fun p hp hpx a ha => by
      rw [hadd]
      exact add_pos_of_pos_of_nonneg (hV.ball_pos p hp a ha)
        (mul_nonneg hN.le (D.ball_rate_nonneg hp ha (hpx ▸ hx.1)))
    have htop : ∀ p ∈ H', D.k p = x → ∀ a, hollowFun D.c' D.ε' a p = 0 →
        0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (-D.topFun a) (D.k p) (V₁ (D.k p)) := fun p hp _ a ha => by
      rw [hneg, hadd, neg_pos]
      exact add_neg_of_neg_of_nonpos (hV.top_neg p hp a ha)
        (mul_nonpos_of_nonneg_of_nonpos hN.le (D.top_rate_nonpos hp ha))
    refine Eventually.and (eventually_all.2 fun a => ?_) (Eventually.and
      (eventually_all.2 fun a => ?_) (Eventually.and (eventually_all.2 fun j => ?_)
        (Eventually.and ?_ (Eventually.and ?_ ?_))))
    · exact eventually_rate_pos hV₁ g.isOpen_image
        (((Kirby.isCompact_hollowBall _ _).inter_right (isClosed_eq
          (contDiff_hollowFun a).continuous continuous_const)).image_of_continuousOn
            (hgc.mono inter_subset_left)).isClosed
        (image_mono (inter_subset_left.trans g.subset)) (D.contMDiffOn_ballFun a)
        fun ⟨p, hp, hpx⟩ => hpx ▸ hball p hp.1 hpx a hp.2
    · exact eventually_rate_pos hV₁ k'.isOpen_image
        (((Kirby.isCompact_hollowBall _ _).inter_right (isClosed_eq
          (contDiff_hollowFun a).continuous continuous_const)).image_of_continuousOn
            (hkc.mono inter_subset_left)).isClosed
        (image_mono (inter_subset_left.trans k'.subset)) (D.contMDiffOn_topFun a).neg
        fun ⟨p, hp, hpx⟩ => hpx ▸ htop p hp.1 hpx a hp.2
    · refine eventually_rate_pos hV₁ (D.ηinv_spec j).isOpen_image
        ((((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall _ _)).inter_right
          (isClosed_le continuous_const continuous_snd.norm)).image_of_continuousOn
            ((D.copy.continuousOn_handle j).mono inter_subset_left)).isClosed
        (image_mono (inter_subset_left.trans (D.ηinv_spec j).subset)) (D.contMDiffOn_sideFun j) ?_
      rintro ⟨q, hq, rfl⟩
      rw [hadd]
      exact add_pos_of_pos_of_nonneg (hV.side_pos j q hq.1 hq.2)
        (mul_nonneg hN.le (D.side_rate_nonneg hq.1 ((D.handle_mem_C_iff hq.1).1 hx.1)))
    · refine eventually_rate_pos hV₁ g.isOpen_image
        (((Kirby.isCompact_hollowBall _ _).inter_right ?_).image_of_continuousOn
            (hgc.mono inter_subset_left)).isClosed
        (image_mono (inter_subset_left.trans g.subset)) (D.contMDiffOn_ballFun none) ?_
      · simp only [ofPred_and, ofPred_forall]
        exact (isClosed_le continuous_const continuous_norm).inter (isClosed_iInter fun l =>
          isClosed_le continuous_const
            ((Kirby.DottedCircle.contDiff_secondCoord.continuous.sub continuous_const).norm.pow 2))
      rintro ⟨p, ⟨hp, -, hpν⟩, rfl⟩
      refine hball p hp rfl none ?_
      by_contra h0
      refine D.notMem_C (p := p) (fun a => ((mem_hollowBall_iff hε).1 hp a).lt_of_ne ?_) hx.1
      rcases a with _ | l
      · exact h0
      · exact (sub_neg.2 (hcut.sq_lt.trans (hcut.lt.trans_le (hpν l)))).ne
    · exact eventually_barrier_pos hε g ℓ hV₁ fun p hp hpx =>
        ⟨fun h => D.notMem_C h (hpx ▸ hx.1), fun a ha => hballd p hp a V₁ ▸ hball p hp hpx a ha⟩
    · refine eventually_barrier_pos hε' k' ℓ' hV₁.neg_section fun p hp hpx => ⟨fun h => ?_,
        fun a ha => ?_⟩
      · refine hx.2 (mem_interior_iff_mem_nhds.2 ?_)
        have hev : ∀ᶠ q in 𝓝 p, q ∈ openHollow D.c' D.ε' :=
          HollowModel.isOpen_openHollow.eventually_mem h
        have hkp := mem_image_of_mem D.k (k'.subset hp)
        have hc : ContinuousAt D.kinv (D.k p) := (k'.contMDiffOn_inv.continuousOn _
          hkp).continuousAt (k'.isOpen_image.mem_nhds hkp)
        filter_upwards [hpx ▸ hc.eventually (by rw [k'.leftInvOn (k'.subset hp)]; exact hev),
          hpx ▸ k'.isOpen_image.mem_nhds hkp] with y hy ⟨q, hq, hqy⟩
        rw [← hqy, k'.leftInvOn hq] at hy
        exact ⟨q, hWH' hy, hqy⟩
      · show 0 < fderiv ℝ (hollowFun D.c' D.ε' a) p (k'.pull (fun y => -V₁ y) p)
        rw [← htopd p hp a fun y => -V₁ y, map_neg, ← hneg]
        exact htop p hp hpx a ha
  set B₀ : Set M := ⋃ j, D.η j '' (bidisc ∩ {q | ‖q.2‖ ≤ 1 / 2})
  have hB₀ : IsClosed B₀ := isClosed_iUnion_of_finite fun j =>
    ((((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall _ _)).inter_right
      (isClosed_le continuous_snd.norm continuous_const)).image_of_continuousOn
        ((D.copy.continuousOn_handle j).mono inter_subset_left)).isClosed
  set W : Set M := interior {y | good V₁ y} ∩ (B₀ᶜ ∩ ({x | 0 < h₁ x} ∩ {x | 0 < h₂ x}))
  have hW : IsOpen W := isOpen_interior.inter (hB₀.isOpen_compl.inter
    ((isOpen_lt continuous_const hh₁.continuous).inter (isOpen_lt continuous_const hh₂.continuous)))
  have hmidW : D.middle ⊆ W := fun x hx => ⟨mem_interior_iff_mem_nhds.2 (hmidgood x hx),
    fun hxB => by
      obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hxB
      have := (D.handle_mem_C_iff hq.1).1 hx.1
      linarith [show ‖q.2‖ ≤ 1 / 2 from hq.2],
    not_le.1 fun h => (hlow x h).2 hx.1, not_le.1 fun h => hx.2 (hhigh x h).1⟩
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 4) (n := (⊤ : ℕ∞))
    hW.isClosed_compl D.isCompact_middle.isClosed (disjoint_compl_left_iff_subset.2 hmidW)
  set X : M → E4 := fun x => Y₁ x + (-Y₂ x - V x) + (N * χ x) • D.Θ x
  have hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M) :=
    (hY₁.add_section (hY₂.neg_section.sub_section hV.contMDiff)).add_section
      ((contMDiff_const.mul χ.contMDiff).smul_section D.contMDiff_Θ)
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX
  have hXlow : ∀ x, h₁ x ≤ 0 → X x = Y₁ x := fun x hx => by
    have h0 : χ x = 0 := hχ0 fun hxW => hxW.2.2.1.not_ge hx
    have h2 : (Y₂ x : E4) = -V x := hY₂V (hdisj x hx).le
    simp [X, h0, h2]
  have hXhigh : ∀ x, h₂ x ≤ 0 → X x = -Y₂ x := fun x hx => by
    have h0 : χ x = 0 := hχ0 fun hxW => hxW.2.2.2.not_ge hx
    have h1 : (Y₁ x : E4) = V x := hY₁V (show 0 ≤ h₁ x from (not_le.1 fun h =>
      (hdisj x h).not_ge hx).le)
    simp [X, h0, h1]
  have hXmid : ∀ x, 0 ≤ h₁ x → 0 ≤ h₂ x → X x = V x + (N * χ x) • D.Θ x := fun x h1 h2 => by
    simp [X, show (Y₁ x : E4) = V x from hY₁V h1, show (Y₂ x : E4) = -V x from hY₂V h2]
  -- a rate positive for both fields is positive for the mixture
  have hmix : ∀ (f : M → ℝ) x, 0 ≤ h₁ x → 0 ≤ h₂ x →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) f x (V x) →
      (x ∈ W → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) f x (V₁ x)) →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) f x (X x) := fun f x h1 h2 ha hb => by
    rw [hXmid x h1 h2, map_add, map_smul, smul_eq_mul]
    by_cases hxW : x ∈ W
    · have hb' := hb hxW
      rw [hadd] at hb'
      exact mix_pos ha hb' (hχI x).1 (hχI x).2
    · simpa [show χ x = 0 from hχ0 hxW] using ha
  have hgood : ∀ x ∈ W, good V₁ x := fun x hx => interior_subset (s := {y | good V₁ y}) hx.1
  have hlow_iff : ∀ q ∈ H, h₁ (D.g q) ≤ 0 → cut q ≤ 0 := fun q hq h => by
    obtain ⟨q', hq', he⟩ := hset₁.subset h
    rwa [g.injOn (g.subset hq) (g.subset (hWH (hsub₁ hq'))) he.symm]
  have hh₂ball : ∀ q ∈ H, 0 < h₂ (D.g q) := fun q hq => not_le.1 fun h =>
    D.ball_notMem_interior hq (hhigh _ h).2
  have hh₁ball : ∀ q ∈ H, 0 ≤ cut q → 0 ≤ h₁ (D.g q) := fun q hq h => by
    by_contra hlt
    have hlt := not_le.1 hlt
    have : cut q = 0 := le_antisymm (hlow_iff q hq hlt.le) h
    exact hlt.ne (hlev₁.ge ⟨q, this, rfl⟩)
  have hh₁out : ∀ q ∈ H, q ∉ openHollow c ε → 0 < h₁ (D.g q) := fun q hq hno =>
    not_le.1 fun h => hno (hsub₁ (hlow_iff q hq h))
  have hh₁top : ∀ q ∈ H', 0 < h₁ (D.k q) := fun q hq => not_le.1 fun h =>
    (hlow _ h).2 (interior_subset (D.top_subset (mem_image_of_mem _ hq)))
  have hhandle : ∀ j, ∀ q ∈ bidisc, 0 < h₂ (D.η j q) ∧ 0 < h₁ (D.η j q) := fun j q hq =>
    ⟨not_le.1 fun h => D.handle_notMem_interior hq (hhigh _ h).2, not_le.1 fun h => by
      obtain ⟨⟨p, hp, hpe⟩, -⟩ := hlow _ h
      obtain ⟨hn, hpt⟩ := (D.copy.ball_eq_handle (hWH hp) hq).1 hpe
      exact ((hp none).ne (hpt ▸ (D.attach_hollowFun j _).1))⟩
  have hXB₀ : ∀ j, ∀ q ∈ bidisc, ‖q.2‖ ≤ 1 / 2 → X (D.η j q) = V (D.η j q) := fun j q hq h => by
    rw [hXmid _ (hhandle j q hq).2.le (hhandle j q hq).1.le,
      show χ (D.η j q) = 0 from hχ0 fun hW' => hW'.2.1 (mem_iUnion.2 ⟨j, q, ⟨hq, h⟩, rfl⟩)]
    simp
  refine ⟨{
    μ := μ, ν := ν, ρ := ρ, ℓ := ℓ, μ' := μ', ν' := ν', ρ' := ρ', ℓ' := ℓ'
    X := X, φ := φ, low := h₁, lowFun := F₁, high := -h₂, highFun := -F₂
    timeNhds := Oτ, time := τ
    isCutData := hcut, isCutData' := hcut'
    near := fun l => ?_
    contMDiff_X := hX, isFlow := hφ
    isFlowCut_low := ⟨hh₁, fun x hx => by
      rw [hXlow x hx.le, hY₁V (show 0 ≤ h₁ x from hx.ge)]
      exact hpos₁ x hx⟩
    isFlowCut_high := ⟨hh₂.neg, fun x hx => by
      have hx0 : h₂ x = 0 := neg_eq_zero.1 hx
      have h := hpos₂ x hx0
      rw [hneg, hXhigh x hx0.le, hY₂V (show 0 ≤ h₂ x from hx0.ge), neg_neg]
      rwa [map_neg] at h⟩
    contMDiff_lowFun := hF₁, contMDiff_highFun := hF₂.neg
    low_set := hset₁, low_level := hlev₁
    low_eventuallyEq := fun q hq => (heq₁ q hq).1
    high_set := by simpa using hset₂
    high_level := by simpa using hlev₂
    lowFun_zero := hF₁0, highFun_zero := fun x hx => by simp [hF₂0 x hx]
    low_pos := fun x hx hc => hXlow x hx ▸ hYpos₁ x hx hc
    low_crit := fun x hx hc => ?_
    high_pos := fun x hx hc => ?_
    high_crit := fun x hx hc => ?_
    ball_pos := fun p hp a ha => ?_
    top_neg := fun p hp a ha => ?_
    barrier_pos := fun q hq hq0 => ?_
    barrier_neg := fun q hq hq0 => ?_
    eq_pure := fun j q hq => ?_
    core_neg := fun j q hq h1 h2 => hXB₀ j q hq h2 ▸ hV.core_neg j q hq h1
    side_pos := fun j q hq h => hmix _ _ (hhandle j q hq).2.le (hhandle j q hq).1.le
      (hV.side_pos j q hq h) fun hxW => (hgood _ hxW).2.2.1 j ⟨q, ⟨hq, h⟩, rfl⟩
    shell_pos := fun q hq hρq hν' => ?_
    exists_clearance := ⟨σ, hν.le, fun l => ?_,
      fun j p l => hσν.le.trans (hν₀t j p l), fun q hq hρq l hl => ?_⟩
    isOpen_timeNhds := hOτ, middle_subset := hmidτ, contMDiffOn_time := hτ
    time_pos := fun x hx => ?_ }⟩
  · have hcl : ‖c l‖ < 1 := by linarith [D.config.2.2.1 _ (mem_range_self l)]
    have hρ1 : 1 < ρ * (1 + ε) := (div_lt_iff₀ (by linarith)).1
      (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hρ)
    rw [show c l / (ρ : ℂ) - c l = ((1 / ρ - 1 : ℝ) : ℂ) * c l by push_cast; ring, norm_mul,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.2 ((one_lt_div hcut.pos).2 hcut.lt_one))]
    have h1 : 1 / ρ - 1 < ε := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hcut.pos]; linarith
    nlinarith [norm_nonneg (c l), sub_pos.2 ((one_lt_div hcut.pos).2 hcut.lt_one)]
  · obtain ⟨hlt, hY0, hnd, ⟨i, hi, hlin⟩, hev⟩ := hYcrit₁ x hx hc
    have hnear : ∀ᶠ y in 𝓝 x, h₁ y ≤ 0 :=
      (hh₁.continuous.continuousAt.eventually_lt continuousAt_const hlt).mono fun y hy => hy.le
    refine ⟨hlt, (hXlow x hx).trans hY0, hnd,
      ⟨i, hi, hlin.congr (hnear.mono fun y hy => hXlow y hy)⟩, ?_⟩
    filter_upwards [hev, hnear.filter_mono nhdsWithin_le_nhds] with y hy hy'
    rwa [hXlow y hy']
  · have hx' : h₂ x ≤ 0 := by simpa using hx
    rw [hneg, hXhigh x hx', map_neg, neg_neg]
    exact hYpos₂ x hx' fun h => hc (isCriticalPoint_neg_iff.2 h)
  · have hx' : h₂ x ≤ 0 := by simpa using hx
    obtain ⟨hlt, hY0, hnd, ⟨i, hi, hlin⟩, hev⟩ :=
      hYcrit₂ x hx' (isCriticalPoint_neg_iff.1 hc)
    have hnear : ∀ᶠ y in 𝓝 x, h₂ y ≤ 0 :=
      (hh₂.continuous.continuousAt.eventually_lt continuousAt_const hlt).mono fun y hy => hy.le
    refine ⟨by simpa using hlt, by rw [hXhigh x hx', hY0, neg_zero], hnd.neg,
      ⟨4 - i, by omega, hlin.neg.congr (hnear.mono fun y hy => hXhigh y hy)⟩, ?_⟩
    filter_upwards [hev, hnear.filter_mono nhdsWithin_le_nhds] with y hy hy'
    rwa [hneg, hXhigh y hy', map_neg, neg_neg]
  · have hno : p ∉ openHollow c ε := fun h => (h a).ne ha
    exact hmix _ _ (hh₁out p hp hno).le (hh₂ball p hp).le (hV.ball_pos p hp a ha) fun hxW =>
      (hgood _ hxW).1 a ⟨p, ⟨hp, ha⟩, rfl⟩
  · have hh₂p : 0 ≤ h₂ (D.k p) := by
      by_contra h
      obtain ⟨p', hp', he⟩ := hset₂.subset (not_le.1 h).le
      rw [k'.injOn (k'.subset (hWH' (hsub₂ hp'))) (k'.subset hp) he] at hp'
      exact (hsub₂ hp' a).ne ha
    have := hmix (-D.topFun a) _ (hh₁top p hp).le hh₂p
      (by rw [hneg, neg_pos]; exact hV.top_neg p hp a ha) fun hxW =>
      (hgood _ hxW).2.1 a ⟨p, ⟨hp, ha⟩, rfl⟩
    rw [hneg, neg_pos] at this
    exact this
  · have hd : DifferentiableAt ℝ (barrier c ε ℓ) q :=
      (HollowModel.hasFDerivAt_barrier hq).differentiableAt
    refine hmix _ _ (hh₁ball q (hWH hq) hq0) (hh₂ball q (hWH hq)).le ?_ fun hxW => ?_ <;>
      rw [g.differential_comp (g.subset (hWH hq)) hd]
    exacts [hΦ₁ q hq hq0, (hgood _ hxW).2.2.2.2.1 q hq rfl]
  · have hd : DifferentiableAt ℝ (barrier D.c' D.ε' ℓ') q :=
      (HollowModel.hasFDerivAt_barrier hq).differentiableAt
    have hh₂q : 0 ≤ h₂ (D.k q) := by
      by_contra h
      obtain ⟨p', hp', he⟩ := hset₂.subset (not_le.1 h).le
      rw [k'.injOn (k'.subset (hWH' (hsub₂ hp'))) (k'.subset (hWH' hq)) he] at hp'
      exact (not_le.1 h).ne (hlev₂.ge ⟨q, le_antisymm hp' hq0, rfl⟩)
    have key : ∀ Z : M → E4, fderiv ℝ (barrier D.c' D.ε' ℓ') q (k'.pull (fun y => -Z y) q) =
        differential (𝓡 4) 𝓘(ℝ, ℝ) (-(barrier D.c' D.ε' ℓ' ∘ D.kinv)) (D.k q) (Z (D.k q)) :=
      fun Z => by
        rw [hneg, k'.differential_comp (k'.subset (hWH' hq)) hd, IsInverseNhds.pull, map_neg,
          map_neg]
    have := hmix (-(barrier D.c' D.ε' ℓ' ∘ D.kinv)) _ (hh₁top q (hWH' hq)).le hh₂q
      (key V ▸ hΦ₂ q hq hq0) fun hxW => key V₁ ▸ (hgood _ hxW).2.2.2.2.2 q hq rfl
    rw [hneg, neg_pos] at this
    exact this
  · rw [hXB₀ j q (pureBox_subset hq) (mem_closedBall_zero_iff.1 hq.2)]
    exact hV.eq_pure j q hq
  · have hcq : 0 ≤ cut q := cutFun_nonneg_of_le hcut hρq
    refine hmix _ _ (hh₁ball q hq hcq) (hh₂ball q hq).le ?_ fun hxW =>
      (hgood _ hxW).2.2.2.1 ⟨q, ⟨hq, hρq, hν'⟩, rfl⟩
    rw [hballd q hq]
    exact hr₀V q hq (((le_max_left _ _).trans_lt hρ).trans_le hρq)
  · have hρ' : 1 - (√σ - ε) < ρ :=
      (((le_max_right _ _).trans (le_max_right _ _))).trans_lt hρ
    have hcl : ‖c l‖ < 1 := by linarith [D.config.2.2.1 _ (mem_range_self l)]
    nlinarith [norm_nonneg (c l), hcut.lt_one]
  · have hd := hν₀disc l q hq (hl ▸ hσν)
    rw [← hballd q hq _ V, ← hballd q hq _ V₁] at hd
    refine hmix _ _ (hh₁ball q hq ?_) (hh₂ball q hq).le hd.1 fun _ => hd.2
    exact cutFun_nonneg_of_le hcut hρq
  · rw [hXmid x (hmidW hx).2.2.1.le (hmidW hx).2.2.2.le, show χ x = 1 from hχ1 hx, mul_one]
    exact hτpos x hx

end Data

end HandleCalculus.Presentation

end
