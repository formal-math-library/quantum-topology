/-
Terms of evolution equations which depend on two times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.LocalRegularity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.DiagonalPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LocalLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Families

/-!
# Terms which depend on two times

The terms of order zero in an evolution equation may depend on two times, which run with the same
speed from different beginnings and may be infinite.  If the terms depend continuously on both
times in every order, then the equations look like each other where their times are near.

## Main definition

* `FurtherProofs.MonopoleKnot.IsSquareTerm hT k B`: the terms `k p q` for `p` and `q` in `[-∞, ∞]`
  and their extensions `B (p, q)`.

## Main results

* `FurtherProofs.MonopoleKnot.IsSquareTerm.isOrderZero`: the terms along a diagonal.
* `FurtherProofs.MonopoleKnot.IsSquareTerm.looksLike`: equations with near times.
-/

open Set Module Filter Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped ContDiff Manifold BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Square

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}

/-- The terms `k p q` for two times in `[-∞, ∞]` are bounded operators `B (p, q)` which depend
continuously on the times.  So do their lifts to every order from the second, and these are smooth
and bounded with all derivatives along the diagonals. -/
structure IsSquareTerm (hT : SolvableOperator T) (k : EReal → EReal → End ℝ S)
    (B : C(EReal × EReal, Completion S →L[ℝ] Completion S)) : Prop where
  apply_coe (p q : EReal) (v : S) : B (p, q) v = k p q v
  exists_lifts {n : ℕ} : 2 ≤ n → ∃ L : C(EReal × EReal, Completion S →L[ℝ] Completion S),
    (∀ p q j, IsBddSmooth j (diagonal L p q)) ∧
      ∀ p q v, L (p, q) (hT.embed n v) = hT.embed n (k p q v)

variable {hT : SolvableOperator T} {k : EReal → EReal → End ℝ S}
  {B : C(EReal × EReal, Completion S →L[ℝ] Completion S)}

namespace IsSquareTerm

variable (h : IsSquareTerm hT k B)

include h

/-- **The terms along a diagonal** have order zero. -/
theorem isOrderZero (p q : EReal) :
    IsOrderZero hT (fun t => k (t + p) (t + q)) (diagonal B p q) := by
  choose! L hL hLk using fun n => h.exists_lifts (n := n)
  refine isOrderZero_of_isBddSmooth (fun t => h.apply_coe _ _) (fun n hn => hL n hn p q)
    fun n hn t x => ?_
  refine DFunLike.congr_fun (SolvableOperator.ext_embed (hT := hT) (m := n)
    (f := (hT.inclusion ^ n).comp (diagonal (L n) p q t))
    (f' := (diagonal B p q t).comp (hT.inclusion ^ n)) fun u => ?_) x
  simp only [ContinuousLinearMap.comp_apply, diagonal_apply, hLk n hn, inclusion_pow_embed_self,
    h.apply_coe]

/-- **The terms are uniformly bounded** in every order. -/
theorem exists_norm_embed_le (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ p q v, ‖hT.embed n (k p q v)‖ ≤ C * ‖hT.embed n v‖ := by
  obtain ⟨L, -, hL⟩ := h.exists_lifts (n := n + 2) (by omega)
  refine ⟨max ‖B‖ ‖L‖, by positivity, fun p q => norm_embed_le_of_le hT (Nat.le_add_right n 2)
    (fun v => ?_) fun v => ?_⟩
  · rw [← Completion.norm_coe, ← Completion.norm_coe v, ← h.apply_coe]
    exact (B (p, q)).le_of_opNorm_le ((B.norm_coe_le_norm _).trans (le_max_left _ _)) _
  · rw [← hL]
    exact (L (p, q)).le_of_opNorm_le ((L.norm_coe_le_norm _).trans (le_max_right _ _)) _

/-- Smooth paths stay smooth. -/
theorem contDiff_embed {x : ℝ → S} (hx : ∀ n, ContDiff ℝ ∞ fun t => hT.embed n (x t))
    (p q : EReal) (n : ℕ) :
    ContDiff ℝ ∞ fun t : ℝ => hT.embed n (k (t + p) (t + q) (x t)) := by
  obtain ⟨L, hL, hLk⟩ := h.exists_lifts (n := n + 2) (by omega)
  have h1 := (hT.inclusion ^ 2).contDiff.comp
    ((contDiff_of_forall_isBddSmooth (hL p q)).clm_apply (hx (n + 2)))
  refine (congrArg (ContDiff ℝ ∞) (funext fun t => ?_)).mp h1
  rw [Function.comp_apply, diagonal_apply, hLk, hT.inclusion_pow_embed]

/-- **Terms with near times** are near each other on bounded intervals. -/
theorem eventually_norm_embed_sub_le {x : ℝ → S} (n : ℕ)
    (hx : Continuous fun t => hT.embed (n + 2) (x t)) {ε : ℝ} (hε : 0 < ε) (p₀ q₀ : EReal) (R : ℝ) :
    ∀ᶠ z in 𝓝 (p₀, q₀), ∀ t ∈ Icc (-R) R,
      ‖hT.embed n (k (t + z.1) (t + z.2) (x t) - k (t + p₀) (t + q₀) (x t))‖ < ε := by
  obtain ⟨L, -, hLk⟩ := h.exists_lifts (n := n + 2) (by omega)
  let g (z : (EReal × EReal) × ℝ) : Completion S :=
    (hT.inclusion ^ 2) (L (z.2 + z.1.1, z.2 + z.1.2) (hT.embed (n + 2) (x z.2)))
  have hg (z : (EReal × EReal) × ℝ) : g z = hT.embed n (k (z.2 + z.1.1) (z.2 + z.1.2) (x z.2)) := by
    simp only [g, hLk, hT.inclusion_pow_embed]
  have hc (π : EReal × EReal → EReal) (hπ : Continuous π) :
      Continuous fun z : (EReal × EReal) × ℝ => (z.2 : EReal) + π z.1 :=
    continuous_iff_continuousAt.2 fun z =>
      ContinuousAt.comp (g := fun a : EReal × EReal => a.1 + a.2)
        (f := fun z : (EReal × EReal) × ℝ => ((z.2 : EReal), π z.1))
        (EReal.continuousAt_add (.inl (EReal.coe_ne_top z.2)) (.inl (EReal.coe_ne_bot z.2)))
        ((continuous_coe_real_ereal.comp continuous_snd).prodMk
          (hπ.comp continuous_fst)).continuousAt
  have hgc : Continuous g := (hT.inclusion ^ 2).continuous.comp
    ((L.continuous.comp ((hc _ continuous_fst).prodMk (hc _ continuous_snd))).clm_apply
      (hx.comp continuous_snd))
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
  have h1 : Continuous fun z : (EReal × EReal) × ℝ => ‖g z - g ((p₀, q₀), z.2)‖ :=
    (hgc.sub (hgc.comp (continuous_const.prodMk continuous_snd))).norm
  filter_upwards [h1.continuousAt.eventually_lt (x₀ := ((p₀, q₀), t)) continuousAt_const
    (by simpa using hε)] with z hz
  rwa [hg, hg, ← map_sub] at hz

end IsSquareTerm

end Square

section Dirac

open FarTopology.InstantonClosed
open InstantonFloer.Closed (OrientedFrame)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {P : Type}
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P] {σ : Fin 3 → P →L[ℝ] P}
  (hσ : IsCliffordSystem σ) {A : Y → P →L[ℝ] P} (hA : ContMDiff (𝓡 3) 𝓘(ℝ, P →L[ℝ] P) ∞ A)
  {T : End ℝ (FrameFields e.isFrame P)} (hT' : ∀ v, ⇑(T v) = systemApply σ A e.toFun ⇑v)
  {hT : SolvableOperator T} {k : EReal → EReal → End ℝ (FrameFields e.isFrame P)}
  {B : C(EReal × EReal, Completion (FrameFields e.isFrame P) →L[ℝ]
    Completion (FrameFields e.isFrame P))}

include hσ hA hT'

/-- **Equations with near times** look like each other. -/
theorem IsSquareTerm.looksLike (h : IsSquareTerm hT k B) (hJ : IsJetScale hT)
    (hc : HasSmoothCore hT) {X ι : Type*} [AddCommGroup X] [Module ℝ X] {U : Submodule ℝ X}
    {Φ : U →ₗ[ℝ] ℝ → FrameFields e.isFrame P} (hΦ : ∀ u, IsSmoothFamily fun t => ⇑(Φ u t))
    {D : EReal → EReal → X → X}
    (hD : ∀ p q (v w : U), D p q v = w → SolvesPath T (fun t => k (t + p) (t + q)) (Φ w) (Φ v))
    {l : Filter ι} {p q c : ι → ℝ} {p₀ q₀ : EReal} (r : ι → ℝ)
    (hp : Tendsto (fun i => ((p i + c i : ℝ) : EReal)) l (𝓝 p₀))
    (hq : Tendsto (fun i => ((q i + c i : ℝ) : EReal)) l (𝓝 q₀)) :
    LooksLike Φ (largestValue e.isFrame P) l (fun i => D (p i) (q i)) c r U (D p₀ q₀) := by
  obtain ⟨C, hC0, hC⟩ := h.exists_norm_embed_le 0
  obtain ⟨C', hC0', hC'⟩ := h.exists_norm_embed_le 1
  obtain ⟨a, ha⟩ := hJ.exists_jetNorm_le 1
  obtain ⟨b, hb⟩ := hJ.exists_norm_embed_le 1
  have hcast (i : ι) (t : ℝ) (f : ι → ℝ) :
      ((t + c i : ℝ) : EReal) + f i = t + ((f i + c i : ℝ) : EReal) := by
    rw [← EReal.coe_add, ← EReal.coe_add]
    congr 1
    ring
  refine looksLike_of_solvesPath hσ hA hT' hT hΦ (M := max C (|a| * (C' * |b|)))
    (fun i s v => ⟨?_, ?_⟩) (fun w _ => ⟨fun i => ?_, ?_⟩) (fun i => hD _ _) (hD _ _)
  · have h1 := hC (s + p i) (s + q i) v
    rw [hT.embed_zero, hT.embed_zero, Completion.norm_coe, Completion.norm_coe] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))
  · have h2 : 0 ≤ jetNorm e.toFun 1 ⇑v := jetNorm_nonneg 1 _
    have h3 := (hb v).trans (mul_le_mul_of_nonneg_right (le_abs_self b) h2)
    refine ((ha _).trans (mul_le_mul (le_abs_self a) ((hC' _ _ v).trans
      (mul_le_mul_of_nonneg_left h3 hC0')) (norm_nonneg _) (abs_nonneg a))).trans ?_
    rw [← mul_assoc, ← mul_assoc, mul_assoc |a|]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) h2
  · have hx := (hJ.isSmoothFamily_iff hc).1 (hΦ w)
    refine (hJ.isSmoothFamily_iff hc).2 fun n => ?_
    simp only [hcast, map_sub]
    exact (h.contDiff_embed hx _ _ n).sub (h.contDiff_embed hx _ _ n)
  · obtain ⟨n, C₁, hC₁⟩ := hJ.exists_evaluation []
    refine fun R => Metric.tendsto_nhds.2 fun ε hε => eventually_prod_principal_iff.2 ?_
    have h1 : 0 < ε / (2 * (|C₁| + 1)) := by positivity
    filter_upwards [(hp.prodMk_nhds hq).eventually (h.eventually_norm_embed_sub_le n
      (((hJ.isSmoothFamily_iff hc).1 (hΦ w) (n + 2)).continuous) h1 p₀ q₀ R)] with i hi t ht
    rw [Real.dist_0_eq_abs, abs_of_nonneg (apply_nonneg _ _), hcast, hcast]
    refine ((largestValue_le_iff (half_pos hε).le).2 fun y => ?_).trans_lt (half_lt_self hε)
    obtain ⟨L, hL, hL'⟩ := hC₁ y
    have h2 := (hL' _).trans (mul_le_mul (le_abs_self C₁) (hi t ht).le (norm_nonneg _)
      (abs_nonneg C₁))
    rw [hL] at h2
    refine h2.trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [abs_nonneg C₁]

end Dirac

end FurtherProofs.MonopoleKnot
