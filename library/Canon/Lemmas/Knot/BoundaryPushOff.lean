/-
Push-offs of closed curves to one side of a level set.
-/
import Canon.Lemmas.Knot.GaussLinking
import Canon.Knot.LinkingNumber

/-!
# Push-offs to one side of a level set

Let a function vanish on two closed curves of `ℝ³`.  Pushing the second curve along a field on
which the differential of the function is positive takes it off the first one, and all such
push-offs have the same linking number with it.

* `Knot.eventually_forall_pos_of_fderiv_pos`: small steps along such fields make the function
  positive, uniformly on a compact family.
* `Knot.eventually_curveLinkingNumber_eq_of_fderiv_pos`: the linking numbers agree.
-/

open scoped Manifold ContDiff Topology
open Filter

noncomputable section

namespace Knot

/-- Let `φ` be smooth on an open set containing the points `γ x`, zero at them, with positive
differential on the vectors `w x`.  Then `φ (γ x + ε • w x) > 0` for all small `ε > 0`, uniformly
in `x` in a compact set. -/
theorem eventually_forall_pos_of_fderiv_pos {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : ContDiffOn ℝ ∞ φ U)
    {γ w : X → EuclideanSpace ℝ (Fin 3)} (hγ : Continuous γ) (hw : Continuous w)
    (hγU : ∀ x ∈ K, γ x ∈ U) (h0 : ∀ x ∈ K, φ (γ x) = 0)
    (hpos : ∀ x ∈ K, 0 < fderiv ℝ φ (γ x) (w x)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ K, 0 < φ (γ x + ε • w x) := by
  have hV : IsOpen {q : ℝ × X | γ q.2 + q.1 • w q.2 ∈ U} :=
    hU.preimage ((hγ.comp continuous_snd).add (continuous_fst.smul (hw.comp continuous_snd)))
  have hg : ContinuousOn (fun q : ℝ × X => fderiv ℝ φ (γ q.2 + q.1 • w q.2) (w q.2))
      {q : ℝ × X | γ q.2 + q.1 • w q.2 ∈ U} :=
    ((hφ.continuousOn_fderiv_of_isOpen hU (by simp)).comp
      ((hγ.comp continuous_snd).add (continuous_fst.smul (hw.comp continuous_snd))).continuousOn
      fun q hq => hq).clm_apply (hw.comp continuous_snd).continuousOn
  have hW := hg.isOpen_inter_preimage hV isOpen_Ioi (t := Set.Ioi (0 : ℝ))
  have hev : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ x ∈ K,
      γ x + η • w x ∈ U ∧ 0 < fderiv ℝ φ (γ x + η • w x) (w x) :=
    hK.eventually_forall_of_forall_eventually fun x hx => by
      have hmem : ((0 : ℝ), x) ∈ {q : ℝ × X | γ q.2 + q.1 • w q.2 ∈ U} ∩
          (fun q : ℝ × X => fderiv ℝ φ (γ q.2 + q.1 • w q.2) (w q.2)) ⁻¹' Set.Ioi 0 := by
        simp [hγU x hx, hpos x hx]
      exact Filter.mem_of_superset (hW.mem_nhds hmem) fun q hq => hq
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε x hx
  have hin : ∀ η ∈ Set.Icc (0 : ℝ) ε, γ x + η • w x ∈ U ∧
      0 < fderiv ℝ φ (γ x + η • w x) (w x) := fun η hη => by
    refine hball ?_ x hx
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hη.1]
    linarith [hη.2, hε.2]
  have hd : ∀ η ∈ Set.Icc (0 : ℝ) ε, HasDerivAt (fun s => φ (γ x + s • w x))
      (fderiv ℝ φ (γ x + η • w x) (w x)) η := fun η hη => by
    have h1 := ((hasDerivAt_id η).smul_const (w x)).const_add (γ x)
    have h2 := ((hφ.contDiffAt (hU.mem_nhds (hin η hη).1)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt η h1
    simpa [Function.comp_def] using h2
  obtain ⟨η, hη, he⟩ := exists_hasDerivAt_eq_slope (fun s => φ (γ x + s • w x)) _ hε.1
    (fun η hη => (hd η hη).continuousAt.continuousWithinAt)
    (fun η hη => hd η (Set.Ioo_subset_Icc_self hη))
  have h := (hin η (Set.Ioo_subset_Icc_self hη)).2
  rw [he, zero_smul, add_zero, h0 x hx, sub_zero, sub_zero] at h
  exact (div_pos_iff_of_pos_right hε.1).1 h

/-- **Push-offs to one side of a level set.**  Let `φ` be smooth on an open set and vanish on the
closed curves `a` and `b` inside it.  Two periodic fields along `b` on which the differential of
`φ` is positive give, for all small `ε > 0`, push-offs of `b` with the same linking number with
`a`. -/
theorem eventually_curveLinkingNumber_eq_of_fderiv_pos {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : ContDiffOn ℝ ∞ φ U)
    {a b v v' : ℝ → EuclideanSpace ℝ (Fin 3)} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hv : ContDiff ℝ ∞ v) (hv' : ContDiff ℝ ∞ v') (hpa : Function.Periodic a (2 * Real.pi))
    (hpb : Function.Periodic b (2 * Real.pi)) (hpv : Function.Periodic v (2 * Real.pi))
    (hpv' : Function.Periodic v' (2 * Real.pi)) (ha0 : ∀ t, φ (a t) = 0) (hbU : ∀ t, b t ∈ U)
    (hb0 : ∀ t, φ (b t) = 0) (hpos : ∀ t, 0 < fderiv ℝ φ (b t) (v t))
    (hpos' : ∀ t, 0 < fderiv ℝ φ (b t) (v' t)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), curveLinkingNumber a (fun t => b t + ε • v t) =
      curveLinkingNumber a (fun t => b t + ε • v' t) := by
  have hσ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hmix : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ t,
      0 < fderiv ℝ φ (b t) ((1 - c) • v t + c • v' t) := fun c hc t => by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases eq_or_lt_of_le hc.1 with h | h
    · simp [← h, hpos t]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hc.2]) (hpos t).le)
        (mul_pos h (hpos' t))
  have hev := eventually_forall_pos_of_fderiv_pos
    (K := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (0 + 2 * Real.pi)) (isCompact_Icc.prod isCompact_Icc)
    hU hφ (γ := fun q : ℝ × ℝ => b q.2)
    (w := fun q : ℝ × ℝ => (1 - q.1) • v q.2 + q.1 • v' q.2) (hb.continuous.comp continuous_snd)
    (((continuous_const.sub continuous_fst).smul (hv.continuous.comp continuous_snd)).add
      (continuous_fst.smul (hv'.continuous.comp continuous_snd)))
    (fun q _ => hbU _) (fun q _ => hb0 _) (fun q hq => hmix q.1 hq.1 q.2)
  filter_upwards [hev] with ε hε
  have hσc : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hg₂ : ContDiff ℝ 2 fun p : ℝ × ℝ => b p.2 + ε • ((1 - Real.smoothTransition p.1) • v p.2 +
      Real.smoothTransition p.1 • v' p.2) :=
    ((hb.comp contDiff_snd).add ((((contDiff_const.sub hσc).smul (hv.comp contDiff_snd)).add
      (hσc.smul (hv'.comp contDiff_snd))).const_smul ε)).of_le ENat.LEInfty.out
  have key := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => a s)
    (g₂ := fun u t => b t + ε • ((1 - Real.smoothTransition u) • v t +
      Real.smoothTransition u • v' t))
    ((ha.comp contDiff_snd).of_le ENat.LEInfty.out) hg₂ (fun _ => hpa)
    (fun u t => by simp only [hpb t, hpv t, hpv' t])
    (fun u s t he => by
      obtain ⟨t', ht', e⟩ := (show Function.Periodic
        (fun t => b t + ε • ((1 - Real.smoothTransition u) • v t +
          Real.smoothTransition u • v' t)) (2 * Real.pi) from
        fun t => by simp only [hpb t, hpv t, hpv' t]).exists_mem_Ico₀ Real.two_pi_pos t
      have h := hε (Real.smoothTransition u, t') ⟨hσ u, ht'.1, by linarith [ht'.2]⟩
      rw [show b t' + ε • ((1 - Real.smoothTransition u) • v t' +
        Real.smoothTransition u • v' t') = a s from e.symm.trans he.symm, ha0] at h
      exact lt_irrefl _ h) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, one_smul, zero_smul,
    add_zero, sub_self, zero_add] at key
  unfold curveLinkingNumber
  rw [key]

end Knot
