/-
Translates by small heights with small slopes are small translates.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Translate

/-!
# Small heights give small translates

Near the radius in which a wound circle crosses its dual band, the coordinates of the band of the
circle and of the dual band differ by a smooth change which on the radius exchanges the two
coordinates.  So a graph with small height and slope in the first band is, in the second, a graph
over the height with small angle and slope; outside the gap the shift of the winding then
outweighs that slope.  The bounds hold for all small `δ`.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.eventually_translate_bounds`,
  `eventually_radius_bounds`: the angle is smooth and small with its slope, and the angle on the
  upper circle grows with the height.
* `FloerTheory.TorsionNonvanishing.WindFrame.eventually_isSmallTranslate`: small heights with
  small slopes give small translates.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand)

/-- A change of coordinates which exchanges the two axes takes graphs of small height and slope to
curves that are near the second axis with their derivative. -/
theorem eventually_graph_bounds {Ψ : ℝ × ℝ → ℝ × ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hΨ : ContDiffOn ℝ ∞ Ψ W) {a : ℝ} (hax : ∀ s ∈ Icc (-a) a, (s, (0 : ℝ)) ∈ W)
    (h0 : ∀ s, (s, (0 : ℝ)) ∈ W → |s| ≤ a → Ψ (s, 0) = (0, s) ∧ fderiv ℝ Ψ (s, 0) (1, 0) = (0, 1))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (-a) a, ∀ y v : ℝ, |y| ≤ δ → |v| ≤ δ →
      (s, y) ∈ W ∧ |(Ψ (s, y)).1| < ε ∧ |(Ψ (s, y)).2 - s| < ε ∧
        |(fderiv ℝ Ψ (s, y) (1, v)).1| < ε ∧ |(fderiv ℝ Ψ (s, y) (1, v)).2 - 1| < ε := by
  have hev : ∀ᶠ q in 𝓝 ((0, 0) : ℝ × ℝ), ∀ s ∈ Icc (-a) a, (s, q.1) ∈ W ∧
      |(Ψ (s, q.1)).1| < ε ∧ |(Ψ (s, q.1)).2 - s| < ε ∧
      |(fderiv ℝ Ψ (s, q.1) (1, q.2)).1| < ε ∧
      |(fderiv ℝ Ψ (s, q.1) (1, q.2)).2 - 1| < ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have hmem := hax s hs
    obtain ⟨e₀, e₁⟩ := h0 s hmem (abs_le.2 hs)
    have hc : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => ((z.2, z.1.1) : ℝ × ℝ)) ((0, 0), s) := by
      fun_prop
    have h₁ : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => Ψ (z.2, z.1.1)) ((0, 0), s) :=
      (hΨ.continuousOn.continuousAt (hW.mem_nhds hmem)).comp_of_eq hc rfl
    have h₂ : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => fderiv ℝ Ψ (z.2, z.1.1) (1, z.1.2))
        ((0, 0), s) :=
      (((hΨ.continuousOn_fderiv_of_isOpen hW (by simp)).continuousAt
        (hW.mem_nhds hmem)).comp_of_eq hc rfl).clm_apply (by fun_prop)
    have d₁ : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => |(Ψ (z.2, z.1.1)).1|) ((0, 0), s) := h₁.fst.abs
    have d₂ : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => |(Ψ (z.2, z.1.1)).2 - z.2|) ((0, 0), s) :=
      (h₁.snd.sub (by fun_prop)).abs
    have d₃ : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => |(fderiv ℝ Ψ (z.2, z.1.1) (1, z.1.2)).1|)
        ((0, 0), s) := h₂.fst.abs
    have d₄ : ContinuousAt (fun z : (ℝ × ℝ) × ℝ =>
        |(fderiv ℝ Ψ (z.2, z.1.1) (1, z.1.2)).2 - 1|) ((0, 0), s) :=
      (h₂.snd.sub continuousAt_const).abs
    filter_upwards [hc.preimage_mem_nhds (hW.mem_nhds hmem),
      d₁.preimage_mem_nhds (Iio_mem_nhds (by simpa [e₀] using hε)),
      d₂.preimage_mem_nhds (Iio_mem_nhds (by simpa [e₀] using hε)),
      d₃.preimage_mem_nhds (Iio_mem_nhds (by simpa [e₁] using hε)),
      d₄.preimage_mem_nhds (Iio_mem_nhds (by simpa [e₁] using hε))] with z a₀ a₁ a₂ a₃ a₄
    exact ⟨a₀, a₁, a₂, a₃, a₄⟩
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Ioo_mem_nhdsGT hη] with δ hδ s hs y v hy hv
  exact hball (show dist (y, v) ((0, 0) : ℝ × ℝ) < η by
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt (hy.trans_lt hδ.2) (hv.trans_lt hδ.2)) s hs

namespace WindFrame

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {d k : ℕ} (F : WindFrame X d k)

/-- On the radius the band of the circle and the dual band exchange their coordinates. -/
theorem band_eq_dual_zero (i : Fin k) {s : ℝ} (hs : |s| < 1) :
    F.band (F.idx i) (s, 0) = F.dual i (0, s) :=
  (Manifold.circleDescent_exp ((F.isBand_band _).periodic_graph (h := (0 : ℝ → ℝ)) fun _ => rfl)
    s).symm.trans ((F.isRadius i).apply_exp s hs)

/-- The change from the band of a wound circle to its dual band about the radius. -/
theorem exists_transition [RiemannSurface X] (i : Fin k) :
    ∃ (W : Set (ℝ × ℝ)) (Ψ : ℝ × ℝ → ℝ × ℝ), IsOpen W ∧ ContDiffOn ℝ ∞ Ψ W ∧
      (∀ p ∈ W, |(Ψ p).2| < 1 ∧ F.dual i (Ψ p) = F.band (F.idx i) p) ∧
      ∀ s : ℝ, |s| < 1 → ((s, (0 : ℝ)) ∈ W ∧ Ψ (s, 0) = (0, s) ∧
        fderiv ℝ Ψ (s, 0) (1, 0) = (0, 1)) := by
  set Q : Set (ℝ × ℝ) := Ioo (-π) π ×ˢ Ioo (-1 : ℝ) 1
  have hQ : InjOn (F.dual i) Q := fun p hp q hq h =>
    (F.isBand_dual i).eq_of_abs_lt (abs_lt.2 hp.2) (abs_lt.2 hq.2) h
      (abs_lt.2 ⟨by linarith [hp.1.1, hq.1.2], by linarith [hp.1.2, hq.1.1]⟩)
  set W := F.band (F.idx i) ⁻¹' (F.dual i '' Q)
  set Ψ := fun p => invFunOn (F.dual i) Q (F.band (F.idx i) p)
  have hW : IsOpen W :=
    ((Isotopy.isBandSystem F.isBand_dual F.dual_disjoint).isOpen_image i Q
      (isOpen_Ioo.prod isOpen_Ioo) (prod_mono (subset_univ _) Subset.rfl)).preimage
      (F.isBand_band _).contMDiff.continuous
  have hspec : ∀ p ∈ W, Ψ p ∈ Q ∧ F.dual i (Ψ p) = F.band (F.idx i) p := fun p hp =>
    ⟨invFunOn_mem hp, invFunOn_eq hp⟩
  have hsmooth : ContDiffOn ℝ ∞ Ψ W := by
    intro p hp
    obtain ⟨hmem, he⟩ := hspec p hp
    have hloc := (F.isBand_dual i).isLocalDiffeomorphAt (Ψ p) (abs_lt.2 hmem.2)
    have hsrc := he ▸ hloc.localInverse_mem_source
    have hL : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun r => hloc.localInverse (F.band (F.idx i) r)) p :=
      (hloc.contmdiffOn_localInverse.contMDiffAt
        (hloc.localInverse_open_source.mem_nhds hsrc)).comp p ((F.isBand_band _).contMDiff p)
    refine ((contMDiffAt_iff_contDiffAt.1 hL).congr_of_eventuallyEq ?_).contDiffWithinAt
    have h0 : hloc.localInverse (F.band (F.idx i) p) = Ψ p := by
      rw [← he]; exact hloc.localInverse_eqOn_left hloc.localInverse_mem_target
    filter_upwards [hW.mem_nhds hp,
      (F.isBand_band _).contMDiff.continuous.continuousAt.preimage_mem_nhds
        (hloc.localInverse_open_source.mem_nhds hsrc),
      hL.continuousAt.preimage_mem_nhds ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (h0 ▸ hmem))]
      with r hrW hrs hrQ
    exact hQ (hspec r hrW).1 hrQ ((hspec r hrW).2.trans (hloc.localInverse_right_inv hrs).symm)
  refine ⟨W, Ψ, hW, hsmooth, fun p hp => ⟨abs_lt.2 (hspec p hp).1.2, (hspec p hp).2⟩,
    fun s hs => ?_⟩
  have haxis : ∀ r : ℝ, |r| < 1 → (r, (0 : ℝ)) ∈ W ∧ Ψ (r, 0) = (0, r) := fun r hr => by
    have hm : ((0, r) : ℝ × ℝ) ∈ Q :=
      ⟨⟨by linarith [Real.pi_pos], Real.pi_pos⟩, abs_lt.1 hr⟩
    have hW' : (r, (0 : ℝ)) ∈ W := ⟨_, hm, (F.band_eq_dual_zero i hr).symm⟩
    exact ⟨hW', hQ (hspec _ hW').1 hm ((hspec _ hW').2.trans (F.band_eq_dual_zero i hr))⟩
  refine ⟨(haxis s hs).1, (haxis s hs).2, ?_⟩
  have h₁ : HasDerivAt (fun r => Ψ (r, 0)) (fderiv ℝ Ψ (s, 0) (1, 0)) s :=
    ((hsmooth.contDiffAt (hW.mem_nhds (haxis s hs).1)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, (0 : ℝ))) s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s 0))
  refine h₁.unique
    (((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s)).congr_of_eventuallyEq ?_)
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hs] with r hr
  exact (haxis r hr).2

/-- A graph of small height meets a dual band, short of its edges, only near the radius. -/
theorem eventually_mem_radius [T2Space X] (i : Fin k) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ h : ℝ → ℝ, (∀ s, |h s| ≤ δ) → ∀ u (p : ℝ × ℝ), |p.2| ≤ 39 / 40 →
      graphCircle (F.band (F.idx i)) h u = F.dual i p →
        ∃ s ∈ Icc (-197 / 200 : ℝ) (197 / 200), F.band (F.idx i) (s, h s) = F.dual i p := by
  set M := F.dual i '' (univ ×ˢ Icc (-(39 / 40 : ℝ)) (39 / 40))
  set S := Icc (-π) π \ Ioo (-197 / 200 : ℝ) (197 / 200)
  have hev : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ s ∈ S, F.band (F.idx i) (s, y) ∉ M := by
    refine (isCompact_Icc.diff isOpen_Ioo).eventually_forall_of_forall_eventually fun s hs => ?_
    refine ((F.isBand_band _).contMDiff.continuous.comp continuous_swap).continuousAt.eventually
      ((F.isBand_dual i).isClosed_image_middle.isOpen_compl.mem_nhds fun hm => ?_)
    obtain ⟨p, ⟨-, hp⟩, he⟩ := hm
    have hp1 : |p.2| < 1 := (abs_le.2 hp).trans_lt (by norm_num)
    obtain ⟨θ, hθ, hθe⟩ := (F.isRadius i).eq_exp (Circle.exp s) p hp1
      ((Manifold.circleDescent_exp
        ((F.isBand_band _).periodic_graph (h := (0 : ℝ → ℝ)) fun _ => rfl) s).trans he.symm)
    have hθp : θ = p.2 := by
      refine (((F.isBand_dual i).injective p (0, θ) hp1 hθ ?_).1).symm
      rw [← (F.isRadius i).apply_exp θ hθ, ← hθe]
      exact he.trans (Manifold.circleDescent_exp
        ((F.isBand_band _).periodic_graph (h := (0 : ℝ → ℝ)) fun _ => rfl) s).symm
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hθe
    have hb := abs_le.2 hp
    rw [← hθp] at hb
    have hm0 : m = 0 := Int.abs_lt_one_iff.1 <| by
      have h1 : |(m : ℝ) * (2 * π)| < 1 * (2 * π) := by
        rw [show (m : ℝ) * (2 * π) = s - θ by linarith, one_mul]
        exact abs_lt.2 ⟨by linarith [hs.1.1, (abs_le.1 hb).2, Real.pi_gt_three],
          by linarith [hs.1.2, (abs_le.1 hb).1, Real.pi_gt_three]⟩
      rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_mul_iff_of_pos_right Real.two_pi_pos] at h1
      exact_mod_cast h1
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
    exact hs.2 ⟨by linarith [(abs_le.1 hb).1], by linarith [(abs_le.1 hb).2]⟩
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Ioo_mem_nhdsGT hη] with δ hδ h hh u p hp he
  refine ⟨Complex.arg u, ?_, he⟩
  by_contra hout
  refine hball (show dist (h (Complex.arg u)) 0 < η by
    rw [Real.dist_eq, sub_zero]; exact (hh _).trans_lt hδ.2) (Complex.arg u)
    ⟨⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, fun hin => hout (Ioo_subset_Icc_self hin)⟩
    ⟨p, ⟨trivial, abs_le.1 hp⟩, ?_⟩
  exact he.symm

/-- **A translate with small height and slope in a dual band**: its angle is smooth, unique and
small with its slope, and the angle on the upper circle grows with the height. -/
theorem eventually_translate_bounds [RiemannSurface X] (i : Fin k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ h : Fin d → ℝ → ℝ, ContDiff ℝ ∞ (h (F.idx i)) →
      Periodic (h (F.idx i)) (2 * π) → (∀ s, |h (F.idx i) s| ≤ δ) →
      (∀ s, |deriv (h (F.idx i)) s| ≤ δ) →
      (∃ ρ : ℝ → ℝ, ∀ t, |t| < 39 / 40 → ContDiffAt ℝ ∞ ρ t ∧ 0 < deriv ρ t ∧
        F.band (F.idx i) (ρ t, h (F.idx i) (ρ t)) = F.dual i (F.translateRadius h i t, t)) ∧
      (∀ t, |t| < 39 / 40 → |F.translateRadius h i t| < F.gap ∧
        F.dual i (F.translateRadius h i t, t) ∈
          range (graphCircle (F.band (F.idx i)) (h (F.idx i))) ∧
        ContDiffAt ℝ ∞ (F.translateRadius h i) t ∧
        |F.translateRadius h i t| ≤ ε ∧ |deriv (F.translateRadius h i) t| ≤ ε) ∧
      ∀ p : ℝ × ℝ, |p.2| < 39 / 40 →
        F.dual i p ∈ range (graphCircle (F.band (F.idx i)) (h (F.idx i))) →
          ∃ l : ℤ, p.1 = F.translateRadius h i p.2 + l * (2 * π) := by
  obtain ⟨W, Ψ, hW, hΨ, hspec, hax⟩ := F.exists_transition i
  set ε' := min (min (ε / 2) F.gap) (1 / 200)
  have hε' : 0 < ε' := lt_min (lt_min (half_pos hε) F.gap_pos) (by norm_num)
  have hεgap : ε' ≤ F.gap := (min_le_left _ _).trans (min_le_right _ _)
  have hε2 : ε' ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε₀ : ε' ≤ 1 / 200 := min_le_right _ _
  have ha1 : ∀ s ∈ Icc (-(197 / 200 : ℝ)) (197 / 200), |s| < 1 := fun s hs =>
    (abs_le.2 hs).trans_lt (by norm_num)
  filter_upwards [eventually_graph_bounds (a := 197 / 200) hW hΨ (fun s hs => (hax s (ha1 s hs)).1)
      (fun s _ hs => (hax s (hs.trans_lt (by norm_num))).2) hε', F.eventually_mem_radius i]
    with δ hbd hnear h hsm hper hlt hslope
  set g := h (F.idx i)
  set r : ℝ → ℝ × ℝ := fun s => Ψ (s, g s)
  have hb := fun s hs => hbd s hs (g s) (deriv g s) (hlt s) (hslope s)
  have hrd : ∀ s ∈ Icc (-(197 / 200 : ℝ)) (197 / 200), ContDiffAt ℝ ∞ r s ∧
      HasDerivAt r (fderiv ℝ Ψ (s, g s) (1, deriv g s)) s := fun s hs =>
    have hΨs := hΨ.contDiffAt (hW.mem_nhds (hb s hs).1)
    ⟨hΨs.comp s (contDiff_id.prodMk hsm).contDiffAt,
      (hΨs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun u => (u, g u)) s
        ((hasDerivAt_id s).prodMk (hsm.differentiable (by simp) s).hasDerivAt)⟩
  have hgraph : ∀ s ∈ Icc (-(197 / 200 : ℝ)) (197 / 200),
      F.dual i (r s) ∈ range (graphCircle (F.band (F.idx i)) g) := fun s hs =>
    ⟨Circle.exp s, (Manifold.circleDescent_exp ((F.isBand_band _).periodic_graph hper) s).trans
      (hspec _ (hb s hs).1).2.symm⟩
  have hT : ContinuousOn (fun s => (r s).2) (Icc (-(197 / 200)) (197 / 200)) := fun s hs =>
    ((hrd s hs).1.continuousAt.snd).continuousWithinAt
  have hmono : StrictMonoOn (fun s => (r s).2) (Icc (-(197 / 200)) (197 / 200)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hT fun s hs => by
      rw [interior_Icc] at hs
      have hs' := Ioo_subset_Icc_self hs
      have hd : HasDerivAt (fun u => (r u).2) (fderiv ℝ Ψ (s, g s) (1, deriv g s)).2 s :=
        (hasFDerivAt_snd (p := r s)).comp_hasDerivAt (f := r) s (hrd s hs').2
      rw [hd.deriv]
      have := (abs_lt.1 (hb s hs').2.2.2.2).1
      linarith
  -- a point of the graph in the band is a point of the curve
  have hkey : ∀ p : ℝ × ℝ, |p.2| < 39 / 40 → F.dual i p ∈ range (graphCircle (F.band (F.idx i)) g) →
      ∃ s ∈ Icc (-(197 / 200 : ℝ)) (197 / 200), (r s).2 = p.2 ∧
        ∃ l : ℤ, p.1 = (r s).1 + l * (2 * π) := by
    rintro p hp ⟨u, hu⟩
    obtain ⟨s, hs, he⟩ := hnear g hlt u p hp.le hu
    rw [neg_div] at hs
    obtain ⟨h2, l, hl⟩ := (F.isBand_dual i).injective p (r s) (hp.trans (by norm_num))
      (hspec _ (hb s hs).1).1 (he.symm.trans (hspec _ (hb s hs).1).2.symm)
    exact ⟨s, hs, h2.symm, l, by linarith⟩
  have hval : ∀ s ∈ Icc (-(197 / 200 : ℝ)) (197 / 200), ∀ t, |t| < 39 / 40 → (r s).2 = t →
      F.translateRadius h i t = (r s).1 := by
    intro s hs t ht hst
    obtain ⟨hlt', hmem'⟩ := Classical.epsilon_spec (p := fun θ => |θ| < F.gap ∧
      F.dual i (θ, t) ∈ range (graphCircle (F.band (F.idx i)) (h (F.idx i))))
      ⟨(r s).1, (hb s hs).2.1.trans_le hεgap, by rw [← hst]; exact hgraph s hs⟩
    obtain ⟨s', hs', hst', l, hl⟩ := hkey (F.translateRadius h i t, t) ht hmem'
    obtain rfl := hmono.injOn hs' hs (hst'.trans hst.symm)
    have hl0 : l = 0 := Int.abs_lt_one_iff.1 <| by
      have h1 : |(l : ℝ) * (2 * π)| < 1 * (2 * π) := by
        rw [show (l : ℝ) * (2 * π) = F.translateRadius h i t - (r s').1 by
          linarith [show F.translateRadius h i t = (r s').1 + l * (2 * π) from hl], one_mul]
        refine (abs_sub _ _).trans_lt ?_
        linarith [show |F.translateRadius h i t| < F.gap from hlt', (hb s' hs').2.1, F.gap_lt]
      rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_mul_iff_of_pos_right Real.two_pi_pos] at h1
      exact_mod_cast h1
    simpa [hl0] using hl
  set σ : ℝ → ℝ := invFunOn (fun s => (r s).2) (Icc (-(197 / 200)) (197 / 200))
  suffices hmain : ∀ t, |t| < 39 / 40 → (ContDiffAt ℝ ∞ σ t ∧ 0 < deriv σ t ∧
      F.band (F.idx i) (σ t, g (σ t)) = F.dual i (F.translateRadius h i t, t)) ∧
      |F.translateRadius h i t| < F.gap ∧ F.dual i (F.translateRadius h i t, t) ∈
        range (graphCircle (F.band (F.idx i)) g) ∧
      ContDiffAt ℝ ∞ (F.translateRadius h i) t ∧
      |F.translateRadius h i t| ≤ ε ∧ |deriv (F.translateRadius h i) t| ≤ ε from
    ⟨⟨σ, fun t ht => (hmain t ht).1⟩, fun t ht => (hmain t ht).2, fun p hp hmem => by
      obtain ⟨s, hs, hst, l, hl⟩ := hkey p hp hmem
      exact ⟨l, by rw [hval s hs p.2 hp hst]; exact hl⟩⟩
  intro t ht
  have ht' := abs_lt.1 ht
  obtain ⟨s, hs, hst : (r s).2 = t⟩ := intermediate_value_Ioo (by norm_num) hT
    ⟨(show (r (-(197 / 200))).2 < t by
        linarith [(abs_lt.1 (hb _ (left_mem_Icc.2 (by norm_num))).2.2.1).2]),
      (show t < (r (197 / 200)).2 by
        linarith [(abs_lt.1 (hb _ (right_mem_Icc.2 (by norm_num))).2.2.1).1])⟩
  have hs' := Ioo_subset_Icc_self hs
  obtain ⟨-, hb₁, -, hb₃, hb₄⟩ := hb s hs'
  have he := hval s hs' t ht hst
  set D := fderiv ℝ Ψ (s, g s) (1, deriv g s)
  have hD : HasDerivAt (fun u => (r u).2) D.2 s :=
    (hasFDerivAt_snd (p := r s)).comp_hasDerivAt s (hrd s hs').2
  have hD0 : 1 / 2 < D.2 := by linarith [(abs_lt.1 hb₄).1]
  have hTs : ContDiffAt ℝ ∞ (fun u => (r u).2) s := contDiffAt_snd.comp s (hrd s hs').1
  have hne : D.2 ≠ 0 := by linarith
  set φ := hTs.localInverse (hD.hasFDerivAt_equiv hne) (by simp)
  have hφ : ContDiffAt ℝ ∞ φ t := hst ▸ hTs.to_localInverse (hD.hasFDerivAt_equiv hne) (by simp)
  have hφ0 : φ t = s := hst ▸ hTs.localInverse_apply_image (hD.hasFDerivAt_equiv hne) (by simp)
  have hright : ∀ᶠ v in 𝓝 t, (r (φ v)).2 = v := hst ▸
    (hTs.hasStrictFDerivAt' (hD.hasFDerivAt_equiv hne) (by simp)).eventually_right_inverse
  have heq : F.translateRadius h i =ᶠ[𝓝 t] fun v => (r (φ v)).1 := by
    filter_upwards [hright, hφ.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (hφ0.symm ▸ hs.1)
      (hφ0.symm ▸ hs.2)), (isOpen_lt continuous_abs continuous_const).mem_nhds ht] with v h1 h2 h3
    exact hval (φ v) (Ioo_subset_Icc_self h2) v h3 h1
  have hφd : HasDerivAt φ D.2⁻¹ t :=
    HasDerivAt.of_local_left_inverse hφ.continuousAt (hφ0.symm ▸ hD) hne hright
  have hσ : σ =ᶠ[𝓝 t] φ := by
    filter_upwards [hright, hφ.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (hφ0.symm ▸ hs.1)
      (hφ0.symm ▸ hs.2))] with v h1 h2
    have hv : ∃ u ∈ Icc (-(197 / 200 : ℝ)) (197 / 200), (r u).2 = v :=
      ⟨φ v, Ioo_subset_Icc_self h2, h1⟩
    exact hmono.injOn (invFunOn_mem hv) (Ioo_subset_Icc_self h2) ((invFunOn_eq hv).trans h1.symm)
  have hσ0 : σ t = s := hσ.self_of_nhds.trans hφ0
  refine ⟨⟨hφ.congr_of_eventuallyEq hσ, by
    rw [hσ.deriv_eq, hφd.deriv]
    exact inv_pos.2 (by linarith), ?_⟩,
    he ▸ hb₁.trans_le hεgap, by rw [he, ← hst]; exact hgraph s hs', ?_⟩
  · rw [hσ0, he, ← hst]
    exact (hspec _ (hb s hs').1).2.symm
  refine ⟨((contDiffAt_fst.comp t ((hφ0.symm ▸ (hrd s hs').1).comp t hφ))).congr_of_eventuallyEq
    heq, he ▸ (hb₁.le.trans (hε2.trans (half_le_self hε.le))), ?_⟩
  have hrad : HasDerivAt (fun v => (r (φ v)).1) (D.1 * D.2⁻¹) t :=
    ((hasFDerivAt_fst (p := r s)).comp_hasDerivAt s (hrd s hs').2).comp_of_eq t hφd hφ0.symm
  rw [heq.deriv_eq, hrad.deriv, abs_mul, abs_inv, abs_of_pos (by linarith : (0 : ℝ) < D.2),
    ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
  exact hb₃.le.trans (hε2.trans (by nlinarith))

/-- **The angle of a translate with small height and slope** is smooth, unique and small with its
slope. -/
theorem eventually_radius_bounds [RiemannSurface X] (i : Fin k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ h : Fin d → ℝ → ℝ, ContDiff ℝ ∞ (h (F.idx i)) →
      Periodic (h (F.idx i)) (2 * π) → (∀ s, |h (F.idx i) s| ≤ δ) →
      (∀ s, |deriv (h (F.idx i)) s| ≤ δ) →
      (∀ t, |t| < 39 / 40 → |F.translateRadius h i t| < F.gap ∧
        F.dual i (F.translateRadius h i t, t) ∈
          range (graphCircle (F.band (F.idx i)) (h (F.idx i))) ∧
        ContDiffAt ℝ ∞ (F.translateRadius h i) t ∧
        |F.translateRadius h i t| ≤ ε ∧ |deriv (F.translateRadius h i) t| ≤ ε) ∧
      ∀ p : ℝ × ℝ, |p.2| < 39 / 40 →
        F.dual i p ∈ range (graphCircle (F.band (F.idx i)) (h (F.idx i))) →
          ∃ l : ℤ, p.1 = F.translateRadius h i p.2 + l * (2 * π) :=
  (F.eventually_translate_bounds i hε).mono fun _ hb h hsm hper hlt hslope =>
    (hb h hsm hper hlt hslope).2

/-- On a piece the slope of the turns is bounded below outside the gap. -/
theorem exists_pos_le_deriv_turns (n : ℤ) {c : ℝ} (hc : 0 < c) (P : Piece) :
    ∃ m : ℝ, 0 < m ∧ ∀ t ∈ P.heights, (∀ l : ℤ, c ≤ |turns n t - l|) →
      m ≤ P.sign * deriv (turns 1) t := by
  set K := {t ∈ Icc P.lo P.hi | ∀ l : ℤ, c ≤ |turns n t - l|}
  have hKc : IsCompact K := by
    refine isCompact_Icc.of_isClosed_subset ?_ fun t ht => ht.1
    have : K = Icc P.lo P.hi ∩ ⋂ l : ℤ, {t | c ≤ |turns n t - l|} := by ext; simp [K]
    rw [this]
    exact isClosed_Icc.inter (isClosed_iInter fun l => isClosed_le continuous_const
      (((contDiff_turns n).continuous.sub continuous_const).abs))
  have hK : K ⊆ P.heights := fun t ⟨ht, hout⟩ => by
    refine ⟨lt_of_le_of_ne ht.1 fun e => ?_, lt_of_le_of_ne ht.2 fun e => ?_⟩
    · have := hout (P.first n)
      rw [← e, P.turns_lo, sub_self, abs_zero] at this
      linarith
    · have := hout (P.last n)
      rw [e, P.turns_hi, sub_self, abs_zero] at this
      linarith
  obtain ⟨m, hm, hle⟩ := hKc.exists_forall_le'
    (continuous_const.mul ((contDiff_turns 1).continuous_deriv (by simp))).continuousOn
    fun t ht => P.sign_mul_deriv_turns_pos (hK ht)
  exact ⟨m, hm, fun t ht hout => hle t ⟨Ioo_subset_Icc_self ht, hout⟩⟩

/-- **Small heights with small slopes give small translates.** -/
theorem eventually_isSmallTranslate [RiemannSurface X] (n : ℤ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ h : Fin d → ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (h j)) →
      (∀ j, Periodic (h j) (2 * π)) → (∀ j s, |h j s| ≤ δ) → (∀ j s, |deriv (h j) s| ≤ δ) →
      F.IsSmallTranslate n h := by
  have hc : (0 : ℝ) < F.gap / (4 * π) := div_pos F.gap_pos (by positivity)
  choose m hm hmle using exists_pos_le_deriv_turns n hc
  set μ := min (m .fall) (min (m .rise) (m .far))
  have hμ : 0 < μ := lt_min (hm _) (lt_min (hm _) (hm _))
  have hμle : ∀ P, μ ≤ m P := fun P => by
    cases P <;> simp [μ]
  set ε := min (F.gap / 2) μ
  have hε : 0 < ε := lt_min (half_pos F.gap_pos) hμ
  have hturn : ∀ᶠ y in 𝓝 (0 : ℝ), |turns n (-3 / 4 + y / 4)| < 1 / 2 := by
    have hcont : Continuous fun y : ℝ => |turns n (-3 / 4 + y / 4)| :=
      ((contDiff_turns n).continuous.comp (by fun_prop)).abs
    exact hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simp [turns_half]))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hturn
  filter_upwards [eventually_all.2 fun i => F.eventually_radius_bounds i hε,
    Ioo_mem_nhdsGT (lt_min hη one_pos)] with δ hb hδ h hsm hper hlt hslope
  have hb' := fun i => hb i h (hsm _) (hper _) (hlt _) (hslope _)
  refine ⟨hsm, hper, fun j s => (hlt j s).trans_lt (hδ.2.trans_le (min_le_right _ _)),
    fun i s => hball ?_, fun i t ht => ⟨((hb' i).1 t ht).1, ((hb' i).1 t ht).2.1⟩,
    fun i t ht => (((hb' i).1 t (abs_lt.2 ⟨by linarith [ht.1], ht.2⟩)).2.2.1).contDiffWithinAt,
    fun i => (hb' i).2, fun i P t ht hout => ?_⟩
  · rw [Real.dist_eq, sub_zero]
    exact (hlt _ s).trans_lt (hδ.2.trans_le (min_le_left _ _))
  have ht' := Piece.abs_lt_of_mem_Icc (Ioo_subset_Icc_self ht)
  obtain ⟨-, -, hcd, hρ, hρ'⟩ := (hb' i).1 t ht'
  have hn : n ≠ 0 := fun hn => by
    have h0 := hout 0
    simp [windAngle, turnShift, hn] at h0
    linarith [hρ.trans (min_le_left _ _), F.gap_pos]
  have hout' : ∀ l : ℤ, F.gap / (4 * π) ≤ |turns n t - l| := fun l => by
    have h1 : |F.windAngle n h i t - l * (2 * π)| ≤
        |F.translateRadius h i t| + |turns n t - l| * (2 * π) := by
      rw [windAngle, turnShift, show F.translateRadius h i t + 2 * π * turns n t - l * (2 * π) =
        F.translateRadius h i t + (turns n t - l) * (2 * π) by ring]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos Real.two_pi_pos])
    rw [div_le_iff₀ (by positivity)]
    linarith [hout l, hρ.trans (min_le_left _ _)]
  have hd : deriv (F.windAngle n h i) t =
      deriv (F.translateRadius h i) t + 2 * π * n * deriv (turns 1) t := by
    have e : F.windAngle n h i = fun u => F.translateRadius h i u + 2 * π * n * turns 1 u :=
      funext fun u => by rw [windAngle, turnShift, turns_eq_mul]; ring
    rw [e]
    exact ((hcd.differentiableAt (by simp)).hasDerivAt.add
      ((((contDiff_turns 1).differentiable (by simp)) t).hasDerivAt.const_mul _)).deriv
  have hslope' := hmle P t ht hout'
  have hsign : |((P.sign : ℤ) : ℝ)| = 1 := by cases P <;> simp [Piece.sign]
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  set ρ' := deriv (F.translateRadius h i) t
  set q : ℝ := P.sign * deriv (turns 1) t
  have hρμ : |ρ'| ≤ μ := hρ'.trans (min_le_right _ _)
  have hqμ : μ ≤ q := (hμle P).trans hslope'
  have hlow : -(|(n : ℝ)| * μ) ≤ (P.sign : ℝ) * n * ρ' := by
    refine (neg_le_neg ?_).trans (neg_abs_le _)
    rw [abs_mul, abs_mul, hsign, one_mul]
    exact mul_le_mul_of_nonneg_left hρμ (abs_nonneg _)
  have hmain : |(n : ℝ)| * μ < 2 * π * (n : ℝ) ^ 2 * q := by
    rw [← sq_abs (n : ℝ), sq]
    have h1 : |(n : ℝ)| * μ ≤ |(n : ℝ)| * |(n : ℝ)| * q :=
      (mul_le_mul_of_nonneg_left hqμ (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg _) hn1) (hμ.le.trans hqμ))
    have h2 : 0 < |(n : ℝ)| * |(n : ℝ)| * q :=
      mul_pos (by nlinarith) (hμ.trans_le hqμ)
    nlinarith [Real.pi_gt_three]
  rw [hd]
  push_cast
  rw [show (P.sign : ℝ) * n * (ρ' + 2 * π * n * deriv (turns 1) t) =
    P.sign * n * ρ' + 2 * π * n ^ 2 * q by simp only [q]; ring]
  linarith

end WindFrame

end FloerTheory.TorsionNonvanishing
