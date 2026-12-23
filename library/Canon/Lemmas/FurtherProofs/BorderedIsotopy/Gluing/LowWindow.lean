/-
Windows far down a twisted curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.LowWindow
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.KernelMotion
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Inside.InjectivePoints

/-!
# Windows far down a twisted curve

A twisted curve whose surface projection is not constant near a puncture at `-∞` moves along the
translations at points as far down as one likes.

## Main results

* `BorderedFloer.Isotopy.IsSimpleCurve.exists_mem_of_im_lt`: points near a puncture at `-∞`.
* `BorderedFloer.Isotopy.IsSimpleCurve.exists_moving_low`: moving points far down.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer StripCover

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {X : Type}
  [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X]
  {V : Set H.Surface} {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- A point over the strip far down whose value is near that of a puncture at `-∞` is near that
puncture. -/
theorem IsSimpleCurve.exists_mem_of_im_lt [CompactSpace X]
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {q₀ : X} (hq₀ : q₀ ∈ Pm) {U : Set X}
    (hU : U ∈ 𝓝 q₀) :
    ∃ A ∈ 𝓝 (u q₀), ∃ R : ℝ, ∀ p ∉ Pm ∪ Pp, (v p).im < R → u p ∈ A → p ∈ U := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  obtain ⟨A, hA, R, hR⟩ := (h.isInsideCurve hJ).exists_mem_of_im_lt
    (h.asymptotic.1.1.congr fun q hq => (TwistedDiagram.moving_of_mem (.inl hq)).symm) hq₀ hU
  rw [TwistedDiagram.moving_of_mem (.inl hq₀)] at hA
  refine ⟨_, inter_mem hA (h.fixed.1 q₀ hq₀), min R (-H.twist.height), fun p hp hlt hup =>
    hR p hp (hlt.trans_le (min_le_left _ _)) ?_⟩
  rw [TwistedDiagram.moving_of_notMem hp,
    H.twist.apply_eq_bot (hlt.le.trans (min_le_right _ _)), hup.2]
  exact hup.1

/-- **Moving points far down.**  Near a puncture at `-∞` about which the surface projection is not
constant, it moves with the time as far down as one likes. -/
theorem IsSimpleCurve.exists_moving_low
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {q₀ : X} (hq₀ : q₀ ∈ Pm) (c : StripChart v)
    (hc : Disjoint c.source (Pm ∪ Pp)) (hcv : EqOn c.toFun v c.source)
    (hnb : insert q₀ c.source ∈ 𝓝 q₀) {ψ : OpenPartialHomeomorph H.Surface ℂ}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) (hψq : u q₀ ∈ ψ.source)
    (hne : ¬ ∀ᶠ p in 𝓝 q₀, u p = u q₀) (T : ℝ) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t < T, windowPoint s t ∈ c.target ∧
      u (c.invFun (windowPoint s t)) ∈ ψ.source ∧
      deriv (fun t => ψ (u (c.invFun (windowPoint s t)))) t ≠ 0 := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  obtain ⟨R, hR⟩ := exists_high_bot h.isStripMap hq₀ c hnb hcv
    (N := u ⁻¹' ψ.source) (h.continuous.1.continuousAt.preimage_mem_nhds
      (ψ.open_source.mem_nhds hψq))
  by_contra! hcon
  -- the values are constant in the time
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t < R, windowPoint s t ∈ c.target ∧
      u (c.invFun (windowPoint s t)) ∈ ψ.source := fun s hs t ht =>
    hR _ (by simpa [closedStrip] using hs) (by simpa using ht)
  have hconst : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t < min R T,
      u (c.invFun (windowPoint s t)) = u q₀ := by
    intro s hs t₀ ht₀
    set f := fun t => ψ (u (c.invFun (windowPoint s t)))
    have hdiff : ∀ t < min R T, DifferentiableAt ℝ f t := fun t ht => by
      obtain ⟨h1, h2⟩ := hmem s (Ioo_subset_Icc_self hs) t (ht.trans_le (min_le_left _ _))
      have hrb : c.invFun (windowPoint s t) ∉ (𝓡∂ 2).boundary X := fun hb =>
        (c.mem_boundary_iff _ (c.map_target' h1)).1 hb
          (by rw [c.right_inv' h1]; simpa [openStrip] using hs)
      have hd := contDiffAt_reading hJ h hc (c.map_target' h1) hrb hψ h2
      rw [c.right_inv' h1] at hd
      exact (hd.differentiableAt (by simp)).comp (f := windowPoint s) t
        (hasDerivAt_windowPoint s t).differentiableAt
    have heq : ∀ t ≤ t₀, f t = f t₀ := fun t ht => by
      refine IsOpen.is_const_of_deriv_eq_zero isOpen_Iio isPreconnected_Iio
        (fun t ht' => (hdiff t ht').differentiableWithinAt) (fun t ht' => ?_) (ht.trans_lt ht₀) ht₀
      have hm := hmem s (Ioo_subset_Icc_self hs) t (lt_of_lt_of_le ht' (min_le_left _ _))
      exact hcon s hs t (lt_of_lt_of_le ht' (min_le_right _ _)) hm.1 hm.2
    have hlim : Tendsto (fun t => u (c.invFun (windowPoint s t))) atBot (𝓝 (u q₀)) := by
      refine (h.continuous.1.tendsto q₀).comp fun N hN => ?_
      obtain ⟨R', hR'⟩ := exists_high_bot h.isStripMap hq₀ c hnb hcv hN
      exact (eventually_lt_atBot R').mono fun t ht =>
        (hR' _ (by simpa [closedStrip] using Ioo_subset_Icc_self hs) (by simpa using ht)).2
    refine tendsto_nhds_unique ?_ hlim
    refine tendsto_const_nhds.congr' ((eventually_le_atBot t₀).mono fun t ht => ?_)
    exact (ψ.injOn (hmem s (Ioo_subset_Icc_self hs) t
      ((ht.trans_lt ht₀).trans_le (min_le_left _ _))).2
      (hmem s (Ioo_subset_Icc_self hs) t₀ (ht₀.trans_le (min_le_left _ _))).2 (heq t ht)).symm
  -- so it is constant near the puncture
  refine hne ?_
  have hdown := eventually_nhdsWithin_iff.1
    ((h.tendsto.1 q₀ hq₀).eventually (eventually_lt_atBot (min R T)))
  filter_upwards [hdown, hnb] with p hp hpc
  rcases hpc with rfl | hps
  · rfl
  have hpt : v p ∈ c.target := hcv hps ▸ c.map_source' hps
  have hre : (v p).re ∈ Icc (0 : ℝ) 1 := h.strip p (disjoint_left.1 hc hps)
  have him := hp fun he => disjoint_left.1 hc hps (.inl (he ▸ hq₀))
  rw [show p = c.invFun (v p) by rw [← hcv hps]; exact (c.left_inv' hps).symm]
  have hcw : ContinuousWithinAt (fun z => u (c.invFun z)) c.target (v p) :=
    h.continuous.1.continuousAt.comp_continuousWithinAt (c.continuousOn_invFun _ hpt)
  set d : ℝ := if (v p).re ≤ 1 / 2 then 1 else -1 with hd
  have hpath : Tendsto (fun ε : ℝ => windowPoint ((v p).re + ε * d) (v p).im) (𝓝[>] 0)
      (𝓝 (v p)) := by
    have hc' : Continuous fun ε : ℝ => windowPoint ((v p).re + ε * d) (v p).im := by
      unfold windowPoint
      fun_prop
    have := (hc'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [windowPoint, Complex.re_add_im] using this
  have hin : ∀ᶠ ε : ℝ in 𝓝[>] 0, (v p).re + ε * d ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
    rw [hd]
    split_ifs <;> constructor <;> nlinarith [hre.1, hre.2, hε.1, hε.2]
  refine tendsto_nhds_unique (hcw.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hpath, hin.mono
    fun ε hε => (hmem _ (Ioo_subset_Icc_self hε) _ (him.trans_le (min_le_left _ _))).1⟩)) ?_
  exact tendsto_const_nhds.congr' (hin.mono fun ε hε => (hconst _ hε _ him).symm)

end BorderedFloer.Isotopy
