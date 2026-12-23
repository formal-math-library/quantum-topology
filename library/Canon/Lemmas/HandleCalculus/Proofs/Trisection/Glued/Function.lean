/-
A Morse function and a wall system from heights on the three pieces.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Steps
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Walls
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchStep
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ZeroIndex
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LinearBox

/-!
# Gluing heights across walls

Let a field cross three walls upwards and increase a height inside each of the three pieces that
they cut out, off its zeros.  Then it is a pseudo-gradient of a Morse function, the heights glued
by steps across the walls, and the walls are a wall system of it.

## Main results

* `HandleCalculus.Trisect.exists_isWallSystem_of_heights`.
-/

noncomputable section

open Set Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]

/-- A field increasing heights inside the pieces of three walls which it crosses upwards has a
Morse function, and the walls are a wall system of it. -/
theorem exists_isWallSystem_of_heights {X : M → EuclideanSpace ℝ (Fin 4)}
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    {W : WallTriple M} {H : Fin 3 → M → ℝ}
    (hleft : IsFlowCut X W.left) (hright : IsFlowCut X W.right) (htop : IsFlowCut X W.top)
    (hpos : ∀ x, W.left x = 0 → W.right x < 0 → 0 < W.top x)
    (hneg : ∀ x, W.left x = 0 → 0 < W.right x → W.top x < 0)
    (heq : ∀ x, W.left x = 0 → W.right x = 0 →
      ∀ᶠ y in 𝓝 x, W.left y = 0 → W.top y = -W.right y)
    (hindep : ∀ x, W.left x = 0 → W.right x = 0 → LinearIndependent ℝ
      ![differential (𝓡 4) 𝓘(ℝ, ℝ) W.left x, differential (𝓡 4) 𝓘(ℝ, ℝ) W.right x])
    (hcov : ⋃ c, W.piece c = univ)
    (hdis : Pairwise fun c d => Disjoint (interior (W.piece c)) (W.piece d))
    (hH : ∀ c, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (H c) (interior (W.piece c)))
    (hrise : ∀ c, ∀ x ∈ interior (W.piece c), X x ≠ 0 →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (H c) x (X x))
    (hzero : ∀ p, X p = 0 → ∃ c i, p ∈ interior (W.piece c) ∧ IsLinearZero X p i ∧
      IsNondegenerateCriticalPoint (𝓡 4) (H c) p ∧ (W.left p < 0 ↔ i ≤ 1) ∧
        (W.right p < 0 ↔ i ≤ 1) ∧ (W.top p < 0 ↔ i ≤ 2)) :
    ∃ (φ : ℝ → M → M) (f : M → ℝ),
      IsMorseFunction (𝓡 4) f ∧ IsPseudoGradient f X ∧ IsWallSystem X φ W := by
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX
  set w : Fin 3 → M → ℝ := ![W.left, W.right, W.top] with hw
  have hwc : ∀ l, IsFlowCut X (w l) := Fin.forall_fin_succ.2 ⟨hleft, Fin.forall_fin_two.2
    ⟨hright, htop⟩⟩
  -- a band about the walls which the field crosses upwards
  obtain ⟨ε, hε, hband⟩ : ∃ ε > (0 : ℝ), ∀ l x, |w l x| ≤ ε →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (w l) x (X x) := by
    have hA : ∀ l, IsCompact {x | differential (𝓡 4) 𝓘(ℝ, ℝ) (w l) x (X x) ≤ 0} := fun l =>
      (isClosed_le (continuous_differential_apply hX (hwc l).contMDiff)
        continuous_const).isCompact
    have hev : ∀ l, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x, |w l x| ≤ ε →
        0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (w l) x (X x) := fun l => by
      rcases eq_empty_or_nonempty {x | differential (𝓡 4) 𝓘(ℝ, ℝ) (w l) x (X x) ≤ 0} with
        h0 | hne
      · exact Eventually.of_forall fun ε x _ => not_le.1 (eq_empty_iff_forall_notMem.1 h0 x)
      obtain ⟨x₀, hx₀, hmin⟩ := (hA l).exists_isMinOn hne
        (hwc l).contMDiff.continuous.abs.continuousOn
      have h0 : 0 < |w l x₀| := abs_pos.2 fun h0 => ((hwc l).pos x₀ h0).not_ge hx₀
      filter_upwards [Ioo_mem_nhdsGT h0] with ε hεI x hx
      by_contra hcon
      exact (hεI.2.trans_le (isMinOn_iff.1 hmin x (not_lt.1 hcon))).not_ge hx
    obtain ⟨ε, hε', hε⟩ := ((eventually_all.2 hev).and self_mem_nhdsWithin).exists
    exact ⟨ε, hε, hε'⟩
  have hz0 : ∀ p, X p = 0 → ∀ l, ε < |w l p| := fun p hp l => not_le.1 fun hle => by
    have := hband l p hle
    rw [hp, map_zero] at this
    exact lt_irrefl _ this
  -- outside the band a point is in the interior of a piece
  have hint : ∀ c x, x ∈ W.piece c → (∀ l, ε ≤ |w l x|) → x ∈ interior (W.piece c) := by
    intro c x hx hfar
    have hne : ∀ l, w l x ≠ 0 := fun l h0 => by
      have := hfar l
      rw [h0, abs_zero] at this
      exact absurd this (not_le.2 hε)
    have ha : W.left x ≠ 0 := hne 0
    have hb : W.right x ≠ 0 := hne 1
    have hc : W.top x ≠ 0 := hne 2
    have cl := hleft.contMDiff.continuous
    have cr := hright.contMDiff.continuous
    have ct := htop.contMDiff.continuous
    refine mem_interior_iff_mem_nhds.2 ?_
    fin_cases c
    · filter_upwards [cl.continuousAt.eventually_lt continuousAt_const (hx.1.lt_of_ne ha),
        cr.continuousAt.eventually_lt continuousAt_const (hx.2.lt_of_ne hb)] with y h1 h2
      exact ⟨h1.le, h2.le⟩
    · filter_upwards [continuousAt_const.eventually_lt cr.continuousAt (hx.1.lt_of_ne hb.symm),
        ct.continuousAt.eventually_lt continuousAt_const (hx.2.lt_of_ne hc)] with y h1 h2
      exact ⟨h1.le, h2.le⟩
    · filter_upwards [continuousAt_const.eventually_lt cl.continuousAt (hx.1.lt_of_ne ha.symm),
        continuousAt_const.eventually_lt ct.continuousAt (hx.2.lt_of_ne hc.symm)] with y h1 h2
      exact ⟨h1.le, h2.le⟩
  set A : Fin 3 → Set M := fun c => W.piece c ∩ {x | ∀ l, ε ≤ |w l x|}
  have hAc : ∀ c, IsClosed (A c) := fun c => by
    refine IsClosed.inter ?_ (by
      simpa only [ofPred_forall] using isClosed_iInter fun l =>
        isClosed_le continuous_const (hwc l).contMDiff.continuous.abs)
    have cl := hleft.contMDiff.continuous
    have cr := hright.contMDiff.continuous
    have ct := htop.contMDiff.continuous
    fin_cases c
    exacts [(isClosed_le cl continuous_const).inter (isClosed_le cr continuous_const),
      (isClosed_le continuous_const cr).inter (isClosed_le ct continuous_const),
      (isClosed_le continuous_const cl).inter (isClosed_le continuous_const ct)]
  have hN : ∀ c, ∃ K, IsCompact K ∧ A c ⊆ interior K ∧ K ⊆ interior (W.piece c) := fun c =>
    exists_compact_between (hAc c).isCompact isOpen_interior fun x hx => hint c x hx.1 hx.2
  choose K hKc hAK hK using hN
  choose χ hχ1 hχ0 hχI using fun c =>
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 4) (n := ⊤) (hAc c) (hAK c)
  set g : Fin 3 → M → ℝ := fun c x => χ c x * H c x
  have hsupp : ∀ c, tsupport (g c) ⊆ K c := fun c =>
    closure_minimal (fun x hx => by_contra fun hxK => hx (by simp [g, hχ0 c x hxK]))
      (hKc c).isClosed
  have hgs : ∀ c, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (g c) := fun c =>
    contMDiff_of_tsupport fun x hx => ((χ c).contMDiff x).mul
      ((hH c).contMDiffAt (isOpen_interior.mem_nhds (hK c (hsupp c hx))))
  set f₀ : M → ℝ := fun x => ∑ c, g c x with hf₀
  have hnear : ∀ c, ∀ x ∈ A c, f₀ =ᶠ[𝓝 x] H c := fun c x hx => by
    filter_upwards [eventually_nhdsSet_iff_forall.1 (hχ1 c) x hx,
      isOpen_interior.mem_nhds (hint c x hx.1 hx.2)] with y hy hyi
    simp only [hf₀]
    rw [Finset.sum_eq_single c (fun d _ hdc => ?_) (by simp)]
    · simp [g, hy]
    · refine mul_eq_zero_of_left (hχ0 d y fun hyK => ?_) _
      exact disjoint_left.1 (hdis (Ne.symm hdc)) hyi (interior_subset (hK d hyK))
  have hcuts : ∀ l : Fin 3 × Set.Icc (-ε) ε, IsFlowCut X fun x => w l.1 x - l.2.1 := by
    refine fun l => ⟨(hwc l.1).contMDiff.sub contMDiff_const, fun x hx => ?_⟩
    have hval : w l.1 x = l.2.1 := sub_eq_zero.1 hx
    have hd : differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => w l.1 y - l.2.1) x (X x) =
        differential (𝓡 4) 𝓘(ℝ, ℝ) (w l.1) x (X x) :=
      hφ.differential_eq_of_hasDerivAt ((hwc l.1).contMDiff.sub contMDiff_const) (by
        have h1 := hφ.hasDerivAt_comp ((hwc l.1).contMDiff.mdifferentiable (by simp)) x 0
        rw [hφ.map_zero] at h1
        exact h1.sub_const _)
    rw [hd]
    exact hband l.1 x (hval ▸ abs_le.2 l.2.2)
  have hzeros : ∀ p, X p = 0 → IsNondegenerateCriticalPoint (𝓡 4) f₀ p ∧
      ∀ᶠ x in 𝓝[≠] p, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) f₀ x (X x) := fun p hp => by
    obtain ⟨c, i, hpc, hlz, hnd, -⟩ := hzero p hp
    have hpA : p ∈ A c := ⟨interior_subset hpc, fun l => (hz0 p hp l).le⟩
    refine ⟨hnd.congr_of_eventuallyEq (hnear c p hpA), eventually_nhdsWithin_iff.2 ?_⟩
    obtain ⟨e, he⟩ := hlz.exists_chart
    filter_upwards [(hnear c p hpA).eventuallyEq_nhds, isOpen_interior.mem_nhds hpc,
      e.open_source.mem_nhds he.mem_source] with y hy hyi hye hyp
    rw [differential, hy.mfderiv_eq]
    exact hrise c y hyi fun h0 => hyp ((he.eq_zero_iff hye).1 h0)
  have hcross : ∀ x, X x ≠ 0 → differential (𝓡 4) 𝓘(ℝ, ℝ) f₀ x (X x) ≤ 0 →
      ∃ l : Fin 3 × Set.Icc (-ε) ε, ∃ t, w l.1 (φ t x) - l.2.1 = 0 := fun x hx hD => by
    by_cases hfar : ∀ l, ε ≤ |w l x|
    · obtain ⟨c, hc⟩ := mem_iUnion.1 (hcov.ge (mem_univ x))
      have := hrise c x (hint c x hc hfar) hx
      rw [differential, ← (hnear c x ⟨hc, hfar⟩).mfderiv_eq] at this
      exact absurd hD this.not_ge
    · push Not at hfar
      obtain ⟨l, hl⟩ := hfar
      exact ⟨(l, ⟨w l x, abs_le.1 hl.le⟩), 0, by simp [hφ.map_zero]⟩
  obtain ⟨f, hfm, hfX⟩ := exists_isPseudoGradient_of_cuts hX hφ hcuts
    (contMDiff_finsetSum fun c _ => hgs c) hzeros hcross
  have hidx : ∀ p i, IsLinearZero X p i →
      (W.left p < 0 ↔ i ≤ 1) ∧ (W.right p < 0 ↔ i ≤ 1) ∧ (W.top p < 0 ↔ i ≤ 2) := fun p i hi => by
    obtain ⟨e, he⟩ := hi.exists_chart
    have hp : X p = 0 := (he.eq_zero_iff he.mem_source).2 rfl
    obtain ⟨c, j, -, hj, -, hs⟩ := hzero p hp
    rwa [hi.unique hj]
  refine ⟨φ, f, hfm, hfX, ?_⟩
  exact
    { contMDiff_field := hX
      isFlow := hφ
      isLinearZero := fun p hp => let ⟨_, i, _, hi, _⟩ := hzero p hp; ⟨i, hi⟩
      exists_tendsto_atBot := fun x => by
        obtain ⟨p, hp, hlim⟩ := exists_tendsto_atTop_of_strictMono hφ.reverse.continuous
          hφ.reverse.map_add hfm.1.continuous.neg hfm.finite_setOf_isCriticalPoint
          (fun _ hp t => hfX.flow_eq_self hφ hp (-t))
          (fun y hy s t hst => neg_lt_neg
            (hfX.strictMono_height hφ hfm.1 hy (neg_lt_neg hst))) x
        exact ⟨p, hfX.eq_zero p hp,
          by simpa [Function.comp_def] using hlim.comp tendsto_neg_atBot_atTop⟩
      exists_tendsto_atTop := fun x => by
        obtain ⟨p, hp, hlim⟩ := exists_tendsto_atTop_of_strictMono hφ.continuous hφ.map_add
          hfm.1.continuous hfm.finite_setOf_isCriticalPoint
          (fun _ hp => hfX.flow_eq_self hφ hp)
          (fun _ hy => hfX.strictMono_height hφ hfm.1 hy) x
        exact ⟨p, hfX.eq_zero p hp, hlim⟩
      cut_left := hleft
      cut_right := hright
      cut_top := htop
      left_neg_iff := fun p i hi => (hidx p i hi).1
      right_neg_iff := fun p i hi => (hidx p i hi).2.1
      top_neg_iff := fun p i hi => (hidx p i hi).2.2
      top_pos_of_neg := hpos
      top_neg_of_pos := hneg
      top_eq_near := heq
      indep_left_right := hindep }

end HandleCalculus.Trisect

end
