/-
A product map below one cut gives one below the next.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Adjust
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Retime
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.StageTime

/-!
# One stage

A map through the handles between two cuts is retimed below the upper cut so that it becomes a
product map there, unchanged near the lower side.

## Main results

* `HandleCalculus.IsStagePair.exists_isProductMap`.
-/

noncomputable section

open Set Filter Function Canon HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M'] [IsManifold (𝓡 4) ∞ M'] [T2Space M']
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h b : M → ℝ} {D : Set M}
  {X' : M' → EuclideanSpace ℝ (Fin 4)} {φ' : ℝ → M' → M'} {h' b' : M' → ℝ} {D' : Set M'}
  {F G : M → M'}

/-- **The map through the handles, retimed, is a product below the upper cut**; near the lower
side it is unchanged and on the crossed orbits it follows the given map. -/
theorem IsStagePair.exists_isProductMap (S : IsStagePair X φ h b D X' φ' h' b' D' F G)
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M)) :
    ∃ F₁ : M → M', IsProductMap φ b φ' b' F₁ ∧ (∀ x, h x ≤ 0 → F₁ =ᶠ[𝓝 x] F) ∧
      ∀ x ∈ IsFlowCut.crossed φ h, x ∈ IsFlowCut.crossed φ b →
        F (crossPoint φ h x) ∈ IsFlowCut.crossed φ' b' ∧
          crossPoint φ' b' (F (crossPoint φ h x)) = F₁ (crossPoint φ b x) := by
  classical
  obtain ⟨a, has, ha⟩ := S.exists_lowTime
  set t := IsFlowCut.crossTime φ b
  set y := crossPoint φ b
  set T : M → ℝ := fun x => IsFlowCut.crossTime φ' b' (G x)
  set w : M → M' := fun x => crossPoint φ' b' (G (y x))
  set η : M → ℝ := fun z => -a z * (T z - a z) / (-a z + (T z - a z))
  have hη : ∀ z, b z = 0 → 0 < η z ∧ a z + η z < 0 ∧ a z + η z < T z := fun z hz => by
    obtain ⟨a1, a2, -⟩ := ha z hz
    have p1 : 0 < -a z := by linarith
    have p2 : 0 < T z - a z := by linarith
    refine ⟨div_pos (mul_pos p1 p2) (by linarith), ?_, ?_⟩
    · have : η z < -a z := (div_lt_iff₀ (by linarith)).2 (by nlinarith)
      linarith
    · have : η z < T z - a z := (div_lt_iff₀ (by linarith)).2 (by nlinarith)
      linarith
  set μ : M → ℝ := fun x => retime (a (y x)) (η (y x)) (T x) (t x)
  set Δ : M → ℝ := fun x =>
    if 0 < h x ∧ x ∈ IsFlowCut.crossed φ b then μ x - T x else 0
  set F₁ : M → M' := fun x => φ' (Δ x) (G x)
  have hzero : ∀ x, h x ≤ 0 → Δ x = 0 := fun x hx => if_neg fun h0 => absurd h0.1 (not_lt.2 hx)
  have hμa : ∀ x, x ∈ IsFlowCut.crossed φ b → T x ≤ a (y x) → μ x = T x := fun x hx hle =>
    retime_of_le (hη _ (apply_crossPoint hx)).1 hle _
  -- on a crossed orbit above the lower cut the map is the crossing moved for the new time
  have hF₁ : ∀ x, 0 < h x → x ∈ IsFlowCut.crossed φ b → F₁ x = φ' (μ x) (w x) ∧
      G x = φ' (T x) (w x) := fun x h0 hx => by
    obtain ⟨-, hG, e⟩ := S.mem_of_crossed h0 hx
    have e' : G x = φ' (T x) (w x) := by
      simp only [w]
      rw [← e]
      exact (S.isFlow'.apply_neg _ _).symm
    refine ⟨?_, e'⟩
    simp only [F₁, Δ, if_pos (And.intro h0 hx)]
    conv_lhs => rw [e', ← S.isFlow'.map_add, sub_add_cancel]
  have hw : ∀ x, x ∈ IsFlowCut.crossed φ b → b' (w x) = 0 ∧
      0 < h' (φ' (a (y x)) (w x)) := fun x hx => by
    have hy : b (y x) = 0 := apply_crossPoint hx
    refine ⟨apply_crossPoint (S.mem_of_crossed (S.pos_of_eq hy) ⟨0, ?_⟩).2.1, (ha _ hy).2.2⟩
    rw [S.isFlow.map_zero, hy]
  have hy_self : ∀ z, b z = 0 → y z = z ∧ t z = 0 := fun z hz =>
    ⟨(crossPoint_eq_of_flow_eq S.isFlowCut_top S.isFlow (t := 0) (S.isFlow.map_zero z) hz).2,
      S.isFlowCut_top.crossTime_eq S.isFlow (by rw [neg_zero, S.isFlow.map_zero, hz])⟩
  -- along an orbit through the upper level both times increase
  have horbit : ∀ z, b z = 0 → ∃ τ : ℝ → ℝ, StrictMonoOn τ {s | 0 < h (φ s z)} ∧
      (∀ s, 0 < h (φ s z) → T (φ s z) = τ s ∧ t (φ s z) = s ∧ y (φ s z) = z ∧
        φ s z ∈ IsFlowCut.crossed φ b) ∧
      StrictMonoOn (fun s => retime (a z) (η z) (τ s) s) {s | 0 < h (φ s z)} ∧
      (∀ s, 0 < h (φ s z) → ∃ d > 0, HasDerivAt τ d s ∧
        ∃ e > 0, HasDerivAt (fun u => retime (a z) (η z) (τ u) u) e s) ∧ τ 0 = T z := by
    intro z hz
    have hzc : z ∈ IsFlowCut.crossed φ b := ⟨0, by rw [S.isFlow.map_zero, hz]⟩
    obtain ⟨hzD, hGz, -⟩ := S.mem_of_crossed (S.pos_of_eq hz) hzc
    obtain ⟨θ, hθ0, hθm, hθ⟩ :=
      S.isThroughMap.exists_time_strictMonoOn S.isFlowCut S.isFlow hzD (S.pos_of_eq hz)
    have hd : ∀ s, 0 < h (φ s z) → ∃ d > 0, HasDerivAt (fun u => T z + θ u) d s ∧
        ∃ e > 0, HasDerivAt (fun u => retime (a z) (η z) (T z + θ u) u) e s := fun s hs => by
      obtain ⟨κ, hκ, hder⟩ := (hθ s hs).2.2
      exact ⟨κ, hκ, hder.const_add _,
        exists_hasDerivAt_retime (hη z hz).1 (hη z hz).2.1 hκ (hder.const_add _)⟩
    refine ⟨fun s => T z + θ s, fun s hs u hu hsu => by simpa using hθm hs hu hsu,
      fun s hs => ⟨?_, ?_, ?_, (S.isFlowCut_top.crossTime_flow S.isFlow hzc s).1⟩, ?_, hd,
      by simp [hθ0]⟩
    · simp only [T]
      rw [(hθ s hs).2.1, (S.isFlowCut_top'.crossTime_flow S.isFlow' hGz _).2]
    · exact S.isFlowCut_top.crossTime_eq S.isFlow (by rw [S.isFlow.neg_apply, hz])
    · exact (crossPoint_eq_of_flow_eq S.isFlowCut_top S.isFlow (t := -s)
        (S.isFlow.neg_apply s z) hz).2
    · refine strictMonoOn_of_deriv_pos (isOpen_ordConnected_pos S.isFlowCut S.isFlow z).2.convex
        (fun s hs => ?_) fun s hs => ?_
      · obtain ⟨-, -, -, e, -, he⟩ := hd s hs
        exact he.continuousAt.continuousWithinAt
      · obtain ⟨-, -, -, e, he0, he⟩ := hd s (interior_subset (s := {s | 0 < h (φ s z)}) hs)
        rwa [he.deriv]
  have hcoord : ∀ x, 0 < h x → x ∈ IsFlowCut.crossed φ b →
      φ (t x) (y x) = x ∧ 0 < h (φ (t x) (y x)) := fun x h0 hx => by
    have e : φ (t x) (y x) = x := S.isFlow.apply_neg _ x
    exact ⟨e, e.symm ▸ h0⟩
  -- away from those orbits the time is nothing nearby
  have hK : IsCompact ((fun q : M × ℝ => φ' (a q.1 + q.2 * -a q.1) (crossPoint φ' b' (G q.1))) ''
      ({z | b z = 0} ×ˢ Icc (0 : ℝ) 1)) := by
    refine (((isClosed_eq S.isFlowCut_top.contMDiff.continuous continuous_const).isCompact).prod
      isCompact_Icc).image_of_continuousOn fun q hq => ContinuousAt.continuousWithinAt ?_
    have hq0 : b q.1 = 0 := hq.1
    obtain ⟨hD, hG, -⟩ := S.mem_of_crossed (S.pos_of_eq hq0) ⟨0, by rw [S.isFlow.map_zero, hq0]⟩
    refine S.isFlow'.continuous.continuousAt.comp (ContinuousAt.prodMk ?_ ?_)
    · exact ((has.continuous.comp continuous_fst).add
        (continuous_snd.mul (has.continuous.comp continuous_fst).neg)).continuousAt
    · exact ((contMDiffAt_crossPoint S.isFlowCut_top' S.isFlow' hG).continuousAt.comp
        (S.isThroughMap.isLocalDiffeomorphAt _ hD).contMDiffAt.continuousAt).comp
          continuousAt_fst
  have hloc0 : ∀ x ∈ D, b x < 0 → (h x ≤ 0 ∨ x ∉ IsFlowCut.crossed φ b) →
      ∀ᶠ z in 𝓝 x, Δ z = 0 := by
    intro x hxD hxb hor
    have hcont : ContinuousAt G x :=
      (S.isThroughMap.isLocalDiffeomorphAt x hxD).contMDiffAt.continuousAt
    have hb' : b' (G x) < 0 ∧ G x ∉ (fun q : M × ℝ =>
        φ' (a q.1 + q.2 * -a q.1) (crossPoint φ' b' (G q.1))) ''
          ({z | b z = 0} ×ˢ Icc (0 : ℝ) 1) := by
      have hKpos : ∀ q ∈ ({z : M | b z = 0} ×ˢ Icc (0 : ℝ) 1),
          0 < h' (φ' (a q.1 + q.2 * -a q.1) (crossPoint φ' b' (G q.1))) ∧
          φ' (a q.1 + q.2 * -a q.1) (crossPoint φ' b' (G q.1)) ∈
            IsFlowCut.crossed φ' b' := fun q ⟨hq, hs⟩ => by
        obtain ⟨a1, -, a3⟩ := ha _ hq
        obtain ⟨-, hG, -⟩ := S.mem_of_crossed (S.pos_of_eq hq)
          ⟨0, by rw [S.isFlow.map_zero]; exact hq⟩
        refine ⟨?_, (S.isFlowCut_top'.crossTime_flow S.isFlow' ⟨0, ?_⟩ _).1⟩
        · rcases (show a q.1 ≤ a q.1 + q.2 * -a q.1 by nlinarith [hs.1]).eq_or_lt with e | hl
          · rwa [← e]
          · exact S.isFlowCut'.pos_of_lt S.isFlow' a3.le hl
        · rw [S.isFlow'.map_zero]
          exact apply_crossPoint hG
      rcases le_or_gt (h x) 0 with hle | hgt
      · have hG0 : h' (G x) ≤ 0 := by
          rw [S.isThroughMap.eq_lower hle]
          exact S.isProductMap.image_lower.subset (mem_image_of_mem F hle)
        exact ⟨S.below' _ hG0, fun ⟨q, hq, e⟩ => absurd (e ▸ (hKpos q hq).1) (not_lt.2 hG0)⟩
      · have hn : G x ∉ IsFlowCut.crossed φ' b' := fun hc =>
          hor.resolve_left (not_le.2 hgt) ((S.crossed_iff x hxD hgt).1 hc)
        obtain ⟨hp, hD'⟩ := S.isThroughMap.mapsTo x hxD hgt
        exact ⟨S.neg_of_notMem' _ hD' hp hn, fun ⟨q, hq, e⟩ => hn (e ▸ (hKpos q hq).2)⟩
    filter_upwards [(hcont.eventually ((S.isFlowCut_top'.contMDiff.continuous.tendsto _).eventually
        (eventually_lt_nhds hb'.1))),
      hcont.eventually_mem (hK.isClosed.isOpen_compl.mem_nhds hb'.2)] with z hz1 hz2
    by_cases hz : 0 < h z ∧ z ∈ IsFlowCut.crossed φ b
    swap
    · exact if_neg hz
    simp only [Δ, if_pos hz, sub_eq_zero]
    refine hμa z hz.2 (not_lt.1 fun hlt => hz2 ⟨(y z, (T z - a (y z)) / -a (y z)), ?_, ?_⟩)
    · have hy : b (y z) = 0 := apply_crossPoint hz.2
      have hT : T z < 0 := by
        by_contra hle
        obtain ⟨-, hG, -⟩ := S.mem_of_crossed hz.1 hz.2
        rcases (not_lt.1 hle).lt_or_eq with h1 | h1
        · have := S.isFlowCut_top'.pos_of_lt S.isFlow' (x := G z) (s := -T z) (t := 0)
            (IsFlowCut.apply_crossTime hG).ge (by linarith)
          rw [S.isFlow'.map_zero] at this
          exact lt_asymm this hz1
        · have e := IsFlowCut.apply_crossTime hG
          rw [show IsFlowCut.crossTime φ' b' (G z) = 0 from h1.symm, neg_zero,
            S.isFlow'.map_zero] at e
          exact hz1.ne e
      refine ⟨hy, div_nonneg (by linarith) (by linarith [(ha _ hy).1]), ?_⟩
      rw [div_le_one (by linarith [(ha _ hy).1])]
      linarith
    · simp only
      rw [div_mul_cancel₀ _ (neg_ne_zero.2 (ha _ (apply_crossPoint hz.2)).1.ne), add_sub_cancel]
      exact (hF₁ z hz.1 hz.2).2.symm
  have hplain : ∀ x ∈ D, b x < 0 → (h x ≤ 0 ∨ x ∉ IsFlowCut.crossed φ b) →
      F₁ =ᶠ[𝓝 x] G := fun x hxD hxb hor => (hloc0 x hxD hxb hor).mono fun z hz => by
    simp only [F₁, hz, S.isFlow'.map_zero]
  -- above the lower cut the image is above it
  have himg : ∀ x, 0 < h x → x ∈ IsFlowCut.crossed φ b → 0 < h' (F₁ x) ∧
      F₁ x ∈ IsFlowCut.crossed φ' b' ∧ crossPoint φ' b' (F₁ x) = w x ∧
        IsFlowCut.crossTime φ' b' (F₁ x) = μ x := fun x h0 hx => by
    obtain ⟨e1, e2⟩ := hF₁ x h0 hx
    obtain ⟨hwb, hwa⟩ := hw x hx
    obtain ⟨c1, c2⟩ := crossPoint_eq_of_flow_eq S.isFlowCut_top' S.isFlow' (t := -μ x)
      (S.isFlow'.neg_apply (μ x) (w x)) hwb
    refine ⟨?_, e1 ▸ c1, e1 ▸ c2,
      e1 ▸ S.isFlowCut_top'.crossTime_eq S.isFlow' (by rw [S.isFlow'.neg_apply, hwb])⟩
    rcases le_or_gt (T x) (a (y x)) with hle | hlt
    · rw [e1, hμa x hx hle, ← e2]
      exact (S.isThroughMap.mapsTo x (S.mem_of_crossed h0 hx).1 h0).1
    · have hy : b (y x) = 0 := apply_crossPoint hx
      rw [e1]
      exact S.isFlowCut'.pos_of_lt S.isFlow' hwa.le
        (lt_retime (hη _ hy).1 (hη _ hy).2.1 hlt _)
  have hμ0 : ∀ z, b z = 0 → μ z = 0 := fun z hz => by
    obtain ⟨p1, p2, p3⟩ := hη z hz
    simp only [μ, (hy_self z hz).1, (hy_self z hz).2]
    exact retime_eq_self p1 p2 (by linarith) (by linarith)
  have hlevel : ∀ z, b z = 0 → F₁ z = w z ∧ b' (F₁ z) = 0 := fun z hz => by
    have hzc : z ∈ IsFlowCut.crossed φ b := ⟨0, by rw [S.isFlow.map_zero, hz]⟩
    have e := (hF₁ z (S.pos_of_eq hz) hzc).1
    rw [hμ0 z hz, S.isFlow'.map_zero] at e
    exact ⟨e, e ▸ (hw z hzc).1⟩
  have hle : ∀ x, 0 < h x → x ∈ IsFlowCut.crossed φ b → b x ≤ 0 → μ x ≤ 0 ∧ (μ x = 0 → b x = 0) :=
    fun x h0 hx hb => by
    have hy : b (y x) = 0 := apply_crossPoint hx
    obtain ⟨τ, -, hτ, hmono, -, -⟩ := horbit _ hy
    obtain ⟨e, hs⟩ := hcoord x h0 hx
    have ht : t x ≤ 0 := not_lt.1 fun hpos => by
      have := S.isFlowCut_top.pos_of_lt S.isFlow (x := y x) (s := 0) (by
        rw [S.isFlow.map_zero, hy]) hpos
      rw [e] at this
      exact absurd this (not_lt.2 hb)
    have h00 : (0 : ℝ) ∈ {s | 0 < h (φ s (y x))} := by
      simpa [S.isFlow.map_zero] using S.pos_of_eq hy
    have hμs : μ x = retime (a (y x)) (η (y x)) (τ (t x)) (t x) := by
      simp only [μ]
      rw [← (hτ _ hs).1, e]
    have hμ00 : retime (a (y x)) (η (y x)) (τ 0) 0 = 0 := by
      rw [← (hτ 0 h00).1, S.isFlow.map_zero]
      have := hμ0 _ hy
      simpa only [μ, (hy_self _ hy).1, (hy_self _ hy).2] using this
    rcases ht.lt_or_eq with hl | he
    · have := hmono hs h00 hl
      simp only [hμ00] at this
      exact ⟨hμs ▸ this.le, fun h' => absurd (hμs ▸ h') this.ne⟩
    · have hx0 : b x = 0 := by rwa [← e, he, S.isFlow.map_zero]
      exact ⟨(hμ0 x hx0).le, fun _ => hx0⟩
  refine ⟨F₁, ⟨fun x hx => ?_, ?_, ?_, ?_, ?_⟩, fun x hx => ?_, fun x hxh hxb => ?_⟩
  · -- a local diffeomorphism
    have hxD := S.subset x hx
    by_cases hgood : 0 < h x ∧ x ∈ IsFlowCut.crossed φ b
    · obtain ⟨h0, hxc⟩ := hgood
      have hy : b (y x) = 0 := apply_crossPoint hxc
      have hev : ∀ᶠ z in 𝓝 x, 0 < h z ∧ z ∈ IsFlowCut.crossed φ b :=
        ((S.isFlowCut.contMDiff.continuous.tendsto x).eventually (eventually_gt_nhds h0)).and
          ((isOpen_crossed S.isFlowCut_top S.isFlow).mem_nhds hxc)
      have hΔ : ∀ᶠ z in 𝓝 x, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ Δ z := by
        filter_upwards [hev.eventually_nhds] with z hz
        obtain ⟨hz0, hzc⟩ := hz.self_of_nhds
        have hzy : b (y z) = 0 := apply_crossPoint hzc
        obtain ⟨hzD, hGz, -⟩ := S.mem_of_crossed hz0 hzc
        obtain ⟨hyD, hGy, -⟩ :=
          S.mem_of_crossed (S.pos_of_eq hzy) ⟨0, by rw [S.isFlow.map_zero, hzy]⟩
        have hyz := contMDiffAt_crossPoint S.isFlowCut_top S.isFlow hzc
        have hT : ∀ {p}, p ∈ D → G p ∈ IsFlowCut.crossed φ' b' →
            ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ T p := fun hpD hp =>
          (S.isFlowCut_top'.contMDiffAt_crossTime S.isFlow' hp).2.comp _
            (S.isThroughMap.isLocalDiffeomorphAt _ hpD).contMDiffAt
        obtain ⟨p1, p2, -⟩ := hη _ hzy
        have hηs : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ η (y z) := by
          have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => -p.1 * (p.2 - p.1) / (-p.1 + (p.2 - p.1)))
              (a (y z), T (y z)) := by
            refine ContDiffAt.div (by fun_prop) (by fun_prop) ?_
            obtain ⟨a1, a2, -⟩ := ha _ hzy
            show -a (y z) + (T (y z) - a (y z)) ≠ 0
            linarith
          exact h1.contMDiffAt.comp (f := fun p => (a p, T p)) (y z)
            (has.contMDiffAt.prodMk_space (hT hyD hGy))
        refine ((((contDiffAt_retime p1 p2 (T z) (t z)).contMDiffAt.comp
          (f := fun p => (a (y p), η (y p), T p, t p)) z ((has.contMDiffAt.comp z hyz).prodMk_space
            ((hηs.comp z hyz).prodMk_space ((hT hzD hGz).prodMk_space
              (S.isFlowCut_top.contMDiffAt_crossTime S.isFlow hzc).2)))).sub
          (hT hzD hGz))).congr_of_eventuallyEq ?_
        filter_upwards [hz] with p hp
        simp only [Δ, if_pos hp]
        rfl
      obtain ⟨e, hs⟩ := hcoord x h0 hxc
      obtain ⟨τ, -, hτ, -, hder, -⟩ := horbit _ hy
      obtain ⟨d, hd, hdτ, dμ, hdμ, hdμτ⟩ := hder _ hs
      have hX0 : X x ≠ 0 := fun h00 => by
        have := S.isFlow.eq_self_of_field_eq_zero hX h00 (-t x)
        exact S.isFlowCut_top.ne_zero_of_field_eq_zero (x := y x)
          (by rw [show y x = φ (-t x) x from rfl, this]; exact h00) hy
      obtain ⟨-, hGx, -⟩ := S.mem_of_crossed h0 hxc
      have hS : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < h (φ (t x + s) (y x)) := by
        have hc : Continuous fun s => h (φ (t x + s) (y x)) :=
          S.isFlowCut.contMDiff.continuous.comp (S.isFlow.continuous.comp
            ((continuous_const.add continuous_id).prodMk continuous_const))
        exact (hc.tendsto 0).eventually (eventually_gt_nhds (by rwa [add_zero]))
      refine isLocalDiffeomorphAt_flow_adjust S.isFlow S.isFlow'
        (S.isThroughMap.isLocalDiffeomorphAt x hxD) hΔ hX0 (θ := fun s => τ (t x + s) - τ (t x))
        (by simp) (κ := d) ((HasDerivAt.comp_const_add (t x) 0 (by rwa [add_zero])).sub_const _)
        ?_ (e := dμ) ?_ hdμ.ne'
      · filter_upwards [hS] with s hs'
        have e' : φ (t x + s) (y x) = φ s x := by rw [add_comm, S.isFlow.map_add, e]
        obtain ⟨hT1, -, hy1, hc1⟩ := hτ _ hs'
        obtain ⟨hT0, -, -, -⟩ := hτ _ hs
        rw [e'] at hs' hy1 hc1 hT1
        rw [e] at hT0
        rw [(hF₁ _ hs' hc1).2, (hF₁ x h0 hxc).2, ← S.isFlow'.map_add, hT1, hT0, sub_add_cancel]
        simp only [w, hy1]
      · have h1 : HasDerivAt (fun s => retime (a (y x)) (η (y x)) (τ (t x + s)) (t x + s) - τ (t x))
            dμ 0 :=
          (HasDerivAt.comp_const_add (t x) 0
            (f := fun u => retime (a (y x)) (η (y x)) (τ u) u) (by rwa [add_zero])).sub_const _
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [hS] with s hs'
        have e' : φ (t x + s) (y x) = φ s x := by rw [add_comm, S.isFlow.map_add, e]
        obtain ⟨hT1, ht1, hy1, hc1⟩ := hτ _ hs'
        rw [e'] at hs' hy1 hc1 hT1 ht1
        simp only [Δ, if_pos (And.intro hs' hc1), μ, hy1, hT1, ht1]
        ring
    · have hor : h x ≤ 0 ∨ x ∉ IsFlowCut.crossed φ b := by
        by_contra hcon
        rw [not_or, not_le, not_not] at hcon
        exact hgood hcon
      have hbx : b x < 0 := by
        rcases le_or_gt (h x) 0 with h1 | h1
        · exact S.below x h1
        · exact S.neg_of_notMem x hxD h1 (hor.resolve_left (not_le.2 h1))
      exact (S.isThroughMap.isLocalDiffeomorphAt x hxD).congr_of_eventuallyEq (hplain x hxD hbx hor)
  · -- injective
    intro x hx z hz e
    have hlow : ∀ p, h p ≤ 0 → F₁ p = F p ∧ h' (F₁ p) ≤ 0 := fun p hp => by
      have e : F₁ p = F p := by
        simp only [F₁, hzero p hp, S.isFlow'.map_zero, S.isThroughMap.eq_lower hp]
      exact ⟨e, e ▸ S.isProductMap.image_lower.subset (mem_image_of_mem F hp)⟩
    have hhigh : ∀ p, b p ≤ 0 → 0 < h p → 0 < h' (F₁ p) ∧
        (F₁ p ∈ IsFlowCut.crossed φ' b' ↔ p ∈ IsFlowCut.crossed φ b) := fun p hp h0 => by
      by_cases hc : p ∈ IsFlowCut.crossed φ b
      · exact ⟨(himg p h0 hc).1, iff_of_true (himg p h0 hc).2.1 hc⟩
      · have e : F₁ p = G p := by
          simp only [F₁, Δ, if_neg fun hh : 0 < h p ∧ _ => hc hh.2, S.isFlow'.map_zero]
        rw [e]
        exact ⟨(S.isThroughMap.mapsTo p (S.subset p hp) h0).1,
          S.crossed_iff p (S.subset p hp) h0⟩
    rcases le_or_gt (h x) 0 with h1 | h1 <;> rcases le_or_gt (h z) 0 with h2 | h2
    · exact S.isProductMap.injOn h1 h2 ((hlow x h1).1.symm.trans (e.trans (hlow z h2).1))
    · exact absurd (e ▸ (hlow x h1).2) (not_le.2 (hhigh z hz h2).1)
    · exact absurd (e.symm ▸ (hlow z h2).2) (not_le.2 (hhigh x hx h1).1)
    by_cases hc : x ∈ IsFlowCut.crossed φ b
    · have hc' : z ∈ IsFlowCut.crossed φ b :=
        (hhigh z hz h2).2.1 (e ▸ (hhigh x hx h1).2.2 hc)
      obtain ⟨-, -, cx, tx⟩ := himg x h1 hc
      obtain ⟨-, -, cz, tz⟩ := himg z h2 hc'
      have hyx : b (y x) = 0 := apply_crossPoint hc
      have hyz : b (y z) = 0 := apply_crossPoint hc'
      obtain ⟨hyxD, hGx, -⟩ :=
        S.mem_of_crossed (S.pos_of_eq hyx) ⟨0, by rw [S.isFlow.map_zero, hyx]⟩
      obtain ⟨hyzD, hGz, -⟩ :=
        S.mem_of_crossed (S.pos_of_eq hyz) ⟨0, by rw [S.isFlow.map_zero, hyz]⟩
      have hwe : w x = w z := by rw [← cx, ← cz, e]
      obtain ⟨r, hr⟩ := (crossPoint_eq_iff S.isFlowCut_top' S.isFlow' hGx).1 ⟨hGz, hwe⟩
      obtain ⟨s, hs⟩ := S.isThroughMap.exists_eq_flow _ hyxD _ hyzD (S.pos_of_eq hyx)
        (S.pos_of_eq hyz) r hr
      have hyy : y x = y z := by
        have hs0 : s = 0 := S.isFlowCut_top.eq_of_zero S.isFlow (x := y x)
          (by rw [hs]; exact hyz) (by rw [S.isFlow.map_zero, hyx])
        rw [← hs, hs0, S.isFlow.map_zero]
      obtain ⟨ex, hsx⟩ := hcoord x h1 hc
      obtain ⟨ez, hsz⟩ := hcoord z h2 hc'
      obtain ⟨τ, -, hτ, hmono, -, -⟩ := horbit _ hyx
      rw [← hyy] at ez hsz
      have hμe : μ x = μ z := by rw [← tx, ← tz, e]
      have key : t x = t z := hmono.injOn hsx hsz (by
        show retime _ _ (τ (t x)) (t x) = retime _ _ (τ (t z)) (t z)
        rw [← (hτ _ hsx).1, ← (hτ _ hsz).1, ex, ez]
        simp only [μ, ← hyy] at hμe
        exact hμe)
      rw [← ex, key, ez]
    · have hc' : z ∉ IsFlowCut.crossed φ b := fun hc' =>
        hc ((hhigh x hx h1).2.1 (e.symm ▸ (hhigh z hz h2).2.2 hc'))
      simp only [F₁, Δ, if_neg fun hh : 0 < h x ∧ _ => hc hh.2,
        if_neg fun hh : 0 < h z ∧ _ => hc' hh.2, S.isFlow'.map_zero] at e
      exact S.isThroughMap.injOn ⟨S.subset x hx, h1⟩ ⟨S.subset z hz, h2⟩ e
  · -- onto the lower side
    refine Subset.antisymm ?_ fun x' hx' => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rcases le_or_gt (h x) 0 with h1 | h1
      · refine (S.below' _ ?_).le
        simp only [F₁, hzero x h1, S.isFlow'.map_zero, S.isThroughMap.eq_lower h1]
        exact S.isProductMap.image_lower.subset (mem_image_of_mem F h1)
      by_cases hc : x ∈ IsFlowCut.crossed φ b
      · obtain ⟨-, c1, cw, ct⟩ := himg x h1 hc
        show b' (F₁ x) ≤ 0
        refine not_lt.1 fun hpos => ?_
        have hμ := (hle x h1 hc hx).1
        rw [← ct] at hμ
        rcases hμ.lt_or_eq with hl | he
        · have := S.isFlowCut_top'.pos_of_lt S.isFlow' (x := F₁ x) (s := 0)
            (t := -IsFlowCut.crossTime φ' b' (F₁ x))
            (by rw [S.isFlow'.map_zero]; exact hpos.le) (by linarith)
          exact this.ne' (IsFlowCut.apply_crossTime c1)
        · have := IsFlowCut.apply_crossTime c1
          rw [he, neg_zero, S.isFlow'.map_zero] at this
          exact hpos.ne' this
      · have e : F₁ x = G x := by
          simp only [F₁, Δ, if_neg fun hh : 0 < h x ∧ _ => hc hh.2, S.isFlow'.map_zero]
        rw [e]
        obtain ⟨hp, hD'⟩ := S.isThroughMap.mapsTo x (S.subset x hx) h1
        exact (S.neg_of_notMem' _ hD' hp (mt (S.crossed_iff x (S.subset x hx) h1).1 hc)).le
    rcases le_or_gt (h' x') 0 with h1 | h1
    · obtain ⟨x, hx, e⟩ := S.isProductMap.image_lower.symm.subset h1
      refine ⟨x, (S.below x hx).le, ?_⟩
      simp only [F₁, hzero x hx, S.isFlow'.map_zero, S.isThroughMap.eq_lower hx, e]
    obtain ⟨x, hxD, h0, e⟩ := S.isThroughMap.exists_preimage x' (S.subset' x' hx') h1
    by_cases hc : x ∈ IsFlowCut.crossed φ b
    swap
    · refine ⟨x, (S.neg_of_notMem x hxD h0 hc).le, ?_⟩
      simp only [F₁, Δ, if_neg fun hh : 0 < h x ∧ _ => hc hh.2, S.isFlow'.map_zero, e]
    have hy : b (y x) = 0 := apply_crossPoint hc
    obtain ⟨τ, hτm, hτ, -, hder, hτ0⟩ := horbit _ hy
    obtain ⟨ex, hs⟩ := hcoord x h0 hc
    have h00 : 0 < h (φ 0 (y x)) := by rw [S.isFlow.map_zero]; exact S.pos_of_eq hy
    obtain ⟨p1, p2, -⟩ := hη _ hy
    obtain ⟨a1, a2, a3⟩ := ha _ hy
    have hTt : τ (t x) = T x := by rw [← (hτ _ hs).1, ex]
    obtain ⟨-, hGc, -⟩ := S.mem_of_crossed h0 hc
    have hT0 : T x ≤ 0 := by
      by_contra hpos
      have := S.isFlowCut_top'.pos_of_lt S.isFlow' (x := G x) (s := -T x) (t := 0)
        (IsFlowCut.apply_crossTime hGc).ge (by linarith)
      rw [S.isFlow'.map_zero, e] at this
      exact absurd this (not_lt.2 hx')
    have ex' : x' = φ' (T x) (w x) := by rw [← e, (hF₁ x h0 hc).2]
    have hwit : ∀ s, 0 < h (φ s (y x)) → s ≤ 0 → retime (a (y x)) (η (y x)) (τ s) s = T x →
        ∃ p, b p ≤ 0 ∧ F₁ p = x' := fun s hs' hs0 hval => by
      obtain ⟨hT1, ht1, hy1, hc1⟩ := hτ s hs'
      refine ⟨φ s (y x), not_lt.1 fun hpos => ?_, ?_⟩
      · rcases hs0.lt_or_eq with hl | he
        · have := S.isFlowCut_top.pos_of_lt S.isFlow (x := y x) (s := s) hpos.le hl
          rw [S.isFlow.map_zero, hy] at this
          exact lt_irrefl _ this
        · rw [he, S.isFlow.map_zero, hy] at hpos
          exact lt_irrefl _ hpos
      · rw [(hF₁ _ hs' hc1).1, ex']
        simp only [μ, w, hy1, ht1, hT1, hval]
    rcases le_or_gt (T x) (a (y x)) with hTa | hTa
    · refine hwit (t x) hs ?_ ?_
      · by_contra hpos
        have := hτm h00 hs (not_le.1 hpos)
        rw [hτ0, hTt] at this
        linarith
      · rw [hTt, retime_of_le p1 hTa]
    -- the time is taken by the intermediate value theorem
    have hq' : b' (φ' (a (y x)) (w x)) < 0 := by
      refine not_le.1 fun hge => ?_
      have := S.isFlowCut_top'.pos_of_lt S.isFlow' (x := w x) hge a1
      rw [S.isFlow'.map_zero, (hw x hc).1] at this
      exact lt_irrefl _ this
    obtain ⟨z, hzD, hz0, ez⟩ :=
      S.isThroughMap.exists_preimage _ (S.subset' _ hq'.le) (hw x hc).2
    obtain ⟨hyD, hGy, -⟩ := S.mem_of_crossed (S.pos_of_eq hy) ⟨0, by rw [S.isFlow.map_zero, hy]⟩
    obtain ⟨s, hsz⟩ := S.isThroughMap.exists_eq_flow _ hyD z hzD (S.pos_of_eq hy) hz0
      (a (y x) + -T (y x)) (by rw [S.isFlow'.map_add, ez]; rfl)
    have hspos : 0 < h (φ s (y x)) := hsz.symm ▸ hz0
    have hτs : τ s = a (y x) := by
      rw [← (hτ s hspos).1, hsz]
      simp only [T, ez]
      exact S.isFlowCut_top'.crossTime_eq S.isFlow' (by
        rw [S.isFlow'.neg_apply]; exact (hw x hc).1)
    have hs0 : s < 0 := by
      by_contra hge
      rcases (not_lt.1 hge).lt_or_eq with hl | he
      · have := hτm h00 hspos hl
        rw [hτs, hτ0] at this
        linarith
      · rw [← he, hτ0] at hτs
        linarith
    have hsub : Icc s 0 ⊆ {u | 0 < h (φ u (y x))} :=
      (isOpen_ordConnected_pos S.isFlowCut S.isFlow (y x)).2.out hspos h00
    have hcont : ContinuousOn (fun u => retime (a (y x)) (η (y x)) (τ u) u) (Icc s 0) :=
      fun u hu => by
        obtain ⟨-, -, -, e, -, he⟩ := hder u (hsub hu)
        exact he.continuousAt.continuousWithinAt
    have hμ00 : retime (a (y x)) (η (y x)) (τ 0) 0 = 0 := by
      obtain ⟨-, -, p3⟩ := hη _ hy
      exact retime_eq_self p1 p2 (by rw [hτ0]; linarith) (by linarith)
    obtain ⟨u, hu, hval⟩ := intermediate_value_Icc hs0.le hcont
      (show T x ∈ Icc (retime (a (y x)) (η (y x)) (τ s) s) (retime (a (y x)) (η (y x)) (τ 0) 0) by
        rw [hτs, retime_of_le p1 le_rfl, hμ00]
        exact ⟨hTa.le, hT0⟩)
    exact hwit u (hsub hu) hu.2 hval
  · -- level to level
    refine Subset.antisymm (fun x' ⟨z, hz, e⟩ => e ▸ (hlevel z hz).2) fun x' hx' => ?_
    have h1 : 0 < h' x' := not_le.1 fun hle' => (S.below' x' hle').ne hx'
    obtain ⟨x, hxD, h0, e⟩ := S.isThroughMap.exists_preimage x' (S.subset' x' (le_of_eq hx')) h1
    have hc : x ∈ IsFlowCut.crossed φ b :=
      (S.crossed_iff x hxD h0).1 (e ▸ ⟨0, by rw [S.isFlow'.map_zero]; exact hx'⟩)
    refine ⟨y x, apply_crossPoint hc, ?_⟩
    rw [(hlevel _ (apply_crossPoint hc)).1]
    simp only [w, (hy_self _ (apply_crossPoint hc)).1]
    rw [← (S.mem_of_crossed h0 hc).2.2, e]
    exact (crossPoint_eq_of_flow_eq S.isFlowCut_top' S.isFlow' (t := 0)
      (S.isFlow'.map_zero x') hx').2
  · -- a product near the level
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ z ∈ {z | b z = 0},
        0 < h (φ s z) ∧ a z + η z / 2 < T (φ s z) ∧ (a z + η z / 2) / 4 < s := by
      refine ((isClosed_eq S.isFlowCut_top.contMDiff.continuous
        continuous_const).isCompact).eventually_forall_of_forall_eventually fun z hz => ?_
      obtain ⟨hzD, hGz, -⟩ := S.mem_of_crossed (S.pos_of_eq hz)
        ⟨0, by rw [S.isFlow.map_zero]; exact hz⟩
      obtain ⟨p1, p2, p3⟩ := hη z hz
      have hc : ContinuousAt (fun q : ℝ × M => φ q.1 q.2) (0, z) :=
        S.isFlow.continuous.continuousAt
      have hTc : ContinuousAt T z :=
        (S.isFlowCut_top'.contMDiffAt_crossTime S.isFlow' hGz).2.continuousAt.comp
          (S.isThroughMap.isLocalDiffeomorphAt z hzD).contMDiffAt.continuousAt
      have hac : ContinuousAt (fun q : M => a q + η q / 2) z := by
        refine has.continuous.continuousAt.add (ContinuousAt.div_const ?_ 2)
        refine (has.continuous.continuousAt.neg.mul (hTc.sub has.continuous.continuousAt)).div
          (has.continuous.continuousAt.neg.add (hTc.sub has.continuous.continuousAt)) ?_
        obtain ⟨a1, a2, -⟩ := ha z hz
        show -a z + (T z - a z) ≠ 0
        linarith
      have e0 : φ 0 z = z := S.isFlow.map_zero z
      have h0c : ContinuousAt (fun q : ℝ × M => h (φ q.1 q.2)) (0, z) :=
        S.isFlowCut.contMDiff.continuous.continuousAt.comp hc
      have hac2 : ContinuousAt (fun q : ℝ × M => a q.2 + η q.2 / 2) (0, z) :=
        hac.comp (g := fun q : M => a q + η q / 2) (f := fun q : ℝ × M => q.2)
          (x := ((0 : ℝ), z)) continuousAt_snd
      have hTc2 : ContinuousAt (fun q : ℝ × M => T (φ q.1 q.2)) (0, z) := hTc.comp_of_eq hc e0
      exact (h0c.eventually (eventually_gt_nhds (by simp only [e0]; exact S.pos_of_eq hz))).and
        ((hac2.eventually_lt hTc2 (by simp only [e0]; linarith)).and
          ((hac2.div_const 4).eventually_lt continuousAt_fst (by simp only; linarith)))
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨ε, hε, fun z s hz hs => ?_⟩
    obtain ⟨q1, q2, q3⟩ := hb (by rwa [Real.dist_eq, sub_zero]) z hz
    obtain ⟨τ, -, hτ, -, -, -⟩ := horbit z hz
    obtain ⟨p1, p2, -⟩ := hη z hz
    obtain ⟨hT1, ht1, hy1, hc1⟩ := hτ s q1
    rw [(hF₁ _ q1 hc1).1, (hlevel z hz).1]
    simp only [μ, w, hy1, ht1, (hy_self z hz).1]
    rw [retime_eq_self p1 p2 q2.le q3.le]
  · -- unchanged near the lower side
    have hxD := S.subset x (S.below x hx).le
    exact (hplain x hxD (S.below x hx) (.inl hx)).trans (S.isThroughMap.eventuallyEq_lower x hx)
  · -- following the crossed orbits
    obtain ⟨hz, hzc⟩ : b (y x) = 0 ∧ y x ∈ IsFlowCut.crossed φ h :=
      ⟨apply_crossPoint hxb, (S.isFlowCut.crossTime_flow S.isFlow hxh _).1⟩
    obtain ⟨hGy, hGp⟩ := S.isThroughMap.crossPoint_eq _ hzc (S.pos_of_eq hz)
    obtain ⟨-, hGb, -⟩ := S.mem_of_crossed (S.pos_of_eq hz) ⟨0, by rw [S.isFlow.map_zero, hz]⟩
    have hsame : crossPoint φ h (y x) = crossPoint φ h x :=
      crossPoint_flow S.isFlowCut S.isFlow hxh _
    rw [hsame] at hGp
    rw [(hlevel _ hz).1, ← hGp]
    refine ⟨(S.isFlowCut_top'.crossTime_flow S.isFlow' hGb _).1, ?_⟩
    simp only [w, (hy_self _ hz).1]
    exact crossPoint_flow S.isFlowCut_top' S.isFlow' hGb _

end HandleCalculus

end
