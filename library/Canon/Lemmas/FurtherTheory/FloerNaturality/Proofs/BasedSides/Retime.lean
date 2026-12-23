/-
Cuts between two closed sets, through a given point.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Cuts

/-!
# Cuts between two closed sets

Let `A` and `B` be closed sets with one common point `w`, such that `A` contains the backward and
`B` the forward orbits of its points under the flow of a field. A cut of the field with the zeros
in `A` below and those in `B` above is retimed along the orbits so as to have `A` below and `B`
above, to pass through `w` and to be near `w` a given cut.

## Main results

* `FurtherTheory.FloerNaturality.exists_retimed_by`: a cut retimed by a function on its level;
* `FurtherTheory.FloerNaturality.exists_cut_between`: the cut between the two sets.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherTheory.FloerNaturality

open Canon HandleCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] {X : M → EuclideanSpace ℝ (Fin n)}
  {φ : ℝ → M → M} {h l : M → ℝ}

/-- A cut is retimed along the orbits so as to be reached from its level at the times given by a
smooth function there. -/
theorem exists_retimed_by (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {w : M → ℝ}
    (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w) :
    ∃ h', IsFlowCut X h' ∧ (∀ x ∉ IsFlowCut.crossed φ h, h' x = h x) ∧
      ∀ x ∈ IsFlowCut.crossed φ h,
        (0 < h' x ↔ w (φ (-IsFlowCut.crossTime φ h x) x) < IsFlowCut.crossTime φ h x) ∧
        (h' x = 0 ↔ w (φ (-IsFlowCut.crossTime φ h x) x) = IsFlowCut.crossTime φ h x) := by
  set D := IsFlowCut.crossed φ h
  set T₀ := IsFlowCut.crossTime φ h
  have hDo : IsOpen D := isOpen_iff_mem_nhds.2 fun x hx => (hh.contMDiffAt_crossTime hφ hx).1
  obtain ⟨C', hC'⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuous.continuousOn
  set C : ℝ := |C'| + 1
  have hC : 0 < C := by positivity
  have hwb : ∀ y, |w y| ≤ C := fun y => (hC' y trivial).trans
    ((le_abs_self C').trans (by simp [C]))
  let θ : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  obtain ⟨B, hB⟩ := θ.hasCompactSupport.deriv.exists_bound_of_continuous
    ((θ.contDiff (n := 1)).continuous_deriv le_rfl)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set Λ : ℝ := C * (B + 1) + C
  have hΛ : 0 < Λ := by positivity
  have hCΛ : C < Λ := by
    have : 0 < C * (B + 1) := by positivity
    simp only [Λ]
    linarith
  set foot : M → M := fun x => φ (-T₀ x) x
  classical
  set γ : M → ℝ := fun x => if x ∈ D then w (foot x) * θ (T₀ x / Λ) else 0
  have hγD : ∀ x ∈ D, ∀ s, γ (φ s x) = w (foot x) * θ ((T₀ x + s) / Λ) := fun x hx s => by
    have hc := hh.crossTime_flow hφ hx s
    simp only [γ, D, hc.1, if_true, foot, T₀, hc.2]
    rw [← hφ.map_add,
      show -(IsFlowCut.crossTime φ h x + s) + s = -IsFlowCut.crossTime φ h x by ring]
  have hinvD : ∀ x, x ∉ D → ∀ s, φ s x ∉ D := fun x hx s hs => hx <| by
    have := (hh.crossTime_flow hφ hs (-s)).1
    rwa [hφ.neg_apply] at this
  set K : Set M := (fun q : ℝ × M => φ q.1 q.2) '' (Icc (-(2 * Λ)) (2 * Λ) ×ˢ {y | h y = 0})
  have hKc : IsCompact K := (isCompact_Icc.prod (isClosed_eq hh.contMDiff.continuous
    continuous_const).isCompact).image hφ.continuous
  have hKD : K ⊆ D := by
    rintro _ ⟨⟨s, y⟩, ⟨-, hy⟩, rfl⟩
    exact (hh.crossTime_flow hφ (show y ∈ D from ⟨0, by rwa [hφ.map_zero]⟩) s).1
  have hγK : ∀ x ∉ K, γ x = 0 := fun x hx => by
    by_contra hne
    by_cases hxD : x ∈ D
    · simp only [γ, hxD, if_true] at hne
      refine hx ⟨(T₀ x, foot x), ⟨?_, IsFlowCut.apply_crossTime hxD⟩, hφ.apply_neg _ _⟩
      have h2 : T₀ x / Λ ∈ support (θ : ℝ → ℝ) := right_ne_zero_of_mul hne
      rw [θ.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, abs_div, abs_of_pos hΛ,
        div_lt_iff₀ hΛ] at h2
      exact ⟨(abs_lt.1 h2).1.le, (abs_lt.1 h2).2.le⟩
    · simp [γ, hxD] at hne
  have hγ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ γ := fun x => by
    by_cases hxD : x ∈ D
    · refine ContMDiffAt.congr_of_eventuallyEq ?_
        (show γ =ᶠ[𝓝 x] fun y => w (foot y) * θ (T₀ y / Λ) by
          filter_upwards [hDo.mem_nhds hxD] with y hy using if_pos hy)
      have hT := (hh.contMDiffAt_crossTime hφ hxD).2
      exact (hw.contMDiffAt.comp x (hφ.contMDiff.contMDiffAt.comp x
        (hT.neg.prodMk contMDiffAt_id))).mul
        ((θ.contDiff.comp (contDiff_id.div_const Λ)).contMDiff.contMDiffAt.comp x hT)
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds fun h' => hxD (hKD h')] with y hy
        using hγK y hy
  have hγd : ∀ x, ∃ d, HasDerivAt (fun s => γ (φ s x)) d 0 ∧ d < 1 := fun x => by
    by_cases hxD : x ∈ D
    · refine ⟨w (foot x) * (deriv θ (T₀ x / Λ) * Λ⁻¹), ?_, ?_⟩
      · simp only [hγD x hxD]
        have h1 : HasDerivAt (fun s : ℝ => (T₀ x + s) / Λ) Λ⁻¹ 0 := by
          simpa [one_div] using ((hasDerivAt_id' (0 : ℝ)).const_add (T₀ x)).div_const Λ
        exact ((((θ.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt).comp_of_eq 0 h1
          (by simp)).const_mul _
      · refine lt_of_le_of_lt (le_abs_self _) ?_
        rw [abs_mul, abs_mul (deriv θ (T₀ x / Λ)), abs_inv, abs_of_pos hΛ]
        calc |w (foot x)| * (|deriv θ (T₀ x / Λ)| * Λ⁻¹) ≤ C * (B * Λ⁻¹) := by
              gcongr
              · exact hwb _
              · exact hB _
          _ < 1 := by
              rw [← mul_assoc, ← div_eq_mul_inv, div_lt_one hΛ]
              simp only [Λ]
              nlinarith
    · refine ⟨0, ?_, one_pos⟩
      rw [show (fun s => γ (φ s x)) = fun _ => 0 from funext fun s => if_neg (hinvD x hxD s)]
      exact hasDerivAt_const 0 0
  set h' : M → ℝ := fun x => h (φ (-γ x) x)
  have hh' : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h' :=
    hh.contMDiff.comp (hφ.contMDiff.comp (hγ.neg.prodMk contMDiff_id))
  refine ⟨h', ⟨hh', fun x hx => ?_⟩, fun x hx => by simp [h', γ, hx, hφ.map_zero], fun x hx => ?_⟩
  · obtain ⟨d, hd, hd1⟩ := hγd x
    have h1 := hφ.hasDerivAt_comp (hh.contMDiff.mdifferentiable (by simp)) x (-γ x)
    have h2 : HasDerivAt (fun s => -γ (φ s x) + s) (-d + 1) 0 := hd.neg.add (hasDerivAt_id' 0)
    have h3 := h1.comp_of_eq (0 : ℝ) h2 (by simp [hφ.map_zero])
    have e : (fun s => h' (φ s x)) = (fun s => h (φ s x)) ∘ fun s => -γ (φ s x) + s :=
      funext fun s => by simp only [h', comp_apply, hφ.map_add]
    rw [← e] at h3
    rw [hφ.differential_eq_of_hasDerivAt hh' h3]
    exact mul_pos (hh.pos _ hx) (by linarith)
  · obtain ⟨hy, hyT⟩ := hh.crossTime_flow hφ hx (-γ x)
    have hγx : γ x = w (foot x) * θ (T₀ x / Λ) := if_pos hx
    simp only [h']
    rw [hh.pos_iff hφ hy, hh.eq_zero_iff hφ hy, hyT]
    show (0 < T₀ x + -γ x ↔ w (foot x) < T₀ x) ∧ (T₀ x + -γ x = 0 ↔ w (foot x) = T₀ x)
    rcases le_or_gt |T₀ x| Λ with hle | hgt
    · have h1 : θ (T₀ x / Λ) = 1 := θ.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hΛ]
        exact (div_le_one hΛ).2 hle)
      rw [hγx, h1, mul_one]
      constructor
      · constructor <;> intro h <;> linarith
      · constructor <;> intro h <;> linarith
    · have hθ0 := θ.nonneg (x := T₀ x / Λ)
      have hθ1 := θ.le_one (x := T₀ x / Λ)
      have h1 := abs_le.1 (hwb (foot x))
      have h2 : |γ x| ≤ C := by
        rw [hγx, abs_mul, abs_of_nonneg hθ0]
        exact (mul_le_of_le_one_right (abs_nonneg _) hθ1).trans (hwb _)
      have h3 := abs_le.1 h2
      rcases lt_abs.1 (hCΛ.trans hgt) with h4 | h4
      · exact ⟨iff_of_true (by linarith) (by linarith), iff_of_false (by linarith) (by linarith)⟩
      · exact ⟨iff_of_false (by linarith) (by linarith), iff_of_false (by linarith) (by linarith)⟩

/-- A cut with the zeros in `A` below and those in `B` above is changed to one with `A` below and
`B` above which passes through their common point and is a given cut there. -/
theorem exists_cut_between (hh : IsFlowCut X h) (hl : IsFlowCut X l) (hφ : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hbot : ∀ x, ∃ a, X a = 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 a))
    (htop : ∀ x, ∃ b, X b = 0 ∧ Tendsto (fun t => φ t x) atTop (𝓝 b))
    {A B : Set M} (hA : IsClosed A) (hB : IsClosed B) (hAinv : ∀ x ∈ A, ∀ t ≤ 0, φ t x ∈ A)
    (hBinv : ∀ x ∈ B, ∀ t, 0 ≤ t → φ t x ∈ B) (hAh : ∀ p ∈ A, X p = 0 → h p < 0)
    (hBh : ∀ p ∈ B, X p = 0 → 0 < h p) {w : M} (hAB : A ∩ B = {w}) (hlw : l w = 0)
    (hlAB : ∀ᶠ x in 𝓝 w, x ∈ A ∪ B → l x = 0 → x = w) :
    ∃ h', IsFlowCut X h' ∧ (∀ q, X q = 0 → (h' q < 0 ↔ h q < 0)) ∧ (∀ x ∈ A, x ≠ w → h' x < 0) ∧
      (∀ x ∈ B, x ≠ w → 0 < h' x) ∧ h' =ᶠ[𝓝 w] l := by
  set D := IsFlowCut.crossed φ h
  set T₀ := IsFlowCut.crossTime φ h
  set T₁ := IsFlowCut.crossTime φ l
  obtain ⟨hwA, hwB⟩ : w ∈ A ∩ B := by rw [hAB]; rfl
  have hco : ∀ x, Continuous fun t => φ t x := fun x =>
    hφ.continuous.comp (continuous_id.prodMk continuous_const)
  have hle : ∀ {s t : ℝ} {y : M}, s ≤ t → φ t y ∈ A → φ s y ∈ A := fun {s t y} hst ht => by
    have := hAinv _ ht (s - t) (sub_nonpos.2 hst)
    rwa [← hφ.map_add, sub_add_cancel] at this
  have hge : ∀ {s t : ℝ} {y : M}, s ≤ t → φ s y ∈ B → φ t y ∈ B := fun {s t y} hst hs => by
    have := hBinv _ hs (t - s) (sub_nonneg.2 hst)
    rwa [← hφ.map_add, sub_add_cancel] at this
  -- the limits of the orbits in the two sets
  have hAlim : ∀ x ∈ A, ∃ a ∈ A, X a = 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 a) := fun x hx => by
    obtain ⟨a, ha, hta⟩ := hbot x
    exact ⟨a, hA.mem_of_tendsto hta ((eventually_le_atBot 0).mono fun t ht => hAinv x hx t ht),
      ha, hta⟩
  have hBlim : ∀ x ∈ B, ∃ b ∈ B, X b = 0 ∧ Tendsto (fun t => φ t x) atTop (𝓝 b) := fun x hx => by
    obtain ⟨b, hb, htb⟩ := htop x
    exact ⟨b, hB.mem_of_tendsto htb ((eventually_ge_atTop 0).mono fun t ht => hBinv x hx t ht),
      hb, htb⟩
  have hhc := hh.contMDiff.continuous
  have hAneg : ∀ x ∈ A, x ∉ D → h x < 0 := fun x hx hxD => by
    by_contra! hge
    obtain ⟨a, haA, ha, hta⟩ := hAlim x hx
    obtain ⟨t, ht⟩ := (((hhc.tendsto a).comp hta).eventually
      (eventually_lt_nhds (hAh a haA ha))).exists
    exact hxD (intermediate_value_univ t 0 (hhc.comp (hco x)) ⟨ht.le, by
      simpa [hφ.map_zero] using hge⟩)
  have hBpos : ∀ x ∈ B, x ∉ D → 0 < h x := fun x hx hxD => by
    by_contra! hle
    obtain ⟨b, hbB, hb, htb⟩ := hBlim x hx
    obtain ⟨t, ht⟩ := (((hhc.tendsto b).comp htb).eventually
      (eventually_gt_nhds (hBh b hbB hb))).exists
    exact hxD (intermediate_value_univ 0 t (hhc.comp (hco x)) ⟨by
      simpa [hφ.map_zero] using hle, ht.le⟩)
  have hwD : w ∈ D := by
    obtain ⟨a, haA, ha, hta⟩ := hAlim w hwA
    obtain ⟨b, hbB, hb, htb⟩ := hBlim w hwB
    exact (hh.mem_crossed_iff hφ ha hb hta htb).2 ⟨hAh a haA ha, hBh b hbB hb⟩
  have hwE : w ∈ IsFlowCut.crossed φ l := ⟨0, by rwa [hφ.map_zero]⟩
  have hT₁w : T₁ w = 0 := (hl.eq_zero_iff hφ hwE).1 hlw
  have hDo : IsOpen D := isOpen_iff_mem_nhds.2 fun x hx => (hh.contMDiffAt_crossTime hφ hx).1
  have hEo : IsOpen (IsFlowCut.crossed φ l) :=
    isOpen_iff_mem_nhds.2 fun x hx => (hl.contMDiffAt_crossTime hφ hx).1
  set y₀ : M := φ (-T₀ w) w
  have hy₀E := hl.crossTime_flow hφ hwE (-T₀ w)
  have hy₀w : φ (-T₁ y₀) y₀ = w := by
    rw [show T₁ y₀ = T₁ w + -T₀ w from hy₀E.2, hT₁w, zero_add, neg_neg, ← hφ.map_add,
      add_neg_cancel, hφ.map_zero]
  -- the orbits near that of the common point
  have hgood : ∀ᶠ y in 𝓝 y₀, y ∈ IsFlowCut.crossed φ l ∧
      (φ (-T₁ y) y ∈ A ∪ B → φ (-T₁ y) y = w) := by
    have hc : ContinuousAt (fun y => φ (-T₁ y) y) y₀ := hφ.continuous.continuousAt.comp
      ((hl.contMDiffAt_crossTime hφ hy₀E.1).2.continuousAt.neg.prodMk continuousAt_id)
    rw [← hy₀w] at hlAB
    filter_upwards [hEo.mem_nhds hy₀E.1, hc.eventually hlAB] with y hy hy'
    exact ⟨hy, fun hm => by rw [← hy₀w]; exact hy' hm (IsFlowCut.apply_crossTime hy)⟩
  obtain ⟨W, hW, hWo, hyW⟩ := eventually_nhds_iff.1 hgood
  obtain ⟨G, hGy, hG, hGW⟩ := exists_mem_nhds_isClosed_subset (hWo.mem_nhds hyW)
  let t : M → Set ℝ := fun y => {s | (h y = 0 → (φ s y ∈ A ↔ φ s y ∈ B)) ∧ (y ∈ G → s = -T₁ y)}
  have ht : ∀ y, Convex ℝ (t y) := fun y => by
    refine OrdConnected.convex ⟨fun a ha b hb c hc => ⟨fun h0 => ?_, fun hy => ?_⟩⟩
    · exact ⟨fun hcA => hge hc.1 ((ha.1 h0).1 (hle hc.1 hcA)),
        fun hcB => hle hc.2 ((hb.1 h0).2 (hge hc.2 hcB))⟩
    · exact le_antisymm (hc.2.trans_eq (hb.2 hy)) ((ha.2 hy).symm.trans_le hc.1)
  have hloc : ∀ x₀, ∃ U ∈ 𝓝 x₀, ∃ g : M → ℝ,
      ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ g U ∧ ∀ y ∈ U, g y ∈ t y := fun x₀ => by
    by_cases hx₀ : x₀ ∈ W
    · refine ⟨W, hWo.mem_nhds hx₀, fun y => -T₁ y, fun y hy =>
        (hl.contMDiffAt_crossTime hφ (hW y hy).1).2.neg.contMDiffWithinAt, fun y hy => ⟨fun _ => ?_,
          fun _ => rfl⟩⟩
      exact ⟨fun hm => by rw [(hW y hy).2 (.inl hm)]; exact hwB,
        fun hm => by rw [(hW y hy).2 (.inr hm)]; exact hwA⟩
    have hx₀G : Gᶜ ∈ 𝓝 x₀ := hG.isOpen_compl.mem_nhds fun hm => hx₀ (hGW hm)
    by_cases h0 : h x₀ = 0
    · obtain ⟨s, hs⟩ : ∃ s, φ s x₀ ∉ A ∪ B := by
        by_contra! hall
        obtain ⟨a, ha, hta⟩ := hbot x₀
        obtain ⟨b, hb, htb⟩ := htop x₀
        obtain ⟨hna, hpb⟩ := (hh.mem_crossed_iff hφ ha hb hta htb).1
          ⟨0, by rwa [hφ.map_zero]⟩
        obtain ⟨s, -, hsA, hsB⟩ := isPreconnected_closed_iff.1 (isPreconnected_univ (α := ℝ))
          _ _ (hA.preimage (hco x₀)) (hB.preimage (hco x₀)) (fun s _ => hall s)
          (by
            by_contra! he
            refine (hBh a (hB.mem_of_tendsto hta (Eventually.of_forall fun s => ?_)) ha).asymm hna
            exact (hall s).resolve_left fun hm => (he ▸ ⟨trivial, hm⟩ : s ∈ (∅ : Set ℝ)))
          (by
            by_contra! he
            refine (hAh b (hA.mem_of_tendsto htb (Eventually.of_forall fun s => ?_)) hb).asymm hpb
            exact (hall s).resolve_right fun hm => (he ▸ ⟨trivial, hm⟩ : s ∈ (∅ : Set ℝ)))
        have hsw : φ s x₀ = w := hAB.subset ⟨hsA, hsB⟩
        refine hx₀ ?_
        have hTw : T₀ w = s := hh.crossTime_eq hφ (by
          rw [← hsw, ← hφ.map_add, neg_add_cancel, hφ.map_zero, h0])
        have : y₀ = x₀ := by
          simp only [y₀]
          rw [hTw, ← hsw, ← hφ.map_add, neg_add_cancel, hφ.map_zero]
        exact this ▸ hyW
      refine ⟨_, inter_mem hx₀G ((hA.union hB).isOpen_compl.preimage (f := φ s)
        (hφ.continuous.comp (continuous_const.prodMk continuous_id)) |>.mem_nhds hs),
        fun _ => s, contMDiffOn_const, fun y hy => ⟨fun _ => ?_, fun hyG => absurd hyG hy.1⟩⟩
      exact iff_of_false (fun hm => hy.2 (.inl hm)) fun hm => hy.2 (.inr hm)
    · exact ⟨_, inter_mem hx₀G ((isClosed_eq hhc continuous_const).isOpen_compl.mem_nhds h0),
        fun _ => 0, contMDiffOn_const, fun y hy => ⟨fun hy0 => absurd hy0 hy.2,
          fun hyG => absurd hyG hy.1⟩⟩
  obtain ⟨v, hv⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓡 n) (n := (⊤ : ℕ∞)) ht hloc
  obtain ⟨k, hk, hkD, hkv⟩ := exists_retimed_by hh hφ v.contMDiff
  have hfoot : ∀ x ∈ D, h (φ (-T₀ x) x) = 0 := fun x hx => IsFlowCut.apply_crossTime hx
  have hkA : ∀ x ∈ A, x ≠ w → k x < 0 := fun x hx hxw => by
    by_cases hxD : x ∈ D
    swap
    · rw [hkD x hxD]
      exact hAneg x hx hxD
    by_contra! h0
    have ht : v (φ (-T₀ x) x) ≤ T₀ x := h0.eq_or_lt.elim
      (fun he => ((hkv x hxD).2.1 he.symm).le) fun hlt => ((hkv x hxD).1.1 hlt).le
    have hyx : φ (T₀ x) (φ (-T₀ x) x) = x := hφ.apply_neg _ _
    have := hge ht (((hv _).1 (hfoot x hxD)).1 (hle ht (hyx.symm ▸ hx)))
    exact hxw (hAB.subset ⟨hx, by rwa [hyx] at this⟩)
  have hkB : ∀ x ∈ B, x ≠ w → 0 < k x := fun x hx hxw => by
    by_cases hxD : x ∈ D
    swap
    · rw [hkD x hxD]
      exact hBpos x hx hxD
    by_contra! h0
    have ht : T₀ x ≤ v (φ (-T₀ x) x) := not_lt.1 fun hlt => h0.not_gt ((hkv x hxD).1.2 hlt)
    have hyx : φ (T₀ x) (φ (-T₀ x) x) = x := hφ.apply_neg _ _
    have := hle ht (((hv _).1 (hfoot x hxD)).2 (hge ht (hyx.symm ▸ hx)))
    exact hxw (hAB.subset ⟨by rwa [hyx] at this, hx⟩)
  have hnear : ∀ᶠ x in 𝓝 w, (0 < k x ↔ 0 < l x) ∧ (k x = 0 ↔ l x = 0) := by
    have hc : ContinuousAt (fun x => φ (-T₀ x) x) w := hφ.continuous.continuousAt.comp
      ((hh.contMDiffAt_crossTime hφ hwD).2.continuousAt.neg.prodMk continuousAt_id)
    filter_upwards [hc.eventually hGy, hDo.mem_nhds hwD, hEo.mem_nhds hwE] with x hxG hxD hxE
    have e : v (φ (-T₀ x) x) = -(T₁ x + -T₀ x) := by
      rw [(hv _).2 hxG]
      exact congrArg Neg.neg (hl.crossTime_flow hφ hxE _).2
    rw [(hkv x hxD).1, (hkv x hxD).2, hl.pos_iff hφ hxE, hl.eq_zero_iff hφ hxE]
    show (v (φ (-T₀ x) x) < T₀ x ↔ 0 < T₁ x) ∧ (v (φ (-T₀ x) x) = T₀ x ↔ T₁ x = 0)
    rw [e]
    constructor
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith
  obtain ⟨h', hh', hsgn, he⟩ := exists_blend_sign hk hl hφ hnear
  refine ⟨h', hh', fun q hq => ?_, fun x hx hxw => (hsgn x).1.2 (hkA x hx hxw),
    fun x hx hxw => ?_, he⟩
  · rw [(hsgn q).1, hkD q fun ⟨t, ht⟩ => hh.ne_zero_of_field_eq_zero hq (by
      rwa [hφ.eq_self_of_field_eq_zero hX hq] at ht)]
  · have := hkB x hx hxw
    exact lt_of_le_of_ne (not_lt.1 fun hlt => ((hsgn x).1.1 hlt).asymm this)
      fun h0 => this.ne' ((hsgn x).2.1 h0.symm)

end FurtherTheory.FloerNaturality

end
