/-
The quadruples of two steps are admissible.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductOutside
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepSigns

/-!
# Admissibility of the quadruples of two steps

A multi-periodic domain of two steps that has no negative values, is zero at the far points and
does not jump on the two curves does not jump across the lower circles either.  So it is zero out
of the tunnels, as the cores do not disconnect the surface; over a fibre of a tunnel its values
are the sums of the jumps from below, and two opposite generic fibres meet the two waves and the
axis in opposite orders, so it vanishes.  With the signs at the two curves this makes a bridge
quadruple admissible at the far point and a seam quadruple admissible at `w`.

## Main results

* `KnotFloer.SurgeryFormula.IsStepSystem.apply_eq_zero`: the vanishing.
* `KnotFloer.SurgeryFormula.IsStepSystem.isAdmissible_bridge`, `isAdmissible_seam`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
open FloerAnalysis.Isotopy (CutFamily crossing otherCuts exists_cutFamily_of_circles
  CrossesSeparately exists_multiLift mem_otherCuts isClosed_otherCuts wave periodic_wave abs_wave_le
  contDiff_wave wave_sub)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {Ln : Knot.Link (𝓡 3) Y 1} {t : ℕ}
  {T : Knot.Tube Ln} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}
  {η : ℝ} {e : ℕ} {cs : Fin e → Circle → S} {Q K C : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S}
  {z : Finset S} {p : S} {R : Set ℝ} {q : ℕ} {N : ℤ} {ε b' b : ℝ} {L' L : ℤ → ℝ → ℝ}
  {v' v : ℝ × ℝ} {γ' γ : Circle → S} {d r₀ : ℤ} {l₁ h₁ l₂ h₂ : ℝ}

/-- The heights of the upper families of two steps over the core of a tunnel. -/
def stepHeight (v' v : ℝ × ℝ) : Fin 3 → ℝ → ℝ :=
  ![wave v', wave v, fun _ => 0]

namespace IsStepSystem

variable (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r₀ l₁ h₁ l₂ h₂)

include D

omit [RiemannSurface S] in
/-- The heights are at most a quarter. -/
theorem abs_stepHeight_le (i : Fin 3) (s : ℝ) : |stepHeight v' v i s| ≤ 1 / 4 := by
  fin_cases i
  exacts [(abs_wave_le v' s).trans D.waves.small', (abs_wave_le v s).trans D.waves.small,
    by simp [stepHeight]]

omit [RiemannSurface S] in
/-- In the middle half of a tunnel an upper family is the graph of its height. -/
theorem band_mem_succ_iff {j : Fin (t + 1)} (hj : j ≠ F.μ) (i : Fin 3) (s : ℝ) {θ : ℝ}
    (hθ : |θ| ≤ 1 / 2) :
    F.band j (s, θ) ∈ circleSet (stepFamilies F v' v γ' γ i.succ) ↔
      θ = stepHeight v' v i s := by
  have hb : ∀ r, |stepHeight v' v i r| ≤ 1 / 2 := fun r =>
    (D.abs_stepHeight_le i r).trans (by norm_num)
  fin_cases i
  · exact band_mem_circleSet_iff (periodic_wave v') hb (fun k hk r => waveFamily_exp v' γ' hk r)
      hj (fun x hx u => by rw [waveFamily_self]; exact D.upper.missesTunnels j hj x hx u) s hθ
  · exact band_mem_circleSet_iff (periodic_wave v) hb (fun k hk r => waveFamily_exp v γ hk r)
      hj (fun x hx u => by rw [waveFamily_self]; exact D.lower.missesTunnels j hj x hx u) s hθ
  · exact band_mem_circleSet_iff (fun _ => rfl) hb (fun k _ r => F.core_exp k r)
      hj (fun x hx u => missesTunnels_core F j hj x hx u) s hθ

omit [RiemannSurface S] in
/-- The four families in the middle half of a tunnel. -/
theorem band_mem_families_iff {j : Fin (t + 1)} (hj : j ≠ F.μ) (s : ℝ) {θ : ℝ}
    (hθ : |θ| ≤ 1 / 2) :
    F.band j (s, θ) ∈ (⋃ i, circleSet (stepFamilies F v' v γ' γ i)) ↔
      (∃ k, s ∈ F.level j k) ∨ ∃ i, θ = stepHeight v' v i s := by
  have hθ1 : |((s, θ) : ℝ × ℝ).2| < 1 := hθ.trans_lt (by norm_num)
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hi
      exact Or.inl ⟨k, ((F.isRadial j).mem_iff k (s, θ) hθ1).1 hk⟩
    · exact Or.inr ⟨i, (D.band_mem_succ_iff hj i s hθ).1 hi⟩
  · rintro (⟨k, hk⟩ | ⟨i, hi⟩)
    · exact mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨k, ((F.isRadial j).mem_iff k (s, θ) hθ1).2 hk⟩⟩
    · exact mem_iUnion.2 ⟨i.succ, (D.band_mem_succ_iff hj i s hθ).2 hi⟩

omit [RiemannSurface S] in
/-- **Almost every fibre is generic**: off the lower circles together with the opposite one, with
three different heights. -/
theorem dense_generic (j : Fin (t + 1)) :
    Dense {s : ℝ | (∀ i, s ∉ F.level j i ∧ s + π ∉ F.level j i) ∧
      Injective fun i => stepHeight v' v i s} := by
  have hlev : (⋃ i, F.level j i ∪ (fun s => s + π) ⁻¹' F.level j i).Countable :=
    countable_iUnion fun i => (countable_level F j i).union
      ((countable_level F j i).preimage (add_left_injective π))
  have hzero := ((countable_wave_eq_zero D.waves.ne_zero.1).union
    (countable_wave_eq_zero D.waves.ne_zero.2)).union
    (countable_wave_eq_zero (sub_ne_zero.2 D.waves.ne))
  refine ((hlev.union hzero).dense_compl ℝ).mono fun s hs => ?_
  simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists, mem_preimage,
    mem_ofPred_eq] at hs
  obtain ⟨hl, ⟨h1, h2⟩, h3⟩ := hs
  rw [wave_sub] at h3
  refine ⟨hl, fun i i' h => ?_⟩
  fin_cases i <;> fin_cases i' <;> first
    | rfl
    | (exfalso
       simp only [stepHeight, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
       first
         | exact h1 h
         | exact h2 h
         | exact h1 h.symm
         | exact h2 h.symm
         | exact h3 (by linarith))

variable [Nonempty S] [CompactSpace S] {x : S}
  {hx : ∀ i, x ∉ circleSet (stepFamilies F v' v γ' γ i)} {f : S → ℤ}
  (hf : (D.quadruple x hx).IsMultiPeriodicDomain f)
  (P : IsFarPicture F cs Q K C circ lo hi ch qf z p R) (G : IsFarGap T φT ι F σ (K ∪ C) R η)
  (hfar : ∀ u ∈ Q, f u = 0)

include hf P G hfar

/-- **No jump across the lower circles.** -/
theorem hasJump_zero_lower {k : Fin (t + 1)} {y : ℝ}
    (hy : F.lower k (Circle.exp y) ∉
      ⋃ i ∈ {i : Fin 4 | i ≠ 0}, circleSet (stepFamilies F v' v γ' γ i)) :
    HasJump f (F.lower k) y 0 := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  set M := D.quadruple x hx
  obtain ⟨Gc, hGc, hpaths⟩ := P.paths
  have hfam : ∀ i, ∃ B : CutFamily S (Fin (t + 1)), ∀ k,
      B.curve k = range (stepFamilies F v' v γ' γ i k) := fun i =>
    exists_cutFamily_of_circles (c := stepFamilies F v' v γ' γ i) (M.curve_isSmoothEmbedding i)
      (M.curve_disjoint i)
  choose B hB using hfam
  set C' : Fin 4 → CutFamily S (Fin (t + 1)) := Function.update B 0 Gc with hC'
  have hcurve : ∀ i k, (C' i).curve k = range (stepFamilies F v' v γ' γ i k) := fun i k => by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [hC', update_self]; exact hGc k
    · rw [hC', update_of_ne hi]; exact hB i k
  have hu : ∀ i, (C' i).union = circleSet (stepFamilies F v' v γ' γ i) := fun i =>
    iUnion_congr (hcurve i)
  have hother : ∀ i, otherCuts C' i =
      ⋃ j ∈ {j | j ≠ i}, circleSet (stepFamilies F v' v γ' γ j) :=
    fun i => by simp only [otherCuts, hu]
  have hX : CrossesSeparately C' := by
    intro i i' hne u hu'
    rw [hu, hu] at hu'
    refine ⟨?_, fun j hj hj' huj => ?_⟩
    · rw [hu, hother]
      exact M.exists_isCrossingChart i ⟨hu'.1, mem_iUnion₂.2 ⟨i', hne.symm, hu'.2⟩⟩
    · rw [hu] at huj
      obtain ⟨c₁, h₁⟩ := mem_iUnion.1 hu'.1
      obtain ⟨c₂, h₂⟩ := mem_iUnion.1 hu'.2
      obtain ⟨c₃, h₃⟩ := mem_iUnion.1 huj
      exact (M.no_triple_point i i' j hne hj'.symm hj.symm c₁ c₂ c₃).le ⟨⟨h₁, h₂⟩, h₃⟩
  obtain ⟨N', Ll, hL⟩ := exists_multiLift hX (b := range M.w) (φ := f) fun i => by
    rw [hu, hother]
    exact hf i
  have hG0 : C' 0 = Gc := update_self ..
  have hN0 : ∀ k, N' 0 k = 0 := fun k =>
    coeff_eq_zero_of_shortPaths hL 0 (Z := circleSet cs) (C := C) (fun u hu' => by
        rw [hu, hother] at hu' ⊢
        exact (hf 0).1 u hu')
      hfar (by
        rw [hother]
        simp only [disjoint_iUnion_left]
        exact fun i hi => (D.disjoint_compact P G hi).mono_right subset_union_right)
      (by rw [hu, hG0]; exact hpaths k)
  obtain ⟨g, hg, hge⟩ := exists_continuousOn_lift hL (C := otherCuts C' 0) fun i k hN => by
    rcases eq_or_ne i 0 with rfl | hi
    · exact absurd (hN0 k) hN
    · exact fun y hy => mem_otherCuts.2 ⟨i, hi, mem_iUnion.2 ⟨k, hy⟩⟩
  have hxo : F.lower k (Circle.exp y) ∈ (otherCuts C' 0)ᶜ := by rwa [mem_compl_iff, hother]
  have hV := eventually_eq_of_continuousOn (isClosed_otherCuts (F := C') 0).isOpen_compl hg hxo
  have hside := tendsto_sidePoint (F.lower k) y
  have hoffs : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i : Fin 4, i ≠ 0 →
      sidePoint (F.lower k) y ε ∈
          offCurves (range ∘ F.lower) (range ∘ stepFamilies F v' v γ' γ i) ∧
        sidePoint (F.lower k) y (-ε) ∈
          offCurves (range ∘ F.lower) (range ∘ stepFamilies F v' v γ' γ i) :=
    eventually_all.2 fun i => by
      by_cases hi : i = 0
      · exact Eventually.of_forall fun _ h => absurd hi h
      · exact (Stab.eventually_sidePoint_mem_offCurves (D.isCurveFamily 0) (D.isCurveFamily i)
          fun j hm => hy (mem_iUnion₂.2 ⟨i, hi, mem_iUnion.2 ⟨j, hm⟩⟩)).mono fun _ h _ => h
  filter_upwards [hoffs, (hside.eventually hV).filter_mono nhdsWithin_le_nhds,
    ((hside.comp (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero)).eventually hV).filter_mono
      nhdsWithin_le_nhds] with ε hε h₁ h₂
  have hmiss : ∀ u, (∀ i : Fin 4, i ≠ 0 →
      u ∈ offCurves (range ∘ F.lower) (range ∘ stepFamilies F v' v γ' γ i)) →
      u ∉ ⋃ a, (C' a).union := fun u h hm => by
    simp only [hu] at hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    rcases eq_or_ne i 0 with rfl | hne
    · exact h 1 (by decide) (Or.inl hi)
    · exact h i hne (Or.inr hi)
  simp only [comp_apply] at h₂
  rw [← hge _ (hmiss _ fun i hi => (hε i hi).1), ← hge _ (hmiss _ fun i hi => (hε i hi).2),
    h₁, h₂, sub_self]

variable (hz' : ∀ y, γ' (Circle.exp y) ∉
    ⋃ j ∈ {j : Fin 4 | j ≠ 1}, circleSet (stepFamilies F v' v γ' γ j) → HasJump f γ' y 0)
  (hz : ∀ y, γ (Circle.exp y) ∉
    ⋃ j ∈ {j : Fin 4 | j ≠ 2}, circleSet (stepFamilies F v' v γ' γ j) → HasJump f γ y 0)

include hz' hz

/-- **Zero out of the tunnels.** -/
theorem apply_eq_zero_outside {y : S} (hy : y ∉ ⋃ i, circleSet (stepFamilies F v' v γ' γ i))
    (hy' : y ∉ innerTunnels F) : f y = 0 := by
  obtain ⟨r, hr, -, -⟩ := P.exists_reach_above G D.upper.frame
  set u := F.band F.μ (r, -(15 / 16))
  have huQ : u ∈ Q := (P.radii_far r hr).1
  have hu : u ∉ ⋃ i, circleSet (stepFamilies F v' v γ' γ i) := fun hm => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact D.far_notMem P G huQ i hi
  have hu' : ∀ j, j ≠ F.μ → ∀ w : ℝ × ℝ, |w.2| < 1 → tunnelBand F j w ≠ u := fun j hj w hw e =>
    hj (F.band_disjoint j F.μ (w.1, w.2 / 2) (r, -(15 / 16))
      (by simp only; rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith)
      (by norm_num) e)
  have hcore : ∀ {w : S}, w ∉ ⋃ i, circleSet (stepFamilies F v' v γ' γ i) →
      w ∉ range (F.core F.μ) := fun hw h => hw (mem_iUnion.2 ⟨3, mem_iUnion.2 ⟨F.μ, h⟩⟩)
  obtain ⟨ho, hc⟩ := isPreconnected_outside (γ := F.core F.μ)
    (F.isCurveFamily_core.continuous F.μ) (missesTunnels_core F)
    (by rw [waveFamily_core]; exact F.core_isPreconnected) (hcore hu) hu'
  set X : Set S := ⋃ i : Fin 4, ⋃ i' : Fin 4, ⋃ (_ : i ≠ i'),
    circleSet (stepFamilies F v' v γ' γ i) ∩ circleSet (stepFamilies F v' v γ' γ i') with hX
  have hXfin : X.Finite := finite_iUnion fun i => finite_iUnion fun i' =>
    finite_iUnion fun h => (D.quadruple x hx).finite_inter h
  have hXsub : X ⊆ ⋃ i, circleSet (stepFamilies F v' v γ' γ i) := fun w hw => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hw
    obtain ⟨i', hi'⟩ := mem_iUnion.1 hi
    obtain ⟨-, h⟩ := mem_iUnion.1 hi'
    exact mem_iUnion.2 ⟨i, h.1⟩
  rw [← hfar u huQ]
  refine HS.eq_of_hasJump_zero_on (C := stepFamilies F v' v γ' γ) D.isCurveFamily hXfin
    (fun i i' hne w hw => mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨i', mem_iUnion.2 ⟨hne, hw⟩⟩⟩)
    (D.apply_eq_of_mem_component hf) ho hc (fun i k θ hK hnX => ?_)
    (fun h => h.elim hy' (hcore hy)) (fun h => h.elim hy fun h => hy (hXsub h))
    (fun h => h.elim (notMem_inner hu') (hcore hu)) (fun h => h.elim hu fun h => hu (hXsub h))
  have honly : stepFamilies F v' v γ' γ i k (Circle.exp θ) ∉
      ⋃ j ∈ {j : Fin 4 | j ≠ i}, circleSet (stepFamilies F v' v γ' γ j) := fun h => by
    obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 h
    exact hnX (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨Ne.symm hj,
      mem_iUnion.2 ⟨k, mem_range_self _⟩, hm⟩⟩⟩)
  have hμ : i ≠ 0 → k = F.μ := fun hi => by
    by_contra hk
    refine hK (Or.inl ?_)
    fin_cases i
    · exact absurd rfl hi
    · exact waveFamily_mem_inner D.waves.small' γ' hk _
    · exact waveFamily_mem_inner D.waves.small γ hk _
    · have := waveFamily_mem_inner (F := F) (v := 0) (by simp) (F.core F.μ) hk (Circle.exp θ)
      rwa [waveFamily_core] at this
  fin_cases i
  · exact D.hasJump_zero_lower hf P G hfar honly
  · obtain rfl := hμ (by decide)
    change HasJump f (waveFamily F v' γ' F.μ) θ 0
    change waveFamily F v' γ' F.μ (Circle.exp θ) ∉ _ at honly
    rw [waveFamily_self] at honly ⊢
    exact hz' θ honly
  · obtain rfl := hμ (by decide)
    change HasJump f (waveFamily F v γ F.μ) θ 0
    change waveFamily F v γ F.μ (Circle.exp θ) ∉ _ at honly
    rw [waveFamily_self] at honly ⊢
    exact hz θ honly
  · obtain rfl := hμ (by decide)
    exact absurd (Or.inr (mem_range_self _)) hK

omit [CompactSpace S] hfar hz' hz P G hf [Nonempty S] [RiemannSurface S] D in
/-- A point of a band of a tunnel above the quarters is out of the inner halves. -/
theorem notMem_inner_of_lt {j : Fin (t + 1)} {s θ : ℝ} (hθ : |θ| ≤ 1 / 2) (h : 1 / 4 < |θ|) :
    F.band j (s, θ) ∉ innerTunnels F := fun hm => by
  obtain ⟨j', w, ⟨-, hw⟩, e⟩ := mem_iUnion.1 hm
  have hw' : |w.2 / 2| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith [abs_le.2 hw]
  obtain rfl := F.band_disjoint _ j (w.1, w.2 / 2) (s, θ) (hw'.trans_lt (by norm_num))
    (hθ.trans_lt (by norm_num)) e
  have := ((F.isBand _).injective (w.1, w.2 / 2) (s, θ) (hw'.trans_lt (by norm_num))
    (hθ.trans_lt (by norm_num)) e).1
  simp only at this
  linarith [this ▸ hw']

/-- **The values along a generic fibre**: the sums of the jumps from below. -/
theorem apply_fibre {j : Fin (t + 1)} (hj : j ≠ F.μ) {M : Fin 3 → ℤ}
    (hM : ∀ i y, stepFamilies F v' v γ' γ i.succ j (Circle.exp y) ∉
        ⋃ i' ∈ {i' : Fin 4 | i' ≠ i.succ}, circleSet (stepFamilies F v' v γ' γ i') →
      HasJump f (stepFamilies F v' v γ' γ i.succ j) y (M i))
    {s : ℝ} (hlev : ∀ k, s ∉ F.level j k) (hinj : Injective fun i => stepHeight v' v i s) {θ : ℝ}
    (hθ : θ ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) (hθ' : ∀ i, θ ≠ stepHeight v' v i s) :
    f (F.band j (s, θ)) = ∑ i with stepHeight v' v i s < θ, M i := by
  classical
  set h := fun i => stepHeight v' v i s with hh
  have hconst := D.apply_eq_of_mem_component hf
  have hoff : ∀ {u : ℝ}, |u| ≤ 1 / 2 → (∀ i, u ≠ h i) →
      F.band j (s, u) ∉ ⋃ i, circleSet (stepFamilies F v' v γ' γ i) := fun hu hne hm => by
    rcases (D.band_mem_families_iff hj s hu).1 hm with ⟨k, hk⟩ | ⟨i, hi⟩
    exacts [hlev k hk, hne i hi]
  have hh4 : ∀ i, -(1 / 4) ≤ h i ∧ h i ≤ 1 / 4 := fun i => abs_le.1 (D.abs_stepHeight_le i s)
  have hA : f (F.band j (s, -(1 / 2))) = 0 :=
    D.apply_eq_zero_outside hf P G hfar hz' hz
      (hoff (by norm_num) fun i hi => by linarith [(hh4 i).1])
      (notMem_inner_of_lt (by norm_num) (by norm_num))
  have key := sub_eq_sum_jumps (f := fun u => f (F.band j (s, u)))
    (J := fun u => ∑ i, if h i = u then M i else 0) (({i | h i < θ} : Finset (Fin 3)).image h)
    (A := -(1 / 2)) (B := θ) hθ.1 ?_ ?_ ?_
  · rw [hA, sub_zero, Finset.sum_image hinj.injOn] at key
    rw [key]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hinj.eq_iff]
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
    exact ⟨by linarith [(hh4 i).1], (Finset.mem_filter.1 hi).2⟩
  · intro u w hu huw hw hne
    refine (Plus.eq_of_isPreconnected hconst ((isPreconnected_Icc (a := u) (b := w)).image
      (fun y => F.band j (s, y)) (((F.isBand j).contMDiff.continuous.comp
        (by fun_prop)).continuousOn)) ?_ ⟨u, left_mem_Icc.2 huw, rfl⟩
      ⟨w, right_mem_Icc.2 huw, rfl⟩).symm
    rintro _ ⟨y, hy, rfl⟩
    refine hoff (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2, hθ.2]⟩) fun i hi => ?_
    have hle : h i ≤ θ := hi ▸ hy.2.trans hw
    exact hne (h i) (Finset.mem_image_of_mem _ (Finset.mem_filter.2
      ⟨Finset.mem_univ i, hle.lt_of_ne fun he => hθ' i he.symm⟩)) (hi ▸ hy)
  intro u hu
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
  rw [show (∑ l, if h l = h i then M l else 0) = M i by simp [hinj.eq_iff]]
  have hsep : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 / 4 ∧ ∀ l, l ≠ i → τ < |h l - h i| := by
    refine Filter.Eventually.and (nhdsWithin_le_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))) (eventually_all.2 fun l => ?_)
    by_cases hl : l = i
    · exact Eventually.of_forall fun τ h => absurd hl h
    · filter_upwards [nhdsWithin_le_nhds
        (Iio_mem_nhds (abs_pos.2 (sub_ne_zero.2 (hinj.ne hl))))] with τ hτ _
      exact hτ
  filter_upwards [hsep, eventually_mem_nhdsWithin] with τ ⟨hτ1, hτ2⟩ hτ0
  have hfam := D.isCurveFamily i.succ
  have hexp : ∀ r, stepFamilies F v' v γ' γ i.succ j (Circle.exp r) =
      F.band j (r, stepHeight v' v i r) := fun r => by
    fin_cases i
    exacts [waveFamily_exp v' γ' hj r, waveFamily_exp v γ hj r, F.core_exp j r]
  have hih : |h i| ≤ 1 / 2 := (D.abs_stepHeight_le i s).trans (by norm_num)
  have honly : ∀ i', i' ≠ i.succ →
      F.band j (s, h i) ∉ circleSet (stepFamilies F v' v γ' γ i') := fun i' hne hi' => by
    rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨l, rfl⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hi'
      exact hlev k (((F.isRadial j).mem_iff k (s, h i) (hih.trans_lt (by norm_num))).1 hk)
    · exact hne (congrArg Fin.succ (hinj ((D.band_mem_succ_iff hj l s hih).1 hi').symm))
  have hn : HasJump f (stepFamilies F v' v γ' γ i.succ j) s (M i) := hM i s fun hm => by
    obtain ⟨i', hne, hi'⟩ := mem_iUnion₂.1 hm
    rw [hexp] at hi'
    exact honly i' hne hi'
  have hloc : ∀ᶠ w in 𝓝 (F.band j (s, h i)),
      w ∈ (⋃ i', circleSet (stepFamilies F v' v γ' γ i')) →
        w ∈ range (stepFamilies F v' v γ' γ i.succ j) := by
    have hev : ∀ᶠ w in 𝓝 (F.band j (s, h i)), ∀ i' k, ¬(i' = i.succ ∧ k = j) →
        w ∉ range (stepFamilies F v' v γ' γ i' k) := by
      refine eventually_all.2 fun i' => eventually_all.2 fun k => ?_
      by_cases hik : i' = i.succ ∧ k = j
      · exact Eventually.of_forall fun w hne => absurd hik hne
      have hw : F.band j (s, h i) ∉ range (stepFamilies F v' v γ' γ i' k) := fun hm => by
        rcases eq_or_ne i' i.succ with rfl | hne
        · exact disjoint_left.1 (hfam.disjoint fun e => hik ⟨rfl, e⟩) hm ⟨_, hexp s⟩
        · exact honly i' hne (mem_iUnion.2 ⟨k, hm⟩)
      filter_upwards [(isCompact_range ((D.isCurveFamily i').continuous k)).isClosed.isOpen_compl
        |>.mem_nhds hw] with w hw' _
      exact hw'
    filter_upwards [hev] with w hw hmem
    obtain ⟨i', hi'⟩ := mem_iUnion.1 hmem
    obtain ⟨k, hk⟩ := mem_iUnion.1 hi'
    by_cases hik : i' = i.succ ∧ k = j
    · rwa [hik.1, hik.2] at hk
    · exact absurd hk (hw i' k hik)
  have hdiff : Differentiable ℝ (stepHeight v' v i) := by
    fin_cases i
    exacts [(contDiff_wave v').differentiable (by simp), (contDiff_wave v).differentiable (by simp),
      differentiable_const _]
  have := Plus.sub_eq_of_hasJump_coords (P := F.band j) D.isClosed_families hconst
    (c := stepFamilies F v' v γ' γ i.succ j) (hfam.injective j) (hfam.contMDiff j)
    (hfam.velocity_ne_zero j) hn (by rw [hexp]; exact hloc)
    (γ := fun r => (r, stepHeight v' v i r)) (v := (1, deriv (stepHeight v' v i) s))
    ((hasDerivAt_id _).prodMk (hdiff s).hasDerivAt)
    hexp ((F.isBand j).contMDiff.mdifferentiableAt (by simp))
    (F.band_pos j _ ((D.abs_stepHeight_le i s).trans_lt (by norm_num)))
    (e := ((0 : ℝ), (1 : ℝ))) (by norm_num) (show (0 : ℝ) < τ from hτ0)
    ((F.isBand j).contMDiff.continuous.comp (by fun_prop)).continuousOn
    (fun r hr hr0 => by
      simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero]
      refine hoff (abs_le.2 ⟨by linarith [hr.1, (hh4 i).1], by linarith [hr.2, (hh4 i).2]⟩)
        fun l hl => ?_
      rcases eq_or_ne l i with rfl | hne
      · exact hr0 (by simpa [hh] using hl)
      · have := hτ2 l hne
        rw [← hl] at this
        simp only [hh, add_sub_cancel_left] at this
        linarith [abs_le.2 ⟨hr.1, hr.2⟩])
  simpa [hh, sub_eq_add_neg] using this

variable (hpos : ∀ u ∉ ⋃ i, circleSet (stepFamilies F v' v γ' γ i), 0 ≤ f u)

include hpos

/-- **The domain vanishes.** -/
theorem apply_eq_zero {y : S} (hy : y ∉ ⋃ i, circleSet (stepFamilies F v' v γ' γ i)) :
    f y = 0 := by
  classical
  by_cases hy' : y ∈ innerTunnels F
  swap
  · exact D.apply_eq_zero_outside hf P G hfar hz' hz hy hy'
  obtain ⟨⟨j, hj⟩, ⟨s, θ₂⟩, ⟨-, hθ₂⟩, rfl⟩ := mem_iUnion.1 hy'
  change F.band j (s, θ₂ / 2) ∉ _ at hy
  change f (F.band j (s, θ₂ / 2)) = 0
  set θ := θ₂ / 2 with hθdef
  have hθI : θ ∈ Icc (-(1 / 2) : ℝ) (1 / 2) :=
    ⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩
  choose M hM using fun i : Fin 3 => D.exists_hasJump hf i.succ j
  obtain ⟨s₁, -, hlev, hinj⟩ := (D.dense_generic j).inter_open_nonempty _ isOpen_univ univ_nonempty
  have hrev : ∀ i r, stepHeight v' v i (r + π) = -stepHeight v' v i r := fun i r => by
    fin_cases i <;> simp [stepHeight, wave, Real.sin_add_pi, Real.cos_add_pi, add_comm]
  have hinj' : Injective fun i => stepHeight v' v i (s₁ + π) := fun i i' h =>
    hinj (by simpa [hrev] using h)
  have htot : ∑ i, M i = 0 := by
    have h4 : ∀ i, stepHeight v' v i s₁ < 1 / 2 := fun i =>
      ((le_abs_self _).trans (D.abs_stepHeight_le i s₁)).trans_lt (by norm_num)
    have h := D.apply_fibre hf P G hfar hz' hz hj hM (fun k => (hlev k).1) hinj
      (θ := 1 / 2) ⟨by norm_num, le_rfl⟩ fun i => (h4 i).ne'
    rw [Finset.filter_true_of_mem fun i _ => h4 i] at h
    rw [← h]
    refine D.apply_eq_zero_outside hf P G hfar hz' hz (fun hm => ?_)
      (notMem_inner_of_lt (by norm_num) (by norm_num))
    rcases (D.band_mem_families_iff hj s₁ (by norm_num)).1 hm with ⟨k, hk⟩ | ⟨i, hi⟩
    exacts [(hlev k).1 hk, (h4 i).ne' hi]
  have hsample : ∀ r, (∀ k, r ∉ F.level j k) → Injective (fun i => stepHeight v' v i r) →
      ∀ u, u ∉ range (fun i => stepHeight v' v i r) →
        0 ≤ ∑ i with stepHeight v' v i r < u, M i := by
    intro r hl hi u hu
    have hu' : ∀ i, u ≠ stepHeight v' v i r := fun i h => hu ⟨i, h.symm⟩
    rcases lt_or_ge u (-(1 / 2)) with h1 | h1
    · rw [Finset.filter_false_of_mem fun i _ => by
        linarith [(abs_le.1 (D.abs_stepHeight_le i r)).1], Finset.sum_empty]
    rcases lt_or_ge (1 / 2) u with h2 | h2
    · rw [Finset.filter_true_of_mem fun i _ => by
        linarith [(abs_le.1 (D.abs_stepHeight_le i r)).2], htot]
    rw [← D.apply_fibre hf P G hfar hz' hz hj hM hl hi ⟨h1, h2⟩ hu']
    refine hpos _ fun hm => ?_
    rcases (D.band_mem_families_iff hj r (abs_le.2 ⟨h1, h2⟩)).1 hm with ⟨k, hk⟩ | ⟨i, hi'⟩
    exacts [hl k hk, hu' i hi']
  have hzero : ∀ i, M i = 0 := HS.eq_zero_of_reversed_samples M
    (u := fun i => stepHeight v' v i s₁) (v := fun i => stepHeight v' v i (s₁ + π)) hinj
    (fun i i' h => by simp only [hrev]; linarith) htot
    (hsample s₁ (fun k => (hlev k).1) hinj) (hsample (s₁ + π) (fun k => (hlev k).2) hinj')
  -- perturbing the point
  have hnear : ∀ᶠ r in 𝓝 s, F.band j (r, θ) ∉ (⋃ i, circleSet (stepFamilies F v' v γ' γ i)) ∧
      f (F.band j (r, θ)) = f (F.band j (s, θ)) := by
    have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
    have hc : Continuous fun r : ℝ => F.band j (r, θ) :=
      (F.isBand j).contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
    exact Filter.Eventually.and
      (hc.continuousAt.preimage_mem_nhds (D.isClosed_families.isOpen_compl.mem_nhds hy))
      ((hc.tendsto s).eventually (HS.eventually_eq_of_components D.isClosed_families
        (D.apply_eq_of_mem_component hf) hy))
  obtain ⟨O', hO', hO'open, hsO'⟩ := _root_.eventually_nhds_iff.1 hnear
  obtain ⟨r, hrO, hlev', hinj''⟩ :=
    (D.dense_generic j).inter_open_nonempty O' hO'open ⟨s, hsO'⟩
  obtain ⟨hrU, hre⟩ := hO' r hrO
  have habs : |θ| ≤ 1 / 2 := abs_le.2 hθI
  rw [← hre, D.apply_fibre hf P G hfar hz' hz hj hM (fun k => (hlev' k).1) hinj'' hθI fun i hi =>
    hrU ((D.band_mem_families_iff hj r habs).2 (Or.inr ⟨i, hi⟩))]
  simp [hzero]

end IsStepSystem

namespace IsStepSystem

variable (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r₀ l₁ h₁ l₂ h₂)
  [Nonempty S] (P : IsFarPicture F cs Q K C circ lo hi ch qf z p R)
  (G : IsFarGap T φT ι F σ (K ∪ C) R η) {B : ℝ}
  (hrows : ∀ θ ∈ Icc (-(3 / 4) : ℝ) (-(1 / 2)), IsStepRow q ε η F.s₀ L' L 0 0 F.s₀ B θ)

include D P G hrows

omit P G hrows in
/-- A quadruple in which the domains without negative values vanish is admissible. -/
private theorem isAdmissible_of_vanish {x : S}
    {hx : ∀ i, x ∉ circleSet (stepFamilies F v' v γ' γ i)}
    (h : ∀ f, (D.quadruple x hx).IsMultiPeriodicDomain f →
      (∀ u ∉ ⋃ i, circleSet (stepFamilies F v' v γ' γ i), 0 ≤ f u) →
      ∀ u ∉ ⋃ i, circleSet (stepFamilies F v' v γ' γ i), f u = 0) :
    (D.quadruple x hx).IsAdmissible := by
  intro f hf hne
  obtain ⟨u, hu, hfu⟩ := hne
  constructor
  · by_contra! hle
    exact hfu (neg_eq_zero.1 (h (-f) hf.neg (fun w hw => neg_nonneg.2 (hle w hw)) u hu))
  · by_contra! hge
    exact hfu (h f hf (fun w hw => hge w hw) u hu)

/-- **The quadruple of a bridge step is admissible at the far point.** -/
theorem isAdmissible_bridge (hd : d = 0) (hl : -(3 / 4) < l₁) (hlh : l₁ < h₁)
    (hh : h₁ ≤ -(1 / 2)) :
    (D.quadruple p (D.far_notMem P G P.base_mem)).IsAdmissible :=
  D.isAdmissible_of_vanish fun f hf hpos u hu => by
    have := F.isOfType.compactSpace
    obtain ⟨k', k, hk', hk⟩ := D.exists_hasJump_curves hf
    obtain ⟨hfar, rfl, rfl⟩ := D.bridge_signs hf hpos hk' hk P G hrows hd hl hlh hh
      ((hf 0).2.1 p ⟨(0 : Fin 1), rfl⟩)
    exact D.apply_eq_zero hf P G hfar hk' hk hpos hu

/-- **The quadruple of a seam step is admissible at `w`**, if no lower circle meets the band of
the meridian in the half turn above the longitude and the basepoint of the picture is in that
quadrant. -/
theorem isAdmissible_seam (hd : d = 0 ∨ d = 1) (hl : l₁ = -(1 / 2)) (hh : h₁ = -(1 / 4)) {c : ℕ}
    (hc : q ≤ c) {B' : ℝ} (hB : B ≤ F.s₀ + π) (hB' : B' + ε * q ≤ F.s₀ + 2 * π)
    (R' : IsStepRow q ε η F.s₀ L' L (c + d) c (F.s₀ + π) B' (-(1 / 4)))
    (hd' : ∀ j, ∀ θ ∈ Ioo (-(1 / 2) : ℝ) (-(1 / 4)), deriv (L' j) θ < 0)
    (hdL : ∀ j, ∀ θ ∈ Ioo (-(1 / 2) : ℝ) (-(1 / 4)), deriv (L j) θ < 0)
    (hfree : ∀ i, ∀ y ∈ Icc F.s₀ (F.s₀ + π), y ∉ F.level F.μ i)
    (hquad : ∀ᶠ s in 𝓝[>] F.s₀, F.band F.μ (s, -(15 / 16)) ∈
      connectedComponentIn (univ \ (circleSet F.lower ∪ circleSet cs)) p)
    (hw : ∀ i, F.band F.μ (F.s₀, -(1 / 4)) ∉ circleSet (stepFamilies F v' v γ' γ i)) :
    (D.quadruple (F.band F.μ (F.s₀, -(1 / 4))) hw).IsAdmissible :=
  D.isAdmissible_of_vanish fun f hf hpos u hu => by
    have := F.isOfType.compactSpace
    obtain ⟨k', k, hk', hk⟩ := D.exists_hasJump_curves hf
    obtain ⟨hfar, rfl, rfl⟩ := D.seam_signs hf hpos hk' hk P G hrows hd hl hh hc hB hB' R' hd' hdL
      hfree hquad ((hf 0).2.1 _ ⟨(0 : Fin 1), rfl⟩)
    exact D.apply_eq_zero hf P G hfar hk' hk hpos hu

end IsStepSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
