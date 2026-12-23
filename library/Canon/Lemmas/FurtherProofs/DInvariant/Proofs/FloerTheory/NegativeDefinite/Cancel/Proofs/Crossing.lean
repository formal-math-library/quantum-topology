import Canon.Lemmas.FloerTheory.NegativeDefinite.Cancel.Proofs.Pair
import Canon.Lemmas.FloerTheory.NegativeDefinite.Cancel.Proofs.PairChart
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Ends.Reverse
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Morse.FieldBridge.Across.TimeChange

/-!
# Cancelling index one against index two

Two critical points of index one and two, the only ones in a slab, joined by one orbit near which
linear charts at them see each other linearly across the flow, are cancelled: the chart along the
orbit shows a pair for a positive multiple of the field, which has the same orbits.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsCrossing.exists_cancel`: the
  cancellation. -/

noncomputable section

open Set Filter Function Canon Canon.MorseDynamics

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

omit [T2Space M] in
/-- An injective local diffeomorphism of an open set of space is the inverse of a chart. -/
theorem exists_chart_symm_eq [Nonempty M] {Θ : EuclideanSpace ℝ (Fin 4) → M}
    {U : Set (EuclideanSpace ℝ (Fin 4))} (hU : IsOpen U)
    (hl : ∀ y ∈ U, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ Θ y) (hi : InjOn Θ U) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4)),
      e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M ∧ e.target = U ∧ ∀ y, e.symm y = Θ y := by
  let D := IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn
    (I := 𝓡 4) (J := 𝓡 4) (n := ∞) (fun y : U => hl y y.2) hi hU
  exact ⟨D.symm.toOpenPartialHomeomorph, D.symm.toOpenPartialHomeomorph
    |>.mem_maximalAtlas_of_contMDiffOn D.symm.contMDiffOn_toFun D.symm.contMDiffOn_invFun,
    rfl, fun _ => rfl⟩

variable {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {p q : M}
  {χp χq : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))} {Rp Rq ρ r a c T η : ℝ}
  {δ : EuclideanSpace ℝ (Fin 3) → ℝ} {O : Set M} {b d : ℝ}

/-- An orbit in a slab which never gets above it tends to a critical point of the slab further
up. -/
theorem exists_limit_of_forall_le [CompactSpace M] (hX : IsPseudoGradient f X)
    (hF : IsFlowOf φ X) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
    (hfin : {x | Canon.IsCriticalPoint (𝓡 4) f x}.Finite) (hmem : ∀ x ∈ O, f x ∈ Ioo b d)
    (hclos : ∀ x ∈ closure O, f x ∈ Ioo b d → x ∈ O) (hO : IsOpen O)
    (hreg : ∀ x, f x = b ∨ f x = d → ¬Canon.IsCriticalPoint (𝓡 4) f x) {x : M} (hx : x ∈ O)
    (hxc : ¬Canon.IsCriticalPoint (𝓡 4) f x) (hle : ∀ t, f (φ t x) ≤ d) :
    ∃ z ∈ O, Canon.IsCriticalPoint (𝓡 4) f z ∧ f x < f z ∧
      Tendsto (fun t => φ t x) atTop (𝓝 z) := by
  obtain ⟨z, hz, hlim⟩ := exists_tendsto_atTop_of_strictMono hF.continuous hF.map_add
    hf.continuous hfin (fun _ hp => hX.flow_eq_self hF hp)
    (fun _ hy => hX.strictMono_height hF hf hy) x
  have hsm := hX.strictMono_height hF hf hxc
  have hl : Tendsto (fun t => f (φ t x)) atTop (𝓝 (f z)) := (hf.continuous.tendsto z).comp hlim
  have hlt : f x < f z := by
    have h1 := hsm zero_lt_one
    simp only [hF.map_zero] at h1
    exact h1.trans_le (hsm.monotone.ge_of_tendsto hl 1)
  have hzd : f z ≤ d := le_of_tendsto' hl hle
  have hzv : f z ∈ Ioo b d := ⟨(hmem x hx).1.trans hlt, hzd.lt_of_ne fun e => hreg z (.inr e) hz⟩
  refine ⟨z, hclos z ?_ hzv, hz, hlt, hlim⟩
  refine mem_closure_of_tendsto hlim ((eventually_ge_atTop 0).mono fun t ht => ?_)
  have hS : IsPreconnected ((fun s => φ s x) '' Icc 0 t) := isPreconnected_Icc.image _
    (hF.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hne : ((fun s => φ s x) '' Icc 0 t ∩ O).Nonempty :=
    ⟨x, ⟨0, left_mem_Icc.2 ht, hF.map_zero x⟩, hx⟩
  refine (hS.subset_left_of_subset_union hO (isClosed_closure (s := O)).isOpen_compl
    (disjoint_left.2 fun y hy hy' => hy' (subset_closure hy)) ?_
    hne) (mem_image_of_mem _ (right_mem_Icc.2 ht))
  rintro _ ⟨s, hs, rfl⟩
  by_cases hy : φ s x ∈ closure O
  · refine Or.inl (hclos _ hy ⟨?_, ?_⟩)
    · have := hsm.monotone hs.1
      simp only [hF.map_zero] at this
      exact (hmem x hx).1.trans_le this
    · refine (hle s).lt_of_ne fun e => ?_
      have h1 := hsm (show s < s + 1 by linarith)
      simp only [e] at h1
      exact absurd h1 (not_lt.2 (hle (s + 1)))
  · exact Or.inr hy

/-- An orbit in a slab which never gets below it comes from a critical point of the slab further
down. -/
theorem exists_limit_of_forall_ge [CompactSpace M] (hX : IsPseudoGradient f X)
    (hF : IsFlowOf φ X) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
    (hfin : {x | Canon.IsCriticalPoint (𝓡 4) f x}.Finite) (hmem : ∀ x ∈ O, f x ∈ Ioo b d)
    (hclos : ∀ x ∈ closure O, f x ∈ Ioo b d → x ∈ O) (hO : IsOpen O)
    (hreg : ∀ x, f x = b ∨ f x = d → ¬Canon.IsCriticalPoint (𝓡 4) f x) {x : M} (hx : x ∈ O)
    (hxc : ¬Canon.IsCriticalPoint (𝓡 4) f x) (hge : ∀ t, b ≤ f (φ t x)) :
    ∃ z ∈ O, Canon.IsCriticalPoint (𝓡 4) f z ∧ f z < f x ∧
      Tendsto (fun t => φ t x) atBot (𝓝 z) := by
  have hiff : ∀ y, Canon.IsCriticalPoint (𝓡 4) (fun x => -f x) y ↔
      Canon.IsCriticalPoint (𝓡 4) f y := fun y => isCriticalPoint_neg_iff
  obtain ⟨z, hz, hzc, hlt, hlim⟩ := exists_limit_of_forall_le (b := -d) (d := -b) hX.neg hF.reverse
    hf.neg (by simpa only [hiff] using hfin)
    (fun y hy => ⟨neg_lt_neg (hmem y hy).2, neg_lt_neg (hmem y hy).1⟩)
    (fun y hy hv => hclos y hy ⟨by linarith [hv.2], by linarith [hv.1]⟩) hO
    (fun y hy => (hiff y).not.2 (hreg y (hy.symm.imp neg_inj.1 neg_inj.1))) hx
    ((hiff x).not.2 hxc) fun t => neg_le_neg (hge _)
  exact ⟨z, hz, (hiff z).1 hzc, neg_lt_neg_iff.1 hlt,
    by simpa [comp_def] using hlim.comp tendsto_neg_atBot_atTop⟩

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] in
/-- The chart at index one of a point before the middle. -/
theorem pairMap_of_lt {y : EuclideanSpace ℝ (Fin 4)} (hy : y 0 < -(1 / 5)) :
    pairMap φ χp χq ρ r a c T δ y = longChart χp φ 1 lowerTime (lowerCoords ρ (delay δ y) y) :=
  if_pos hy

namespace IsCrossing

variable (h : IsCrossing f X φ p q χp χq Rp Rq ρ r a c T δ η)

include h

omit [T2Space M] in
/-- The middle of the orbit flows to the section at index two. -/
theorem transit_zero : φ T (χp.symm (lowerSection ρ 0)) = χq.symm (upperSection r a c 0) := by
  have := h.transit 0 (Metric.mem_ball_self h.radius_pos)
  rwa [h.delay_zero, add_zero] at this

/-- The sections without coordinates of one sign lie on the discs of the zeros. -/
theorem tendsto_sections {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ Metric.ball 0 η) :
    (z 0 = 0 → Tendsto (fun t => φ t (χp.symm (lowerSection ρ z))) atBot (𝓝 p)) ∧
      (z 1 = 0 → z 2 = 0 → Tendsto (fun t => φ t (χp.symm (lowerSection ρ z))) atTop (𝓝 q)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h.section_mem _ hz
  have hX := h.pseudo.contMDiff_field
  have hRp := (abs_nonneg ρ).trans_lt h.lower_lt
  have hRq := (abs_nonneg r).trans_lt h.upper_lt
  refine ⟨fun h0 => ?_, fun h1' h2' => ?_⟩
  · have := tendsto_atBot_longChart h.lower h.isFlowOf hX h.lower_cube hRp h2 fun l hl => by
      fin_cases l <;> simp [morseSign, lowerSection, h0] at hl ⊢
      all_goals norm_num at hl
    rwa [longChart_eq_symm h.lower h.isFlowOf hX h.lower_cube h1 h2] at this
  · have := tendsto_atTop_longChart h.upper h.isFlowOf hX h.upper_cube hRq h4 fun l hl => by
      fin_cases l <;> simp [morseSign, upperSection, h1', h2'] at hl ⊢
      all_goals norm_num at hl
    rw [longChart_eq_symm h.upper h.isFlowOf hX h.upper_cube h3 h4, ← h.transit z hz] at this
    exact (h.isFlowOf.tendsto_atTop_iff_flow (T + δ z)).1 this

/-- A point of the disc at index one on the connecting orbit is on the positive part of the
axis. -/
theorem eq_of_lower_mem_orbit {w : EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hw : linFlow 1 lowerTime w ∈ openBox Rp) (h0 : w 0 = 0)
    (he : longChart χp φ 1 lowerTime w = φ t (χp.symm (lowerSection ρ 0))) :
    w 1 = Real.exp t * ρ ∧ w 2 = 0 ∧ w 3 = 0 := by
  obtain ⟨h1, h2, -, -⟩ := h.section_mem 0 (Metric.mem_ball_self h.radius_pos)
  have hX := h.pseudo.contMDiff_field
  rw [← longChart_eq_symm h.lower h.isFlowOf hX h.lower_cube h1 h2] at he
  have e := linFlow_eq_of_longChart_eq h.lower h.isFlowOf hX h.lower_cube (d := 1) (.inl rfl) h2 hw
    (fun l hl => by fin_cases l <;> simp [morseSign, lowerSection] at hl ⊢)
    (fun l hl => by fin_cases l <;> simp [morseSign, h0] at hl ⊢) he
  rw [lowerSection, linFlow_one] at e
  subst e
  simp

/-- A point of the disc at index two on the connecting orbit is on the positive part of the
axis. -/
theorem eq_of_upper_mem_orbit {w : EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hw : linFlow 2 (upperTime T) w ∈ openBox Rq) (h2' : w 2 = 0) (h3' : w 3 = 0)
    (he : longChart χq φ 2 (upperTime T) w = φ t (χp.symm (lowerSection ρ 0))) :
    w 0 = Real.exp (T - t) * r ∧ w 1 = 0 := by
  obtain ⟨-, -, h3, h4⟩ := h.section_mem 0 (Metric.mem_ball_self h.radius_pos)
  have hX := h.pseudo.contMDiff_field
  have he' : longChart χq φ 2 (upperTime T) w =
      φ (t - T) (longChart χq φ 2 (upperTime T) (upperSection r a c 0)) := by
    rw [longChart_eq_symm h.upper h.isFlowOf hX h.upper_cube h3 h4, ← h.transit_zero,
      ← h.isFlowOf.map_add, sub_add_cancel, he]
  have e := linFlow_eq_of_longChart_eq h.upper h.isFlowOf hX h.upper_cube (d := -1) (.inr rfl) h4 hw
    (fun l hl => by fin_cases l <;> simp [morseSign, upperSection] at hl ⊢)
    (fun l hl => by fin_cases l <;> simp [morseSign, h2', h3'] at hl ⊢) he'
  rw [upperSection, linFlow_two] at e
  subst e
  simp [neg_sub]

/-- The section is not critical, and the values at the zeros are apart. -/
theorem connecting : ¬ Canon.IsCriticalPoint (𝓡 4) f (χp.symm (lowerSection ρ 0)) ∧
    (∀ t, f p < f (φ t (χp.symm (lowerSection ρ 0))) ∧
      f (φ t (χp.symm (lowerSection ρ 0))) < f q) := by
  have h0 := Metric.mem_ball_self (x := (0 : EuclideanSpace ℝ (Fin 3))) h.radius_pos
  obtain ⟨h1, -, -, -⟩ := h.section_mem 0 h0
  set x := χp.symm (lowerSection ρ 0)
  have hnc : ¬ Canon.IsCriticalPoint (𝓡 4) f x := fun hc => h.lower_ne <| by
    have e := (h.lower.eq_zero_iff (χp.map_target (h.lower_cube h1))).1 (h.pseudo.eq_zero _ hc)
    have e2 : lowerSection ρ (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
      rw [← χp.right_inv (h.lower_cube h1)]
      exact (congrArg χp e).trans h.lower.map_center
    simpa [lowerSection] using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) e2
  have hsm := h.pseudo.strictMono_height h.isFlowOf h.contMDiff_height hnc
  obtain ⟨hb, ht⟩ := h.tendsto_sections h0
  have hbot := (h.contMDiff_height.continuous.tendsto p).comp (hb (by simp))
  have htop := (h.contMDiff_height.continuous.tendsto q).comp (ht (by simp) (by simp))
  exact ⟨hnc, fun t => ⟨(hsm.monotone.le_of_tendsto hbot (t - 1)).trans_lt (hsm (by linarith)),
    (hsm (show t < t + 1 by linarith)).trans_le (hsm.monotone.ge_of_tendsto htop (t + 1))⟩⟩

/-- The map on the axis: the zeros and the connecting orbit. -/
theorem pairMap_axis :
    pairMap φ χp χq ρ r a c T δ (EuclideanSpace.single 0 (-1)) = p ∧
      pairMap φ χp χq ρ r a c T δ (EuclideanSpace.single 0 0) = q ∧
      ∀ u ∈ Ioo (-1 : ℝ) 0, pairMap φ χp χq ρ r a c T δ (EuclideanSpace.single 0 u) =
        φ (Real.log (riseCoord u)) (χp.symm (lowerSection ρ 0)) := by
  have hX := h.pseudo.contMDiff_field
  refine ⟨?_, ?_, fun u hu => ?_⟩
  · rw [pairMap_of_lt (by simp; norm_num), delay_axis h.delay_zero, lowerCoords_axis]
    have e : (!₂[(0 : ℝ), ρ * riseCoord (-1), 0, 0] : EuclideanSpace ℝ (Fin 4)) = 0 := by
      ext l; fin_cases l <;> simp [riseCoord]
    have e' : linFlow 1 lowerTime (0 : EuclideanSpace ℝ (Fin 4)) = 0 := by ext l; simp
    rw [e, longChart, e', ← h.lower.map_center, χp.left_inv h.lower.mem_source,
      h.lower.flow_center h.isFlowOf hX]
  · rw [show pairMap φ χp χq ρ r a c T δ (EuclideanSpace.single 0 0) = _ from
      if_neg (by simp), upperCoords_axis]
    have e : (!₂[r * Real.exp T * fallCoord 0, 0, 0, 0] : EuclideanSpace ℝ (Fin 4)) = 0 := by
      ext l; fin_cases l <;> simp [fallCoord]
    have e' : linFlow 2 (upperTime T) (0 : EuclideanSpace ℝ (Fin 4)) = 0 := by ext l; simp
    rw [e, longChart, e', ← h.upper.map_center, χq.left_inv h.upper.mem_source,
      h.upper.flow_center h.isFlowOf hX]
  · set y : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 u
    have hy : y 0 = u := by simp [y]
    have hz : acrossFlow y = 0 := acrossFlow_axis
    have hmem := h.axis_mem (u := u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hball : acrossFlow y ∈ Metric.ball 0 η := by
      rw [hz]; exact Metric.mem_ball_self h.radius_pos
    rcases h.pairMap_eventuallyEq hmem with ⟨hl, -, heq⟩ | ⟨hup, -, heq⟩
    · rw [heq.eq_of_nhds, h.lower_eq_flow (by rwa [hy]) hball hl.2.1, hz, hy,
        delay_axis h.delay_zero, add_zero]
    · rw [heq.eq_of_nhds, h.upper_eq_flow (by rwa [hy]) hball hup.2, hz, hy, h.delay_zero, add_zero]

/-- The map is injective on a segment of the axis. -/
theorem injOn_axis (huniq : ∀ x, Tendsto (fun t => φ t x) atBot (𝓝 p) →
      Tendsto (fun t => φ t x) atTop (𝓝 q) → ∃ t, x = φ t (χp.symm (lowerSection ρ 0))) :
    InjOn (fun u : ℝ => pairMap φ χp χq ρ r a c T δ (EuclideanSpace.single 0 u))
      (Icc (-(3 / 2)) (1 / 2)) := by
  have hX := h.pseudo.contMDiff_field
  set zs := χp.symm (lowerSection ρ 0)
  set Θ := pairMap φ χp χq ρ r a c T δ
  set ι : ℝ → EuclideanSpace ℝ (Fin 4) := fun u => EuclideanSpace.single 0 u
  obtain ⟨hp, hq, harc⟩ := h.pairMap_axis
  obtain ⟨hnc, hval⟩ := h.connecting
  have hsm := h.pseudo.strictMono_height h.isFlowOf h.contMDiff_height hnc
  have hι : ∀ u, (ι u) 0 = u := fun u => by simp [ι]
  -- the two ends of the axis in their charts
  have hlow : ∀ u ∈ Icc (-(3 / 2) : ℝ) (1 / 2), u < -(1 / 5) →
      linFlow 1 lowerTime (lowerCoords ρ 0 (ι u)) ∈ openBox Rp ∧
        Θ (ι u) = longChart χp φ 1 lowerTime (lowerCoords ρ 0 (ι u)) := fun u hu h5 => by
    have hd := delay_axis (u := u) h.delay_zero
    rcases h.pairMap_eventuallyEq (h.axis_mem hu) with ⟨hl, -, -⟩ | ⟨-, hgt, -⟩
    · refine ⟨?_, ?_⟩
      · simpa [ι, hd] using hl.2.1
      · rw [show Θ (ι u) = _ from pairMap_of_lt (by rwa [hι]), hd]
    · simp at hgt
      linarith
  have hup : ∀ u ∈ Icc (-(3 / 2) : ℝ) (1 / 2), -(1 / 5) ≤ u →
      Θ (ι u) = longChart χq φ 2 (upperTime T) (upperCoords r T a c (ι u)) := fun u hu h5 =>
    if_neg (by rw [hι]; linarith)
  have hupd : ∀ u, 0 ≤ u → u ≤ 1 / 2 →
      linFlow 2 (upperTime T) (upperCoords r T a c (ι u)) ∈ openBox Rq := fun u h0 h1 => by
    rcases h.pairMap_eventuallyEq (h.axis_mem (u := u) ⟨by linarith, h1⟩) with
      ⟨-, hlt, -⟩ | ⟨hu', -, -⟩
    · simp at hlt
      linarith
    · exact hu'.2
  -- off the segment between the zeros the axis misses the orbit
  have hoff : ∀ u ∈ Icc (-(3 / 2) : ℝ) (1 / 2), u ≤ -1 ∨ 0 ≤ u → ∀ t, Θ (ι u) ≠ φ t zs := by
    rintro u hu (h1 | h1) t he
    · obtain ⟨hd, hev⟩ := hlow u hu (by linarith)
      rw [hev] at he
      have := (h.eq_of_lower_mem_orbit hd (by simp [ι, lowerCoords]) he).1
      simp only [ι, lowerCoords_axis] at this
      have hg := riseCoord_nonpos h1
      have : ρ * (riseCoord u - Real.exp t) = 0 := by
        simp at this
        linarith
      rcases mul_eq_zero.1 this with h2 | h2
      · exact h.lower_ne h2
      · linarith [Real.exp_pos t]
    · rw [hup u hu (by linarith)] at he
      have := (h.eq_of_upper_mem_orbit (hupd u h1 hu.2) (by simp [ι, upperCoords])
        (by simp [ι, upperCoords]) he).1
      simp only [ι, upperCoords_axis] at this
      have : r * (Real.exp T * fallCoord u - Real.exp (T - t)) = 0 := by
        simp at this
        linarith
      rcases mul_eq_zero.1 this with h2 | h2
      · exact h.upper_ne h2
      · nlinarith [Real.exp_pos T, Real.exp_pos (T - t), fallCoord_nonpos h1]
  have hbot : ∀ u ∈ Icc (-(3 / 2) : ℝ) (1 / 2), u ≤ -1 →
      Tendsto (fun t => φ t (Θ (ι u))) atBot (𝓝 p) := fun u hu h1 => by
    obtain ⟨hd, he⟩ := hlow u hu (by linarith)
    rw [he]
    refine tendsto_atBot_longChart h.lower h.isFlowOf hX h.lower_cube
      ((abs_nonneg ρ).trans_lt h.lower_lt) hd fun l hl => ?_
    fin_cases l <;> simp [morseSign, ι, lowerCoords] at hl ⊢
    all_goals norm_num at hl
  have htop : ∀ u ∈ Icc (-(3 / 2) : ℝ) (1 / 2), 0 ≤ u →
      Tendsto (fun t => φ t (Θ (ι u))) atTop (𝓝 q) := fun u hu h1 => by
    rw [hup u hu (by linarith)]
    refine tendsto_atTop_longChart h.upper h.isFlowOf hX h.upper_cube
      ((abs_nonneg r).trans_lt h.upper_lt) (hupd u h1 hu.2) fun l hl => ?_
    fin_cases l <;> simp [morseSign, ι, upperCoords] at hl ⊢
    all_goals norm_num at hl
  intro u hu v hv huv
  change Θ (ι u) = Θ (ι v) at huv
  -- two points of the middle
  have hmid : ∀ u ∈ Icc (-(3 / 2) : ℝ) (1 / 2), ∀ v ∈ Ioo (-1 : ℝ) 0, Θ (ι u) = Θ (ι v) → u = v :=
    fun u hu v hv huv => by
      by_cases hu' : u ∈ Ioo (-1 : ℝ) 0
      · rw [show Θ (ι u) = _ from harc u hu', show Θ (ι v) = _ from harc v hv] at huv
        have e := hsm.injective (congrArg f huv)
        exact eq_of_riseCoord_eq hu'.2.ne hv.2.ne
          (Real.log_injOn_pos (riseCoord_pos hu') (riseCoord_pos hv) e)
      · refine absurd (huv.trans (harc v hv)) (hoff u hu ?_ _)
        simp only [mem_Ioo, not_and_or, not_lt] at hu'
        exact hu'
  rcases le_or_gt u (-1) with h1 | h1 <;> rcases le_or_gt v (-1) with h2 | h2
  · obtain ⟨hdu, heu⟩ := hlow u hu (by linarith)
    obtain ⟨hdv, hev⟩ := hlow v hv (by linarith)
    rw [heu, hev] at huv
    have e := eq_of_longChart_eq h.isFlowOf h.lower_cube hdu hdv huv
    simp only [ι, lowerCoords_axis] at e
    have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 1) e
    simp [h.lower_ne] at e1
    exact eq_of_riseCoord_eq (by linarith) (by linarith) e1
  all_goals first
    | (rcases lt_or_ge v 0 with h4 | h4
       · exact hmid u hu v ⟨by assumption, h4⟩ huv
       · rcases lt_or_ge u 0 with h3 | h3
         · rcases le_or_gt u (-1) with h5 | h5
           · obtain ⟨t, ht⟩ := huniq _ (hbot u hu h5) (huv ▸ htop v hv h4)
             exact absurd ht (hoff u hu (.inl h5) t)
           · exact (hmid v hv u ⟨h5, h3⟩ huv.symm).symm
         · rw [hup u hu (by linarith), hup v hv (by linarith)] at huv
           have e := eq_of_longChart_eq h.isFlowOf h.upper_cube (hupd u h3 hu.2) (hupd v h4 hv.2) huv
           simp only [ι, upperCoords_axis] at e
           have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 0) e
           simp [h.upper_ne, Real.exp_ne_zero] at e1
           exact eq_of_fallCoord_eq (by linarith) (by linarith) e1)
    | (rcases lt_or_ge u 0 with h4 | h4
       · exact (hmid v hv u ⟨by assumption, h4⟩ huv.symm).symm
       · obtain ⟨t, ht⟩ := huniq _ (hbot v hv h2) (huv ▸ htop u hu h4)
         exact absurd ht (hoff v hv (.inl h2) t))

/-- The rate of the delay is smooth and small on the domain. -/
theorem delayRate_spec {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ pairDomain Rp Rq ρ r a c T δ η) :
    ContDiffAt ℝ ∞ (delayRate δ) y ∧ |delayRate δ y| < 1 / 2 := by
  rcases h.pairMap_eventuallyEq hy with ⟨hl, -, -⟩ | ⟨-, hu, -⟩
  · exact ⟨(contDiffAt_delay h.delay_smooth hl.1).2, abs_lt.2 hl.2.2⟩
  · have h0 : Continuous fun z : EuclideanSpace ℝ (Fin 4) => z 0 := by fun_prop
    refine ⟨contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) ?_, ?_⟩
    · filter_upwards [(isOpen_lt continuous_const h0).mem_nhds hu] with z hz
      have hz' : -(1 / 5) < z 0 := hz
      simp only [delayRate, deriv_ramp_of_gt (show -(1 / 3) < z 0 by linarith), zero_mul]
    · simp only [delayRate, deriv_ramp_of_gt (show -(1 / 3) < y 0 by linarith), zero_mul, abs_zero]
      norm_num

/-- A point without falling coordinate below the upper zero comes from the lower zero, and one
beside the upper zero from that. -/
theorem tendsto_atBot_of_falling {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ pairDomain Rp Rq ρ r a c T δ η) (h1 : y 1 = 0)
    (hsm : y 2 ^ 2 + y 3 ^ 2 < 16 * η ^ 2) :
    (y 0 < 0 → Tendsto (fun t => φ t (pairMap φ χp χq ρ r a c T δ y)) atBot (𝓝 p)) ∧
      (y 0 = 0 → Tendsto (fun t => φ t (pairMap φ χp χq ρ r a c T δ y)) atBot (𝓝 q)) := by
  have hX := h.pseudo.contMDiff_field
  rcases h.pairMap_eventuallyEq hy with ⟨hl, hlt, heq⟩ | ⟨hup, hgt, heq⟩
  · refine ⟨fun _ => ?_, fun h0 => by linarith⟩
    rw [heq.eq_of_nhds]
    refine tendsto_atBot_longChart h.lower h.isFlowOf hX h.lower_cube
      ((abs_nonneg ρ).trans_lt h.lower_lt) hl.2.1 fun l hl => ?_
    fin_cases l <;> simp [morseSign, lowerCoords, h1] at hl ⊢
    all_goals norm_num at hl
  refine ⟨fun hneg => ?_, fun h0 => ?_⟩
  · have hu : y 0 ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith, hneg⟩
    have hg : 4 ≤ riseCoord (y 0) := by
      rw [riseCoord, le_div_iff₀ (by linarith)]
      linarith
    have hz : acrossFlow y ∈ Metric.ball 0 η := by
      rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' h.radius_pos,
        Fin.sum_univ_three]
      have hg2 : 16 ≤ riseCoord (y 0) ^ 2 := by nlinarith
      have e : (y 2 ^ 2 + y 3 ^ 2) / riseCoord (y 0) ^ 2 < η ^ 2 := by
        rw [div_lt_iff₀ (by positivity)]
        exact hsm.trans_le (by nlinarith [sq_nonneg η])
      simpa [acrossFlow, h1, div_pow, add_div] using e
    rw [heq.eq_of_nhds, h.upper_eq_flow hu hz hup.2]
    exact (h.isFlowOf.tendsto_atBot_iff_flow _).2
      ((h.tendsto_sections hz).1 (by simp [acrossFlow, h1]))
  · rw [heq.eq_of_nhds]
    refine tendsto_atBot_longChart h.upper h.isFlowOf hX h.upper_cube
      ((abs_nonneg r).trans_lt h.upper_lt) hup.2 fun l hl => ?_
    fin_cases l <;> simp [morseSign, upperCoords, h1, h0, fallCoord] at hl ⊢
    all_goals norm_num at hl

/-- A point without rising coordinates above the lower zero tends to the upper zero, and one
beside the lower zero to that. -/
theorem tendsto_atTop_of_rising {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ pairDomain Rp Rq ρ r a c T δ η) (h2 : y 2 = 0) (h3 : y 3 = 0)
    (hsm : 36 * y 1 ^ 2 < η ^ 2) :
    (-1 < y 0 → Tendsto (fun t => φ t (pairMap φ χp χq ρ r a c T δ y)) atTop (𝓝 q)) ∧
      (y 0 = -1 → Tendsto (fun t => φ t (pairMap φ χp χq ρ r a c T δ y)) atTop (𝓝 p)) := by
  have hX := h.pseudo.contMDiff_field
  rcases h.pairMap_eventuallyEq hy with ⟨hl, hlt, heq⟩ | ⟨hup, hgt, heq⟩
  · refine ⟨fun hgt => ?_, fun h0 => ?_⟩
    · have hu : y 0 ∈ Ioo (-1 : ℝ) 0 := ⟨hgt, by linarith⟩
      have hg : riseCoord (y 0) ≤ 6 := by
        rw [riseCoord, div_le_iff₀ (by linarith)]
        linarith
      have hg0 := riseCoord_pos hu
      have hz : acrossFlow y ∈ Metric.ball 0 η := by
        rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' h.radius_pos,
          Fin.sum_univ_three]
        have e : riseCoord (y 0) ^ 2 * y 1 ^ 2 < η ^ 2 :=
          (mul_le_mul_of_nonneg_right (show riseCoord (y 0) ^ 2 ≤ 36 by nlinarith)
            (sq_nonneg _)).trans_lt hsm
        simpa [acrossFlow, h2, h3, mul_pow] using e
      rw [heq.eq_of_nhds, h.lower_eq_flow hu hz hl.2.1]
      exact (h.isFlowOf.tendsto_atTop_iff_flow _).2
        ((h.tendsto_sections hz).2 (by simp [acrossFlow, h2]) (by simp [acrossFlow, h3]))
    · rw [heq.eq_of_nhds]
      refine tendsto_atTop_longChart h.lower h.isFlowOf hX h.lower_cube
        ((abs_nonneg ρ).trans_lt h.lower_lt) hl.2.1 fun l hl => ?_
      fin_cases l <;> simp [morseSign, lowerCoords, h0, h2, h3, riseCoord] at hl ⊢
      all_goals norm_num at hl
  · refine ⟨fun _ => ?_, fun h0 => by linarith⟩
    rw [heq.eq_of_nhds]
    refine tendsto_atTop_longChart h.upper h.isFlowOf hX h.upper_cube
      ((abs_nonneg r).trans_lt h.upper_lt) hup.2 fun l hl => ?_
    fin_cases l <;> simp [morseSign, upperCoords, h2, h3] at hl ⊢
    all_goals norm_num at hl

/-- **Cancellation.**  When the two zeros are the only critical points of a slab and one orbit
joins them, the function is changed on a compact part of the slab to one without critical points
there. -/
theorem exists_cancel [CompactSpace M] (hf : IsMorseFunction (𝓡 4) f) (hO : IsOpen O)
    (hmem : ∀ x ∈ O, f x ∈ Ioo b d) (hclos : ∀ x ∈ closure O, f x ∈ Ioo b d → x ∈ O)
    (hreg : ∀ x, f x = b ∨ f x = d → ¬Canon.IsCriticalPoint (𝓡 4) f x) (hp : p ∈ O) (hq : q ∈ O)
    (honly : ∀ x ∈ O, Canon.IsCriticalPoint (𝓡 4) f x → x = p ∨ x = q)
    (huniq : ∀ x, Tendsto (fun t => φ t x) atBot (𝓝 p) →
      Tendsto (fun t => φ t x) atTop (𝓝 q) → ∃ t, x = φ t (χp.symm (lowerSection ρ 0))) :
    ∃ (g : M → ℝ) (K : Set M), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g ∧ IsCompact K ∧ K ⊆ O ∧
      (∀ z ∉ K, g =ᶠ[𝓝 z] f) ∧ ∀ z ∈ O, ¬Canon.IsCriticalPoint (𝓡 4) g z := by
  have : Nonempty M := ⟨p⟩
  have hfin := hf.finite_setOf_isCriticalPoint
  set zs := χp.symm (lowerSection ρ 0)
  set Θ := pairMap φ χp χq ρ r a c T δ
  set ι : ℝ → EuclideanSpace ℝ (Fin 4) := fun u => EuclideanSpace.single 0 u
  have hι : Continuous ι := continuous_single_zero
  obtain ⟨hΘp, hΘq, harc⟩ := h.pairMap_axis
  obtain ⟨hzs, hval⟩ := h.connecting
  have hpq : f p < f q := (hval 0).1.trans (hval 0).2
  -- the chart
  set L := {y | IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ Θ y}
  have hL : IsOpen L := isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨Φ, hx, he⟩ := hy
    filter_upwards [Φ.open_source.mem_nhds hx] with z hz
    exact ⟨Φ, hz, he⟩
  obtain ⟨U₀, hU₀, hKU₀, hinj₀⟩ := Set.InjOn.exists_isOpen_superset
    (f := Θ) (s := ι '' Icc (-(3 / 2)) (1 / 2)) (InjOn.image_of_comp (h.injOn_axis huniq))
    (isCompact_Icc.image hι)
    (by
      rintro _ ⟨u, hu, rfl⟩
      exact (h.isLocalDiffeomorphAt_axis hu).contMDiffAt.continuousAt)
    (by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨Φ, hx, he⟩ := h.isLocalDiffeomorphAt_axis hu
      exact ⟨_, Φ.open_source.mem_nhds hx, Φ.toPartialEquiv.injOn.congr he.symm⟩)
  set U := U₀ ∩ pairDomain Rp Rq ρ r a c T δ η ∩ L
  have hU : IsOpen U := (hU₀.inter h.isOpen_pairDomain).inter hL
  have hinj : InjOn Θ U := hinj₀.mono fun y hy => hy.1.1
  have hιU : ∀ u ∈ Icc (-1 : ℝ) 0, ι u ∈ U := fun u hu => by
    have hu' : u ∈ Icc (-(3 / 2) : ℝ) (1 / 2) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨⟨hKU₀ ⟨u, hu', rfl⟩, h.axis_mem hu'⟩, h.isLocalDiffeomorphAt_axis hu'⟩
  obtain ⟨e, he, htarget, hsymm⟩ := exists_chart_symm_eq hU (fun y hy => hy.2) hinj
  have hcont : ContinuousOn Θ U := fun y hy => hy.2.contMDiffAt.continuousAt.continuousWithinAt
  -- the segment lies in the slab
  have hseg : ∀ u ∈ Icc (-1 : ℝ) 0, Θ (ι u) ∈ O := by
    have hS : IsPreconnected ((Θ ∘ ι) '' Icc (-1 : ℝ) 0) := isPreconnected_Icc.image _
      (hcont.comp hι.continuousOn hιU)
    have hne : ((Θ ∘ ι) '' Icc (-1 : ℝ) 0 ∩ O).Nonempty :=
      ⟨p, ⟨-1, left_mem_Icc.2 (by norm_num), hΘp⟩, hp⟩
    refine fun u hu => (hS.subset_left_of_subset_union hO (isClosed_closure (s := O)).isOpen_compl
      (disjoint_left.2 fun y hy hy' => hy' (subset_closure hy)) ?_ hne) (mem_image_of_mem _ hu)
    rintro _ ⟨v, hv, rfl⟩
    by_cases hy : Θ (ι v) ∈ closure O
    · refine Or.inl (hclos _ hy ?_)
      rcases eq_or_ne v (-1) with rfl | hv1
      · rw [show (Θ ∘ ι) (-1) = p from hΘp]
        exact hmem p hp
      rcases eq_or_ne v 0 with rfl | hv0
      · rw [show (Θ ∘ ι) 0 = q from hΘq]
        exact hmem q hq
      show f (Θ (ι v)) ∈ _
      rw [show Θ (ι v) = _ from harc v ⟨lt_of_le_of_ne hv.1 hv1.symm, lt_of_le_of_ne hv.2 hv0⟩]
      exact ⟨(hmem p hp).1.trans (hval _).1, (hval _).2.trans (hmem q hq).2⟩
    · exact Or.inr hy
  obtain ⟨ε, hε, hεV⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).image hι
    |>.exists_cthickening_subset_open (hcont.isOpen_inter_preimage hU hO)
      (image_subset_iff.2 fun u hu => ⟨hιU u hu, hseg u hu⟩)
  obtain ⟨R, hR, hRε, hRη⟩ : ∃ R, 0 < R ∧ 8 * R ≤ ε ^ 2 ∧ 40 * R ≤ η ^ 2 :=
    ⟨min (ε ^ 2) (η ^ 2) / 40,
      div_pos (lt_min (pow_pos hε 2) (pow_pos h.radius_pos 2)) (by norm_num),
      by linarith [min_le_left (ε ^ 2) (η ^ 2), sq_nonneg ε],
      by linarith [min_le_right (ε ^ 2) (η ^ 2)]⟩
  set box := pairBox pairRate (-1 - ε / 2) (ε / 2) R
  have hbox : ∀ y ∈ box, y ∈ U ∧ Θ y ∈ O := fun y hy => by
    have h23 : y 2 ^ 2 + y 3 ^ 2 ≤ R := part_one_pairRate ▸ hy.2.1
    have h1 : y 1 ^ 2 ≤ R := part_neg_pairRate ▸ hy.2.2
    refine hεV (Metric.mem_cthickening_of_dist_le y (ι (max (-1) (min (y 0) 0))) ε _
      ⟨_, ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩, rfl⟩ ?_)
    have h0 : (y 0 - max (-1) (min (y 0) 0)) ^ 2 ≤ (ε / 2) ^ 2 := by
      refine sq_le_sq' ?_ ?_ <;>
        rcases le_total (y 0) 0 with h' | h' <;> rcases le_total (-1) (y 0) with h'' | h'' <;>
        simp [h', h''] <;>
        linarith [hy.1.1, hy.1.2]
    rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff, Fin.sum_univ_four]
    refine ⟨hε.le, ?_⟩
    simp [ι, Real.dist_eq, sq_abs]
    nlinarith
  -- the time is changed
  have hboxc : IsCompact (Θ '' box) := (isCompact_pairBox pairRate_sign).image_of_continuousOn
    (hcont.mono fun y hy => (hbox y hy).1)
  have hsrc : ∀ y ∈ box, Θ y ∈ e.source := fun y hy => by
    rw [← hsymm]
    exact e.map_target (htarget ▸ (hbox y hy).1)
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 4)
    (n := (⊤ : ℕ∞)) e.open_source.isClosed_compl hboxc.isClosed
    (disjoint_left.2 fun x hx => by rintro ⟨y, hy, rfl⟩; exact hx (hsrc y hy))
  obtain ⟨W, hW, htW, hW1⟩ := eventually_nhdsSet_iff_exists.1 hθ1
  have hdom : ∀ x ∈ e.source, e x ∈ pairDomain Rp Rq ρ r a c T δ η := fun x hx =>
    (htarget ▸ e.map_source hx : e x ∈ U).1.2
  set G := fun x => θ x * delayRate δ (e x)
  have hG0 : ∀ x ∉ e.source, G =ᶠ[𝓝 x] fun _ => 0 := fun x hx =>
    (hθ0.filter_mono (nhds_le_nhdsSet hx)).mono fun z hz => by simp [G, hz]
  have hG : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ G := fun x => by
    by_cases hx : x ∈ e.source
    · exact (θ.contMDiff x).mul ((h.delayRate_spec (hdom x hx)).1.contMDiffAt.comp x
        (contMDiffAt_of_mem_maximalAtlas he hx))
    · exact contMDiffAt_const.congr_of_eventuallyEq (hG0 x hx)
  set μ := fun x => 1 + G x
  have hμ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ μ := contMDiff_const.add hG
  have hμ0 : ∀ x, 0 < μ x := fun x => by
    by_cases hx : x ∈ e.source
    · have h1 := abs_lt.1 (h.delayRate_spec (hdom x hx)).2
      show 0 < 1 + θ x * delayRate δ (e x)
      nlinarith [(hθ x).1, (hθ x).2]
    · simp [μ, (hG0 x hx).eq_of_nhds]
  have hY := hμ.smul_section h.pseudo.contMDiff_field
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf (X := fun x => μ x • X x) hY
  have hreach : ∀ x t, ∃ s, ψ s x = φ t x := fun x t => by
    obtain ⟨τ, -, hτ⟩ := HandleCalculus.Cerf.exists_timeChange h.isFlowOf hψ hY hμ.continuous hμ0
      (fun _ => rfl) x
    exact ⟨τ.symm t, by rw [hτ, τ.apply_symm_apply]⟩
  -- the orbits beside the connecting one
  have horb : ∀ y ∈ box, ∀ t, Θ y = φ t zs → ∃ u ∈ Ioo (-1 : ℝ) 0, y = ι u := fun y hy t hyt => by
    have he := Real.exp_pos t
    set u := -(1 + Real.exp t)⁻¹
    have hu : u ∈ Ioo (-1 : ℝ) 0 :=
      ⟨neg_lt_neg (inv_lt_one_of_one_lt₀ (by linarith)), neg_lt_zero.2 (by positivity)⟩
    refine ⟨u, hu, hinj (hbox y hy).1 (hιU u ⟨hu.1.le, hu.2.le⟩) (hyt.trans ?_)⟩
    rw [show Θ (ι u) = _ from harc u hu]
    have e1 : riseCoord u = Real.exp t := by
      simp only [riseCoord, u]
      field_simp
      ring
    rw [e1, Real.log_exp]
  have hnc : ∀ y ∈ box, y ≠ ι (-1) → y ≠ ι 0 → ¬Canon.IsCriticalPoint (𝓡 4) f (Θ y) :=
    fun y hy h1 h0 hc => by
      rcases honly _ (hbox y hy).2 hc with e' | e'
      · exact h1 (hinj (hbox y hy).1 (hιU _ (left_mem_Icc.2 (by norm_num))) (e'.trans hΘp.symm))
      · exact h0 (hinj (hbox y hy).1 (hιU _ (right_mem_Icc.2 (by norm_num))) (e'.trans hΘq.symm))
  have hbd : b < d := (hmem p hp).1.trans (hmem p hp).2
  refine IsPairBox.exists_cancel (n := 3) (X := fun x => μ x • X x) (φ := ψ) (b := b) (c := d)
    (e := e.restr W) (σ := axisSpeed) (ε := pairRate) (u₀ := -1 - ε / 2) (u₁ := ε / 2) (R := R)
    { isFlowOf := hψ
      contMDiff_height := h.contMDiff_height
      contMDiff_field := hY
      lt := hbd
      isOpen := hO
      mem_Ioo := hmem
      mem_of_mem_closure := hclos
      rise_level := fun x hx => by
        rw [map_smul, smul_eq_mul]
        exact mul_pos (hμ0 x) (h.pseudo.pos x (hreg x hx))
      rise := fun x hx h1 h0 => by
        rw [map_smul, smul_eq_mul]
        refine mul_pos (hμ0 x) (h.pseudo.pos x fun hc => ?_)
        rcases honly x hx hc with e' | e'
        · exact h1 (e'.trans ((hsymm _).trans hΘp).symm)
        · exact h0 (e'.trans ((hsymm _).trans hΘq).symm)
      mem_atlas := restr_mem_maximalAtlas _ he hW
      sign := pairRate_sign
      left_lt := by linarith
      right_pos := by linarith
      radius_pos := hR
      box_subset := fun y hy => ⟨htarget ▸ (hbox y hy).1, by
        show e.symm y ∈ interior W
        rw [hW.interior_eq, hsymm]
        exact htW (mem_image_of_mem _ hy)⟩
      box_mem := by
        rintro _ ⟨y, hy, rfl⟩
        exact (hsymm y).symm ▸ (hbox y hy).2
      continuous_speed := by unfold axisSpeed; fun_prop
      speed_zero := by simp [axisSpeed]
      speed_neg := fun u _ hu => by
        simp only [axisSpeed]
        rcases hu with hu | hu <;> nlinarith
      field := fun y hy => ?_
      ascends := fun y hy h₂ hu hex => ?_
      descends := fun y hy h₁ hu hex => ?_ }
  · have hyU : y ∈ U := htarget ▸ hy.1
    have hyW : e.symm y ∈ W := interior_subset hy.2
    show differential (𝓡 4) (𝓡 4) e.symm y _ = μ (e.symm y) • X (e.symm y)
    rw [show μ (e.symm y) = 1 + delayRate δ y by
      simp [μ, G, hW1 _ hyW, e.right_inv hy.1]]
    rw [show (e.symm : EuclideanSpace ℝ (Fin 4) → M) = Θ from funext hsymm]
    exact h.differential_pairMap hyU.1.2 (hyU.2.contMDiffAt.mdifferentiableAt (by simp))
  all_goals rw [show (e.restr W).symm y = Θ y from hsymm y]
  · have h1 : y 1 = 0 := by simpa [part_neg_pairRate] using h₂
    have hex' : y 2 = 0 → y 3 = 0 → y 0 < -1 := fun h2 h3 =>
      hex (by simp [part_one_pairRate, h2, h3])
    have hsm : y 2 ^ 2 + y 3 ^ 2 < 16 * η ^ 2 := by
      linarith [part_one_pairRate ▸ hy.2.1, sq_pos_of_pos h.radius_pos]
    obtain ⟨hbotp, hbotq⟩ := h.tendsto_atBot_of_falling (hbox y hy).1.1.2 h1 hsm
    have hxc := hnc y hy
      (fun e' => by have := hex' (by simp [e', ι]) (by simp [e', ι]); simp [e', ι] at this)
      (fun e' => by have := hex' (by simp [e', ι]) (by simp [e', ι]); simp [e', ι] at this; linarith)
    by_contra hno
    push Not at hno
    obtain ⟨z, hz, hzc, hlt, hlim⟩ := exists_limit_of_forall_le h.pseudo h.isFlowOf hf.1 hfin hmem
      hclos hO hreg (hbox y hy).2 hxc fun t => by
        obtain ⟨s, hs⟩ := hreach (Θ y) t
        exact hs ▸ hno s
    have hmono := h.pseudo.monotone_height h.isFlowOf hf.1 (Θ y)
    have hle : ∀ w, Tendsto (fun t => φ t (Θ y)) atBot (𝓝 w) → f w ≤ f (Θ y) := fun w hw => by
      simpa [h.isFlowOf.map_zero] using
        hmono.le_of_tendsto ((hf.1.continuous.tendsto w).comp hw) 0
    rcases hu.lt_or_eq with hu' | hu'
    · have hpx := hle p (hbotp hu')
      obtain rfl : z = q := (honly z hz hzc).resolve_left fun e' => by subst e'; linarith
      obtain ⟨t, ht⟩ := huniq _ (hbotp hu') hlim
      obtain ⟨u, hu1, rfl⟩ := horb y hy t ht
      have := hex' (by simp [ι]) (by simp [ι])
      simp [ι] at this
      linarith [hu1.1]
    · have hqx := hle q (hbotq hu')
      rcases honly z hz hzc with rfl | rfl <;> linarith
  · have h23 : y 2 ^ 2 + y 3 ^ 2 = 0 := part_one_pairRate ▸ h₁
    have h2 : y 2 = 0 := by nlinarith [sq_nonneg (y 3)]
    have h3 : y 3 = 0 := by nlinarith [sq_nonneg (y 2)]
    have hex' : y 1 = 0 → 0 < y 0 := fun h1 => hex (by simp [part_neg_pairRate, h1])
    have hsm : 36 * y 1 ^ 2 < η ^ 2 := by
      linarith [part_neg_pairRate ▸ hy.2.2, sq_pos_of_pos h.radius_pos]
    obtain ⟨htopq, htopp⟩ := h.tendsto_atTop_of_rising (hbox y hy).1.1.2 h2 h3 hsm
    have hxc := hnc y hy
      (fun e' => by have := hex' (by simp [e', ι]); simp [e', ι] at this; linarith)
      (fun e' => by have := hex' (by simp [e', ι]); simp [e', ι] at this)
    by_contra hno
    push Not at hno
    obtain ⟨z, hz, hzc, hlt, hlim⟩ := exists_limit_of_forall_ge h.pseudo h.isFlowOf hf.1 hfin hmem
      hclos hO hreg (hbox y hy).2 hxc fun t => by
        obtain ⟨s, hs⟩ := hreach (Θ y) t
        exact hs ▸ hno s
    have hmono := h.pseudo.monotone_height h.isFlowOf hf.1 (Θ y)
    have hge : ∀ w, Tendsto (fun t => φ t (Θ y)) atTop (𝓝 w) → f (Θ y) ≤ f w := fun w hw => by
      simpa [h.isFlowOf.map_zero] using
        hmono.ge_of_tendsto ((hf.1.continuous.tendsto w).comp hw) 0
    rcases hu.lt_or_eq with hu' | hu'
    · have hxq := hge q (htopq hu')
      obtain rfl : z = p := (honly z hz hzc).resolve_right fun e' => by subst e'; linarith
      obtain ⟨t, ht⟩ := huniq _ hlim (htopq hu')
      obtain ⟨u, hu1, rfl⟩ := horb y hy t ht
      have := hex' (by simp [ι])
      simp [ι] at this
      linarith [hu1.2]
    · have hxp := hge p (htopp hu'.symm)
      rcases honly z hz hzc with rfl | rfl <;> linarith

end IsCrossing

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
