/-
The circles of two flows with the same graphs are isotopic.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.MiddleForced
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Circle
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.CircleIsotopy
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Pieces

/-!
# The circles of two flows

Let two flows have the same graphs and agree near a saddle of index one.  An orbit of the first flow
out of the saddle crosses orbits of the second, and far in the past it is an orbit of the second.
So the feet of the orbits out of the saddle, for the two flows, are homotopic circles, and the
homotopy misses the points whose orbits are the same.

## Main results

* `FurtherProofs.TautFoliation.IsFlowCollar.exists_homotopy`: the homotopy.
* `FurtherProofs.TautFoliation.IsFlowCollar.isSmoothCircleIsotopy`: the isotopy.
-/

noncomputable section

open Set Filter Function Topology
open Canon (LinearZeroFlow ClosedOrientedManifold)
open scoped Manifold ContDiff unitInterval

namespace FurtherProofs.TautFoliation

variable {M : ClosedOrientedManifold 3} {H H' : LinearZeroFlow M}

namespace IsFlowCollar

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {C C' : X × ℝ → M.carrier}

/-- An orbit on whose past two fields agree is there an orbit of both. -/
theorem flow_eq_of_past (hC : IsFlowCollar E H C) {x : X} {T : ℝ}
    (h : ∀ t ≤ T, H.field (C (x, t)) = H'.field (C (x, t))) {t : ℝ} (ht : t ≤ 0) :
    H'.flow t (C (x, T)) = C (x, t + T) := by
  rw [← hC.flow_collar]
  refine (Canon.Sutured.flow_eq_of_field_eq H'.contMDiff_field H.isFlow H'.isFlow
    fun u hu => ?_).symm
  rw [uIcc_of_ge ht] at hu
  rw [hC.flow_collar]
  exact h _ (by linarith [hu.2])

/-- **The homotopy of the circles of a saddle.** -/
theorem exists_homotopy [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
    (hC : IsFlowCollar E H C) (hC' : IsFlowCollar E H' C')
    (hH : H.HasBranchesToExtrema) (hr : range C = range C') (h0 : ∀ x, C (x, 0) = C' (x, 0))
    {q : M.carrier} (hq : q ∈ H.zeros 1) (hf : ∀ᶠ x in 𝓝 q, H.field x = H'.field x)
    {a : Circle → X} (ha : Continuous a) (hinj : Injective a) (har : range a = comingFrom C q) :
    ∃ F : I × Circle → X, Continuous F ∧ (∀ u, F (0, u) = a u) ∧ (Injective fun u => F (1, u)) ∧
      (range fun u => F (1, u)) = comingFrom C' q ∧
      ∀ p x, (∀ t, ∃ s, C' (x, t) = C (x, s)) → F p = x → x ∈ range a := by
  obtain ⟨b, -, hbr, hb⟩ := hC.exists_circle hH hq
  obtain ⟨T, hT⟩ := eventually_atBot.1 (hb _ hf)
  have hpast (u : Circle) {t : ℝ} (ht : t ≤ 0) : H'.flow t (C (a u, T)) = C (a u, t + T) := by
    obtain ⟨v, hv⟩ := (har.trans hbr.symm).subset (mem_range_self u)
    exact hC.flow_eq_of_past (fun t ht => hv ▸ hT t ht v) ht
  have : Nonempty X := ⟨a 1⟩
  have hmem (z : X × ℝ) : C z ∈ range C' := hr ▸ mem_range_self z
  refine ⟨fun p => (coords C' (C (a p.2, p.1 * T))).1, ?_, fun u => ?_, fun u v h => ?_, ?_,
    fun p x hx hp => ?_⟩
  · refine continuous_iff_continuousAt.2 fun p => continuousAt_fst.comp (ContinuousAt.comp
      (g := coords C') (f := fun p : I × Circle => C (a p.2, p.1 * T))
      (hC'.contMDiffAt_coords (hmem _)).continuousAt (hC.continuous.comp ?_).continuousAt)
    fun_prop
  · simp [h0, hC'.coords_collar]
  · obtain ⟨⟨z, s⟩, hz⟩ := hmem (a u, T)
    obtain ⟨⟨z', s'⟩, hz'⟩ := hmem (a v, T)
    simp only [Icc.coe_one, one_mul, ← hz, ← hz', hC'.coords_collar] at h
    subst h
    wlog hle : s ≤ s' generalizing u v s s'
    · exact (this v u s' hz' s hz (le_of_not_ge hle)).symm
    have h1 := hpast v (sub_nonpos.2 hle)
    rw [← hz', hC'.flow_collar, sub_add_cancel, hz] at h1
    exact hinj (congrArg Prod.fst (hC.injective h1))
  · simp only [Icc.coe_one, one_mul]
    refine subset_antisymm ?_ fun z hz => ?_
    · rintro _ ⟨u, rfl⟩
      obtain ⟨⟨z, s⟩, hz⟩ := hmem (a u, T)
      simp only [← hz, hC'.coords_collar]
      refine (hC'.tendsto_atBot_iff (s := s)).1 ?_
      have hu : a u ∈ comingFrom C q := har ▸ mem_range_self u
      refine ((hC.tendsto_atBot_iff (s := T)).2 hu).congr' ?_
      filter_upwards [eventually_le_atBot 0] with t ht
      rw [hz, hpast u ht, hC.flow_collar]
    · obtain ⟨T', hT'⟩ := eventually_atBot.1 (hz.eventually hf)
      have hz' {t : ℝ} (ht : t ≤ 0) : H.flow t (C' (z, T')) = C' (z, t + T') :=
        hC'.flow_eq_of_past (fun t ht => (hT' t ht).symm) ht
      obtain ⟨⟨x, s⟩, hx⟩ : C' (z, T') ∈ range C := hr ▸ mem_range_self _
      have hxq : x ∈ comingFrom C q := by
        refine (hC.tendsto_atBot_iff (s := s)).1 ?_
        refine ((hC'.tendsto_atBot_iff (s := T')).2 hz).congr' ?_
        filter_upwards [eventually_le_atBot 0] with t ht
        rw [hx, hz' ht, hC'.flow_collar]
      obtain ⟨u, rfl⟩ := har.symm.subset hxq
      refine ⟨u, ?_⟩
      obtain ⟨⟨w, r⟩, hw⟩ := hmem (a u, T)
      simp only [← hw, hC'.coords_collar]
      set t := min 0 (T - s)
      have h1 := hz' (t := t) (min_le_left _ _)
      have h2 := hpast u (t := t + s - T) (by linarith [min_le_right 0 (T - s)])
      rw [← hx, hC.flow_collar] at h1
      rw [← hw, hC'.flow_collar, sub_add_cancel, h1] at h2
      exact congrArg Prod.fst (hC'.injective h2)
  · obtain ⟨⟨w, r⟩, hw⟩ := hmem (a p.2, p.1 * T)
    simp only [← hw, hC'.coords_collar] at hp
    subst hp
    obtain ⟨s, hs⟩ := hx r
    exact ⟨p.2, congrArg Prod.fst (hC.injective (hw.symm.trans hs))⟩

/-- **The upper circles of two flows are isotopic** off the points whose orbits are the same. -/
theorem isSmoothCircleIsotopy {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {C C' : S × ℝ → M.carrier} (hC : IsFlowCollar ℂ H C)
    (hC' : IsFlowCollar ℂ H' C') (hH : H.HasBranchesToExtrema) (hl : H.lowGraph = H'.lowGraph)
    (hh : H.highGraph = H'.highGraph) (h0 : ∀ x, C (x, 0) = C' (x, 0)) {n : ℕ}
    {q : Fin n → M.carrier} (hqi : Injective q)
    (hq : ∀ i, q i ∈ H.zeros 2) (hf : ∀ i, ∀ᶠ x in 𝓝 (q i), H.field x = H'.field x)
    {b b' : Fin n → Circle → S} (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (hbr : ∀ i, range (b i) = goingTo C (q i))
    (hb' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b' i))
    (hbr' : ∀ i, range (b' i) = goingTo C' (q i)) {A : Set S} (hA : IsClosed A)
    (hAb : ∀ i, Disjoint (range (b i)) A) (hAo : ∀ x ∈ A, ∀ t, ∃ s, C' (x, t) = C (x, s))
    (hcomp : ∀ p ∉ ⋃ i, range (b i), ∃ a ∈ A, a ∈ connectedComponentIn (⋃ i, range (b i))ᶜ p) :
    FloerAnalysis.IsSmoothCircleIsotopy A b b' := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hd {C : S × ℝ → M.carrier} {i j : Fin n} (hij : i ≠ j) :
      Disjoint (goingTo C (q i)) (goingTo C (q j)) :=
    disjoint_left.2 fun x hx hx' => hij (hqi (tendsto_nhds_unique hx hx'))
  refine isSmoothCircleIsotopy_off hA hb (fun i j hij => ?_) hb' (fun i j hij => ?_) hcomp
    fun i => ?_
  · simpa only [hbr] using hd hij
  · simpa only [hbr'] using hd hij
  · have hq' : q i ∈ H.reverse.zeros 1 := (H.reverse_zeros (show 1 ≤ 3 by omega)).symm ▸ hq i
    obtain ⟨F, hF, hF0, hi, hFr, hFA⟩ := hC.reverse.exists_homotopy hC'.reverse hH.reverse
      (by rw [hC.reverse.range_eq, hC'.reverse.range_eq, H.lowGraph_reverse, H.highGraph_reverse,
        H'.lowGraph_reverse, H'.highGraph_reverse, hl, hh])
      (fun x => by simpa [timeReversed] using h0 x) hq'
      ((hf i).mono fun x => congrArg Neg.neg) (hb i).isEmbedding.continuous
      (hb i).isEmbedding.injective ((hbr i).trans (comingFrom_timeReversed (q i)).symm)
    refine ⟨F, hF, fun p hp => ?_, by simpa only [hF0] using (hb i).isEmbedding.injective, hi,
      by simp only [hF0], (hFr.trans (comingFrom_timeReversed (q i))).trans (hbr' i).symm⟩
    refine disjoint_left.1 (hAb i) (hFA p _ (fun t => ?_) rfl) hp
    obtain ⟨s, hs⟩ := hAo _ hp (-t)
    exact ⟨-s, hs.trans (congrArg (fun u => C (F p, u)) (neg_neg s).symm)⟩

end IsFlowCollar

end FurtherProofs.TautFoliation
