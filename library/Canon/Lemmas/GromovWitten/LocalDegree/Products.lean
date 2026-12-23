/-
Products of maps with zeros of degree one, and coordinates of the values.
-/
import Canon.Lemmas.GromovWitten.LocalDegree.Kernel

/-!
# Products of zeros of degree one

Zeros of degree one of finitely many maps give one of their product, and local coordinates of the
values do not matter.

## Main results

* `GromovWitten.HasDegreeOneAt.pi`, `GromovWitten.HasDegreeOneAt.prodMap`: products.
* `GromovWitten.HasDegreeOneAt.hasFDerivAt_comp`: coordinates of the values.
-/

open Set Filter Topology Metric

noncomputable section

namespace GromovWitten

/-- **Products of finitely many maps.** -/
theorem HasDegreeOneAt.pi {ι : Type*} [Fintype ι] {V W : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℂ (V i)] [∀ i, NormedAddCommGroup (W i)]
    [∀ i, NormedSpace ℂ (W i)] {F : ∀ i, V i → W i} {x : ∀ i, V i}
    (h : ∀ i, HasDegreeOneAt (F i) (x i)) : HasDegreeOneAt (fun y i => F i (y i)) x := by
  choose r hr H L hc he hz using h
  obtain ⟨ε, hε, hεr⟩ : ∃ ε > 0, ∀ i, ε ≤ r i := by
    have h := eventually_all.2 fun i => Ioc_mem_nhdsGT (hr i)
    obtain ⟨ε, hε⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨ε, hε.2, fun i => (hε.1 i).2⟩
  have hmem : ∀ y ∈ closedBall x ε, ∀ i, y i ∈ closedBall (x i) (r i) := fun y hy i =>
    ((dist_le_pi_dist y x i).trans hy).trans (hεr i)
  refine ⟨ε, hε, fun q i => H i (q.1, q.2 i), .piCongrRight L, ?_, fun y hy =>
    ⟨funext fun i => (he i _ (hmem y hy i)).1, funext fun i => (he i _ (hmem y hy i)).2⟩,
    fun t ht y hy h0 => funext fun i => hz i t ht _ (hmem y hy i) (congrFun h0 i)⟩
  exact continuousOn_pi.2 fun i => (hc i).comp (by fun_prop) fun q hq => ⟨hq.1, hmem _ hq.2 i⟩

variable {V V' W W' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V']
  [NormedSpace ℂ V'] [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup W']
  [NormedSpace ℂ W'] {F : V → W} {x : V}

/-- **Products of two maps.** -/
theorem HasDegreeOneAt.prodMap {F' : V' → W'} {x' : V'} (h : HasDegreeOneAt F x)
    (h' : HasDegreeOneAt F' x') : HasDegreeOneAt (Prod.map F F') (x, x') := by
  obtain ⟨r, hr, H, L, hc, he, hz⟩ := h
  obtain ⟨r', hr', H', L', hc', he', hz'⟩ := h'
  have hmem : ∀ y ∈ closedBall (x, x') (min r r'), y.1 ∈ closedBall x r ∧ y.2 ∈ closedBall x' r' :=
    fun y hy => by
      rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hy
      exact ⟨hy.1.trans (min_le_left _ _), hy.2.trans (min_le_right _ _)⟩
  refine ⟨min r r', lt_min hr hr', fun q => (H (q.1, q.2.1), H' (q.1, q.2.2)), L.prodCongr L', ?_,
    fun y hy => ⟨Prod.ext (he _ (hmem y hy).1).1 (he' _ (hmem y hy).2).1,
      Prod.ext (he _ (hmem y hy).1).2 (he' _ (hmem y hy).2).2⟩,
    fun t ht y hy h0 => Prod.ext (hz t ht _ (hmem y hy).1 (congrArg Prod.fst h0))
      (hz' t ht _ (hmem y hy).2 (congrArg Prod.snd h0))⟩
  exact (hc.comp (by fun_prop) fun q hq => ⟨hq.1, (hmem _ hq.2).1⟩).prodMk
    (hc'.comp (by fun_prop) fun q hq => ⟨hq.1, (hmem _ hq.2).2⟩)

/-- **Coordinates of the values** do not matter. -/
theorem HasDegreeOneAt.hasFDerivAt_comp {G : W → W'} {b : W} {M : W ≃L[ℂ] W'}
    (h : HasDegreeOneAt (fun y => F y - b) x) (hF : ∀ᶠ y in 𝓝 x, ContinuousAt F y) (hb : F x = b)
    (hG : HasFDerivAt G (M : W →L[ℂ] W') b) (hGc : ∀ᶠ w in 𝓝 b, ContinuousAt G w) :
    HasDegreeOneAt (fun y => G (F y) - G b) x := by
  have h' : HasDegreeOneAt (fun y => M (F y - b)) x := HasDegreeOneAt.of_comp M.symm (by simpa)
  have hFt : Tendsto F (𝓝 x) (𝓝 b) := hb ▸ hF.self_of_nhds
  refine h'.of_segment ?_ ?_ ?_
  · filter_upwards [hF, hFt.eventually hGc] with y h₁ h₂
    exact (ContinuousAt.comp h₂ h₁).sub continuousAt_const
  · filter_upwards [hF] with y h₁
    exact M.continuous.continuousAt.comp (h₁.sub continuousAt_const)
  · have hseg := eventually_segment_ne_zero (F := fun w => G w - G b) (hG.sub_const _) (sub_self _)
    filter_upwards [hFt.eventually hseg, h.eventually_eq] with y h₁ h₂ t ht h0
    exact h₂ (sub_eq_zero.2 (h₁ t ht h0))

end GromovWitten
