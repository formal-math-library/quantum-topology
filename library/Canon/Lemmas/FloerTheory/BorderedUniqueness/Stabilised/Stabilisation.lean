/-
Codes of stabilised diagrams of the torus.
-/
import Canon.Lemmas.BorderedFloer.Invariance.Stabilisation.Basic
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Stabilised.Surface

/-!
# Codes of stabilised diagrams

A stabilisation in the region of the basepoint carries the loops of a diagram of the torus to
loops, and carries its curves to curves, the two new circles meeting once, with the region of the
basepoint around them.  So every code of the diagram lies in every code of the stabilised one.

## Main results

* `isLoopPair_of_baseStabilisation`: the loops are carried.
* `exists_isCodeEmbedding_of_baseStabilisation`: the codes lie in one another.
-/

open Set Metric Filter Topology Function HeegaardFloer BorderedFloer
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open BorderedFloer.Gluing (chartPolar)
open scoped Manifold Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Stabilised

variable {H K : AnalyticBorderedDiagram torusCircle} (e : BaseStabilisation H K)
  {γ : Fin 2 → Circle → H.Surface}

/-- The numbers of the old α-circles. -/
def lowerIndex (i : Fin H.alphaCount) : Fin K.alphaCount :=
  e.alphaEquiv (some i)

/-- The numbers of the old β-circles. -/
def upperIndex (j : Fin (H.alphaCount + 1)) : Fin (K.alphaCount + 1) :=
  (e.betaEquiv (some (j.cast (add_comm _ _)))).cast (add_comm _ _)

/-- An α-circle that is not an old one is the new one. -/
theorem eq_none_of_notMem_lowerIndex {i : Fin K.alphaCount} (hi : i ∉ range (lowerIndex e)) :
    i = e.alphaEquiv none := by
  obtain ⟨o, rfl⟩ := e.alphaEquiv.surjective i
  rcases o with _ | o
  · rfl
  · exact absurd ⟨o, rfl⟩ hi

/-- A β-circle that is not an old one is the new one. -/
theorem eq_none_of_notMem_upperIndex {j : Fin (K.alphaCount + 1)}
    (hj : j ∉ range (upperIndex e)) : j.cast (add_comm _ _) = e.betaEquiv none := by
  obtain ⟨o, ho⟩ := e.betaEquiv.surjective (j.cast (add_comm _ _))
  rcases o with _ | o
  · exact ho.symm
  · exact absurd ⟨o.cast (add_comm _ _),
      Fin.cast_injective (add_comm K.alphaCount 1) (show e.betaEquiv (some o) = _ from ho)⟩ hj

/-- The loops of a diagram are off the point of the sum. -/
theorem range_loop_subset_source (hγ : IsLoopPair H γ) (s : Fin 2) :
    range (γ s) ⊆ e.map.source := fun x hx => by
  rw [(hγ s).2.1] at hx
  exact e.mem_source_of_mem (.inl (.inr (mem_iUnion.2 ⟨s, hx⟩)))

/-- **The loops are carried.** -/
theorem isLoopPair_of_baseStabilisation (hγ : IsLoopPair H γ) :
    IsLoopPair K fun s => e.map ∘ γ s := by
  intro s
  obtain ⟨hemb, hran, h1, hback⟩ := hγ s
  have hsub : ∀ u, γ s u ∈ e.map.source := fun u =>
    range_loop_subset_source e hγ s (mem_range_self u)
  have : T2Space K.Surface := RiemannSurface.toT2Space
  refine ⟨((e.map.continuousOn.comp_continuous hemb.continuous hsub).isClosedEmbedding
    fun u v huv => hemb.injective (e.map.injOn (hsub u) (hsub v) huv)).isEmbedding,
    by rw [range_comp, hran, e.arc_image], (congrArg e.map h1).trans e.map_puncture, ?_⟩
  filter_upwards [hback] with t ⟨r, hr, he⟩
  refine ⟨r, hr, ?_⟩
  rw [Function.comp_apply, he, chartPolar, chartPolar, e.angle_eq]
  refine e.map_endChart_symm ?_
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr.1.le]
  exact hr.2

/-- **The curves are carried.** -/
theorem isCurveEmbedding_of_baseStabilisation (hγ : IsLoopPair H γ) :
    IsCurveEmbedding e.map H.alpha (upperCircles H) γ K.alpha (upperCircles K)
      (fun s => e.map ∘ γ s) (lowerIndex e) (upperIndex e) where
  subset_source := by
    rw [curves_eq_of_isLoopPair hγ]
    exact fun x hx => e.mem_source_of_mem hx
  positive := isPositive_trans_chartAt e.smooth e.positive
  alpha_image i := e.alpha_image i
  beta_image j := e.beta_image _
  loop_eq _ _ := rfl
  low_injective _ _ h := Option.some_injective _ (e.alphaEquiv.injective h)
  up_injective _ _ h := Fin.cast_injective _
    (Option.some_injective _ (e.betaEquiv.injective (Fin.cast_injective _ h)))
  further_alpha i hi := by
    rw [eq_none_of_notMem_lowerIndex e hi, e.target_eq, disjoint_compl_right_iff_subset]
    exact subset_union_left
  further_beta j hj := by
    rw [upperCircles, eq_none_of_notMem_upperIndex e hj, e.target_eq,
      disjoint_compl_right_iff_subset]
    exact subset_union_right
  alpha_meet i hi := by
    rw [eq_none_of_notMem_lowerIndex e hi, iUnion_range_upperCircles, e.betaSet_eq]
    refine ⟨e.crossing, ⟨e.crossing_mem.1, .inr e.crossing_mem.2⟩, fun y ⟨hya, hyb⟩ => ?_⟩
    rcases hyb with ⟨x, hx, rfl⟩ | hyb
    · exact absurd (.inl hya) (e.map_notMem_newCurves (e.mem_source_of_mem (.inr hx)))
    · exact e.crossing_eq.subset ⟨hya, hyb⟩
  beta_meet j hj := by
    rw [upperCircles, eq_none_of_notMem_upperIndex e hj,
      (isLoopPair_of_baseStabilisation e hγ).union_eq, e.alphaSet_eq]
    refine ⟨e.crossing, ⟨e.crossing_mem.2, .inr e.crossing_mem.1⟩, fun y ⟨hyb, hya⟩ => ?_⟩
    rcases hya with ⟨x, hx, rfl⟩ | hya
    · exact absurd (.inr hyb) (e.map_notMem_newCurves (e.mem_source_of_mem (.inl hx)))
    · exact e.crossing_eq.subset ⟨hya, hyb⟩

variable {m m' : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin H.alphaCount ⊕ Fin 2} {up : Fin m → Fin (H.alphaCount + 1)}
  {P : Finset (Fin m × ZMod 4)} {p₀' : Fin m'}
  {edge' : Fin m' × ZMod 4 → Fin m' × ZMod 4}
  {low' : Fin m' → Fin K.alphaCount ⊕ Fin 2} {up' : Fin m' → Fin (K.alphaCount + 1)}
  {P' : Finset (Fin m' × ZMod 4)}

/-- **Every code of the diagram lies in every code of the stabilised one.** -/
theorem exists_isCodeEmbedding_of_baseStabilisation (hγ : IsLoopPair H γ)
    (hX : IsBorderedCode univ H.alpha (upperCircles H) γ p₀ edge low up P)
    (hX' : IsBorderedCode univ K.alpha (upperCircles K) (fun s => e.map ∘ γ s) p₀' edge' low' up'
      P') :
    ∃ ι r, IsCodeEmbedding p₀ edge low up P p₀' edge' low' up' P' ι r (lowerIndex e)
      (upperIndex e) := by
  obtain ⟨pt, c, w, h⟩ := hX
  obtain ⟨pt', c', w', h'⟩ := hX'
  have hγ' := isLoopPair_of_baseStabilisation e hγ
  refine exists_isCodeEmbedding (isCurveEmbedding_of_baseStabilisation e hγ) h h'
    (isCurveSystem_of_isLoopPair hγ') (isCurveSystem_of_isLoopPair hγ) (loop_one hγ 1)
    (fun y hy _ => ?_) fun y hy hyt => ?_
  · rw [curves_eq_of_isLoopPair hγ, curves_eq_of_isLoopPair hγ', ← baseRegion_eq_region hγ h,
      ← baseRegion_eq_region hγ' h']
    exact e.map_mem_baseRegion_iff hy
  · rw [curves_eq_of_isLoopPair hγ', ← baseRegion_eq_region hγ' h']
    have hnew : y ∈ e.newCurves := by_contra fun hn => hyt (e.mem_target hn)
    filter_upwards [e.isClosed_image_compl.isOpen_compl.mem_nhds fun hm =>
      disjoint_left.1 e.disjoint_image_newCurves hm hnew] with x hx hoff
    by_contra hb
    rcases e.notMem_baseRegion_iff.1 hb with hb | hb
    · exact hx hb
    · exact hoff (e.curves_eq.symm.subset (.inr hb))

end FloerTheory.BorderedUniqueness.Stabilised

end
