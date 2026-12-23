import Canon.Lemmas.HigherFusion.Ribbon.Examples.Flux

/-!
# Fluxes refined by intervals of heights

The strands of a tube at a height in an interval of the source land at heights in intervals of
the target.  The flux refined by these intervals counts those from a given one into a given one.
Refined fluxes compose as matrices, and the tube of an operator sends an interval only to its
image.

## Main definitions and results

* `HigherFusion.TubeMap.slabFlux`: the refined flux.
* `HigherFusion.TubeMap.sum_slabFlux`: the refined fluxes add up to the flux.
* `HigherFusion.TubeMap.slabFlux_comp`: refined fluxes compose as matrices.
* `HigherFusion.CellOperator.slabFlux_tube`: the refined fluxes of operators.
-/

open Set Filter Topology CategoryTheory HigherBord

noncomputable section

namespace HigherFusion

namespace Cell

variable {J : Cell}

/-- The heights nearer to the `k`th interval than to the others, with their parameters. -/
def nearSlab (k : Fin (J.len 2 + 1)) : Set (ℝ × ExtSimplex J.dim) :=
  {y | (∀ k' < k, ((J.I 2).b k' y.2 + (J.I 2).a k y.2) / 2 < y.1) ∧
    ∀ k', k < k' → y.1 < ((J.I 2).b k y.2 + (J.I 2).a k' y.2) / 2}

/-- The heights near an interval form an open set. -/
theorem isOpen_nearSlab (k : Fin (J.len 2 + 1)) : IsOpen (J.nearSlab k) := by
  have hb : ∀ j, Continuous fun y : ℝ × ExtSimplex J.dim => (J.I 2).b j y.2 := fun j =>
    (continuous_of_isSmooth ((J.I 2).smooth_b j)).comp continuous_snd
  have ha : ∀ j, Continuous fun y : ℝ × ExtSimplex J.dim => (J.I 2).a j y.2 := fun j =>
    (continuous_of_isSmooth ((J.I 2).smooth_a j)).comp continuous_snd
  simp only [nearSlab, ofPred_and, ofPred_forall]
  exact (isOpen_iInter_of_finite fun k' => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (((hb k').add (ha k)).div_const _) continuous_fst).inter
    (isOpen_iInter_of_finite fun k' => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_fst (((hb k).add (ha k')).div_const _))

/-- The sets near different intervals are disjoint. -/
theorem eq_of_mem_nearSlab {k k' : Fin (J.len 2 + 1)} {y : ℝ × ExtSimplex J.dim}
    (h : y ∈ J.nearSlab k) (h' : y ∈ J.nearSlab k') : k = k' := by
  rcases lt_trichotomy k k' with hlt | heq | hlt
  · exact absurd (h.2 k' hlt) (h'.1 k hlt).not_gt
  · exact heq
  · exact absurd (h'.2 k hlt) (h.1 k' hlt).not_gt

/-- An interval is near itself only. -/
theorem mem_nearSlab_iff {k k' : Fin (J.len 2 + 1)} {z : ℝ} {s : ExtSimplex J.dim}
    (h : (J.I 2).a k' s ≤ z ∧ z ≤ (J.I 2).b k' s) : (z, s) ∈ J.nearSlab k ↔ k = k' := by
  have hk : (z, s) ∈ J.nearSlab k' := by
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;>
      linarith [h.1, h.2, J.separated 2 hi s]
  exact ⟨fun hz => eq_of_mem_nearSlab hz hk, fun e => e ▸ hk⟩

end Cell

namespace TubeMap

variable {J K N : Cell} (f : TubeMap J K)

/-- The weight one on the strands in a rectangle that land near an interval. -/
def slabWeight (P Q : J.GridPoint) (k : Fin (K.len 2 + 1)) (x : SpacePoint J.dim) : ℤ :=
  J.rectWeight P Q x * (K.nearSlab k).indicator 1 (f.ψ x 2, ExtSimplex.map f.param x.2)

/-- At the heights in the intervals the weight is locally constant. -/
theorem slabWeight_eventuallyEq (P Q : J.GridPoint) (k : Fin (K.len 2 + 1)) {x : SpacePoint J.dim}
    (hx : x ∈ f.U) (hs : J.InSlab 2 x) :
    f.slabWeight P Q k =ᶠ[𝓝 x] fun _ => f.slabWeight P Q k x := by
  obtain ⟨k', hk'⟩ := (f.cut x hx hs).1
  have hc : ContinuousAt (fun y => (f.ψ y 2, ExtSimplex.map f.param y.2)) x :=
    (((continuous_apply 2).comp continuous_fst).prodMk continuous_snd).continuousAt.comp
      (f.continuousOn_toTarget.continuousAt (f.isOpen.mem_nhds hx))
  refine ((Cell.rectWeight_eventuallyEq P Q (f.subset hx)).and (hc.preimage_mem_nhds
    ((K.isOpen_nearSlab k').mem_nhds ((Cell.mem_nearSlab_iff hk').2 rfl)))).mono
    fun y hy => ?_
  obtain ⟨h1, h2⟩ := hy
  simp only [slabWeight, h1]
  congr 1
  by_cases hk : k = k'
  · subst hk
    rw [indicator_of_mem h2, indicator_of_mem ((Cell.mem_nearSlab_iff hk').2 rfl)]
    rfl
  · rw [indicator_of_notMem fun h => hk (Cell.eq_of_mem_nearSlab h h2),
      indicator_of_notMem fun h => hk ((Cell.mem_nearSlab_iff hk').1 h)]

/-- The signed count of the strands over the centre of a gap in a rectangle, from the `j`th
interval of heights into the `k`th. -/
def slabFlux (j : Fin (J.len 2 + 1)) (k : Fin (K.len 2 + 1)) (q : K.GapIndex)
    (P Q : J.GridPoint) : ℤ :=
  f.sliceCount (f.slabWeight P Q k)
    (K.gapCentre q (ExtSimplex.map f.param (origin J.dim)),
      J.slabHeight j (origin J.dim), (origin J.dim).1)

/-- The strands over the centre of a gap at the middle of an interval are finitely many. -/
theorem finite_centre_fibre (j : Fin (J.len 2 + 1)) (q : K.GapIndex) :
    (fibreIn f.sliceMap f.sliceSet (K.gapCentre q (ExtSimplex.map f.param (origin J.dim)),
      J.slabHeight j (origin J.dim), (origin J.dim).1)).Finite :=
  f.finite_fibre (Cell.inGap_gapCentre q _).gapFree (Cell.innerHeight_slabHeight j _)
    (Cell.inSlab_slabHeight j _)

/-- The refined flux is additive in the rectangle. -/
theorem slabFlux_split (j : Fin (J.len 2 + 1)) (k : Fin (K.len 2 + 1)) (q : K.GapIndex)
    (P Q : J.GridPoint) (i : Fin 2) (y : Fin (J.len i.castSucc + 1)) (hP : P i ≤ y)
    (hQ : y ≤ Q i) :
    f.slabFlux j k q P Q = f.slabFlux j k q P (Function.update Q i y) +
      f.slabFlux j k q (Function.update P i y) Q := by
  simp only [slabFlux, sliceCount, fibreSum]
  rw [← finsum_mem_add_distrib (f.finite_centre_fibre j q)]
  refine finsum_mem_congr rfl fun v hv => ?_
  simp only [slabWeight, Cell.rectWeight_split P Q i y hP hQ (f.subset hv.1)]
  ring

/-- The refined flux through a degenerate rectangle is zero. -/
theorem slabFlux_eq_zero (j : Fin (J.len 2 + 1)) (k : Fin (K.len 2 + 1)) (q : K.GapIndex)
    (P Q : J.GridPoint) (i : Fin 2) (h : Q i ≤ P i) : f.slabFlux j k q P Q = 0 :=
  finsum_mem_eq_zero_of_forall_eq_zero fun v _ => by
    rw [slabWeight, Cell.rectWeight_eq_zero P Q i h, zero_mul, mul_zero]

/-- The refined fluxes into all the intervals of heights add up to the flux. -/
theorem sum_slabFlux (j : Fin (J.len 2 + 1)) (q : K.GapIndex) (P Q : J.GridPoint) :
    ∑ k, f.slabFlux j k q P Q = f.flux q P Q := by
  rw [← f.sliceCount_rectWeight_eq_flux q P Q (Cell.inGap_gapCentre q _)
    (Cell.innerHeight_slabHeight j (origin J.dim)) (Cell.inSlab_slabHeight j (origin J.dim))]
  simp only [slabFlux, sliceCount, fibreSum,
    finsum_mem_eq_finite_toFinset_sum _ (f.finite_centre_fibre j q)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  replace hv := (Set.Finite.mem_toFinset _).1 hv
  have hs : J.InSlab 2 (slicePoint v) := ⟨j, by
    rw [show v = (v.1, J.slabHeight j (origin J.dim), (origin J.dim).1) from
      Prod.ext rfl (congrArg Prod.snd hv.2 :)]
    simp only [slicePoint_val, show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
    exact Cell.inSlab_slabHeight j _⟩
  obtain ⟨k, hk⟩ := (f.cut (slicePoint v) hv.1 hs).1
  rw [← Finset.mul_sum]
  congr 1
  simp only [slabWeight]
  rw [← Finset.mul_sum, Finset.sum_eq_single k (fun k' _ hne =>
      indicator_of_notMem (fun h => hne ((Cell.mem_nearSlab_iff hk).1 h)) _) (by simp),
    indicator_of_mem ((Cell.mem_nearSlab_iff hk).2 rfl), Pi.one_apply, mul_one]

/-- The refined fluxes of a composite are the sums over the gaps and intervals in between of the
products. -/
theorem slabFlux_comp (g : TubeMap K N) (j : Fin (J.len 2 + 1)) (l : Fin (N.len 2 + 1))
    (r : N.GapIndex) (P Q : J.GridPoint) :
    (f.comp g).slabFlux j l r P Q = ∑ q : K.GapIndex, ∑ k : Fin (K.len 2 + 1),
      f.slabFlux j k q P Q * g.slabFlux k l r q.lo q.hi := by
  have hmid : ∀ v ∈ fibreIn (f.comp g).sliceMap (f.comp g).sliceSet
      (N.gapCentre r (ExtSimplex.map (f.comp g).param (origin J.dim)),
        J.slabHeight j (origin J.dim), (origin J.dim).1),
      (f.comp g).slabWeight P Q l (slicePoint v) = J.rectWeight P Q (slicePoint v) *
        (N.nearSlab l).indicator 1 (g.ψ (f.toTarget (slicePoint v)) 2,
          ExtSimplex.map g.param (f.toTarget (slicePoint v)).2) := fun v hv => by
    rw [slabWeight, show (f.comp g).ψ = compMap f g from rfl, compMap_of_mem f g hv.1,
      show (f.comp g).param = g.param.comp f.param from rfl, OrderHom.comp_coe,
      ExtSimplex.map_comp]
    rfl
  refine (finsum_mem_congr rfl fun v hv => by rw [hmid v hv]).trans
    ((f.sliceCount_comp g r j (V := fun y => (N.nearSlab l).indicator 1
        (g.ψ y 2, ExtSimplex.map g.param y.2))
      (fun x hx _ => Cell.rectWeight_eventuallyEq P Q (f.subset hx))
      (fun q z => ∑ k, (K.nearSlab k).indicator 1
        (z, ExtSimplex.map f.param (origin J.dim)) * g.slabFlux k l r q.lo q.hi)
      fun q z hz k hk => ?_).trans (Finset.sum_congr rfl fun q _ => ?_))
  · rw [Finset.sum_eq_single k (fun k' _ hne => by
      rw [indicator_of_notMem fun h => hne ((Cell.mem_nearSlab_iff hk).1 h), zero_mul])
      (by simp), indicator_of_mem ((Cell.mem_nearSlab_iff hk).2 rfl), Pi.one_apply, one_mul]
    exact g.sliceCount_eq_centre r (fun x hx hs => g.slabWeight_eventuallyEq q.lo q.hi l hx hs)
      (Cell.inGap_gapCentre r _) hz hk
  · have hs : ∀ v ∈ fibreIn f.sliceMap f.sliceSet (K.gapCentre q
        (ExtSimplex.map f.param (origin J.dim)), J.slabHeight j (origin J.dim), (origin J.dim).1),
        (slicePoint v).2 = origin J.dim := fun v hv => by
      rw [show v = (v.1, J.slabHeight j (origin J.dim), (origin J.dim).1) from
        Prod.ext rfl (congrArg Prod.snd hv.2 :), slicePoint_val]
    simp only [slabFlux, sliceCount, fibreSum]
    rw [finsum_mem_eq_finite_toFinset_sum _ (f.finite_centre_fibre j q)]
    simp only [finsum_mem_eq_finite_toFinset_sum _ (f.finite_centre_fibre j q), Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [Finset.mul_sum, slabWeight, hs v ((Set.Finite.mem_toFinset _).1 hv), mul_assoc]

end TubeMap

namespace CellOperator

variable {J K : Cell} (e : CellOperator J K)

open scoped Classical in
/-- The tube of an operator sends an interval of heights to its image only. -/
theorem slabFlux_tube (j : Fin (J.len 2 + 1)) (k : Fin (K.len 2 + 1)) (q : K.GapIndex)
    (P Q : J.GridPoint) :
    TubeMap.slabFlux e.tube j k q P Q =
      if k = e.1.2 2 j ∧ ∀ i : Fin 2, e.1.2 i.castSucc (P i) ≤ (q i).castSucc ∧
        (q i).succ ≤ e.1.2 i.castSucc (Q i) then 1 else 0 := by
  have key : TubeMap.slabFlux e.tube j k q P Q =
      (if k = e.1.2 2 j then 1 else 0) * e.tube.flux q P Q := by
    rw [← e.tube.sliceCount_rectWeight_eq_flux q P Q (Cell.inGap_gapCentre q _)
      (Cell.innerHeight_slabHeight j (TubeMap.origin J.dim))
      (Cell.inSlab_slabHeight j (TubeMap.origin J.dim))]
    simp only [TubeMap.slabFlux, TubeMap.sliceCount, fibreSum]
    rw [finsum_mem_eq_finite_toFinset_sum _ (e.tube.finite_centre_fibre j q),
      finsum_mem_eq_finite_toFinset_sum _ (e.tube.finite_centre_fibre j q), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    replace hv := (Set.Finite.mem_toFinset _).1 hv
    have hv' : v = (v.1, J.slabHeight j (TubeMap.origin J.dim), (TubeMap.origin J.dim).1) :=
      Prod.ext rfl (congrArg Prod.snd hv.2 :)
    have hh : e.tube.ψ (slicePoint v) 2 = J.slabHeight j (TubeMap.origin J.dim) := by
      rw [show e.tube.ψ (slicePoint v) = (slicePoint v).1 from
        indicator_of_mem (show slicePoint v ∈ e.tube.U from hv.1) _, hv', slicePoint_val]
      exact Fin.snoc_last (α := fun _ : Fin 3 => ℝ) (J.slabHeight j _) v.1
    have hin : (K.I 2).a (e.1.2 2 j) (ExtSimplex.map e.1.1 (TubeMap.origin J.dim)) ≤
          J.slabHeight j (TubeMap.origin J.dim) ∧
        J.slabHeight j (TubeMap.origin J.dim) ≤
          (K.I 2).b (e.1.2 2 j) (ExtSimplex.map e.1.1 (TubeMap.origin J.dim)) :=
      ⟨(e.2 2 j _).1.trans (Cell.inSlab_slabHeight j _).1,
        (Cell.inSlab_slabHeight j _).2.trans (e.2 2 j _).2⟩
    have hs : (slicePoint v).2 = TubeMap.origin J.dim := by rw [hv', slicePoint_val]
    simp only [TubeMap.slabWeight, hh, hs]
    change _ * (_ * (K.nearSlab k).indicator 1
      (_, ExtSimplex.map e.1.1 (TubeMap.origin J.dim))) = _
    by_cases hk : k = e.1.2 2 j
    · rw [if_pos hk, indicator_of_mem ((Cell.mem_nearSlab_iff hin).2 hk), Pi.one_apply, mul_one,
        one_mul]
    · rw [if_neg hk, indicator_of_notMem fun h => hk ((Cell.mem_nearSlab_iff hin).1 h), mul_zero,
        mul_zero, zero_mul]
  rw [key, CellOperator.flux_tube]
  by_cases hk : k = e.1.2 2 j <;> simp [hk]

end CellOperator

end HigherFusion
