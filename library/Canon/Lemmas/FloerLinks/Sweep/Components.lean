/-
Chain maps of drawn diagrams by their components between resolutions.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.FloerLinks.Sweep.Filtered

/-!
# Components of chain maps of diagrams

A chain map of the foam complexes of two drawn diagrams is determined by its components between
resolutions, and those of a composite are composed like matrices.

* `FloerLinks.Sweep.toFun_apply_eq_sum`: the components give the map back.
* `FloerLinks.Sweep.component_ext`: maps with equal components are equal.
* `FloerLinks.Sweep.component_of_comp`: the components of a composite.
-/

open GlFoam FoamCat

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' D'' : DrawnDiagram} {d d' d'' : ℤ}

/-- A component between resolutions of different homological degrees is zero. -/
theorem component_eq_zero (f : GradedChainMap N D D' d) {r : D.State} {r' : D'.State}
    (h : D'.stateDegree r' ≠ D.stateDegree r) : f.component r r' = 0 :=
  dif_neg h

/-- A component, in a named homological degree, is the map on the chains at one resolution. -/
theorem component_apply (f : GradedChainMap N D D' d) {i : ℤ} {r : D.State} {r' : D'.State}
    (h : D.stateDegree r = i) (h' : D'.stateDegree r' = i)
    (x : StateSpace N ℤ (D.resolution r)) :
    f.component r r' x = f.toFun i (Pi.single (⟨r, h⟩ : {s // D.stateDegree s = i}) x) ⟨r', h'⟩ := by
  classical
  subst h
  rw [GradedChainMap.component, dif_pos h']
  rfl

open Classical in
/-- **The components give the map back.** -/
theorem toFun_apply_eq_sum (f : GradedChainMap N D D' d) (i : ℤ) (y : D.Chain N ℤ i)
    (r' : {s : D'.State // D'.stateDegree s = i}) :
    f.toFun i y r' = ∑ r : {s : D.State // D.stateDegree s = i}, f.component r.1 r'.1 (y r) := by
  conv_lhs => rw [← Finset.univ_sum_single y]
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun r _ => (component_apply f r.2 r'.2 (y r)).symm

/-- **Chain maps with the same components are equal**, degree by degree. -/
theorem component_ext {f : GradedChainMap N D D' d} {g : GradedChainMap N D D' d'}
    (h : ∀ r r', f.component r r' = g.component r r') (i : ℤ) : f.toFun i = g.toFun i :=
  LinearMap.ext fun y => funext fun r' => by
    classical
    rw [toFun_apply_eq_sum, toFun_apply_eq_sum]
    simp [h]

open Classical in
/-- **The components of a composite** are composed like matrices. -/
theorem component_of_comp (f : GradedChainMap N D D' d) (g : GradedChainMap N D' D'' d')
    (h : GradedChainMap N D D'' d'') (hh : ∀ i, h.toFun i = (g.toFun i).comp (f.toFun i)) :
    h.component = matrixComp g.component f.component := by
  funext r r''
  refine LinearMap.ext fun x => ?_
  simp only [matrixComp, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply]
  by_cases hdeg : D''.stateDegree r'' = D.stateDegree r
  · rw [component_apply h rfl hdeg, hh, LinearMap.comp_apply, toFun_apply_eq_sum]
    rw [Finset.sum_congr rfl fun s _ => by rw [← component_apply f rfl s.2 x]]
    refine Finset.sum_bij_ne_zero (fun s _ _ => s.1) (fun s _ _ => Finset.mem_univ _)
      (fun s _ _ t _ _ e => Subtype.ext e) (fun b _ hb => ?_) fun _ _ _ => rfl
    refine ⟨⟨b, by_contra fun hb' => hb ?_⟩, Finset.mem_univ _, hb, rfl⟩
    rw [component_eq_zero f hb', LinearMap.zero_apply, map_zero]
  · rw [component_eq_zero h hdeg, LinearMap.zero_apply, eq_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : D'.stateDegree b = D.stateDegree r
    · rw [component_eq_zero g (r := b) (r' := r'') fun e => hdeg (e.trans hb),
        LinearMap.zero_apply]
    · rw [component_eq_zero f hb, LinearMap.zero_apply, map_zero]

end FloerLinks.Sweep
