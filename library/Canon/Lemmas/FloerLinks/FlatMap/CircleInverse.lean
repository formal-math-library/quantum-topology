/-
The steps that put a circle in and take it out again.
-/
import Canon.Lemmas.FloerLinks.FlatMap.Maps
import Canon.Lemmas.FloerLinks.Window.OutsideLinear
import Canon.Lemmas.FoamCategories.Reidemeister.CircleAway

/-!
# Flat steps over an empty disc

A flat step from a diagram that misses the disc puts a circle in.  Its map has a left inverse up to
the sign, the step back with `N - 1` dots, and the map of the step back has a right inverse.  So
neither map is a proper multiple.

## Main results

* `FloerLinks.IsFlatStep.exists_comp_toFun_eq_neg`: the map that puts a circle in.
* `FloerLinks.IsFlatStep.exists_toFun_comp_eq_neg`: the map that takes one out.
-/

namespace FloerLinks.IsFlatStep

open GlFoam FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} [NeZero n] {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)} {P : Fin n → ℝ × ℝ}
  {C : ℝ × ℝ} {N : ℕ}

/-- A diagram without segments in the disc has no ends of segments there in its resolutions. -/
theorem ne_of_discSegments_eq_empty (hU : StrictConvex ℝ U) (hint : (interior U).Nonempty)
    (hD : FitsDisc D U D.numCrossings) (h0 : discSegments D U = ∅) (r : D.State)
    (e : Fin (D.resolution r).numEdges) {p : ℝ × ℝ} (hp : p ∈ interior U) :
    (D.resolution r).tail e ≠ p ∧ (D.resolution r).head e ≠ p := by
  have hno : ¬((D.resolution r).tail e ∈ U ∧ (D.resolution r).head e ∈ U) := fun h =>
    Set.eq_empty_iff_forall_notMem.1 h0 _
      (mem_discSegments_of_resolution hU.convex hint hD r e h.1 h.2)
  obtain ⟨hseg, -⟩ := (isClearOutside_resolution hU.convex hint hD
    (hasClearSegments_of_strictConvex hU hD) r e).resolve_left hno
  exact ⟨fun h => Set.eq_empty_iff_forall_notMem.1 hseg p ⟨h ▸ left_mem_segment ℝ _ _, hp⟩,
    fun h => Set.eq_empty_iff_forall_notMem.1 hseg p ⟨h ▸ right_mem_segment ℝ _ _, hp⟩⟩

/-- The decoration without dots. -/
theorem dotPower_zero : dotPower 0 = 1 :=
  Subtype.ext (pow_zero _)

/-- In one resolution the map of a circle put in has a left inverse up to the sign. -/
theorem exists_comp_foamMap_eq_neg (h : IsFlatStep D D' U P C) (h0 : discSegments D U = ∅)
    (hN : 1 ≤ N) (r : D.State) :
    ∃ L : StateSpace N ℤ (D'.resolution (h.state r)) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D.resolution r),
      L ∘ₗ StateSpace.foamMap N ℤ (h.stepBetween r) = -LinearMap.id := by
  obtain ⟨-, hint, hD, -⟩ := h.disc
  obtain ⟨left, hc⟩ := h.exists_isCycleStep (h.sameOuter_state r)
  have ex := h.hasExits (h.sameOuter_state r)
  have e := map_comp_map_of_away hc (fun e k => ne_of_discSegments_eq_empty h.agree.1 hint hD h0 r e
    (h.corner_mem k)) ex (D.isDualWeb_resolution N r) (D'.isDualWeb_resolution N _)
    (a := 0) (b := N - 1) (by omega)
  rw [dotPower_zero, ← foamMap_polygonStep (h.isPolygonStep (h.sameOuter_state r)) hc 1 ex] at e
  exact ⟨_, e⟩

/-- In one resolution the map of a circle taken out has a right inverse up to the sign. -/
theorem exists_foamMap_comp_eq_neg (h : IsFlatStep D D' U P C) (h0 : discSegments D' U = ∅)
    (hN : 1 ≤ N) (r : D.State) :
    ∃ R : StateSpace N ℤ (D'.resolution (h.state r)) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D.resolution r),
      StateSpace.foamMap N ℤ (h.stepBetween r) ∘ₗ R = -LinearMap.id := by
  obtain ⟨-, hint, -, hD', -⟩ := h.disc
  obtain ⟨left, hc⟩ := h.exists_isCycleStep (h.sameOuter_state r)
  have ex := h.hasExits (h.sameOuter_state r)
  have e := map_comp_map_of_away hc.symm (fun e k => ne_of_discSegments_eq_empty h.agree.1 hint hD'
    h0 _ e (h.corner_mem k.rev)) (hasExits_symm ex) (D'.isDualWeb_resolution N _)
    (D.isDualWeb_resolution N r) (a := N - 1) (b := 0) (by omega)
  have key : ∀ (Q : Fin n → ℝ × ℝ) (b : Bool) (k : IsCycleStep (D.resolution r)
      (D'.resolution (h.state r)) 1 Q b), Q = P → b = left → (k.slab (dotPower 0)).map
        (D.isDualWeb_resolution N r) (D'.isDualWeb_resolution N _) =
      StateSpace.foamMap N ℤ (h.stepBetween r) := by
    rintro _ _ k rfl rfl
    rw [dotPower_zero, ← foamMap_polygonStep (h.isPolygonStep (h.sameOuter_state r)) k 1 ex]
  rw [key _ _ hc.symm.symm (by simp [Function.comp_def, Fin.rev_rev]) (Bool.not_not left)] at e
  exact ⟨_, e⟩

variable {T : LocalTerm N} {d : ℤ} {F : GradedChainMap N D D' d}

/-- The flat map joins only states with the same choices. -/
theorem component_eq_zero_of_isFlatMap (h : IsFlatStep D D' U P C) (hF : IsFlatMap U T F)
    {r : D.State} {s : D'.State} (hs : h.state r ≠ s) : F.component r s = 0 := by
  obtain ⟨m, -, rfl, -, -, -, -, hr⟩ := hF
  exact (hr r s).1 fun e => hs ((h.sameOuter_iff r s).1 e)

/-- On chains the flat map is its map in each resolution. -/
theorem toFun_apply_state (h : IsFlatStep D D' U P C) (hF : IsFlatMap U T F)
    (hcomp : ∀ r, F.component r (h.state r) = StateSpace.foamMap N ℤ (h.stepBetween r)) {i : ℤ}
    (x : D.Chain N ℤ i) (r : {s : D.State // D.stateDegree s = i})
    (hr : D'.stateDegree (h.state r.1) = i) :
    F.toFun i x ⟨h.state r.1, hr⟩ = StateSpace.foamMap N ℤ (h.stepBetween r.1) (x r) := by
  rw [Window.toFun_apply, ← hcomp]
  refine Finset.sum_eq_single r (fun s _ hs => ?_) fun h => absurd (Finset.mem_univ _) h
  rw [h.component_eq_zero_of_isFlatMap hF fun e => hs (Subtype.ext (h.state_injective e)),
    LinearMap.zero_apply]

/-- **A circle put in.**  The flat map has a left inverse up to the sign. -/
theorem exists_comp_toFun_eq_neg (h : IsFlatStep D D' U P C) (h0 : discSegments D U = ∅)
    (hN : 1 ≤ N) (hF : IsFlatMap U T F)
    (hcomp : ∀ r, F.component r (h.state r) = StateSpace.foamMap N ℤ (h.stepBetween r)) (i : ℤ) :
    ∃ L : D'.Chain N ℤ i →ₗ[SymPoly N ℤ] D.Chain N ℤ i, ∀ x, L (F.toFun i x) = -x := by
  choose L hL using h.exists_comp_foamMap_eq_neg h0 hN
  refine ⟨LinearMap.pi fun r => L r.1 ∘ₗ LinearMap.proj (R := SymPoly N ℤ)
    (φ := fun s : {s : D'.State // D'.stateDegree s = i} => StateSpace N ℤ (D'.resolution s.1))
    ⟨h.state r.1, (h.stateDegree_state (N := N) r.1).1.trans r.2⟩, fun x => funext fun r => ?_⟩
  show L r.1 (F.toFun i x ⟨h.state r.1, _⟩) = -x r
  rw [h.toFun_apply_state hF hcomp]
  exact LinearMap.congr_fun (hL r.1) (x r)

/-- **A circle taken out.**  The flat map has a right inverse up to the sign. -/
theorem exists_toFun_comp_eq_neg (h : IsFlatStep D D' U P C) (h0 : discSegments D' U = ∅)
    (hN : 1 ≤ N) (hF : IsFlatMap U T F)
    (hcomp : ∀ r, F.component r (h.state r) = StateSpace.foamMap N ℤ (h.stepBetween r)) (i : ℤ) :
    ∃ R : D'.Chain N ℤ i →ₗ[SymPoly N ℤ] D.Chain N ℤ i, ∀ x, F.toFun i (R x) = -x := by
  choose R hR using h.exists_foamMap_comp_eq_neg h0 hN
  refine ⟨LinearMap.pi fun r => R r.1 ∘ₗ LinearMap.proj (R := SymPoly N ℤ)
    (φ := fun s : {s : D'.State // D'.stateDegree s = i} => StateSpace N ℤ (D'.resolution s.1))
    ⟨h.state r.1, (h.stateDegree_state (N := N) r.1).1.trans r.2⟩, fun x => funext ?_⟩
  rintro ⟨s, hs⟩
  obtain ⟨r, rfl⟩ := h.state_surjective s
  rw [h.toFun_apply_state hF hcomp _ ⟨r, (h.stateDegree_state (N := N) r).1.symm.trans hs⟩]
  exact LinearMap.congr_fun (hR r) (x ⟨h.state r, hs⟩)

end FloerLinks.IsFlatStep
