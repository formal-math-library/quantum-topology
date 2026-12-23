/-
Maps at a curl that go through a cup or a cap.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.CurlDottedMaps

/-!
# Maps at a curl that go through a cup or a cap

At the smoothed curl a tube between the strand and the circle can be cut, plainly or beside the step
to the thick curl.  So a map to the smoothed curl that vanishes after taking out a circle with few
dots, or after this step, goes through one fixed map, and so does a map from the smoothed curl.

* `FoamCat.CurlMaps.eq_cup_comp`, `FoamCat.CurlMaps.eq_comp_cap`: through the plain cup and cap.
* `FoamCat.CurlMaps.eq_dottedCup_comp`, `FoamCat.CurlMaps.eq_comp_dottedCap`: through the dotted
  ones.
-/

open GlFoam LinkPoly.FoamEvaluation

namespace FoamCat.CurlMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-- The leading coefficient of `∏ⱼ (T - xⱼ)` is one. -/
theorem rootSym_self (N : ℕ) : GlFoam.CurlMaps.rootSym N N = 1 :=
  Subtype.ext (by simp [GlFoam.CurlMaps.rootSym, Vinyl.rootCoeff])

variable {N : ℕ} {O : Type} {X Y Z : O → PlaneWeb}
  {stepX : ∀ o o', StateSpace N ℤ (X o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (X o')}
  {stepY : ∀ o o', StateSpace N ℤ (Y o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Y o')}
  {stepZ : ∀ o o', StateSpace N ℤ (Z o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Z o')}
  (m : GlFoam.CurlMaps N stepX stepY stepZ) (hN : 2 ≤ N) (o : O)
include hN

/-- A map to the smoothed curl that is killed by taking out a circle with fewer than `N - 1` dots
goes through the plain cup. -/
theorem eq_cup_comp {f : StateSpace N ℤ (X o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Y o)}
    (h : ∀ j < N - 1, (m.cap j o).comp f = 0) :
    f = (m.cup 0 o).comp ((m.circle o).comp ((m.cap (N - 1) o).comp f)) := by
  refine LinearMap.ext fun x => ?_
  have hz : ∀ j < N - 1, m.cap j o (f x) = 0 := fun j hj => LinearMap.congr_fun (h j hj) x
  refine (m.sum_cup_capComb (by omega) o (f x)).symm.trans ?_
  rw [Finset.sum_eq_single 0 (fun i _ hi => ?_)
    (fun h0 => absurd (Finset.mem_range.2 (by omega)) h0)]
  · rw [GlFoam.CurlMaps.capComb, LinearMap.sum_apply, Finset.sum_eq_single N (fun k hk hne => ?_)
      (fun h0 => absurd (Finset.mem_Icc.2 (by omega)) h0)]
    · rw [rootSym_self, one_smul]
      rfl
    · have := Finset.mem_Icc.1 hk
      rw [LinearMap.smul_apply, hz _ (by omega), smul_zero]
  · rw [GlFoam.CurlMaps.capComb, LinearMap.sum_apply, Finset.sum_eq_zero fun k hk => ?_, map_zero,
      map_zero]
    have := Finset.mem_Icc.1 hk
    rw [LinearMap.smul_apply, hz _ (by omega), smul_zero]

/-- A map from the smoothed curl that kills putting in a circle with fewer than `N - 1` dots goes
through the plain cap. -/
theorem eq_comp_cap {g : StateSpace N ℤ (Y o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (X o)}
    (h : ∀ j < N - 1, g.comp (m.cup j o) = 0) :
    g = ((g.comp (m.cup (N - 1) o)).comp (m.circle o)).comp (m.cap 0 o) := by
  have hz : ∀ j < N - 1, ∀ x, g (m.cup j o x) = 0 := fun j hj x => LinearMap.congr_fun (h j hj) x
  have comb : ∀ i x, g (m.cupComb i o x) =
      ∑ k ∈ Finset.Icc (i + 1) N, GlFoam.CurlMaps.rootSym N k • g (m.cup (k - (i + 1)) o x) :=
    fun i x => by
      rw [GlFoam.CurlMaps.cupComb, LinearMap.sum_apply]
      exact (map_sum g _ _).trans (Finset.sum_congr rfl fun k _ => g.map_smul _ _)
  refine LinearMap.ext fun y => (congrArg g (m.sum_cupComb_cap (by omega) o y)).symm.trans
    ((map_sum g _ _).trans ?_)
  rw [Finset.sum_eq_single 0 (fun i _ hi => ?_)
    (fun h0 => absurd (Finset.mem_range.2 (by omega)) h0), comb,
    Finset.sum_eq_single N (fun k hk hne => ?_)
      (fun h0 => absurd (Finset.mem_Icc.2 (by omega)) h0)]
  · rw [rootSym_self, one_smul]
    rfl
  · have := Finset.mem_Icc.1 hk
    rw [hz _ (by omega), smul_zero]
  · rw [comb]
    refine Finset.sum_eq_zero fun k hk => ?_
    have := Finset.mem_Icc.1 hk
    rw [hz _ (by omega), smul_zero]

/-- A map to the smoothed curl that the step to the thick one kills goes through the dotted cup. -/
theorem eq_dottedCup_comp {f : StateSpace N ℤ (X o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Y o)}
    (h : (m.up o).comp f = 0) :
    f = (dottedCup m o).comp ((m.circle o).comp ((m.cap 0 o).comp f)) := by
  obtain ⟨s, -, -, hs⟩ := exists_homotopy_up m hN
  refine LinearMap.ext fun x => ?_
  have e := hs o (f x)
  rw [show m.up o (f x) = 0 from LinearMap.congr_fun h x, map_zero, zero_add] at e
  exact e.symm

/-- A map from the smoothed curl that kills the step from the thick one goes through the dotted
cap. -/
theorem eq_comp_dottedCap {g : StateSpace N ℤ (Y o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (X o)}
    (h : g.comp (m.down o) = 0) :
    g = ((g.comp (m.cup 0 o)).comp (m.circle o)).comp (dottedCap m o) := by
  obtain ⟨s, -, -, hs⟩ := exists_homotopy_down m hN
  refine LinearMap.ext fun y => ?_
  have e := congrArg g (hs o y)
  rw [map_add, show g (m.down o (s o y)) = 0 from LinearMap.congr_fun h _, zero_add] at e
  exact e.symm

end FoamCat.CurlMaps
