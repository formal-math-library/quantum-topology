/-
Two diagrams on the sphere whose lower circles are isotopic only across a basepoint.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.Diagram.SphereDiagrams
import Canon.Lemmas.Links2.LinkFloer.OneInEachComponent
import Canon.Published2.LinkFloer.Diagram

/-!
# Circles that are isotopic only across a basepoint

The circle of radius `3 / 2` about `1` separates `0` and `2` from `-2` and `∞`, and the one about
`-1` separates `0` and `-2` from `2` and `∞`.  Moving the centre leads from one to the other without
meeting `0` or `∞`, but every isotopy meets `2` or `-2`.

## Main definitions and results

* `Published2.LinkFloer.Moves.right`, `left`: two diagrams with these lower circles.
* `Published2.LinkFloer.Moves.isSmoothCircleIsotopy_poles`: an isotopy that avoids `0` and `∞`.
* `Published2.LinkFloer.Moves.not_isSmoothCircleIsotopy_across`: there is none that avoids `-2` and
  `∞`.
-/

open Set FloerAnalysis Metric
open FloerAnalysis.SphereDiagrams FloerAnalysis.PlaneCircles
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

noncomputable section

namespace Published2.LinkFloer.Moves

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- A point outside a round circle lies in the same component of its complement as `∞`. -/
theorem infty_mem_component {c : ℂ} {r : ℝ} (hr : 0 < r) {a : ℂ} (ha : r < ‖a - c‖) :
    OnePoint.infty ∈ connectedComponentIn (⋃ i : Fin 1, range ((fun _ => planeCircle c r) i))ᶜ
      (a : OnePoint ℂ) := by
  have hsub : insert (OnePoint.infty : OnePoint ℂ) (((↑) : ℂ → OnePoint ℂ) '' {z | r < ‖z - c‖}) ⊆
      closure (((↑) : ℂ → OnePoint ℂ) '' {z | r < ‖z - c‖}) :=
    insert_subset (infty_mem_closure_image (R := ‖c‖ + r) fun z hz => by
      change r < ‖z - c‖
      linarith [norm_le_norm_add_norm_sub' z c, norm_sub_rev z c]) subset_closure
  refine (((isPreconnected_outside c hr.le).image _
    OnePoint.continuous_coe.continuousOn).subset_closure (subset_insert _ _)
    hsub).subset_connectedComponentIn (mem_insert_of_mem _ ⟨a, ha, rfl⟩) ?_ (mem_insert _ _)
  rw [iUnion_one]
  rintro _ (rfl | ⟨ζ, hζ, rfl⟩)
  · exact infty_notMem_range_planeCircle c r
  · rw [mem_compl_iff, coe_mem_range_planeCircle hr]
    exact hζ.ne'

/-- The points `0` and `∞`. -/
def poles : Fin 2 → OnePoint ℂ := ![((0 : ℂ) : OnePoint ℂ), OnePoint.infty]

/-- A round circle with `0` in its inside separates `0` from `∞`. -/
theorem existsUnique_poles {c : ℂ} {r : ℝ} (h : ‖c‖ < r) :
    ∀ p ∉ ⋃ i : Fin 1, range ((fun _ => planeCircle c r) i), ∃! m,
      poles m ∈ connectedComponentIn (⋃ i : Fin 1, range ((fun _ => planeCircle c r) i))ᶜ p := by
  have hr : 0 < r := (norm_nonneg c).trans_lt h
  have h0 : ‖(0 : ℂ) - c‖ < r := by rwa [zero_sub, norm_neg]
  have h1 : r < ‖c + (2 * r : ℝ) - c‖ := by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  refine fun p hp => existsUnique_mem_connectedComponentIn (Equiv.refl (Fin 2)) (fun m => ?_)
    (existsUnique_component_one hr (Or.inl ⟨h0, h1⟩) p hp)
  fin_cases m
  · refine mem_connectedComponentIn ?_
    rw [iUnion_one, mem_compl_iff, Equiv.refl_apply]
    exact fun hm => h0.ne ((coe_mem_range_planeCircle hr).1 hm)
  · exact infty_mem_component hr h1

/-- The basepoints `2` and `-2` differ from `0` and `∞`. -/
theorem injective_basepoints : Function.Injective
    (Sum.elim (fun m : Fin 2 => ((![(2 : ℂ), -2] m : ℂ) : OnePoint ℂ)) poles) := by
  refine Function.Injective.sumElim (fun m n h => ?_) (fun m n h => ?_) fun m n h => ?_ <;>
    fin_cases m <;> fin_cases n <;> simp_all [poles] <;> norm_num [Complex.ext_iff] at h

/-- The diagram on the sphere with the basepoints `2`, `-2` and `0`, `∞` whose lower circle has the
centre `1`. -/
@[reducible] def right : LinkDiagram where
  toPointedDiagram := twoPointed 1 1 (3 / 2) (7 / 4) 2 (-2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (Or.inl (by norm_num)) (Or.inl (by norm_num))
  z := poles
  basepoint_injective := injective_basepoints
  lower_component_z := existsUnique_poles (by norm_num)
  upper_component_z := existsUnique_poles (by norm_num)

/-- The same diagram with the centre `-1` of the lower circle. -/
@[reducible] def left : LinkDiagram where
  toPointedDiagram := twoPointed (-1) 1 (3 / 2) (7 / 4) 2 (-2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (Or.inr (by norm_num)) (Or.inl (by norm_num))
  z := poles
  basepoint_injective := injective_basepoints
  lower_component_z := existsUnique_poles (by norm_num)
  upper_component_z := existsUnique_poles (by norm_num)

/-- Two families that are one and the same family up to the way in which the length is written. -/
theorem eq_cast {S : Type*} {k k' n : ℕ} {w : Fin k → S} {w' : Fin k' → S} {v : Fin n → S}
    (hk : k = n) (hk' : k' = n) (hw : ∀ m, w (Fin.cast hk.symm m) = v m)
    (hw' : ∀ m, w' (Fin.cast hk'.symm m) = v m) (h : k = k') (i : Fin k) :
    w i = w' (Fin.cast h i) := by
  subst hk' h
  exact (hw i).trans (hw' i).symm

/-- The two diagrams have the same numbered basepoints. -/
theorem right_eq_left : ∃ h : right.k = left.k, ∀ i : Fin right.k,
    @Eq (OnePoint ℂ) (right.w i) (left.w (Fin.cast h i)) ∧
      @Eq (OnePoint ℂ) (right.z i) (left.z (Fin.cast h i)) := by
  have h1 : right.k = 2 := rfl
  have h2 : left.k = 2 := rfl
  exact ⟨h1.trans h2.symm, fun i =>
    ⟨eq_cast (v := fun m : Fin 2 => ((![(2 : ℂ), -2] m : ℂ) : OnePoint ℂ)) h1 h2 (fun _ => rfl)
      (fun _ => rfl) (h1.trans h2.symm) i,
      eq_cast (v := poles) h1 h2 (fun _ => rfl) (fun _ => rfl) (h1.trans h2.symm) i⟩⟩

/-- Two circles of one radius about `0` and real centres are isotopic off `0` and `∞`. -/
theorem isSmoothCircleIsotopy_poles {a b r : ℝ} (ha : |a| < r) (hb : |b| < r) :
    IsSmoothCircleIsotopy (range poles) (fun _ : Fin 1 => planeCircle (a : ℂ) r)
      fun _ : Fin 1 => planeCircle (b : ℂ) r := by
  have hr : 0 < r := (abs_nonneg a).trans_lt ha
  refine ⟨fun _ p => planeCircle ((a + p.1 * (b - a) : ℝ) : ℂ) r p.2,
    fun _ => contMDiff_movingCircle (c := fun t => ((a + t * (b - a) : ℝ) : ℂ)) (r := fun _ => r)
    (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => a + t * (b - a)))
    contDiff_const, by simp [Function.comp_def], by simp [Function.comp_def],
    fun t ht => ⟨fun _ => ⟨isSmoothEmbedding_planeCircle ((a + t * (b - a) : ℝ) : ℂ) hr.ne', ?_⟩,
      fun i j hij => absurd (Subsingleton.elim i j) hij⟩⟩
  rw [disjoint_right]
  rintro _ ⟨m, rfl⟩ (hm : poles m ∈ range (planeCircle ((a + t * (b - a) : ℝ) : ℂ) r))
  fin_cases m
  · have h := (coe_mem_range_planeCircle hr).1 hm
    rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs] at h
    exact (abs_lt.2 ((convex_Ioo (-r) r).add_smul_sub_mem (abs_lt.1 ha) (abs_lt.1 hb) ht)).ne h
  · exact infty_notMem_range_planeCircle _ _ hm

/-- The lower circles of the two diagrams are isotopic off `0` and `∞`, and the upper circles stand
still. -/
theorem isSmoothCircleIsotopy_across :
    IsSmoothCircleIsotopy (range poles) (fun _ : Fin 1 => planeCircle 1 (3 / 2))
        (fun _ : Fin 1 => planeCircle (-1) (3 / 2)) ∧
      IsSmoothCircleIsotopy (range poles) (fun _ : Fin 1 => planeCircle 1 (7 / 4))
        fun _ : Fin 1 => planeCircle 1 (7 / 4) := by
  have h1 := isSmoothCircleIsotopy_poles (a := 1) (b := -1) (r := 3 / 2) (by norm_num) (by norm_num)
  have h2 := isSmoothCircleIsotopy_poles (a := 1) (b := 1) (r := 7 / 4) (by norm_num) (by norm_num)
  push_cast at h1 h2
  exact ⟨h1, h2⟩

/-- The lower circles of the two diagrams are not isotopic off `-2` and `∞`. -/
theorem not_isSmoothCircleIsotopy_across {avoid : Set (OnePoint ℂ)}
    (h : ((-2 : ℂ) : OnePoint ℂ) ∈ avoid) (h' : OnePoint.infty ∈ avoid) :
    ¬ IsSmoothCircleIsotopy avoid (fun _ : Fin 1 => planeCircle 1 (3 / 2))
      fun _ : Fin 1 => planeCircle (-1) (3 / 2) := by
  rintro ⟨F, hF, h0, h1, ht⟩
  have key : ∀ {c : ℂ} {t : ℝ}, (range fun i => range fun u => F i (t, u)) =
      range (range ∘ fun _ : Fin 1 => planeCircle c (3 / 2)) →
      range (fun u => F 0 (t, u)) = range (planeCircle c (3 / 2)) := fun h => by
    obtain ⟨i, hi⟩ := h.subset (mem_range_self (0 : Fin 1))
    exact hi.symm
  refine false_of_family (a := -2) (c := 1) (c' := -1) (r := 3 / 2) (R := 3 / 2) (by norm_num)
    (by norm_num) (by norm_num) (F := fun p : unitInterval × Circle => F 0 ((p.1 : ℝ), p.2))
    ((hF 0).continuous.comp (by fun_prop)) (fun p hp => ?_) (by simpa using key h0)
    (by simpa using ((ht 0 (by norm_num)).1 0).1.isEmbedding) (by simpa using key h1)
    (by simpa using ((ht 1 (by norm_num)).1 0).1.isEmbedding)
  refine disjoint_left.1 ((ht _ p.1.2).1 0).2 (mem_range_self p.2) ?_
  rcases hp with hp | hp
  · exact hp ▸ h
  · exact (mem_singleton_iff.1 hp) ▸ h'

end Published2.LinkFloer.Moves
