/-
Real lifts of circle-valued functions off two disjoint closed sets.
-/
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UrysohnsLemma

/-!
# Real lifts off two closed sets

Let `A` and `B` be disjoint closed subsets of a simply connected space, and take circle-valued
functions that are continuous off `A` and off `B`.  If their sum has a real lift off `A ∪ B`, each
of them has one off its own set.

## Main results

* `FurtherTheorems.GordonLitherland.exists_continuousOn_lift_of_add`.
-/

open Set

namespace FurtherTheorems.GordonLitherland

/-- **Lifts of the summands.**  Let `Φ` and `Ψ` be circle-valued functions, continuous off the
disjoint closed sets `A` and `B`.  If their sum has a real lift off `A ∪ B`, then `Φ` has a real
lift off `A`: a partition of the lift leaves a function that extends to the whole space. -/
theorem exists_continuousOn_lift_of_add {X : Type*} [TopologicalSpace X] [NormalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {p : ℝ} {A B : Set X} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : Disjoint A B) {Φ Ψ : X → AddCircle p} (hΦ : ContinuousOn Φ Aᶜ)
    (hΨ : ContinuousOn Ψ Bᶜ) {f : X → ℝ} (hf : ContinuousOn f (A ∪ B)ᶜ)
    (h : ∀ x ∈ (A ∪ B)ᶜ, (f x : AddCircle p) = Φ x + Ψ x) :
    ∃ g : X → ℝ, ContinuousOn g Aᶜ ∧ ∀ x ∈ Aᶜ, (g x : AddCircle p) = Φ x := by
  classical
  obtain ⟨U, hU, hAU, hUB⟩ := normal_exists_closure_subset hA hB.isOpen_compl
    (disjoint_left.1 hAB)
  obtain ⟨V, hV, hBV, hVU⟩ := normal_exists_closure_subset hB isClosed_closure.isOpen_compl
    fun x hx hxU => hUB hxU hx
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
    isClosed_closure (disjoint_left.2 fun x (hx : x ∈ closure U) hxV => hVU hxV hx)
  -- the two parts of the lift
  have hopen : IsOpen (A ∪ B)ᶜ := (hA.union hB).isOpen_compl
  have hfA : ContinuousOn (fun x => (1 - χ x) * f x) Aᶜ := fun x hx => by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hxB : x ∈ B
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hV.mem_nhds (hBV hxB)] with y hy
      simp [hχ1 (subset_closure hy)]
    · exact (continuousAt_const.sub χ.continuous.continuousAt).mul
        (hf.continuousAt (hopen.mem_nhds fun h => h.elim hx hxB))
  have hfB : ContinuousOn (fun x => χ x * f x) Bᶜ := fun x hx => by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hxA : x ∈ A
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hU.mem_nhds (hAU hxA)] with y hy
      simp [hχ0 (subset_closure hy)]
    · exact χ.continuous.continuousAt.mul
        (hf.continuousAt (hopen.mem_nhds fun h => h.elim hxA hx))
  -- the remainder extends to the whole space
  let H : X → AddCircle p := fun x =>
    if x ∈ A then ((χ x * f x : ℝ) : AddCircle p) - Ψ x else Φ x - ((1 - χ x) * f x : ℝ)
  have hHB : ∀ x ∈ Bᶜ, ((χ x * f x : ℝ) : AddCircle p) - Ψ x = H x := fun x hx => by
    by_cases hxA : x ∈ A
    · exact (if_pos hxA).symm
    · refine Eq.trans ?_ (if_neg hxA).symm
      rw [sub_eq_sub_iff_add_eq_add, ← h x fun h => h.elim hxA hx, ← AddCircle.coe_add]
      congr 1
      ring
  have hc : ∀ {g : X → ℝ} {s : Set X}, ContinuousOn g s →
      ContinuousOn (fun x => (g x : AddCircle p)) s := fun hg =>
    (AddCircle.continuous_mk' p).comp_continuousOn hg
  have hH : Continuous H := continuous_iff_continuousAt.2 fun x => by
    by_cases hxA : x ∈ A
    · have hB' := hB.isOpen_compl.mem_nhds (disjoint_left.1 hAB hxA)
      exact (((hc hfB).sub hΨ).continuousAt hB').congr (Filter.mem_of_superset hB' hHB)
    · have hA' := hA.isOpen_compl.mem_nhds hxA
      exact ((hΦ.sub (hc hfA)).continuousAt hA').congr
        (Filter.mem_of_superset hA' fun y hy => (if_neg hy).symm)
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨e, he⟩ : ∃ e : ℝ, (e : AddCircle p) = H x₀ := QuotientAddGroup.mk_surjective _
  obtain ⟨η, -, hη⟩ := ((AddCircle.isCoveringMap_coe p).existsUnique_continuousMap_lifts ⟨H, hH⟩ x₀
    e he).exists
  refine ⟨fun x => η x + (1 - χ x) * f x, η.continuous.continuousOn.add hfA, fun x hx => ?_⟩
  rw [AddCircle.coe_add, show (η x : AddCircle p) = Φ x - ((1 - χ x) * f x : ℝ) from
    (congrFun hη x).trans (if_neg hx), sub_add_cancel]

end FurtherTheorems.GordonLitherland
