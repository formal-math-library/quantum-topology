/-
Sections of a linear problem that vanish near its ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Framings
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Images
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.SolutionSpace
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CappedFamily
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Local sections

Sections of a linear problem that vanish near its ends are also sections of the problem with
operators glued in at its punctures at a small scale, and have the same images.

## Main definitions

* `KnotContact.localMaps x`: the maps that vanish near the punctures `x` and near infinity.

## Main results

* `KnotContact.exists_cutOff`: cut-off functions.
* `KnotContact.DiscProblem.eventually_mem_discSections`: local sections at small scales.
-/

open Set Filter Topology
open scoped ContDiff Manifold
open Bornology (cobounded)

noncomputable section

namespace KnotContact

variable {k : ℕ} {x : Fin k → ℝ} {f : ℂ → Vec}

/-- The maps that vanish near the punctures and near infinity. -/
def localMaps (x : Fin k → ℝ) : Submodule ℝ (ℂ → Vec) where
  carrier := {f | (∀ i, f =ᶠ[𝓝 (x i : ℂ)] 0) ∧ f =ᶠ[cobounded ℂ] 0}
  zero_mem' := ⟨fun _ => .rfl, .rfl⟩
  add_mem' hf hg :=
    ⟨fun i => ((hf.1 i).add (hg.1 i)).trans (by simp), (hf.2.add hg.2).trans (by simp)⟩
  smul_mem' c _ hf :=
    ⟨fun i => ((hf.1 i).const_smul c).trans (by simp), (hf.2.const_smul c).trans (by simp)⟩

/-- The maps that vanish near the ends up to some scale. -/
theorem mem_localMaps_of_forall {η : ℝ} (hη : 0 < η)
    (h : ∀ z : ℂ, (1 ≤ η * ‖z‖ ∨ ∃ i, ‖z - x i‖ ≤ η) → f z = 0) : f ∈ localMaps x := by
  refine ⟨fun i => ?_, hasBasis_cobounded_norm.eventually_iff.2 ⟨η⁻¹, trivial, fun z hz =>
    h z (.inl ((inv_le_iff_one_le_mul₀' hη).1 hz))⟩⟩
  filter_upwards [Metric.closedBall_mem_nhds _ hη] with z hz
  exact h z (.inr ⟨i, mem_closedBall_iff_norm.1 hz⟩)

/-- A local map vanishes near the ends up to all small scales. -/
theorem eventually_of_mem_localMaps (hf : f ∈ localMaps x) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ z : ℂ, (1 ≤ η * ‖z‖ ∨ ∃ i, ‖z - x i‖ ≤ η) → f z = 0 := by
  obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.1 hf.2
  choose r hr h using fun i => Metric.eventually_nhds_iff.1 (hf.1 i)
  have h1 : ∀ᶠ η : ℝ in 𝓝 0, η * |R| < 1 :=
    (by fun_prop : Continuous fun η : ℝ => η * |R|).continuousAt.eventually_lt_const (by simp)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1,
    nhdsWithin_le_nhds (eventually_all.2 fun i => eventually_lt_nhds (hr i))] with η h0 h1 h2 z hz
  rcases hz with hz | ⟨i, hz⟩
  · refine hR ((le_abs_self R).trans (le_of_not_gt fun h => ?_))
    nlinarith [mul_lt_mul_of_pos_left h (show 0 < η from h0)]
  · exact h i (by rw [dist_eq_norm]; exact hz.trans_lt (h2 i))

/-- A map that is smooth off the punctures and vanishes near them is smooth. -/
theorem contDiffOn_of_mem_localMaps (hf : ContDiffOn ℝ ∞ f (puncturedHalf x))
    (h : f ∈ localMaps x) : ContDiffOn ℝ ∞ f (puncturedHalf (Fin.elim0 : Fin 0 → ℝ)) := by
  intro z hz
  by_cases hx : ∃ i, z = x i
  · obtain ⟨i, rfl⟩ := hx
    exact (contDiffWithinAt_const (c := (0 : Vec))).congr_of_eventuallyEq
      (nhdsWithin_le_nhds (h.1 i)) (h.1 i).self_of_nhds
  · have hz' : z ∈ puncturedHalf x := ⟨hz.1, fun i hi => hx ⟨i, hi⟩⟩
    exact ((hf z hz').mono_of_mem_nhdsWithin (puncturedHalf_mem_nhdsWithin hz')).mono
      fun w hw => hw.1

/-- A local admitted right-hand side is one without punctures. -/
theorem mem_discTargets_of_mem_localMaps (hf : f ∈ discTargets x) (h : f ∈ localMaps x) :
    f ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) :=
  ⟨fun z hz => hf.1 z fun h => hz ⟨h.1, fun i => i.elim0⟩, contDiffOn_of_mem_localMaps hf.2.1 h,
    fun i => i.elim0, hf.2.2.2⟩

/-- Local maps with the boundary condition are admitted sections. -/
theorem mem_discSections_of_mem_localMaps (h : f ∈ localMaps x)
    (h0 : ∀ z ∉ puncturedHalf x, f z = 0) (hf : ContDiffOn ℝ ∞ f (puncturedHalf x))
    {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} (hF : ∀ s : ℝ, f s ∈ range (F s)) (r : Vec) :
    f ∈ discSections x F r := by
  refine ⟨h0, hf, fun s _ => hF s, fun i => ?_, 0, ?_⟩
  · obtain ⟨R, hR⟩ := exists_forall_exp (h.1 i)
    exact (isExpDecaying_zero _).congr fun w _ hw => hR w hw
  · obtain ⟨R, hR⟩ := exists_forall_exp_top h.2
    exact (isExpDecaying_zero _).congr fun w _ hw => by rw [zero_smul, sub_zero]; exact hR w hw

/-- What vanishes wherever a local map vanishes nearby is local. -/
theorem mem_localMaps_of_eventuallyEq {g : ℂ → Vec} (h : f ∈ localMaps x)
    (hg : ∀ z, f =ᶠ[𝓝 z] 0 → g z = 0) : g ∈ localMaps x := by
  refine ⟨fun i => (h.1 i).eventuallyEq_nhds.mono hg, ?_⟩
  obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.1 h.2
  refine hasBasis_cobounded_norm.eventually_iff.2 ⟨R + 1, trivial, fun z hz => hg z ?_⟩
  have hz' : R < ‖z‖ := (lt_add_one R).trans_le hz
  filter_upwards [continuous_norm.continuousAt.eventually_const_lt hz'] with w hw using hR hw.le

/-- The image of a local map. -/
theorem dbarOperator_mem_localMaps (h : f ∈ localMaps x) (B : ℂ → Vec →L[ℝ] Vec) :
    dbarOperator x B f ∈ localMaps x :=
  mem_localMaps_of_eventuallyEq h fun z hz =>
    (dbarOperator_congr hz).trans (congrFun dbarOperator_zero z)

theorem dbarOperator_mem_discTargets (h : f ∈ localMaps x) (hf : ContDiffOn ℝ ∞ f (puncturedHalf x))
    {B : ℂ → Vec →L[ℝ] Vec} (hB : ContDiffOn ℝ ∞ B (puncturedHalf x)) :
    dbarOperator x B f ∈ discTargets x :=
  have h' := dbarOperator_mem_localMaps h B
  mem_discTargets_of_eq_zero (fun _ hz => if_neg hz) (contDiffOn_dbarOperator hB hf)
    (fun i => (h'.1 i).mono fun _ hz _ => hz) (h'.2.mono fun _ hz _ => hz)

/-- **Cut-off functions** that are one near a compact set, and zero near finitely many other points
and far out. -/
theorem exists_cutOff {A S : Set ℂ} (hA : IsCompact A) (hS : S.Finite) (h : Disjoint A S) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z ∈ A, χ =ᶠ[𝓝 z] 1) ∧ (∀ z ∈ S, χ =ᶠ[𝓝 z] 0) ∧
      χ =ᶠ[cobounded ℂ] 0 := by
  obtain ⟨R, hR⟩ := hA.isBounded.subset_ball 0
  have hd : Disjoint (S ∪ {z : ℂ | R ≤ ‖z‖}) A :=
    (h.symm).union_left (Set.disjoint_left.2 fun z hz hzA =>
      (mem_ball_zero_iff.1 (hR hzA)).not_ge hz)
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℂ) (n := (⊤ : ℕ∞))
    (hS.isClosed.union (isClosed_le continuous_const continuous_norm)) hA.isClosed hd
  rw [eventually_nhdsSet_iff_forall] at h0 h1
  exact ⟨χ, χ.contMDiff.contDiff, fun z hz => h1 z hz, fun z hz => h0 z (.inl hz),
    hasBasis_cobounded_norm.eventually_iff.2 ⟨R, trivial, fun z hz =>
      (h0 z (.inr hz)).self_of_nhds⟩⟩

/-- A section cut off near the ends. -/
theorem smul_mem_discSections {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {r : Vec}
    (hf : f ∈ discSections x F r) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h : ∀ i, χ =ᶠ[𝓝 (x i : ℂ)] 0) (h' : χ =ᶠ[cobounded ℂ] 0) :
    (fun z => χ z • f z) ∈ localMaps x ∧ (fun z => χ z • f z) ∈ discSections x F r := by
  have h0 : ∀ z, χ z = 0 → χ z • f z = 0 := fun z hz => by rw [hz, zero_smul]
  have h1 : (fun z => χ z • f z) ∈ localMaps x :=
    ⟨fun i => (h i).mono fun z hz => h0 z hz, h'.mono fun z hz => h0 z hz⟩
  refine ⟨h1, mem_discSections_of_mem_localMaps h1 (fun z hz => by rw [hf.1 z hz, smul_zero])
    (hχ.contDiffOn.smul hf.2.1) (fun s => ?_) r⟩
  by_cases hs : ∃ i, s = x i
  · obtain ⟨i, rfl⟩ := hs
    rw [h0 _ (h i).self_of_nhds]
    exact ⟨0, map_zero _⟩
  · exact (F s).range.smul_mem (χ s) (hf.2.2.1 s fun i hi => hs ⟨i, hi⟩)

/-- Admitted forms read finitely many points. -/
theorem exists_finite_of_mem_discForms {n : ℕ} {Q : (ℂ → Vec) → Fin n → ℝ}
    (hQ : ∀ i, (fun ξ => Q ξ i) ∈ discForms x) : ∃ A : Set ℂ, A.Finite ∧ A ⊆ puncturedHalf x ∧
      ∀ ξ ξ' : ℂ → Vec, EqOn ξ ξ' A → Q ξ = Q ξ' := by
  choose f hf hQf using fun i => exists_finsupp_eq (hQ i)
  refine ⟨⋃ i, (f i).support, finite_iUnion fun i => (f i).support.finite_toSet,
    iUnion_subset fun i => hf i, fun ξ ξ' h => funext fun i => ?_⟩
  rw [show Q ξ i = _ from congrFun (hQf i) ξ, show Q ξ' i = _ from congrFun (hQf i) ξ']
  exact Finset.sum_congr rfl fun z hz => congrArg (f i z) (h (mem_iUnion.2 ⟨i, hz⟩))

/-- A local map is not seen by a form at a puncture at small scales. -/
theorem eventually_form_eq_zero (h : f ∈ localMaps x) (i : Fin k) {q : (ℂ → Vec) → ℝ}
    (hq : q ∈ discForms (Fin.elim0 : Fin 0 → ℝ)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), q (fun ζ => f (insertedPoint (x i) ε ζ)) = 0 := by
  obtain ⟨A, hA, -, hq'⟩ :=
    exists_finite_of_mem_discForms (Q := fun ξ (_ : Fin 1) => q ξ) fun _ => hq
  have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ ζ ∈ A, f (insertedPoint (x i) ε ζ) = 0 :=
    (eventually_all_finite hA).2 fun ζ _ => by
      have h2 : Continuous fun ε : ℝ => insertedPoint (x i) ε ζ := by
        unfold insertedPoint
        fun_prop
      exact (h2.tendsto' 0 _ (by simp [insertedPoint])).eventually (h.1 i)
  filter_upwards [nhdsWithin_le_nhds h1] with ε hε
  exact (congrFun (hq' _ 0 hε) 0).trans (isLinearMap_discForm hq).map_zero

/-- Away from the points and from infinity a patched map is the map itself. -/
theorem IsApart.patched_eq_self {ι X V : Type*} [NormedAddCommGroup X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [Fintype ι] {y : ι → X} {ε : ℝ} (h : IsApart y (fun _ => ε) ε) {s : X}
    (hs : ¬(1 ≤ 2 * ε * ‖s‖ ∨ ∃ i, ‖s - y i‖ ≤ 2 * ε)) (u : X → V) (F : ι → X → V) (g : X → V) :
    patched u y F g (fun _ => ε) ε s = u s := by
  push Not at hs
  rw [h.patched_eq_outer fun i => (hs.2 i).le, Real.smoothTransition.zero_of_nonpos (by linarith),
    zero_smul, add_zero]

namespace DiscProblem

variable {P : DiscProblem} {top : EndOperator} {C : Fin P.arity → EndOperator}

/-- **Local sections** are sections of the problem with operators glued in at small scales, and have
the same images. -/
theorem eventually_mem_discSections (hx : Function.Injective P.puncture) (hf : f ∈ P.sections)
    (h : f ∈ localMaps P.puncture) (r : Vec) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      f ∈ discSections (Fin.elim0 : Fin 0 → ℝ) (P.cappedFrame top C ε) r ∧
        dbarOperator (Fin.elim0 : Fin 0 → ℝ) (P.cappedPotential top C ε) f = P.operator f := by
  obtain ⟨ε₀, hε₀, hsep⟩ := exists_isApart hx
  have h1 : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with ε hε using mul_pos two_pos (mem_Ioi.1 hε)⟩
  filter_upwards [h1.eventually (eventually_of_mem_localMaps h), Ioo_mem_nhdsGT hε₀] with ε hε hε'
  refine ⟨mem_discSections_of_mem_localMaps ⟨fun i => i.elim0, h.2⟩
    (fun z hz => hf.1 z fun hz' => hz ⟨hz'.1, fun i => i.elim0⟩)
    (contDiffOn_of_mem_localMaps hf.2.1 h) (fun s => ?_) r, funext fun z => ?_⟩
  · by_cases hs : 1 ≤ 2 * ε * ‖(s : ℂ)‖ ∨ ∃ i, ‖(s : ℂ) - P.puncture i‖ ≤ 2 * ε
    · exact ⟨0, by rw [map_zero, hε s hs]⟩
    · rw [cappedFrame_eq_patched, (hsep ε hε').patched_eq_self (by
        simpa only [← Complex.ofReal_sub, Complex.norm_real] using hs)]
      refine hf.2.2.1 s fun i hi => hs (.inr ⟨i, ?_⟩)
      rw [hi, sub_self, norm_zero]
      exact mul_nonneg two_pos.le hε'.1.le
  · by_cases hz : z ∈ upperHalf
    · by_cases hx : ∃ i, z = P.puncture i
      · obtain ⟨i, rfl⟩ := hx
        rw [dbarOperator_congr (h.1 i), operator, dbarOperator_congr (h.1 i), dbarOperator_zero,
          dbarOperator_zero]
      · have hB : P.cappedPotential top C ε z (f z) = P.potential z (f z) := by
          by_cases hs : 1 ≤ 2 * ε * ‖z‖ ∨ ∃ i, ‖z - P.puncture i‖ ≤ 2 * ε
          · rw [hε z hs, map_zero, map_zero]
          · rw [cappedPotential_eq_patched, (hsep ε hε').ofReal.patched_eq_self hs]
        rw [operator, dbarOperator, dbarOperator, if_pos ⟨hz, fun i => i.elim0⟩,
          if_pos ⟨hz, fun i hi => hx ⟨i, hi⟩⟩, hB]
    · rw [operator, dbarOperator, dbarOperator, if_neg fun h => hz h.1, if_neg fun h => hz h.1]

end DiscProblem

end KnotContact

end
