/-
The space of solutions of the linearised equation of a disc with moving ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Solutions
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Spaces

/-!
# The space of solutions

The solutions of the linearised equation of a disc form a vector space.  Forms that frame the
equation and do not see the variations at the punctures are coordinates on it, so the solutions on
which a framing is positive are a basis.

## Main results

* `KnotContact.FramedTarget.IsSolution.add`, `KnotContact.FramedTarget.IsSolution.smul`
* `KnotContact.FramedTarget.IsSolution.exists_section`: a solution and the unknowns that it gives.
* `KnotContact.FramedTarget.IsSolution.eq_zero`: a solution is known by its values on a framing.
* `KnotContact.FramedTarget.IsPositiveFraming.linearIndependent`,
  `KnotContact.FramedTarget.IsPositiveFraming.exists_eq_sum`: bases of solutions.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {k n : ℕ} {x : Fin k → ℝ}

/-- The combinations of evaluations are linear. -/
theorem isLinearMap_discForm {q : (ℂ → Vec) → ℝ} (hq : q ∈ discForms x) :
    IsLinearMap ℝ q := by
  refine Submodule.span_induction (p := fun q _ => IsLinearMap ℝ q) ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨z, -, ℓ, rfl⟩
    exact ⟨fun ξ η => map_add ℓ _ _, fun c ξ => map_smul ℓ _ _⟩
  · exact ⟨fun _ _ => (add_zero 0).symm, fun c _ => (smul_zero c).symm⟩
  · exact fun q q' _ _ hq hq' => ⟨fun ξ η => by
      simp only [Pi.add_apply, hq.map_add, hq'.map_add, add_add_add_comm], fun c ξ => by
      simp only [Pi.add_apply, hq.map_smul, hq'.map_smul, smul_add]⟩
  · exact fun c q _ hq => ⟨fun ξ η => by simp only [Pi.smul_apply, hq.map_add, smul_add],
      fun a ξ => by simp only [Pi.smul_apply, hq.map_smul, smul_comm c]⟩

/-- The operator of combinations of smooth maps. -/
theorem dbarOperator_sum {B : ℂ → Vec →L[ℝ] Vec} {ι : Type*} {s : Finset ι}
    {ξ : ι → ℂ → Vec} (hξ : ∀ i, ContDiffOn ℝ ∞ (ξ i) (puncturedHalf x)) (a : ι → ℝ) :
    ContDiffOn ℝ ∞ (∑ i ∈ s, a i • ξ i) (puncturedHalf x) ∧
      dbarOperator x B (∑ i ∈ s, a i • ξ i) = ∑ i ∈ s, a i • dbarOperator x B (ξ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : ContDiffOn ℝ ∞ (0 : ℂ → Vec) (puncturedHalf x) := contDiffOn_const
    have h := dbarOperator_smul (B := B) h0 0
    rw [zero_smul, zero_smul] at h
    exact ⟨h0, h⟩
  | insert i s hi ih =>
    have h : ContDiffOn ℝ ∞ (a i • ξ i) (puncturedHalf x) := (hξ i).const_smul (a i)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, dbarOperator_add h ih.1, ih.2,
      dbarOperator_smul (hξ i)]
    exact ⟨h.add ih.1, rfl⟩

namespace FramedTarget

variable {T : FramedTarget} {u : ℂ → Phase} {r : Vec} {v w : ℂ → Vec}

namespace IsSolution

variable (hs : ∀ j, ContDiffOn ℝ ∞ (T.endVariation x u j) (puncturedHalf x))

include hs

/-- Solutions are smooth. -/
theorem contDiffOn (hv : T.IsSolution x u r v) : ContDiffOn ℝ ∞ v (puncturedHalf x) := by
  obtain ⟨c, hc⟩ := hv.2
  have h := hc.2.1.add (ContDiffOn.sum fun j (_ : j ∈ Finset.univ) => (hs j).const_smul (c j))
  refine h.congr fun z _ => ?_
  simp

/-- Sums of solutions are solutions. -/
theorem add (hv : T.IsSolution x u r v) (hw : T.IsSolution x u r w) :
    T.IsSolution x u r (v + w) := by
  refine ⟨?_, ?_⟩
  · rw [dbarOperator_add (hv.contDiffOn hs) (hw.contDiffOn hs), hv.1, hw.1, add_zero]
  · obtain ⟨c, hc⟩ := hv.2
    obtain ⟨c', hc'⟩ := hw.2
    refine ⟨c + c', ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, add_sub_add_comm]
    exact (discSectionSpace x (T.boundaryFrame u) r).add_mem hc hc'

/-- Multiples of solutions are solutions. -/
theorem smul (hv : T.IsSolution x u r v) (a : ℝ) : T.IsSolution x u r (a • v) := by
  refine ⟨?_, ?_⟩
  · rw [dbarOperator_smul (hv.contDiffOn hs), hv.1, smul_zero]
  · obtain ⟨c, hc⟩ := hv.2
    refine ⟨a • c, ?_⟩
    simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, ← smul_sub]
    exact (discSectionSpace x (T.boundaryFrame u) r).smul_mem a hc

/-- Combinations of solutions are solutions. -/
theorem sum {ι : Type*} {s : Finset ι} {v : ι → ℂ → Vec} (hv : ∀ i, T.IsSolution x u r (v i))
    (a : ι → ℝ) : T.IsSolution x u r (∑ i ∈ s, a i • v i) := by
  refine ⟨?_, ?_⟩
  · rw [(dbarOperator_sum (fun i => (hv i).contDiffOn hs) a).2]
    exact Finset.sum_eq_zero fun i _ => by rw [(hv i).1, smul_zero]
  · choose c hc using fun i => (hv i).2
    refine ⟨∑ i ∈ s, a i • c i, ?_⟩
    have h := (discSectionSpace x (T.boundaryFrame u) r).sum_mem (t := s) fun i _ =>
      (discSectionSpace x (T.boundaryFrame u) r).smul_mem (a i) (hc i)
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum] at h
    rw [Finset.sum_comm] at h
    simp only [Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, smul_assoc]
    exact h

/-- **A solution is a section up to the variations at the punctures**, and these are unknowns that
solve the equation with it. -/
theorem exists_section (hv : T.IsSolution x u r v) : ∃ w ∈ (T.problem x u r).sections,
    ∃ c : Fin (k * 2) → ℝ, v = w + ∑ j, c j • T.endVariation x u j ∧
      (T.problem x u r).operator w + ∑ j, c j • (T.problem x u r).image j = 0 := by
  obtain ⟨h1, c, hc⟩ := hv
  refine ⟨_, hc, c, (sub_add_cancel _ _).symm, ?_⟩
  have h2 := dbarOperator_sum (B := T.potential u) (s := Finset.univ) hs c
  have h3 := dbarOperator_add (x := x) (B := T.potential u) hc.2.1 h2.1
  rw [sub_add_cancel, h1, h2.2] at h3
  exact h3.symm

/-- **A solution is known by its values** on forms that frame the equation and do not see the
variations at the punctures. -/
theorem eq_zero (hv : T.IsSolution x u r v) {Q : Fin n → (ℂ → Vec) → ℝ}
    (hQ : (T.problem x u r).IsFramedBy Q) (hQ0 : ∀ i j, Q i (T.endVariation x u j) = 0)
    (h0 : ∀ i, Q i v = 0) : v = 0 := by
  obtain ⟨h1, c, hc⟩ := hv
  have hlin i : IsLinearMap ℝ (Q i) := isLinearMap_discForm (hQ.2.1 i)
  have h2 := dbarOperator_sum (B := T.potential u) (s := Finset.univ) hs c
  have h3 := dbarOperator_sum (B := T.potential u) (s := ∅) hs c
  have h4 := dbarOperator_add (B := T.potential u) hc.2.1 h2.1
  have h5 i : Q i (∑ j, c j • T.endVariation x u j) = 0 := by
    rw [← IsLinearMap.mk'_apply (hlin i), map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, IsLinearMap.mk'_apply, hQ0, smul_zero]
  have key : (v - ∑ j, c j • T.endVariation x u j, c) = ((0 : ℂ → Vec), (0 : Fin (k * 2) → ℝ)) :=
    (hQ.2.2.2.2 0 (discTargetSpace x).zero_mem 0).unique
      ⟨hc, Prod.ext ?_ (funext fun i => ?_)⟩
      ⟨(discSectionSpace x (T.boundaryFrame u) r).zero_mem, Prod.ext ?_ (funext fun i => ?_)⟩
  · obtain ⟨h6, h7⟩ := Prod.ext_iff.1 key
    exact (sub_eq_zero.1 h6).trans (by simp [show c = 0 from h7])
  · change dbarOperator x (T.potential u) (v - ∑ j, c j • T.endVariation x u j) +
      ∑ j, c j • dbarOperator x (T.potential u) (T.endVariation x u j) = 0
    rw [← h2.2, ← h1]
    refine h4.symm.trans ?_
    rw [sub_add_cancel]
    rfl
  · change Q i (v - ∑ j, c j • T.endVariation x u j) +
      (0 : Matrix (Fin n) (Fin (k * 2)) ℝ).mulVec c i = 0
    rw [(hlin i).map_sub, h0, h5]
    simp
  · change dbarOperator x (T.potential u) 0 +
      ∑ j, (0 : Fin (k * 2) → ℝ) j • dbarOperator x (T.potential u) (T.endVariation x u j) = 0
    simpa using h3.2
  · change Q i 0 + (0 : Matrix (Fin n) (Fin (k * 2)) ℝ).mulVec 0 i = 0
    rw [(hlin i).map_zero]
    simp

end IsSolution

namespace IsPositiveFraming

variable {v : Fin n → ℂ → Vec} {Q : Fin n → (ℂ → Vec) → ℝ} (hQ : T.IsPositiveFraming x u r v Q)

include hQ

/-- The forms are linear. -/
theorem isLinearMap (i : Fin n) : IsLinearMap ℝ (Q i) :=
  isLinearMap_discForm (hQ.2.1.2.1 i)

/-- The values of the forms on combinations. -/
theorem mulVec_eq (a : Fin n → ℝ) :
    (Matrix.of fun i j => Q i (v j)).mulVec a = fun i => Q i (∑ j, a j • v j) := by
  ext i
  rw [← IsLinearMap.mk'_apply (hQ.isLinearMap i), map_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, map_smul, IsLinearMap.mk'_apply,
    smul_eq_mul, mul_comm]

/-- The fields on which a framing is positive are independent. -/
theorem linearIndependent : LinearIndependent ℝ v := by
  refine Fintype.linearIndependent_iff.2 fun a ha =>
    congrFun (Matrix.eq_zero_of_mulVec_eq_zero hQ.2.2.ne' ?_)
  rw [hQ.mulVec_eq, ha]
  exact funext fun i => (hQ.isLinearMap i).map_zero

/-- **A positive framing gives a basis** of the solutions. -/
theorem exists_eq_sum (hs : ∀ j, ContDiffOn ℝ ∞ (T.endVariation x u j) (puncturedHalf x))
    (hv : ∀ i, T.IsSolution x u r (v i)) (hw : T.IsSolution x u r w) :
    ∃ a : Fin n → ℝ, w = ∑ j, a j • v j := by
  have hdet := isUnit_iff_ne_zero.2 hQ.2.2.ne'
  refine ⟨(Matrix.of fun i j => Q i (v j))⁻¹.mulVec fun i => Q i w, sub_eq_zero.1 ?_⟩
  have h1 := hQ.mulVec_eq ((Matrix.of fun i j => Q i (v j))⁻¹.mulVec fun i => Q i w)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] at h1
  have h2 := hw.add hs ((IsSolution.sum hs (s := Finset.univ) hv
    ((Matrix.of fun i j => Q i (v j))⁻¹.mulVec fun i => Q i w)).smul hs (-1))
  rw [neg_one_smul, ← sub_eq_add_neg] at h2
  refine h2.eq_zero hs hQ.2.1 hQ.1 fun i => ?_
  rw [(hQ.isLinearMap i).map_sub, sub_eq_zero]
  exact congrFun h1 i

end IsPositiveFraming

end FramedTarget

end KnotContact

end
