/-
The signature of a triple with a handle.
-/
import Canon.Lemmas.FurtherTheory.TwoHandle.Signature
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.PeriodicSplit
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Triple
import Canon.Lemmas.Inertia.Gram

/-!
# The signature of a triple with a handle

The periodic domains of a pointed triple to which the three circles of a handle are added are glued
from those of the triple and those of the three circles on the torus, and their intersection
numbers add.  So the intersection form is an orthogonal sum and the signature a sum.

## Main results

* `FloerAnalysis.isTripleSignature_of_fintype`: the signature from any finite spanning family.
* `FloerTheory.AbsoluteGrading.IsHandleSetting.hasIntersectionPairing`: intersection numbers add.
* `FloerTheory.AbsoluteGrading.IsHandleSetting.isTripleSignature`: signatures add.
-/

open Set FloerAnalysis FloerAnalysis.Stab HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis

/-- The signature from a spanning family with any finite index type. -/
theorem isTripleSignature_of_fintype {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : ι → S → ℤ} {M : Matrix ι ι ℤ}
    (hP : ∀ i, IsTriplyPeriodicDomain a b c z (P i))
    (hspan : ∀ R, IsTriplyPeriodicDomain a b c z R →
      ∃ (m : ℤ) (r : ι → ℤ), m ≠ 0 ∧ ∀ p ∈ offTriple a b c, m * R p = ∑ i, r i * P i p)
    (hM : ∀ i j, HasIntersectionPairing a b c z (P i) (P j) (M i j)) :
    IsTripleSignature a b c z (M.map (Int.cast : ℤ → ℝ)).signature := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨_, P ∘ e, M.submatrix e e, fun i => hP _, fun R hR => ?_, fun i j => hM _ _,
    (Matrix.signature_submatrix_equiv e (M.map Int.cast)).symm⟩
  obtain ⟨m, r, hm, hr⟩ := hspan R hR
  exact ⟨m, r ∘ e, hm, fun p hp => (hr p hp).trans (e.sum_comp fun i => r i * P i p).symm⟩

end FloerAnalysis

namespace FloerTheory.AbsoluteGrading.IsHandleSetting

variable {D : PointedDiagram} {C : BoundaryCoordinates D.Surface 1} {z : D.Surface}
  {a b c : Fin D.d → Circle → D.Surface} {δ : Fin 3 → Circle → AngleTorus}
  (h : IsHandleSetting C z a b c δ)
include h

/-- **Intersection numbers add** under gluing at a handle. -/
theorem hasIntersectionPairing {P P' : D.Surface → ℤ} {R R' : AngleTorus → ℤ} {q r : ℤ}
    (hP : HasIntersectionPairing a b c z P P' q)
    (hR : HasIntersectionPairing (fun _ : Fin 1 => δ 0) (fun _ => δ 1) (fun _ => δ 2) torusCenter
      R R' r) :
    HasIntersectionPairing (modelCircles D C a (δ 0)) (modelCircles D C b (δ 1))
      (modelCircles D C c (δ 2)) (oldMap C z) (handleDomain C P R) (handleDomain C P' R')
      (q + r) := by
  obtain ⟨ja, jb, jc, ja', jb', jc', h₁, h₂, rfl⟩ := hP
  obtain ⟨ka, kb, kc, ka', kb', kc', h₃, h₄, rfl⟩ := hR
  refine ⟨_, _, _, _, _, _, hasPeriodicBoundary_handleDomain h h₁ h₃,
    hasPeriodicBoundary_handleDomain h h₂ h₄, ?_⟩
  have hb := fun i t => (h.mem_source i t).2.1
  have hc := fun i t => (h.mem_source i t).2.2
  have e1 : ∀ i j, algebraicIntersection (oldMap C ∘ b i) (oldMap C ∘ c j) =
      algebraicIntersection (b i) (c j) := fun i j => algebraicIntersection_oldMap (hb i) (hc j)
  have e2 : ∀ i, algebraicIntersection (oldMap C ∘ b i) (newMap C ∘ δ 2) = 0 := fun i =>
    (algebraicIntersection_mixed h.target (hb i) (h.handle.notMem 2)).1
  have e3 : ∀ i, algebraicIntersection (newMap C ∘ δ 1) (oldMap C ∘ c i) = 0 := fun i =>
    (algebraicIntersection_mixed h.target (hc i) (h.handle.notMem 1)).2
  have e4 := algebraicIntersection_newMap h.target (h.handle.notMem 1) (h.handle.notMem 2)
  simp only [Fin.sum_univ_castSucc, modelCircles, Fin.snoc_castSucc, Fin.snoc_last, e1, e2, e3, e4]
  simp

omit h in
/-- The points off the sums are those off the old circles and those off the circles of the
handle. -/
theorem mem_offTriple {q : ModelSurface C} (hq : q ∈ offTriple (modelCircles D C a (δ 0))
      (modelCircles D C b (δ 1)) (modelCircles D C c (δ 2))) :
    (∃ p ∈ offTriple a b c, p ∈ (oldMap C).source ∧ oldMap C p = q) ∨
      ∃ y ∈ offTriple (fun _ : Fin 1 => δ 0) (fun _ => δ 1) (fun _ => δ 2),
        y ∈ (newMap C).source ∧ newMap C y = q := by
  simp only [offTriple, circleSet_modelCircles, mem_compl_iff, mem_union, not_or] at hq
  obtain ⟨⟨⟨ha, ha'⟩, hb, hb'⟩, hc, hc'⟩ := hq
  rcases mem_oldMap_target_or C q with ht | ht
  · refine Or.inl ⟨(oldMap C).symm q, ?_, (oldMap C).map_target ht, (oldMap C).right_inv ht⟩
    rintro ((hp | hp) | hp)
    exacts [ha ⟨_, hp, (oldMap C).right_inv ht⟩, hb ⟨_, hp, (oldMap C).right_inv ht⟩,
      hc ⟨_, hp, (oldMap C).right_inv ht⟩]
  · refine Or.inr ⟨(newMap C).symm q, ?_, (newMap C).map_target ht, (newMap C).right_inv ht⟩
    simp only [offTriple, circleSet, iUnion_const]
    rintro ((hp | hp) | hp)
    exacts [ha' ⟨_, hp, (newMap C).right_inv ht⟩, hb' ⟨_, hp, (newMap C).right_inv ht⟩,
      hc' ⟨_, hp, (newMap C).right_inv ht⟩]

/-- **Signatures add** under gluing at a handle. -/
theorem isTripleSignature {σ τ : ℤ} (hσ : IsTripleSignature a b c z σ)
    (hτ : IsTripleSignature (fun _ : Fin 1 => δ 0) (fun _ => δ 1) (fun _ => δ 2) torusCenter τ) :
    IsTripleSignature (modelCircles D C a (δ 0)) (modelCircles D C b (δ 1))
      (modelCircles D C c (δ 2)) (oldMap C z) (σ + τ) := by
  obtain ⟨N, P, M, hP, hspan, hM, rfl⟩ := hσ
  obtain ⟨N', R, M', hR, hspan', hM', rfl⟩ := hτ
  have hzero : ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
      (a b c : Fin d → Circle → S) (z : S), HasPeriodicBoundary a b c z 0 0 0 0 := fun a b c z =>
    ⟨fun _ _ _ _ => rfl, rfl, fun _ _ _ => Filter.Eventually.of_forall fun _ => sub_self _,
      fun _ _ _ => Filter.Eventually.of_forall fun _ => sub_self _,
      fun _ _ _ => Filter.Eventually.of_forall fun _ => sub_self _⟩
  have hleft : ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
      {a b c : Fin d → Circle → S} {z : S} {P : S → ℤ}, IsTriplyPeriodicDomain a b c z P →
      HasIntersectionPairing a b c z P 0 0 ∧ HasIntersectionPairing a b c z 0 P 0 :=
    fun ⟨ja, jb, jc, hP⟩ => ⟨⟨_, _, _, _, _, _, hP, hzero _ _ _ _, by simp⟩,
      ⟨_, _, _, _, _, _, hzero _ _ _ _, hP, by simp⟩⟩
  have h00 : HasIntersectionPairing a b c z 0 0 0 := (hleft ⟨_, _, _, hzero a b c z⟩).1
  have key := isTripleSignature_of_fintype (a := modelCircles D C a (δ 0))
    (b := modelCircles D C b (δ 1)) (c := modelCircles D C c (δ 2)) (z := oldMap C z)
    (P := Sum.elim (fun i => handleDomain C (P i) 0) fun j => handleDomain C 0 (R j))
    (M := Matrix.fromBlocks M 0 0 M') ?_ ?_ ?_
  · rw [Matrix.fromBlocks_map, Matrix.map_zero _ Int.cast_zero,
      Matrix.map_zero _ Int.cast_zero] at key
    convert key using 1
    simp only [Matrix.signature, Matrix.posInertia_fromBlocks_zero,
      Matrix.negInertia_fromBlocks_zero]
    push_cast
    ring
  · rintro (i | j)
    · obtain ⟨_, _, _, hi⟩ := hP i
      exact ⟨_, _, _, hasPeriodicBoundary_handleDomain h hi (hzero _ _ _ _)⟩
    · obtain ⟨_, _, _, hj⟩ := hR j
      exact ⟨_, _, _, hasPeriodicBoundary_handleDomain h (hzero _ _ _ _) hj⟩
  · rintro Q ⟨ja, jb, jc, hQ⟩
    obtain ⟨P', R', hP', hR', heq⟩ := h.exists_split hQ
    obtain ⟨m, r, hm, hr⟩ := hspan P' ⟨_, _, _, hP'⟩
    obtain ⟨m', r', hm', hr'⟩ := hspan' R' ⟨_, _, _, hR'⟩
    refine ⟨m * m', Sum.elim (m' • r) (m • r'), mul_ne_zero hm hm', fun q hq => ?_⟩
    rw [heq hq, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    have hdisc : ∀ {P : D.Surface → ℤ}, IsTriplyPeriodicDomain a b c z P →
        ∀ p ∈ (C.coord 0).source, P p = P (C.point 0) := fun ⟨_, _, _, hP⟩ p hp =>
      (h.eq_zero hP hp).trans (h.eq_zero hP (C.point_mem 0)).symm
    have hpunc : ∀ {R : AngleTorus → ℤ}, IsTriplyPeriodicDomain (fun _ : Fin 1 => δ 0)
        (fun _ => δ 1) (fun _ => δ 2) torusCenter R →
        ∀ y ∈ (torusCoordinates.coord 0).source, R y = 0 := fun ⟨_, _, _, hR⟩ y hy =>
      h.handle.eq_zero hR hy
    have hzd : ∀ {P : D.Surface → ℤ}, IsTriplyPeriodicDomain a b c z P → P (C.point 0) = 0 :=
      fun ⟨_, _, _, hP⟩ => h.eq_zero hP (C.point_mem 0)
    have h0 := hzero a b c z
    have h0' := hzero (fun _ : Fin 1 => δ 0) (fun _ => δ 1) (fun _ => δ 2) torusCenter
    have hPR := And.intro (⟨_, _, _, hP'⟩ : IsTriplyPeriodicDomain a b c z P')
      (⟨_, _, _, hR'⟩ : IsTriplyPeriodicDomain (fun _ : Fin 1 => δ 0) (fun _ => δ 1) (fun _ => δ 2)
        torusCenter R')
    rcases mem_offTriple hq with ⟨p, hp, hps, rfl⟩ | ⟨y, hy, hys, rfl⟩
    · simp only [handleDomain_oldMap (hdisc hPR.1) (hpunc hPR.2) hps,
        fun i => handleDomain_oldMap (hdisc (hP i)) (hpunc ⟨_, _, _, h0'⟩) hps,
        fun j => handleDomain_oldMap (hdisc ⟨_, _, _, h0⟩) (hpunc (hR j)) hps, Pi.zero_apply,
        mul_zero, Finset.sum_const_zero, add_zero, mul_assoc, ← Finset.mul_sum, ← hr p hp]
      ring
    · simp only [handleDomain_newMap (hdisc hPR.1) (hpunc hPR.2) hys,
        fun i => handleDomain_newMap (hdisc (hP i)) (hpunc ⟨_, _, _, h0'⟩) hys,
        fun j => handleDomain_newMap (hdisc ⟨_, _, _, h0⟩) (hpunc (hR j)) hys, Pi.zero_apply,
        hzd hPR.1, fun i => hzd (hP i), add_zero, zero_add, mul_zero, Finset.sum_const_zero,
        mul_assoc, ← Finset.mul_sum, ← hr' y hy]
  · rintro (i | i) (j | j)
    · simpa using h.hasIntersectionPairing (hM i j) (hleft ⟨_, _, _, hzero _ _ _ _⟩).1
    · simpa using h.hasIntersectionPairing (hleft (hP i)).1 (hleft (hR j)).2
    · simpa using h.hasIntersectionPairing (hleft (hP j)).2 (hleft (hR i)).1
    · simpa using h.hasIntersectionPairing h00 (hM' i j)

end FloerTheory.AbsoluteGrading.IsHandleSetting

end
