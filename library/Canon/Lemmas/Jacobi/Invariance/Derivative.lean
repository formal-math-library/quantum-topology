/-
The series of configuration space integrals flows along the anomaly.
-/
import Canon.Lemmas.Jacobi.Invariance.DiagramSum
import Canon.Lemmas.Jacobi.Invariance.STUCancel
import Canon.Lemmas.Jacobi.Invariance.SeriesFlow
import Canon.Lemmas.Jacobi.Invariance.WholeComponent

/-!
# The series of configuration space integrals along an isotopy

Along an isotopy the terms of the series of configuration space integrals change by half the
change of the Gauss integral times the product of the anomaly with the series.

## Main results

* `Jacobi.Invariance.hasDerivAt_knotConfigurationTerm`
* `Jacobi.Invariance.hasDerivAt_singleChord`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space Config)

variable {t s : ℕ} {Γ : CurveFamily} {u₀ : ℝ}

/-- The derivative of the integral of one diagram. -/
theorem hasDerivAt_knotConfigurationIntegral (V : Variation Γ u₀) {D : Diagram (Fin t) (Fin s)}
    (hD : D.IsLoopFree) :
    HasDerivAt (fun u => D.knotConfigurationIntegral (Γ.curve u))
      (-∑ A : {A : Finset (Fin t ⊕ Fin s) // 2 ≤ A.card}, faceValue V D (cyclicWeight s) A.1) u₀ := by
  refine (hasDerivAt_sum_faceValue V hD (isSectorWeight_cyclicWeight Γ u₀ t s) fun F =>
    ⟨_, F.hasWeight_cyclicFaceWeight _⟩).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  exact setIntegral_knotConfigurationDomain D (Γ.curve u) _

variable (V : Variation Γ u₀)

/-- The integral of the empty diagram. -/
theorem knotConfigurationIntegral_of_empty (D : Diagram (Fin 0) (Fin 0))
    (γ : ℝ → Convergence.Space) : D.knotConfigurationIntegral γ = 1 := by
  have hd : D.knotConfigurationDomain γ = Set.univ := by
    ext c
    simp only [Set.mem_univ, iff_true]
    exact ⟨fun l => l.elim0, ⟨[], List.IsRotated.refl _, List.Pairwise.nil⟩,
      fun a => (a.elim (fun v => v.elim0) fun l => l.elim0 : _)⟩
  have hT : ∀ c, D.knotConfigurationDensity D.edgeTails γ c = 1 := fun c => by
    have : D.edgeTails = ∅ := Finset.eq_empty_of_forall_notMem fun x => by
      rcases x with ⟨v, _⟩ | l
      exacts [v.elim0, l.elim0]
    simp [Diagram.knotConfigurationDensity, Diagram.directionFormValue, this]
  simp only [Diagram.knotConfigurationIntegral, hd, hT]
  simp [MeasureTheory.measureReal_def, Measure.volume_eq_prod, volume_pi,
    ← Set.univ_prod_univ, Measure.prod_prod]

/-- The values of the pairs of a leg and a vertex. -/
def legVertexSum (φ : ClosedSpace ℝ →ₗ[ℝ] ℝ) (t s : ℕ) : ℝ :=
  (Diagram.circleNamingCount t s : ℝ)⁻¹ * ∑ D ∈ loopFree t s, φ (D.closedClass ℝ) *
    ∑ v : Fin t, ∑ l : Fin s, faceValue V D (cyclicWeight s) {Sum.inr l, Sum.inl v}

/-- The values of the pairs of neighbouring legs without chord. -/
def neighbourSum (φ : ClosedSpace ℝ →ₗ[ℝ] ℝ) (t s : ℕ) : ℝ :=
  (Diagram.circleNamingCount t s : ℝ)⁻¹ * ∑ D ∈ loopFree t s, φ (D.closedClass ℝ) *
    ∑ A ∈ neighbourPairs t s, if IsComponent D A then 0 else faceValue V D (cyclicWeight s) A

/-- **The faces at pairs with a leg cancel by STU.** -/
theorem sum_legPairs_eq_zero (φ : ClosedSpace ℝ →ₗ[ℝ] ℝ) (n : ℕ) :
    ∑ s ∈ Finset.range (2 * n + 1),
      (legVertexSum V φ (2 * n - s) s + neighbourSum V φ (2 * n - s) s) = 0 := by
  rcases n with _ | n
  · simp [legVertexSum, neighbourSum, neighbourPairs]
  have h0 : ∀ t, legVertexSum V φ t 0 = 0 := fun t => by simp [legVertexSum]
  have h0' : ∀ s, legVertexSum V φ 0 s = 0 := fun s => by simp [legVertexSum]
  have h1 : ∀ t, neighbourSum V φ t 0 = 0 ∧ neighbourSum V φ t 1 = 0 := fun t => by
    constructor <;> simp [neighbourSum, neighbourPairs]
  rw [Finset.sum_add_distrib, show 2 * (n + 1) + 1 = (2 * n + 1 + 1) + 1 by ring]
  rw [Finset.sum_range_succ, show 2 * (n + 1) - (2 * n + 1 + 1) = 0 by omega, h0', add_zero,
    Finset.sum_range_succ' _ (2 * n + 1), h0, add_zero,
    Finset.sum_range_succ' (fun s => neighbourSum V φ (2 * (n + 1) - s) s) (2 * n + 1 + 1),
    Finset.sum_range_succ' _ (2 * n + 1), (h1 _).1, (h1 _).2, add_zero, add_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hm := Finset.mem_range.1 hm
  rw [show 2 * (n + 1) - (m + 1) = 2 * (n + 1) - (m + 1 + 1) + 1 by omega]
  exact sum_stu_faceValue V φ (2 * (n + 1) - (m + 1 + 1)) m

/-- The values of all faces of the diagrams of one degree. -/
theorem sum_faceValues_eq (φ : ClosedSpace ℝ →ₗ[ℝ] ℝ) (n : ℕ) :
    (∑ s ∈ Finset.range (2 * n + 1), (Diagram.circleNamingCount (2 * n - s) s : ℝ)⁻¹ *
        ∑ D ∈ loopFree (2 * n - s) s, φ (D.closedClass ℝ) *
          ∑ A : {A : Finset (Fin (2 * n - s) ⊕ Fin s) // 2 ≤ A.card},
            faceValue V D (cyclicWeight s) A.1) =
      (∫ θ in Ico 0 (2 * Real.pi), tangentForm Γ u₀ θ) * φ (∑ i ∈ Finset.range (n + 1),
        bottTaubesAnomalyTerm ℝ i * knotConfigurationTerm ℝ (Γ.curve u₀) (n - i)) := by
  rw [← sum_components_eq V φ n, ← add_zero (∑ s ∈ Finset.range (2 * n + 1),
    (Diagram.circleNamingCount (2 * n - s) s : ℝ)⁻¹ *
      ∑ D ∈ loopFree (2 * n - s) s, φ (D.closedClass ℝ) * componentTerm V D),
    ← sum_legPairs_eq_zero V φ n, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  generalize 2 * n - s = t
  have hsplit : ∀ D ∈ loopFree t s, φ (D.closedClass ℝ) *
      ∑ A : {A : Finset (Fin t ⊕ Fin s) // 2 ≤ A.card}, faceValue V D (cyclicWeight s) A.1 =
        φ (D.closedClass ℝ) * ∑ A ∈ vertexPairs t s, faceValue V D (cyclicWeight s) A +
        φ (D.closedClass ℝ) *
          (∑ v : Fin t, ∑ l : Fin s, faceValue V D (cyclicWeight s) {Sum.inr l, Sum.inl v}) +
        φ (D.closedClass ℝ) * (∑ A ∈ neighbourPairs t s,
          if IsComponent D A then 0 else faceValue V D (cyclicWeight s) A) +
        φ (D.closedClass ℝ) * componentTerm V D := by
    intro D hD
    by_cases hl : D.IsLegLinked
    · have hfree := mem_loopFree.1 hD
      rw [← mul_add, ← mul_add, ← mul_add]
      congr 1
      refine sum_faceValue_eq V hfree (isSectorWeight_cyclicWeight Γ u₀ t s)
        exists_hasWeight_cyclicWeight hl (blockTerm V D)
        (fun A j m hm _ => faceValue_blockSet A j V hfree hm)
        (fun m hm _ => ?_) (fun S _ hlegs hne => ?_)
        fun a b hab _ h1 h2 => ?_
      · subst hm
        rw [faceValue_eq_sum_blockTerm V hfree fun l => Finset.mem_univ _]
        simp
      · obtain ⟨l, l', hll, h, h'⟩ := hlegs
        exact faceValue_eq_zero_of_not_block V hfree hll h h' fun j m hm => hne _ j m hm
      · refine faceValue_eq_zero_of_not_block V hfree hab (by simp) (by simp) fun j m hm he => ?_
        have : NeZero s := NeZero.of_pos j.pos
        have hmem : ∀ l, (l = a ∨ l = b) ↔ ((l - j : Fin s) : ℕ) < m + 2 := fun l => by
          rw [← mem_blockSet_inr (A := Finset.toLeft {Sum.inr a, Sum.inr b}), ← he]
          simp
        have hs1 : 1 % s = 1 := Nat.mod_eq_of_lt (by omega)
        have hone : (1 : Fin s).val = 1 := by
          rw [Fin.val_one']
          exact Nat.mod_eq_of_lt (by omega)
        have hj := (hmem j).2 (by simp)
        have hj1 := (hmem (j + 1)).2 (by rw [add_sub_cancel_left, hone]; omega)
        rcases hj with rfl | rfl <;> rcases hj1 with e | e
        · exact absurd (congrArg Fin.val (add_eq_left.1 e)) (by simp [hs1])
        · exact h1 (by rw [← e, add_sub_cancel_left, hone])
        · exact h2 (by rw [← e, add_sub_cancel_left, hone])
        · exact absurd (congrArg Fin.val (add_eq_left.1 e)) (by simp [hs1])
    · simp [Diagram.closedClass, hl]
  rw [Finset.sum_congr rfl hsplit]
  simp only [Finset.sum_add_distrib, sum_vertexPairs_eq_zero V φ, zero_add, legVertexSum,
    neighbourSum, mul_add]
  ring

theorem hasDerivAt_linear_knotConfigurationTerm (φ : ClosedSpace ℝ →ₗ[ℝ] ℝ) (n : ℕ) :
    HasDerivAt (fun u => φ (knotConfigurationTerm ℝ (Γ.curve u) n))
      (-(∫ θ in Ico 0 (2 * Real.pi), tangentForm Γ u₀ θ) * φ (∑ i ∈ Finset.range (n + 1),
        bottTaubesAnomalyTerm ℝ i * knotConfigurationTerm ℝ (Γ.curve u₀) (n - i))) u₀ := by
  obtain ⟨V⟩ := nonempty_variation Γ u₀
  rw [neg_mul, ← sum_faceValues_eq V φ n, ← Finset.sum_neg_distrib]
  simp only [knotConfigurationTerm, finsum_mem_isLoopFree, map_sum, map_smul, smul_eq_mul,
    Algebra.algebraMap_self, RingHom.id_apply]
  refine HasDerivAt.fun_sum fun s _ => ?_
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  refine (HasDerivAt.fun_sum fun D hD => ?_).const_mul _
  exact ((hasDerivAt_knotConfigurationIntegral V (mem_loopFree.1 hD)).mul_const _).congr_deriv
    (by ring)

/-- The derivative of the Gauss integral. -/
theorem hasDerivAt_singleChord :
    HasDerivAt (fun u => Diagram.singleChord.knotConfigurationIntegral (Γ.curve u))
      (-2 * ∫ θ in Ico 0 (2 * Real.pi), tangentForm Γ u₀ θ) u₀ := by
  obtain ⟨V⟩ := nonempty_variation Γ u₀
  have hfree := Diagram.isLoopFree_singleChord
  refine (hasDerivAt_knotConfigurationIntegral V hfree).congr_deriv ?_
  rw [Fintype.sum_eq_single ⟨Finset.univ, by simp⟩ fun A hA => ?_,
    faceValue_eq_sum_blockTerm (m := 0) V hfree fun l => Finset.mem_univ _,
    show Finset.toLeft (Finset.univ : Finset (Fin 0 ⊕ Fin 2)) = Finset.univ from Subsingleton.elim _ _]
  · have hterm : ∀ j : Fin 2, blockTerm V Diagram.singleChord Finset.univ j 0 =
        ∫ θ in Ico 0 (2 * Real.pi), tangentForm Γ u₀ θ := fun j => by
      have hcomp : IsComponent Diagram.singleChord
          (blockSet (Finset.univ.map (Function.Embedding.inl.trans
            (Equiv.sumEmpty (Fin 0) (Fin 0)).toEmbedding)) j 2) := by
        rw [Subsingleton.elim (Finset.univ.map _) Finset.univ, blockSet_univ]
        refine ⟨fun _ _ => Finset.mem_univ _, ⟨Sum.inr 0, Finset.mem_univ _⟩, ?_⟩
        have h01 : Diagram.singleChord.Linked (Sum.inr 0) (Sum.inr 1) :=
          Diagram.singleChord.linked_pair (Sum.inr 0)
        rintro (⟨v, hv⟩ | a) - (⟨w, hw⟩ | b) -
        · omega
        · omega
        · omega
        fin_cases a <;> fin_cases b
        exacts [Diagram.Linked.refl _ _, h01, h01.symm, Diagram.Linked.refl _ _]
      obtain ⟨D₁, D₂, hD⟩ := exists_insertBlock (s₂ := 0) (Equiv.sumEmpty (Fin 0) (Fin 0)) j rfl hcomp
      rw [Subsingleton.elim (Finset.univ : Finset (Fin 0)) (Finset.univ.map
        (Function.Embedding.inl.trans (Equiv.sumEmpty (Fin 0) (Fin 0)).toEmbedding)), ← hD]
      have hlf := (isLoopFree_insertBlock _ _).1 (hD.symm ▸ hfree)
      rw [blockTerm_insertBlock j V rfl _ hlf.1 hlf.2, D₁.eq_singleChord,
        Diagram.anomalyIntegral_singleChord, one_mul, gapIntegral_of_no_legs,
        knotConfigurationIntegral_of_empty, mul_one]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · refine absurd (Subtype.ext (Finset.eq_univ_of_card _ ?_)) hA
    have := A.2
    have := A.1.card_le_univ
    simp at this ⊢
    omega

/-- **The terms of the series flow along half the anomaly, at the rate of the Gauss integral.** -/
theorem hasDerivAt_knotConfigurationTerm (φ : ClosedSpace ℝ →ₗ[ℝ] ℝ) (n : ℕ) :
    HasDerivAt (fun u => φ (knotConfigurationTerm ℝ (Γ.curve u) n))
      (-2 * (∫ θ in Ico 0 (2 * Real.pi), tangentForm Γ u₀ θ) * φ (∑ i ∈ Finset.range (n + 1),
        ((1 / 2 : ℝ) • bottTaubesAnomalyTerm ℝ i) *
          knotConfigurationTerm ℝ (Γ.curve u₀) (n - i))) u₀ := by
  refine (hasDerivAt_linear_knotConfigurationTerm φ n).congr_deriv ?_
  simp only [smul_mul_assoc, ← Finset.smul_sum, map_smul, smul_eq_mul]
  ring

end Jacobi.Invariance
