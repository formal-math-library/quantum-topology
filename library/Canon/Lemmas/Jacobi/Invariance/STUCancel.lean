/-
The faces at pairs with a leg cancel by STU.
-/
import Canon.Lemmas.Jacobi.Invariance.FaceSum
import Canon.Lemmas.Jacobi.Invariance.LegPairValue
import Canon.Lemmas.Jacobi.Invariance.LegVertexValue

/-!
# The faces cancelled by STU

Where a vertex runs into a leg the diagrams are those with two neighbouring legs merged, and the
value is minus that of the face where these legs run together.  STU and the exchange of the two
legs, which changes the sign of the latter, make the sum over the diagrams vanish.

## Main results

* `Jacobi.Invariance.sum_stu_faceValue`

This file contains lemmas and auxiliary definitions only.
-/

open Set MeasureTheory
open scoped Classical

noncomputable section

namespace Jacobi.Invariance

open Diagram TangleDiagram
open Convergence (Config)

variable {t m : ℕ} {Γ : CurveFamily} {u₀ : ℝ} (V : Variation Γ u₀)

/-- The diagrams without small loop and without chord from `q` to the leg before it. -/
def stuSources (t : ℕ) {m : ℕ} (q : Fin (m + 2)) : Finset (Diagram (Fin t) (Fin (m + 2))) :=
  (loopFree t (m + 2)).filter fun R => R.pair (Sum.inr (q - 1)) ≠ Sum.inr q

theorem mem_stuSources {q : Fin (m + 2)} {R : Diagram (Fin t) (Fin (m + 2))} :
    R ∈ stuSources t q ↔ R.IsLoopFree ∧ R.pair (Sum.inr (q - 1)) ≠ Sum.inr q := by
  simp [stuSources]

/-- The exchange of two neighbouring legs. -/
def exchange (q : Fin (m + 2)) (R : Diagram (Fin t) (Fin (m + 2))) :
    Diagram (Fin t) (Fin (m + 2)) :=
  R.conj (Equiv.swap (Sum.inr (q - 1)) (Sum.inr q))

theorem exchange_eq_map (q : Fin (m + 2)) (R : Diagram (Fin t) (Fin (m + 2))) :
    exchange q R = R.map (halfEdgeEquiv (Equiv.refl _) (Equiv.swap (q - 1) q)) := by
  refine congrArg (fun e => R.map e) (Equiv.ext fun z => ?_)
  rcases z with ⟨x, j⟩ | a
  · simp [Equiv.swap_apply_of_ne_of_ne]
  · simp [halfEdgeEquiv, Equiv.swap_apply_def]
    split_ifs <;> rfl

theorem exchange_exchange (q : Fin (m + 2)) (R : Diagram (Fin t) (Fin (m + 2))) :
    exchange q (exchange q R) = R := by
  rw [exchange, exchange, ← conj_mul, Equiv.swap_mul_self, conj_one]

theorem exchange_mem {q : Fin (m + 2)} {R : Diagram (Fin t) (Fin (m + 2))}
    (hR : R ∈ stuSources t q) : exchange q R ∈ stuSources t q := by
  obtain ⟨h1, h2⟩ := mem_stuSources.1 hR
  refine mem_stuSources.2 ⟨?_, fun e => h2 ?_⟩
  · rw [exchange_eq_map]
    exact (isLoopFree_rename_iff _ _ R).2 h1
  · rw [exchange, show (Sum.inr (q - 1) : HalfEdge (Fin t) (Fin (m + 2))) =
        Equiv.swap (Sum.inr (q - 1)) (Sum.inr q) (Sum.inr q) from (Equiv.swap_apply_right _ _).symm,
      Equiv.swap_apply_right] at e
    have h3 := map_pair_apply (Equiv.swap (Sum.inr (q - 1)) (Sum.inr q)) R (Sum.inr q)
    rw [Equiv.swap_apply_right] at h3
    rw [conj] at e
    rw [e] at h3
    have h4 : R.pair (Sum.inr q) = Sum.inr (q - 1) :=
      (Equiv.swap (Sum.inr (q - 1)) (Sum.inr q)).injective (by
        rw [← h3, Equiv.swap_apply_left])
    rw [← h4, R.pair_pair]

/-- **The exchange of the two legs changes the sign of their face.** -/
theorem faceValue_exchange {q : Fin (m + 2)} {R : Diagram (Fin t) (Fin (m + 2))}
    (hR : R ∈ stuSources t q) :
    faceValue V (exchange q R) (cyclicWeight (m + 2)) (Face.legPair q).A =
      -faceValue V R (cyclicWeight (m + 2)) (Face.legPair q).A := by
  obtain ⟨h1, h2⟩ := mem_stuSources.1 hR
  obtain ⟨h1', -⟩ := mem_stuSources.1 (exchange_mem hR)
  set F : Face t (m + 2) := Face.legPair q
  obtain ⟨w, hw⟩ : F.moving.Nonempty :=
    ⟨Sum.inr q, (Face.mem_legPair_moving q).2 rfl⟩
  have hq := isSectorWeight_cyclicWeight Γ u₀ t (m + 2)
  rw [faceValue_eq V h1' hq F (Face.isGauge_screen hw) (F.hasWeight_cyclicFaceWeight _)
      (isEdgeDirection_edgeTails _),
    faceValue_eq V h1 hq F (Face.isGauge_screen hw) (F.hasWeight_cyclicFaceWeight _)
      (isEdgeDirection_edgeTails _), ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
  have hd := F.density_conj (V := V) R (Equiv.swap (Sum.inr (q - 1)) (Sum.inr q))
    (isEdgeDirection_edgeTails R) (isEdgeDirection_edgeTails (exchange q R))
    (fun h => by
      rcases eq_or_ne h (Sum.inr (q - 1)) with rfl | ha
      · simp [F, Face.mem_legPair, vertexOf]
      rcases eq_or_ne h (Sum.inr q) with rfl | hb
      · simp [F, Face.mem_legPair, vertexOf]
      rw [Equiv.swap_apply_of_ne_of_ne ha hb])
    (fun h hh => by
      have hcases : h = Sum.inr (q - 1) ∨ h = Sum.inr q := by
        by_contra hn
        rw [not_or] at hn
        exact hh (Equiv.swap_apply_of_ne_of_ne hn.1 hn.2)
      have hleg : ∀ (z : HalfEdge (Fin t) (Fin (m + 2))) a, vertexOf z = Sum.inr a → z = Sum.inr a :=
        fun z a hz => by
          rcases z with ⟨x, k⟩ | x
          · exact absurd hz Sum.inl_ne_inr
          · exact congrArg Sum.inr (Sum.inr_injective hz)
      refine ⟨by rcases hcases with rfl | rfl <;> simp [F, Face.mem_legPair, vertexOf], fun hin => ?_⟩
      rcases (Face.mem_legPair q).1 hin with e | e <;> have e := hleg _ _ e <;>
        rcases hcases with rfl | rfl
      · exact R.pair_ne _ e
      · exact h2 (by rw [← e, R.pair_pair])
      · exact h2 e
      · exact R.pair_ne _ e)
    (fun c => Real.log ‖F.screen (Γ.curve u₀) c w‖) c
  rw [show Equiv.Perm.sign (Equiv.swap (Sum.inr (q - 1) : HalfEdge (Fin t) (Fin (m + 2)))
      (Sum.inr q)) = -1 from Equiv.Perm.sign_swap (by simp)] at hd
  show F.cyclicFaceWeight c * _ = _
  erw [hd]
  simp

/-- A function whose sign the exchange changes sums, against a difference, to twice its sum. -/
theorem sum_sub_exchange {q : Fin (m + 2)} (a b : Diagram (Fin t) (Fin (m + 2)) → ℝ)
    (hb : ∀ R ∈ stuSources t q, b (exchange q R) = -b R) :
    ∑ R ∈ stuSources t q, (a R - a (exchange q R)) * b R =
      2 * ∑ R ∈ stuSources t q, a R * b R := by
  have h : ∑ R ∈ stuSources t q, a (exchange q R) * b R =
      -∑ R ∈ stuSources t q, a R * b R := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (exchange q) (exchange q) (fun R hR => exchange_mem hR)
      (fun R hR => exchange_mem hR) (fun R _ => exchange_exchange q R)
      (fun R _ => exchange_exchange q R) fun R hR => ?_
    rw [hb R hR]
    ring
  simp only [sub_mul, Finset.sum_sub_distrib, h]
  ring

variable (φ : ClosedSpace ℝ →ₗ[ℝ] ℝ)

/-- The values of the faces of a slot of a vertex and a leg, by the merged diagrams. -/
theorem sum_slot_leg (v : Fin (t + 1)) (i : Fin 3) (q : Fin (m + 2)) (l : Fin (m + 1)) :
    ∑ D ∈ (loopFree (t + 1) (m + 1)).filter (fun D => D.pair (Sum.inr l) = Sum.inl (v, i)),
        φ (D.closedClass ℝ) * faceValue V D (cyclicWeight (m + 1)) {Sum.inr l, Sum.inl v} =
      -∑ R ∈ stuSources t q, (φ (R.closedClass ℝ) - φ ((exchange q R).closedClass ℝ)) *
        mergedIntegral q l V R := by
  rw [← Finset.sum_neg_distrib, Finset.sum_bij (fun R _ => stuDiagram v i q l R)
    (t := (loopFree (t + 1) (m + 1)).filter fun D => D.pair (Sum.inr l) = Sum.inl (v, i))
    (g := fun D => φ (D.closedClass ℝ) *
      faceValue V D (cyclicWeight (m + 1)) {Sum.inr l, Sum.inl v})]
  · exact fun R hR => Finset.mem_filter.2 ⟨mem_loopFree.2
      ((isLoopFree_stuDiagram_iff v i q l R).2 (mem_stuSources.1 hR)),
      stuDiagram_pair_leg v i q l R⟩
  · exact fun R _ R' _ h => stuDiagram_injective v i q l h
  · intro D hD
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hD
    obtain ⟨R, rfl⟩ := exists_stuDiagram_eq v i q l h2
    exact ⟨R, mem_stuSources.2 ((isLoopFree_stuDiagram_iff v i q l R).1 (mem_loopFree.1 h1)), rfl⟩
  · intro R hR
    obtain ⟨h1, h2⟩ := mem_stuSources.1 hR
    rw [closedClass_stuDiagram, map_sub, show ({Sum.inr l, Sum.inl v} : Finset _) =
      (Face.legVertex v l).A from rfl, faceValue_legVertex v l q V i h1 h2]
    exact (mul_neg _ _).symm

/-- The values of the faces at a vertex and a leg, by the slots that meet the leg. -/
theorem sum_vertex_leg (v : Fin (t + 1)) (l : Fin (m + 1)) :
    ∑ D ∈ loopFree (t + 1) (m + 1), φ (D.closedClass ℝ) *
        faceValue V D (cyclicWeight (m + 1)) {Sum.inr l, Sum.inl v} =
      ∑ i : Fin 3, ∑ D ∈ (loopFree (t + 1) (m + 1)).filter
        (fun D => D.pair (Sum.inr l) = Sum.inl (v, i)),
          φ (D.closedClass ℝ) * faceValue V D (cyclicWeight (m + 1)) {Sum.inr l, Sum.inl v} := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D hD => ?_
  by_cases h : vertexOf (D.pair (Sum.inr l)) = Sum.inl v
  · rcases hp : D.pair (Sum.inr l) with ⟨w, i⟩ | a
    · obtain rfl : w = v := by simpa [hp, vertexOf] using h
      simp
    · simp [hp, vertexOf] at h
  · rw [faceValue_eq_zero_of_leg_vertex V (mem_loopFree.1 hD)
      (isSectorWeight_cyclicWeight Γ u₀ _ _)
      (fun F => ⟨F.cyclicFaceWeight, F.hasWeight_cyclicFaceWeight _,
        fun _ _ e => F.cyclicFaceWeight_congr e⟩) h]
    simp

theorem legPair_inj (hm : 1 ≤ m) {q q' : Fin (m + 2)}
    (h : (Face.legPair (t := t) q).A = (Face.legPair q').A) : q = q' := by
  have h1 : q = q' - 1 ∨ q = q' :=
    ((Face.mem_legPair (t := t) q').1 (h ▸ (Face.mem_legPair q).2 (Or.inr rfl))).imp
      (fun e => Sum.inr_injective e) fun e => Sum.inr_injective e
  have h2 : q' = q - 1 ∨ q' = q :=
    ((Face.mem_legPair (t := t) q).1 (h.symm ▸ (Face.mem_legPair q').2 (Or.inr rfl))).imp
      (fun e => Sum.inr_injective e) fun e => Sum.inr_injective e
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · have h3 : (1 : Fin (m + 2)) + 1 = 0 := by
        have e : q' - 1 - 1 = q' := by rw [← h1, ← h2]
        rw [sub_sub, sub_eq_self] at e
        exact e
      have h4 := congrArg Fin.val h3
      rw [Fin.val_add] at h4
      simp [Nat.mod_eq_of_lt (show 2 < m + 2 by omega)] at h4
    · exact h2.symm
  · exact h1

theorem neighbourPairs_eq_image (t m : ℕ) :
    neighbourPairs t (m + 2) = Finset.univ.image fun q => (Face.legPair (t := t) q).A := by
  ext A
  simp only [neighbourPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨a, b, -, h, rfl⟩
    have hb : b - a = 1 := Fin.ext (h.trans (by simp))
    exact ⟨b, by simp [Face.legPair, ← hb]⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q - 1, q, sub_one_ne q, by simp, rfl⟩

/-- A pair of legs is a component exactly when a chord joins them. -/
theorem isComponent_legPair_iff (q : Fin (m + 2)) (R : Diagram (Fin t) (Fin (m + 2))) :
    IsComponent R (Face.legPair q).A ↔ R.pair (Sum.inr (q - 1)) = Sum.inr q := by
  constructor
  · intro h
    have hin := h.1 (Sum.inr (q - 1)) ((Face.mem_legPair q).2 (Or.inl rfl))
    rcases hp : R.pair (Sum.inr (q - 1)) with ⟨x, j⟩ | a
    · rw [hp] at hin
      simp [Face.mem_legPair, vertexOf] at hin
    · rw [hp] at hin
      have hin : a = q - 1 ∨ a = q := by simpa [Face.mem_legPair, vertexOf] using hin
      rcases hin with rfl | rfl
      · exact absurd hp (R.pair_ne _)
      · rfl
  · intro h
    have h' : R.pair (Sum.inr q) = Sum.inr (q - 1) := by rw [← h, R.pair_pair]
    have hl : R.Linked (Sum.inr (q - 1)) (Sum.inr q) := by
      simpa [h, vertexOf] using R.linked_pair (Sum.inr (q - 1))
    refine ⟨?_, ⟨Sum.inr q, (Face.mem_legPair q).2 (Or.inr rfl)⟩, fun a ha b hb => ?_⟩
    · rintro (⟨x, j⟩ | a) ha <;> simp [Face.mem_legPair, vertexOf] at ha
      rcases ha with rfl | rfl <;> simp [h, h', Face.mem_legPair, vertexOf]
    · rcases (Face.mem_legPair q).1 ha with rfl | rfl <;>
        rcases (Face.mem_legPair q).1 hb with rfl | rfl
      exacts [Linked.refl R _, hl, hl.symm, Linked.refl R _]

/-- The values of a neighbouring pair, over the diagrams without chord on it. -/
theorem sum_neighbour (q : Fin (m + 2)) :
    (∑ D ∈ loopFree t (m + 2), φ (D.closedClass ℝ) *
      if IsComponent D (Face.legPair q).A then 0
        else faceValue V D (cyclicWeight (m + 2)) (Face.legPair q).A) =
      ∑ R ∈ stuSources t q,
        φ (R.closedClass ℝ) * faceValue V R (cyclicWeight (m + 2)) (Face.legPair q).A := by
  rw [stuSources, Finset.sum_filter]
  refine Finset.sum_congr rfl fun D _ => ?_
  by_cases h : D.pair (Sum.inr (q - 1)) = Sum.inr q
  · simp [h, (isComponent_legPair_iff q D).2 h]
  · simp [h, (isComponent_legPair_iff q D).not.2 h]

/-- **The faces at pairs with a leg cancel by STU.** -/
theorem sum_stu_faceValue (t m : ℕ) :
    (circleNamingCount (t + 1) (m + 1) : ℝ)⁻¹ * (∑ D ∈ loopFree (t + 1) (m + 1),
      φ (D.closedClass ℝ) * ∑ v : Fin (t + 1), ∑ l : Fin (m + 1),
        faceValue V D (cyclicWeight (m + 1)) {Sum.inr l, Sum.inl v}) +
    (circleNamingCount t (m + 2) : ℝ)⁻¹ * (∑ D ∈ loopFree t (m + 2),
      φ (D.closedClass ℝ) * ∑ A ∈ neighbourPairs t (m + 2),
        if IsComponent D A then 0 else faceValue V D (cyclicWeight (m + 2)) A) = 0 := by
  set S : Fin (m + 2) → ℝ := fun q => ∑ R ∈ stuSources t q,
    φ (R.closedClass ℝ) * faceValue V R (cyclicWeight (m + 2)) (Face.legPair q).A with hS
  set T : ℝ := ∑ D ∈ loopFree (t + 1) (m + 1),
    φ (D.closedClass ℝ) * ∑ v : Fin (t + 1), ∑ l : Fin (m + 1),
      faceValue V D (cyclicWeight (m + 1)) {Sum.inr l, Sum.inl v}
  have hT : T = ∑ v : Fin (t + 1), ∑ l : Fin (m + 1), ∑ i : Fin 3,
      ∑ D ∈ (loopFree (t + 1) (m + 1)).filter (fun D => D.pair (Sum.inr l) = Sum.inl (v, i)),
        φ (D.closedClass ℝ) * faceValue V D (cyclicWeight (m + 1)) {Sum.inr l, Sum.inl v} := by
    simp only [T, Finset.mul_sum, ← sum_vertex_leg]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_comm
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hclass : ∀ (q : Fin 2) (R : Diagram (Fin t) (Fin 2)),
        (exchange q R).closedClass ℝ = R.closedClass ℝ := fun q R => by
      rw [exchange_eq_map]
      refine closedClass_rename ℝ ?_ R
      fin_cases q <;> decide
    have hT0 : T = 0 := by
      rw [hT]
      refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun l _ =>
        Finset.sum_eq_zero fun i _ => ?_
      simp [sum_slot_leg V φ v i 1 l, hclass]
    have hN : ∀ A ∈ neighbourPairs t 2, ∑ D ∈ loopFree t 2, φ (D.closedClass ℝ) *
        (if IsComponent D A then 0 else faceValue V D (cyclicWeight 2) A) = 0 := fun A hA => by
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 (neighbourPairs_eq_image t 0 ▸ hA)
      rw [sum_neighbour]
      have h := sum_sub_exchange (t := t) (q := q) (fun R => φ (R.closedClass ℝ))
        (fun R => faceValue V R (cyclicWeight 2) (Face.legPair q).A)
        (fun R hR => faceValue_exchange V hR)
      simp only [hclass, sub_self, zero_mul, Finset.sum_const_zero] at h
      exact ((mul_eq_zero.1 h.symm).resolve_left two_ne_zero)
    simp only [hT0, mul_zero, zero_add, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun A hA => ?_
    rw [← Finset.mul_sum, hN A hA, mul_zero]
  · have hTq : ∀ q, T = -(6 * ((t : ℝ) + 1) * ((m : ℝ) + 1)) * S q := fun q => by
      have hslot : ∀ (v : Fin (t + 1)) (l : Fin (m + 1)) (i : Fin 3),
          ∑ D ∈ (loopFree (t + 1) (m + 1)).filter (fun D => D.pair (Sum.inr l) = Sum.inl (v, i)),
            φ (D.closedClass ℝ) * faceValue V D (cyclicWeight (m + 1)) {Sum.inr l, Sum.inl v} =
          -(2 * S q) := fun v l i => by
        rw [sum_slot_leg V φ v i q l, hS, ← sum_sub_exchange (fun R => φ (R.closedClass ℝ))
          (fun R => faceValue V R (cyclicWeight (m + 2)) (Face.legPair q).A)
          (fun R hR => faceValue_exchange V hR)]
        refine congrArg _ (Finset.sum_congr rfl fun R hR => ?_)
        rw [faceValue_legPair q l V hm (mem_stuSources.1 hR).1 (mem_stuSources.1 hR).2]
      rw [hT]
      simp only [hslot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have hN : (∑ D ∈ loopFree t (m + 2), φ (D.closedClass ℝ) *
        ∑ A ∈ neighbourPairs t (m + 2),
          if IsComponent D A then 0 else faceValue V D (cyclicWeight (m + 2)) A) =
        ((m : ℝ) + 2) * S 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm, neighbourPairs_eq_image,
        Finset.sum_image fun q _ q' _ h => legPair_inj hm h]
      simp only [sum_neighbour]
      have hc : ∀ q, S q = S 0 := fun q => by
        have h : (6 * ((t : ℝ) + 1) * ((m : ℝ) + 1)) ≠ 0 := by positivity
        exact mul_left_cancel₀ (neg_ne_zero.2 h) ((hTq q).symm.trans (hTq 0))
      rw [Finset.sum_congr rfl fun q _ => hc q, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [hN, hTq 0, circleNamingCount, circleNamingCount, max_eq_right (by omega : 1 ≤ m + 1),
      max_eq_right (by omega : 1 ≤ m + 2), Nat.factorial_succ, pow_succ]
    push_cast
    have : (t.factorial : ℝ) ≠ 0 := by exact_mod_cast t.factorial_ne_zero
    have : ((t : ℝ) + 1) ≠ 0 := by positivity
    have : ((m : ℝ) + 1) ≠ 0 := by positivity
    have : ((m : ℝ) + 2) ≠ 0 := by positivity
    field_simp
    ring

end Jacobi.Invariance
