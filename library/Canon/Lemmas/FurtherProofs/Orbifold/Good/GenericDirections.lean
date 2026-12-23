/-
Generic coefficients of finitely many directions, on countably many bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CurvatureBound
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Directions
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.Ends

/-!
# Generic coefficients

Finitely many smooth terms live on a compact set off the ends of a four-orbifold, for countably many
bundles.  Then there are arbitrarily small coefficients, the same for all bundles, for which the
linearised equation is onto at each solution where it is onto together with the terms.

## Main results

* `FurtherProofs.Orbifold.Perturbation.exists_toFun_eq_sum`: linear combinations of smooth terms.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreDirections.exists_isOntoWith_empty`
-/

open scoped Topology NNReal
open Set
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (Represents exists_forall_summable_mul toForm)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M]

section Sum

variable {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- **Multiples of smooth perturbations** are smooth. -/
theorem Perturbation.IsSmoothTerm.smul (c : ℝ) {P : Perturbation F} (hP : P.IsSmoothTerm) :
    (c • P).IsSmoothTerm := ⟨fun {A} hA {k C} hk hC => by
  obtain ⟨Φ, hΦ, h1⟩ := hP.exists_contDiff hA hk hC
  refine ⟨fun J => c • Φ J, hΦ.const_smul c, fun J => ?_⟩
  have hc (R : Perturbation F) : Continuous (R.jetMap hA hC) :=
    continuous_iff_continuousAt.2 fun J => (hasFDerivAt_jetMap hA hC J).continuousAt
  rw [map_smul, h1]
  refine F.imaginaryForms.denseRange_smoothJet.induction_on (F.imaginaryForms.toJet J)
    (isClosed_eq ((hc P).const_smul c) (hc (c • P))) fun w => ?_
  have hw := MetricBundle.isJet_smoothJet w
  have h2 : Represents (P.jetMap hA hC (F.imaginaryForms.smoothJet w))
      (P.toFun (A + fun y => toForm (w.1 y)) - P.toFun A) := toForm_jetMap hA hC hw
  have h3 : Represents ((c • P).jetMap hA hC (F.imaginaryForms.smoothJet w))
      (c • (P.toFun (A + fun y => toForm (w.1 y)) - P.toFun A)) :=
    (toForm_jetMap (P := c • P) hA hC hw).mono fun x hx => hx.trans
      (smul_sub c (P.toFun (A + fun y => toForm (w.1 y)) x) (P.toFun A x)).symm
  exact (h2.smul c).eq h3⟩

/-- **Linear combinations of smooth perturbations.** -/
theorem Perturbation.exists_toFun_eq_sum [T2Space M] {β : Type*} [Fintype β]
    {R : β → Perturbation F} (hR : ∀ j, (R j).IsSmoothTerm) (c : β → ℝ) :
    ∃ Q : Perturbation F, Q.IsSmoothTerm ∧ ∀ A, Q.toFun A = ∑ j, c j • (R j).toFun A := by
  have h (s : Finset β) : ∃ Q : Perturbation F, Q.IsSmoothTerm ∧
      ∀ A, Q.toFun A = ∑ j ∈ s, c j • (R j).toFun A := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨0, hasSmoothBounds_zero.isSmoothTerm, fun _ => rfl⟩
    | cons j s hj ih =>
      obtain ⟨Q, hQ, h⟩ := ih
      refine ⟨c j • R j + Q, ((hR j).smul _).add hQ, fun A => ?_⟩
      rw [Finset.sum_cons, ← h]
      rfl
  exact h Finset.univ

end Sum

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [T2Space M] [SigmaCompactSpace M] {κ : Type*}
  [Finite κ] {ε : κ → ℝ} {ι : Type} [Countable ι] {N : ι → κ → SliceDatum J} {K : ι → Set M}
  {T : ι → MetricFrame I M 4} {F : ∀ i, QuaternionBundle (T i)} {W : ∀ i, (F i).Ends (N i) ε}

/-- **Generic coefficients** for countably many bundles at once. -/
theorem QuaternionBundle.Ends.AreDirections.exists_isOntoWith_empty
    [∀ i k, ConnectedSpace (N i k).Slice] {β : Type} [Fintype β] {R : ∀ i, β → Perturbation (F i)}
    (h : ∀ i, (W i).AreDirections (K i) (R i)) (hR : ∀ i j, (R i j).IsSmoothTerm)
    (hR' : ∀ i j, (R i j).HasSmoothBounds) (hN : ∀ i k, (N i k).term.IsRegular)
    (hM : ∀ i, ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < (W i).time y)
    {Q : ∀ i, Perturbation (F i)} (hQ : ∀ i, (Q i).IsSmoothTerm)
    (hW : ∀ i, ((Q i).family Unit).IsAdapted (W i)) {V : Set (β → ℝ)} (hV : V ∈ 𝓝 0) :
    ∃ c ∈ V, ∀ i (Q' : Perturbation (F i)), (∀ A, (F i).IsConnection A →
      Q'.toFun A = (Q i).toFun A + ∑ j, c j • (R i j).toFun A) → ∀ A, (F i).theory.IsField A →
        (F i).IsSolution Q'.toFun A → (∃ x, A ∈ (W i).withLimits x) →
          Q'.IsOntoWith (range (R i)) A → Q'.IsOntoWith ∅ A := by
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨g, hg⟩ := exists_injective_nat β
  let R' (i : ι) : ℕ → Perturbation (F i) := Function.extend g (R i) 0
  have hRg (i : ι) (j : β) : R' i (g j) = R i j := hg.extend_apply (R i) 0 j
  have hR0 (i : ι) {n : ℕ} (hn : n ∉ range g) : R' i n = 0 := Function.extend_apply' _ _ _ hn
  have hRs (i : ι) (n : ℕ) : (R' i n).HasSmoothBounds ∧ (W i).VanishesWithin (R' i n) 1 0 := by
    by_cases hn : n ∈ range g
    · obtain ⟨j, rfl⟩ := hn
      exact hRg i j ▸ ⟨hR' i j, fun k A t X _ ht _ _ y => (h i).toFun_map_eq_zero j A ht y⟩
    · exact hR0 i hn ▸ ⟨Perturbation.hasSmoothBounds_zero, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  -- the factors
  have hB (i : ι) : ∃ B : ℕ → ℝ≥0, ∀ s : ℕ → ℝ≥0, (∀ n, 0 < s n) → (Summable fun n => s n * B n) →
      Perturbation.IsGenericSeries (R' i) s := by
    obtain ⟨K, hK⟩ := (W i).isEndSystem.exists_isCurvatureBound fun k =>
      ((W i).toEnd k).isSliceBundle_imaginaryForms
    obtain ⟨K', hK'⟩ := (W i).exists_isCurvatureBound_forms
    obtain ⟨C, hC⟩ := (W i).isEndSystem.exists_isSobolevPiece_univ
    exact Perturbation.exists_forall_isGenericSeries (fun n => (hRs i n).1)
      (W i).isEndSystem.isSecondExhaustion hK hK' hC
  choose B hB using hB
  obtain ⟨e, he⟩ := exists_injective_nat ι
  obtain ⟨s, hs, hs1, hsB⟩ := exists_forall_summable_mul fun n => Function.extend e
    (fun i => B i n + (1 + 1⁻¹) * ((R' i n).bound + (R' i n).majorant.bound)) 0
  replace hsB (i : ι) := hsB (e i)
  simp only [he.extend_apply] at hsB
  let f (c : lp (fun _ : ℕ => ℝ) 1) (j : β) : ℝ := c (g j) * s (g j)
  choose S hSs hS using fun i c => Perturbation.exists_toFun_eq_sum (hR i) (f c)
  have hser (i : ι) : Perturbation.IsSeriesOf (R' i) s (S i) := fun c A x _ => by
    have h1 : (S i c).toFun A x = ∑ j, c (g j) • (s (g j) : ℝ) • (R' i (g j)).toFun A x := by
      rw [hS, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by simp [f, hRg, mul_smul]
    rw [h1]
    refine (hg.hasSum_iff fun n hn => ?_).1 (hasSum_fintype _)
    rw [hR0 i hn]
    exact (congrArg (c n • ·) (smul_zero (s n : ℝ))).trans (smul_zero (c n))
  choose Z hZ h1 using fun i => QuaternionBundle.Ends.exists_isMeagre_isOntoWith_empty (P := Q i)
    (S := fun _ k => (N i k).term) (U := univ) (W i) (hM i) (hB i s hs
      (NNReal.summable_of_le (fun n => mul_le_mul' le_rfl le_self_add) (hsB i))) (hser i)
    (ρ := 1) (fun _ => one_pos) (fun n => (hRs i n).2)
    (NNReal.summable_of_le (fun n => mul_le_mul' le_rfl le_add_self) (hsB i))
    (fun c _ => (hQ i).add (hSs i c)) (fun _ _ => hN i) (fun _ _ _ _ => id)
    (fun c _ => (h i).isAdapted (hW i) (c := f c) fun A _ =>
      congrArg ((Q i).toFun A + ·) (hS i c A)) (hN i)
  obtain ⟨c, hcZ, hc⟩ := (dense_of_mem_residual (isMeagre_iUnion hZ)).exists_dist_lt 0 hδ
  refine ⟨f c, hδV (mem_ball_zero_iff.2 ?_), fun i Q' hQ' A hA hs' hx hr => ?_⟩
  · rw [dist_zero_left] at hc
    refine (pi_norm_lt_iff hδ).2 fun j => lt_of_le_of_lt ?_ hc
    rw [norm_mul, NNReal.norm_eq]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hs1 _)).trans
      (lp.norm_apply_le_norm one_ne_zero c _)
  · have h2 (B) (hB : (F i).IsConnection B) : Q'.toFun B = (Q i + S i c).toFun B :=
      (hQ' B hB).trans (congrArg ((Q i).toFun B + ·) (hS i c B).symm)
    refine (h1 i c (mem_univ c) (fun h => hcZ (mem_iUnion_of_mem i h)) A hA ⟨hA.1, fun j x => by
      rw [← h2 A hA.1, hs'.selfDualCurvature_add]⟩ hx (hr.congr h2 ?_)).congr
        (fun B hB => (h2 B hB).symm) (by simp)
    rintro _ ⟨j, rfl⟩
    exact ⟨_, mem_range_self (g j), by rw [hRg]⟩

end FurtherProofs.Orbifold
