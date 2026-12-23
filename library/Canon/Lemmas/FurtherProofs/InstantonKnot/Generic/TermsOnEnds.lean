/-
The terms of a family of equations on the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CalmEnd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.LateTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SlicedFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SymmetricTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.IrreducibleEnds

/-!
# The terms of a family on the ends

Let a family of equations on a four-manifold with ends have further perturbations from a detecting
space.  On the ends its terms are symmetric, and its solutions with irreducible limits are
irreducible on each slice.

## Main results

* `FurtherProofs.InstantonKnot.Family.isSymmetricOn_withTerms`: the terms are symmetric.
* `FurtherProofs.InstantonKnot.Family.exists_hasSymmetries_withTerms`: infinitesimal gauge
  transformations which keep a connection on a slice keep the terms.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.eq_zero_of_covForm_slice`: solutions are
  irreducible on the slices.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε}

/-- **Solutions with regular limits** are irreducible on the slices of the ends. -/
theorem QuaternionBundle.Ends.eq_zero_of_covForm_slice {Q : (M → FormSpace) → M → FormSpace}
    {A : M → FormSpace} (hA : F.IsSolution Q A) {x : ∀ k, (N k).CriticalClass}
    (hx : A ∈ W.withLimits x) {k : κ} (hN : (N k).term.IsRegular) {R : ℝ} (hR : 0 ≤ R) {C : ℝ≥0}
    (hq : ∀ t, R < ε k * t → ∃ q, (N k).bundle.HasSymmetries ((W.toEnd k).slice A t) q C ∧
      ∀ y, Q A ((W.endAt k).map (t, y)) = liftForm (q y)) {t : ℝ} (ht : R < ε k * t)
    {φ : (N k).Slice → ℍ[ℝ]} (hφ : (N k).bundle.IsTest φ)
    (h0 : (N k).bundle.covForm ((W.toEnd k).slice A t) φ = 0) : φ = 0 := by
  obtain ⟨A₀, R₀, -, hn, hc⟩ := hx
  choose! q hq hQ using hq
  refine hA.eq_zero_of_covForm_slice (e := W.toEnd k) (q := q) hn (hc k)
    (fun B _ ψ hψ h => hN.eq_zero_of_covForm B.2 hψ h) hR (fun s hs => ⟨C, ?_⟩)
    (fun s hs y i => congrArg (fun a : FormSpace => a i.succ) (hQ s hs y)) ht hφ h0
  filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hs]
    with r hr using hq r hr

variable [SigmaCompactSpace M] [T2Space M] {U : Set M}

/-- Sums of symmetric terms. -/
private theorem exists_isSymmetricOn_sum {η : Type*} {R : η → Perturbation F}
    (h : ∀ i, (R i).IsSymmetricOn U) (c : η → ℝ) (s : Finset η) : ∃ Q : Perturbation F,
      (∀ A, Q.toFun A = ∑ i ∈ s, c i • (R i).toFun A) ∧ Q.IsSymmetricOn U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun A => rfl, .zero⟩
  | insert i s hi ih =>
    obtain ⟨Q, hQ, hs⟩ := ih
    refine ⟨c i • R i + Q, fun A => ?_, ((h i).smul _).add hs⟩
    rw [Finset.sum_insert hi, ← hQ]
    rfl

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The terms of a family are symmetric if its summands are. -/
theorem Family.isSymmetricOn {P : Family F Λ} {l : Λ} {Q : Perturbation F}
    (hQ : Q.toFun = P.term l) (h : P.fixedTerm.IsSymmetricOn U)
    (h' : ∀ m, (P.localTerm m).IsSymmetricOn U) : Q.IsSymmetricOn U := by
  obtain ⟨R, hR, hs⟩ := exists_isSymmetricOn_sum h' (fun m => P.coefficient m l) Finset.univ
  refine (h.add hs).congr fun A _ => ?_
  rw [hQ]
  funext x
  refine congrArg (P.fixedTerm.toFun A x + ·) ?_
  rw [hR, Finset.sum_apply]
  rfl

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : PerturbationSpace F X}
  {𝓣 : ∀ k, Set (SliceTerm (N k).bundle)} {R : ℝ} {ι : Type} [Fintype ι]

  {P : Family F Λ} {b : ι → Λ → ℝ} (hPD : Disjoint P.core D.domain) (hb : ∀ i, ContDiff ℝ ∞ (b i))
  {w : ι → X} {l : Λ} (hD : D.IsDetecting W 𝓣 R) (hR : 0 ≤ R) (hP : ∀ x ∈ P.core, W.time x ≤ R)
  {k : κ} (hW : (W.toEnd k).IsSliceTermAfter P.fixedTerm.toFun R)
include hD hR hP hW

/-- **The terms of a family with further perturbations** are symmetric on the ends. -/
theorem Family.isSymmetricOn_withTerms {Q : Perturbation F}
    (hQ : Q.toFun = (P.withTerms D w hPD hb).term l) :
    Q.IsSymmetricOn {x | x ∈ (W.endAt k).map.target ∧ R < W.time x} := by
  set O : Set ℝ := {t | R < ε k * t}
  have hO (t : ℝ) (ht : t ∈ O) : 0 < ε k * t := hR.trans_lt ht
  have hU : {x | x ∈ (W.endAt k).map.target ∧ R < W.time x} ⊆
      (W.endAt k).map.target ∩ (fun x => ((W.endAt k).map.symm x).1) ⁻¹' O := fun x ⟨hx, hxR⟩ => by
    exact ⟨hx, hxR.trans_eq ((congrArg W.time ((W.endAt k).map.right_inv hx)).symm.trans
      (W.isEndSystem.apply_map k _ ((W.endAt k).map.map_target hx)))⟩
  refine Family.isSymmetricOn hQ ?_ (Sum.rec (fun m => ?_) fun i => ?_)
  · refine (QuaternionBundle.End.IsWeightedTerm.isSymmetricOn (e := W.toEnd k) (S := (N k).term)
      (φ := 1) (fun A hA t ht y => ?_) hO).mono hU
    exact (hW A hA t y ht).trans (one_smul ℝ _).symm
  · refine (QuaternionBundle.End.IsWeightedTerm.isSymmetricOn (e := W.toEnd k) (S := (N k).term)
      (φ := 0) (fun A hA t ht y => ?_) hO).mono hU
    refine ((P.localTerm m).eq_zero fun h => ?_).trans (zero_smul ℝ _).symm
    exact (hP _ (P.support_subset m h)).not_gt (ht.trans_eq (W.time_map k (hO t ht)).symm)
  · obtain ⟨S, φ, -, -, -, hS⟩ := hD.exists_isWeightedTerm k
    exact D.isSymmetricOn_perturbation (fun i => ((hS i).isSymmetricOn fun _ h => h).mono
      fun x hx => ⟨(hU hx).1, hO _ (hU hx).2⟩) _

omit [SigmaCompactSpace M] in
/-- **The symmetries of the terms** of a family with further perturbations on the slices. -/
theorem Family.exists_hasSymmetries_withTerms : ∃ C, ∀ A, F.IsConnection A → ∀ t, R < ε k * t →
    ∃ q, (N k).bundle.HasSymmetries ((W.toEnd k).slice A t) q C ∧ ∀ y,
      (P.withTerms D w hPD hb).term l A ((W.endAt k).map (t, y)) = liftForm (q y) := by
  obtain ⟨C, hC⟩ := hD.exists_hasSymmetries k (∑ i, b i l • w i)
  refine ⟨C, fun A hA t ht => ?_⟩
  obtain ⟨q, hq, h⟩ := hC A hA t (hR.trans_lt ht)
  refine ⟨q, hq, fun y => Eq.trans ?_ (h y)⟩
  let p : X →+ M → FormSpace :=
    AddMonoidHom.mk' (fun v => (D.perturbation v).toFun A) (D.perturbation_add_toFun hA)
  have h1 : (D.perturbation (∑ i, b i l • w i)).toFun A =
      ∑ i, b i l • (D.perturbation (w i)).toFun A :=
    (map_sum p _ _).trans (Finset.sum_congr rfl fun i _ => D.perturbation_smul_toFun hA _ _)
  have h2 : P.term l A ((W.endAt k).map (t, y)) =
      liftForm ((N k).term.toFun ((W.toEnd k).slice A t) y) := by
    refine Eq.trans (add_eq_left.2 (Finset.sum_eq_zero fun m _ => ?_)) (hW A hA t y ht)
    rw [(P.localTerm m).eq_zero fun h => ?_, smul_zero]
    exact (hP _ (P.support_subset m h)).not_gt
      (ht.trans_eq (W.time_map k (p := (t, y)) (hR.trans_lt ht)).symm)
  rw [h1]
  exact (congrFun (P.addTerms_term _ _ _ _ _ l A) _).trans (congrArg₂ (· + ·) h2 rfl)

end FurtherProofs.InstantonKnot
