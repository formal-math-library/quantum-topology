/-
The terms of a family of equations on the ends, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CalmEnd
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.LateTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Universal
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.FieldOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.IrreducibleEnds

/-!
# The terms of a family on the ends over orbifolds

Let a family of equations on a four-dimensional orbifold with ends have further perturbations from a
detecting space.  On the ends its terms are symmetric, and its solutions with irreducible limits are
irreducible on each slice.

## Main definition

* `FurtherProofs.Orbifold.Family.HasSliceTerms`: the terms of the family are slice terms on the
  ends, which may change with the time.

## Main results

* `FurtherProofs.Orbifold.Family.HasSliceTerms.isSymmetricOn_withTerms`: the terms are symmetric.
* `FurtherProofs.Orbifold.Family.exists_eq_tsum_withTerms`: on the slices they are series of slice
  terms.
* `FurtherProofs.Orbifold.Family.HasSliceTerms.exists_hasSymmetries_withTerms`: infinitesimal
  gauge transformations which keep a connection on a slice keep the terms.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.eq_zero_of_covForm_slice`: solutions are
  irreducible on the slices.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}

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

/-- After the time `R` the terms of the family for the parameter `l` are slice terms, which may
change with the time, but have bounded size.  Their derivatives are symmetric. -/
structure Family.HasSliceTerms (P : Family F Λ) (l : Λ) (W : F.Ends N ε) (R : ℝ) : Prop where
  isSymmetricOn {Q : Perturbation F} (k : κ) : Q.toFun = P.term l →
    Q.IsSymmetricOn {x | x ∈ (W.endAt k).map.target ∧ R < W.time x}
  exists_eq (k : κ) : ∃ C : ℝ≥0, ∀ t, R < ε k * t → ∃ S : SliceTerm (N k).bundle,
    S.majorant.bound ≤ C ∧ ∀ A, F.IsConnection A → ∀ y,
      P.term l A ((W.endAt k).map (t, y)) = liftForm (S.toFun ((W.toEnd k).slice A t) y)

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [J.Boundaryless] [SigmaCompactSpace M] [T2Space M] in
/-- The later part of an end. -/
private theorem QuaternionBundle.Ends.mem_of_lt {R : ℝ} {k : κ} {x : M}
    (hx : x ∈ (W.endAt k).map.target) (hxR : R < W.time x) :
    x ∈ (W.endAt k).map.target ∩ (fun x => ((W.endAt k).map.symm x).1) ⁻¹' {t | R < ε k * t} :=
  ⟨hx, hxR.trans_eq ((congrArg W.time ((W.endAt k).map.right_inv hx)).symm.trans
    (W.isEndSystem.apply_map k _ ((W.endAt k).map.map_target hx)))⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : PerturbationSpace F X}
  {𝓣 : ∀ k, Set (SliceTerm (N k).bundle)} {R : ℝ} {ι : Type} [Fintype ι] {P : Family F Λ}
  {b : ι → Λ → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i)) {w : ι → X} {l : Λ} (hR : 0 ≤ R)
include hR

omit [J.Boundaryless] [SigmaCompactSpace M] [T2Space M] hR in
private theorem PerturbationSpace.perturbation_sum_toFun {A : M → FormSpace} (hA : F.IsConnection A)
    (c : ι → ℝ) : (D.perturbation (∑ i, c i • w i)).toFun A =
      ∑ i, c i • (D.perturbation (w i)).toFun A := by
  let p : X →+ M → FormSpace :=
    AddMonoidHom.mk' (fun v => (D.perturbation v).toFun A) (D.perturbation_add_toFun hA)
  exact (map_sum p _ _).trans (Finset.sum_congr rfl fun i _ => D.perturbation_smul_toFun hA _ _)

section Constant

variable (hP : ∀ x ∈ P.core, W.time x ≤ R)
include hP

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] [J.Boundaryless] in
private theorem Family.term_eq {k : κ} (hW : (W.toEnd k).IsSliceTermAfter P.fixedTerm.toFun R)
    {A : M → FormSpace} (hA : F.IsConnection A) {t : ℝ} (ht : R < ε k * t) (y : (N k).Slice) :
    P.term l A ((W.endAt k).map (t, y)) =
      liftForm ((N k).term.toFun ((W.toEnd k).slice A t) y) := by
  refine Eq.trans (add_eq_left.2 (Finset.sum_eq_zero fun m _ => ?_)) (hW A hA t y ht)
  rw [(P.localTerm m).eq_zero fun h => ?_, smul_zero]
  exact (hP _ (P.support_subset m h)).not_gt
    (ht.trans_eq (W.time_map k (p := (t, y)) (hR.trans_lt ht)).symm)

/-- **Constant terms** of the slices. -/
theorem Family.hasSliceTerms (hW : ∀ k, (W.toEnd k).IsSliceTermAfter P.fixedTerm.toFun R) :
    P.HasSliceTerms l W R where
  isSymmetricOn {Q} k hQ := (QuaternionBundle.End.IsWeightedTerm.isSymmetricOn (e := W.toEnd k)
    (S := (N k).term) (φ := 1) (fun A hA t ht y => by
      rw [hQ]
      exact (P.term_eq hR hP (hW k) hA ht y).trans (one_smul ℝ _).symm) fun t ht =>
        hR.trans_lt ht).mono fun x hx => QuaternionBundle.Ends.mem_of_lt hx.1 hx.2
  exists_eq k := ⟨_, fun t ht => ⟨_, le_rfl, fun A hA y => P.term_eq hR hP (hW k) hA ht y⟩⟩

variable (hD : D.IsDetecting W 𝓣 R)
include hD

omit [J.Boundaryless] [SigmaCompactSpace M] [T2Space M] in
/-- **The terms of a family with further perturbations** on the slices are series of slice terms. -/
theorem Family.exists_eq_tsum_withTerms {k : κ}
    (hW : (W.toEnd k).IsSliceTermAfter P.fixedTerm.toFun R) :
    ∃ (S : ℕ → SliceTerm (N k).bundle) (C : ℝ≥0),
    ∀ t, R < ε k * t → ∃ c : ℕ → ℝ, (∀ m, c m = 0 ∨ S m ∈ insert (N k).term (𝓣 k)) ∧
      (Summable fun m => ‖c m‖₊ * (S m).majorant.bound) ∧
      ∑' m, ‖c m‖₊ * (S m).majorant.bound ≤ C ∧ ∀ A, F.IsConnection A → ∀ y,
        (P.withTerms D w hb).term l A ((W.endAt k).map (t, y)) =
          liftForm (∑' m, c m • (S m).toFun ((W.toEnd k).slice A t) y) := by
  obtain ⟨S, C, h⟩ := hD.exists_eq_tsum k (∑ i, b i l • w i)
  refine ⟨S, C, fun t ht => ?_⟩
  obtain ⟨c, hc, hs, hC, h⟩ := h t (hR.trans_lt ht)
  refine ⟨c, hc, hs, hC, fun A hA y => Eq.trans ?_ (h A hA y)⟩
  rw [D.perturbation_sum_toFun hA]
  exact (congrFun (P.addTerms_term _ _ _ _ l A) _).trans
    (congrArg₂ (· + ·) (P.term_eq hR hP hW hA ht y) rfl)

end Constant

namespace Family.HasSliceTerms

variable (h : P.HasSliceTerms l W R) (hD : D.IsDetecting W 𝓣 R) (k : κ)
include h hD

/-- **The terms of a family with further perturbations** are symmetric on the ends. -/
theorem isSymmetricOn_withTerms {Q : Perturbation F}
    (hQ : Q.toFun = (P.withTerms D w hb).term l) :
    Q.IsSymmetricOn {x | x ∈ (W.endAt k).map.target ∧ R < W.time x} := by
  obtain ⟨Q₀, -, hQ₀, -⟩ := P.exists_perturbation l
  obtain ⟨S, φ, -, -, -, -, hS⟩ := hD.exists_isWeightedTerm k
  refine ((h.isSymmetricOn k hQ₀).add (D.isSymmetricOn_perturbation (fun i =>
    ((hS i).isSymmetricOn fun _ h => h).mono fun x hx => ?_) (∑ i, b i l • w i))).congr
      fun A hA => ?_
  · exact QuaternionBundle.Ends.mem_of_lt hx.1 (hR.trans_lt hx.2)
  · refine (hQ ▸ P.addTerms_term _ _ _ _ l A).trans (congrArg₂ (· + ·) (congrFun hQ₀ A).symm ?_)
    exact (D.perturbation_sum_toFun hA _).symm

omit [SigmaCompactSpace M] [T2Space M] in
/-- **The symmetries of the terms** of a family with further perturbations on the slices. -/
theorem exists_hasSymmetries_withTerms : ∃ C, ∀ A, F.IsConnection A → ∀ t, R < ε k * t →
    ∃ q, (N k).bundle.HasSymmetries ((W.toEnd k).slice A t) q C ∧ ∀ y,
      (P.withTerms D w hb).term l A ((W.endAt k).map (t, y)) = liftForm (q y) := by
  obtain ⟨C₀, h⟩ := h.exists_eq k
  obtain ⟨S, C, hS⟩ := hD.exists_hasSum k (∑ i, b i l • w i)
  refine ⟨C₀ + C, fun A hA t ht => ?_⟩
  obtain ⟨S₀, hC₀, h⟩ := h t ht
  obtain ⟨c, -, hs, hC, hc⟩ := hS t (hR.trans_lt ht)
  obtain ⟨S', hS0, hS'⟩ : ∃ S' : ℕ → SliceTerm (N k).bundle, S' 0 = S₀ ∧ ∀ i, S' (i + 1) = S i :=
    ⟨fun i => i.casesOn S₀ S, rfl, fun _ => rfl⟩
  obtain ⟨c', hc0, hc'⟩ : ∃ c' : ℕ → ℝ, c' 0 = 1 ∧ ∀ i, c' (i + 1) = c i :=
    ⟨fun i => i.casesOn 1 c, rfl, fun _ => rfl⟩
  simp only [← hc', ← hS'] at hs hC hc
  refine ⟨_, fun ψ hψ => (QuaternionBundle.hasSymmetries_tsum S'
    ((NNReal.summable_nat_add_iff 1).1 hs) ((W.toEnd k).isConnection_slice hA (hR.trans_lt ht)) ψ
      hψ).trans (mul_le_mul' (ENNReal.coe_le_coe.2 ?_) le_rfl), fun y => ?_⟩
  · rw [tsum_eq_zero_add' (f := fun i => ‖c' i‖₊ * (S' i).majorant.bound) hs, hc0, hS0,
      nnnorm_one, one_mul]
    exact add_le_add hC₀ hC
  · obtain ⟨q, hq, hc⟩ := hc A hA y
    rw [(HasSum.zero_add (f := fun m => c' m • (S' m).toFun ((W.toEnd k).slice A t) y)
      hq).tsum_eq, hc0, hS0, one_smul]
    refine (congrFun (P.addTerms_term _ _ _ _ l A) _).trans ((congrArg₂ (· + ·) (h A hA y)
      ((congrFun (D.perturbation_sum_toFun hA _) _).symm.trans hc)).trans ?_)
    exact PiLp.ext fun i => Fin.cases (zero_add _) (fun i => rfl) i

end Family.HasSliceTerms

end FurtherProofs.Orbifold
