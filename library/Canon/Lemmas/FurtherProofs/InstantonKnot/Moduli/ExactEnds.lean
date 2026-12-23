/-
Exact sums of forms on the ends of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.EndIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ActRange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.StokesEnds

/-!
# Exact sums of forms on the ends

Closed forms on the slices of the ends of a four-manifold have matrices, their integrals over the
trajectories.  If a sum of these forms at late times is exact on the connections over the manifold,
then the matrices together map integrals over the solutions to boundaries.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsCounted.exists_forall_integral_eq`:
  Stokes' theorem.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsCounted.exists_act_eq`: exact sums.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Function MeasureTheory Filter Manifold Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

namespace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum J} {ε : κ → ℝ}

omit [J.Boundaryless] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] [Fintype κ] in
/-- Matrices act linearly. -/
theorem act_mul (W : F.Ends N ε) (r : κ → ℕ) (d : ∀ e, (N e).CriticalClass → ZMod 2) (e : κ)
    (J : (N e).CriticalClass → (N e).CriticalClass → ℂ) (c : ℂ)
    (φ : (∀ e, (N e).CriticalClass) → ℂ) (x : ∀ e, (N e).CriticalClass) :
    W.act r d e J (fun y => c * φ y) x = c * W.act r d e J φ x := by
  simp only [act, mul_left_comm _ c]
  exact (smul_finsum c _).symm

omit [J.Boundaryless] [I.Boundaryless] [SigmaCompactSpace M] [Fintype κ] in
/-- The integral of the form zero. -/
theorem integral_zero [BoundarylessManifold I M] {W : F.Ends N ε} {P : Perturbation F}
    {x : ∀ e, (N e).CriticalClass} (o : (P.family Unit).Signs (W.withLimits x)) {k : ℕ} :
    W.integral o (0 : SectionForm M FormSpace k) = 0 := by
  have h := W.integral_const_smul o 0 (0 : SectionForm M FormSpace k)
  rwa [zero_smul, Complex.ofReal_zero, zero_mul] at h

omit [J.Boundaryless] [I.Boundaryless] [SigmaCompactSpace M] [Fintype κ] in
/-- Integrals of sums. -/
theorem IsIntegrable.sum_smul [BoundarylessManifold I M] {W : F.Ends N ε} {P : Perturbation F}
    {x : ∀ e, (N e).CriticalClass} {o : (P.family Unit).Signs (W.withLimits x)} {k : ℕ}
    {Φ : κ → SectionForm M FormSpace k} (h : ∀ e, W.IsIntegrable o (Φ e)) (a : κ → ℝ)
    (s : Finset κ) : W.IsIntegrable o (∑ e ∈ s, a e • Φ e) ∧
      W.integral o (∑ e ∈ s, a e • Φ e) = ∑ e ∈ s, a e * W.integral o (Φ e) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨(integrable_zero _ _ _).congr (.of_forall fun q => (mul_zero _).symm),
      W.integral_zero o⟩
  | insert e s he ih =>
    rw [Finset.sum_insert he, Finset.sum_insert he, ← ih.2, ← integral_const_smul]
    exact ⟨((h e).const_smul _).add ih.1, ((h e).const_smul _).integral_add ih.1⟩

variable {W : F.Ends N ε} {P : Perturbation F} {m : ℕ} {r : κ → ℕ}
  {d : ∀ e, (N e).CriticalClass → ZMod 2} {o₀ : ∀ e, (N e).Signs}
  {n : ∀ e, (N e).CriticalClass → (N e).CriticalClass → ℂ}
  {o : ∀ x, (P.family Unit).Signs (W.withLimits x)}

/-- **Stokes' theorem.** -/
theorem IsCounted.exists_forall_integral_eq (h : W.IsCounted P m r d o₀ o)
    (hN : ∀ e, (N e).IsCounted (o₀ e) (n e)) (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hm : m ≤ 7) {k : ℕ} (hk : k + 1 ≤ m) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ {Ω : SectionForm M FormSpace k} {Ω'},
      F.IsIntegrand (W.solutions P) Ω Ω' → ∀ x, W.integral (o x) Ω' =
        c * ∑ e, (if ε e = 1 then 1 else (-1) ^ (k + 1)) *
          W.act r d e (n e) (fun y => W.integral (o y) Ω) x := by
  obtain ⟨c, hc, h1⟩ := h.hasLimits hN hE hE' hm k 1 hk
  refine ⟨c * basisSign oneCoordinate, mul_ne_zero hc fun h0 => ?_, fun hΩ x => ?_⟩
  · have h2 := basisSign_mul_self oneCoordinate
    rw [Int.cast_eq_zero.1 h0] at h2
    exact absurd h2 (by norm_num)
  · refine (h.isRegularUpTo.of_le (by exact_mod_cast hk)).integral_extDeriv_eq hE hE'
      h.exists_time_pos h.isSmoothTerm (fun e => (hN e).isSmoothTerm) (hk.trans hm)
      (fun e => (hN e).isInvariant) (fun e => (hN e).toIsCount) (fun e => (hN e).apply_self) r d
      h.isCoherent.isInvariant (fun e => (hN e).exists_isClock) (fun {Ω Ω'} hΩ {e S} hS => ?_) hΩ
    have h2 : (N e).bundle.irreducibles ⊆ {A | (N e).bundle.IsConnection A} := fun A hA => hA.1
    have h3 := h1 hΩ e ((SliceTerm.isExtDeriv_function hS).closed.mono h2)
      (SliceTerm.isBasic_differential.mono h2) ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ x
    simpa only [mul_one] using h3

/-- **Exact sums of forms on the ends.** -/
theorem IsCounted.exists_act_eq (h : W.IsCounted P m r d o₀ o)
    (hN : ∀ e, (N e).IsCounted (o₀ e) (n e)) (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hm : m ≤ 7) {k l : ℕ} (hk : Even k) (hl : Odd l) (hkl : k + l + 1 ≤ m)
    {Ω : SectionForm M FormSpace k} (hΩ : F.IsIntegrand (W.solutions P) Ω 0)
    {Ψ : ∀ e, SectionForm (N e).Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (l + 1)}
    (hΨ : ∀ e, (N e).bundle.forms.IsExtDeriv (N e).bundle.irreducibles (Ψ e) 0)
    (hΨb : ∀ e, (N e).bundle.IsBasic (N e).bundle.irreducibles (Ψ e)) (a : κ → ℝ)
    (hβ : ∀ᶠ t : ℝ in atTop, ∃ β : SectionForm M FormSpace l, F.IsIntegrand (W.solutions P) β
      (∑ e, a e • (Ψ e).comap (sliceForm (W.endAt e).map (ε e * t)))) :
    ∃ φ, ∀ x, ∑ e, a e * W.act r d e (SliceDatum.integral (o₀ e) (Ψ e))
      (fun y => W.integral (o y) Ω) x = ∑ e, W.act r d e (n e) φ x := by
  obtain ⟨c, hc, h1⟩ := h.hasLimits hN hE hE' hm k (l + 1) hkl
  obtain ⟨c', -, h2⟩ := h.exists_forall_integral_eq hN hE hE' hm hkl
  obtain ⟨R, hR⟩ := h.isRegularUpTo.exists_isNeighbourhood
  have hkl' : Even (k * (l + 1)) := hk.mul_right _
  have hkl'' : Even (k + l + 1) := hk.add hl.add_one
  refine Exists.elim (W.exists_act_eq_of_tendsto (fun e => (h.isRegularUpTo.isMorse e).finite) r d n
    (l := atTop) (v := fun t : ℝ => fun x => W.integral (o x) (Ω.wedge
      (∑ e, a e • (Ψ e).comap (sliceForm (W.endAt e).map (ε e * t)))))
    (u := fun x => c * ∑ e, a e * W.act r d e (SliceDatum.integral (o₀ e) (Ψ e))
      (fun y => W.integral (o y) Ω) x) (hβ.mono fun t ⟨β, hβ⟩ => ?_) fun x => ?_) fun φ hφ => ?_
  · have h3 := hΩ.closed_wedge hβ
    rw [hk.neg_one_pow, one_smul] at h3
    refine ⟨fun x => c' * W.integral (o x) (Ω.wedge β), fun x => (h2 h3 x).trans ?_⟩
    simp only [hkl''.neg_one_pow, ite_self, one_mul, act_mul, Finset.mul_sum]
  · have h3 := tendsto_finsetSum Finset.univ fun e _ =>
      (h1 hΩ e (hΨ e) (hΨb e) ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ x).const_mul (a e : ℂ)
    simp only [hkl'.neg_one_pow, ite_self, one_mul, mul_left_comm _ c, ← Finset.mul_sum] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (max R 0)] with t ht
    have h4 (e : κ) : W.IsIntegrable (o x)
        (Ω.wedge ((Ψ e).comap (sliceForm (W.endAt e).map (ε e * t)))) := by
      have h5 := hΩ.closed_wedge (isIntegrand_comap_slice ((le_max_right R 0).trans_lt ht)
        (fun A hA => hR {t} isCompact_singleton
          (singleton_subset_iff.2 ((le_max_left R 0).trans_lt ht)) A hA)
        (hΨ e) (hΨb e) ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩)
      exact (h.isRegularUpTo.of_le (by exact_mod_cast hkl)).integrable_value h.isSmoothTerm hE
        h.exists_time_pos (h.isCoherent.isInvariant x) h5 (hkl.trans hm) hE'
    rw [SectionForm.wedge_sum_smul, (IsIntegrable.sum_smul h4 a Finset.univ).2]
  · refine ⟨fun x => c⁻¹ * φ x, fun x => ?_⟩
    simp only [act_mul, ← Finset.mul_sum]
    rw [← hφ, inv_mul_cancel_left₀ hc]

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
