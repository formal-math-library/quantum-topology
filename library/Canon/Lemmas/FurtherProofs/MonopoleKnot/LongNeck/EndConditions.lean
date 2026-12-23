/-
Conditions far out on an end of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.RegularPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.EndPairs

/-!
# Conditions far out on an end

Conditions on the pairs on a cylinder are imposed far out on an end of a four-manifold, with a
further parameter.  The monopoles of dimension zero which satisfy them are glued from a monopole on
the four-manifold and a trajectory with the conditions.  So if the conditions are regular on the
cylinder, they are so far out on the end.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.SignSystem.exists_eventually_isRegularOver`
-/

open scoped Manifold ContDiff
open Set Function Filter Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

private theorem eq_of_mul_eq {a b g w s : ℤ} (ha : a * a = 1) (hb : b * b = 1)
    (h : a * b * w = g * s) : w = a * b * g * s := by
  linear_combination a * b * h - w * b * b * ha - w * hb

/-- The coordinates of the parameters of the cylinder at a neck. -/
private abbrev coordinates : (Unit × Unit × ℝ) ≃L[ℝ] Unit × ℝ := .uniqueProd ℝ (Unit × ℝ) Unit

variable (Φ) in
/-- The coordinates of the conditions. -/
private abbrev conditionCoordinates : Φ ≃L[ℝ] Unit × Φ :=
  (ContinuousLinearEquiv.uniqueProd ℝ Φ Unit).symm

variable [FiniteDimensional ℝ Φ]

variable (Φ) in
/-- The sign of the pairs of a monopole and a trajectory. -/
private def pairSign : ℤ := basisSign coordinates * basisSign (conditionCoordinates Φ) *
  gluedSign Unit (Unit × ℝ) Unit Φ

private theorem pairSign_mul_self : pairSign Φ * pairSign Φ = 1 := by
  have h1 := basisSign_mul_self coordinates
  have h2 := basisSign_mul_self (conditionCoordinates Φ)
  have h3 := productSign_mul_self (V := Unit) (W := Unit × ℝ)
  have h4 := productSign_mul_self (V := Unit) (W := Φ)
  rw [pairSign, gluedSign, finrank_zero_of_subsingleton (M := Unit), zero_mul, pow_zero, mul_one,
    mul_mul_mul_comm, mul_mul_mul_comm (basisSign _), h1, h2, mul_mul_mul_comm (productSign _ _),
    h3, h4, one_mul, one_mul]

namespace SpincBundle.Ends

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε} {P : S.Family Unit} [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  [SigmaCompactSpace M] [Fintype κ]

/-- Conditions are regular if they are so in the coordinates at a neck. -/
private theorem isRegularOver_constant (hr : P.IsRegularOver W (fun _ _ => ()) univ 0)
    {C : Unit × ℝ → (M → PairSpace) → Φ} (hC : S.theory.IsCondition C) {U : Set (Unit × ℝ)}
    (hUo : IsOpen U) (hUc : IsCompact (closure U))
    (h : let Q := ((P.constant (Unit × ℝ)).problem C).change coordinates (conditionCoordinates Φ)
      ∀ x, ∀ d ∈ Icc (1 - finrank ℝ Φ : ℤ) 0, ∀ w ∈ Q.solutions (W.ofDimension Q x d),
        w.1.2 ∈ closure U → Q.IsRegular w ∧ w.1.2 ∈ U) :
    (P.constant (Unit × ℝ)).IsRegularOver W C U 0 := by
  have h1 {x z} (hz : z ∈ ((P.constant (Unit × ℝ)).problem C).solutions
      {z | z.2 ∈ withLimits W.toEnd x}) (hzU : z.1 ∈ closure U) {d}
      (hd : d ≤ 0) (hzd : ((P.constant (Unit × ℝ)).problem C).HasDimension z d) :
      ((P.constant (Unit × ℝ)).problem C).IsRegular z ∧ z.1 ∈ U := by
    obtain ⟨L, hL, hF, hi⟩ := id hzd
    obtain ⟨h5, h6⟩ := FloerAnalysis.isFredholm_equiv_comp hF
      (coordinates.prodCongr (.refl ℝ S.pairs.jets))
      ((ContinuousLinearEquiv.refl ℝ (Lp PairSpace 2 T.volume)).prodCongr (conditionCoordinates Φ))
    have h7 := h x d ⟨?_, hd⟩ (((), z.1), z.2)
      ⟨(Problem.isSolution_change_iff (z := (((), z.1), z.2)) coordinates
        (conditionCoordinates Φ)).2 hz.1, hz.2, ⟨_, Problem.IsLinearization.change
          (z := (((), z.1), z.2)) coordinates (conditionCoordinates Φ) hL, h5, h6.trans hi⟩⟩ hzU
    · exact ⟨(Problem.isRegular_change_iff (z := (((), z.1), z.2)) coordinates
        (conditionCoordinates Φ)).1 h7.1, h7.2⟩
    · have h8 : d = (d + finrank ℝ Φ - 1) + finrank ℝ (Unit × ℝ) - finrank ℝ Φ := by
        simp only [finrank_prod, finrank_self, finrank_zero_of_subsingleton]
        push_cast
        ring
      rw [h8] at hzd
      have h9 := (hr.hasRegularEnds.hasDimension_constant_iff hC hz.1 hz.2).1 hzd
      by_contra! h10
      have h11 := (hr.isRegularTo x).nonneg (z := ((), z.2))
        ⟨⟨hz.1.1, hz.1.2, rfl⟩, hz.2, subset_closure trivial⟩ h9 (by linarith)
      linarith
  refine ⟨hr.hasRegularEnds.comp contDiff_const hC, hUo, hUc, fun x z hz L hL hF hi => ?_,
    fun x z hz hl => ?_⟩
  · obtain ⟨L', hL', hi'⟩ := (h1 ⟨hz.1, hz.2.1⟩ hz.2.2 hi ⟨L, hL, hF, rfl⟩).1
    rw [hL.eq hL']
    exact hi'.surjective
  · exact hl.2 (hUo.interior_eq.superset
      (h1 ⟨hz.1, hz.2.1⟩ (frontier_subset_closure hl) le_rfl hz.2.2).2)

variable {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}

open Classical in
/-- **Conditions far out on an end** are satisfied by pairs of a monopole and a trajectory. -/
theorem SignSystem.exists_eventually_isRegularOver (τ : W.SignSystem r d o₀)
    (hE : finrank ℝ E = 4) (hi : ∀ k x, (o₀ k x).IsInvariant) (hP : P.IsCylindrical W)
    (hQ : (P.constant (Unit × ℝ)).IsCylindrical W)
    (hr : P.IsRegularOver W (fun _ _ => ()) univ 0) : ∃ c : ℤˣ, ∀ (k : κ) {U : Set (Unit × ℝ)}
      {C' : Unit × ℝ → (ℝ × (N k).Slice → PairSpace) → Φ}
      {n : (N k).CriticalClass → (N k).CriticalClass → ℤ},
      ((N k).family (Unit × ℝ)).IsRegularOver (N k).cylinder C' U 0 →
      (∀ s t, (((N k).family (Unit × ℝ)).problem C').number
        {u | u.2 ∈ withLimits (N k).cylinder.toEnd (SliceDatum.limits s t) ∧ u.1 ∈ U}
          ((o₀ k).withParameter (SliceDatum.limits s t)).sgn = n s t) →
      ∀ {C : ℝ → Unit × ℝ → (M → PairSpace) → Φ}, (∀ R > 0, S.theory.IsCondition (C R)) →
      (∀ R > 0, ∀ l v u, (∀ p : ℝ × (N k).Slice, 0 ≤ ε k * p.1 →
        v (W.map k (p.1 + ε k * R, p.2)) = u p) → C R l v = C' l u) →
      ∀ᶠ R in atTop, (P.constant (Unit × ℝ)).IsRegularOver W (C R) U 0 ∧
        ∀ x, ((P.constant (Unit × ℝ)).problem (C R)).number
            {z | z.2 ∈ withLimits W.toEnd x ∧ z.1 ∈ U} (τ.signs hQ x).sgn =
          c * ∑ᶠ s, W.changeSign r d x k s * (if 0 < ε k then n s (x k) else n (x k) s) *
            τ.number hP univ (update x k s) := by
  refine ⟨⟨pairSign Φ, pairSign Φ, pairSign_mul_self, pairSign_mul_self⟩, ?_⟩
  intro k U C' n hC' hn C hC h
  have hi' := (τ.isCoherent hQ).isInvariant
  have h1 := (τ.isCoherent hP).eventually_number_eq
    (o' := fun x => Family.Signs.change (τ.signs hQ x) coordinates)
    (fun x l v hv hv' p q A => τ.sign_eq hQ hP ⟨rfl, rfl⟩ x _ _ A) hr (fun x => (hi' x).change _) hE
    (hi k) hC' hC h hn
  filter_upwards [h1, eventually_gt_atTop 0] with R h1 hR
  have h0 : P.withParameter.problem (fun l v => ((), C R l.2 v)) =
    ((P.constant (Unit × ℝ)).problem (C R)).change coordinates (conditionCoordinates Φ) := rfl
  rw [h0] at h1
  obtain ⟨h1, h2⟩ := h1
  refine ⟨isRegularOver_constant hr (hC R hR) hC'.isOpen hC'.isCompact_closure
    fun x d hd w hw hwU => ?_, fun x => ?_⟩
  · have h3 := h1 x d hd w hw ⟨subset_closure trivial, hwU⟩
    exact ⟨h3.1, h3.2.2⟩
  · have h3 := (hi' x).number_change (hC R hR) coordinates (conditionCoordinates Φ) (U := U)
    have h4 : {z : (Unit × Unit × ℝ) × (M → PairSpace) | z.2 ∈ withLimits W.toEnd x ∧
        coordinates z.1 ∈ U} = {z | z.2 ∈ withLimits W.toEnd x ∧ z.1 ∈ univ ×ˢ U} := by
      ext
      simp
    rw [h4] at h3
    have h5 := h3.symm.trans (h2 x)
    rw [finrank_zero_of_subsingleton (M := Unit), add_zero, mul_zero, pow_zero, ite_self,
      mul_one] at h5
    exact eq_of_mul_eq (basisSign_mul_self _) (basisSign_mul_self _) h5

end SpincBundle.Ends

end FurtherProofs.MonopoleKnot
