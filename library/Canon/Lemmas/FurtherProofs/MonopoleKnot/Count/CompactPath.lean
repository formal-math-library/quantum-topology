/-
The number of monopoles does not change along a regular path on which they are compact.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.FiniteLevel
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SignSystem
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.NearOnto

/-!
# Compact paths

A path of metrics and perturbations joins two families on a four-manifold with ends.  If the
monopoles of dimension zero with given limits are compact along the path, regular at its ends and
regular together with the parameter of the path in between, then they have the same number at both
ends.  The monopoles may have to satisfy conditions and to lie in a region, and these may change
along the path.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.SignSystem.number_eq_of_isCompact_of_condition`:
  the number of monopoles which satisfy conditions and lie in a region.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.SignSystem.number_eq_of_isCompact`: the number of
  all monopoles.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Ends

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {Φ : Type*}

/-- The problem and the conditions for a fixed value of the last parameter. -/
theorem comp_problem_of_eq {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {R : S.Family (Unit × Λ)} {C : Unit × Λ → (M → PairSpace) → Φ} {P : S.Family Unit}
    {c : (M → PairSpace) → Φ} {t : Λ} (h : R.AgreesAt ((), t) P ()) (hc : C ((), t) = c) :
    (R.problem C).comp (fun l => (l, t)) = P.problem fun _ => c := by
  subst hc
  exact congrArg₂ (fun m t' => (⟨m, t', fun _ => C ((), t)⟩ : Problem S.theory Unit Φ))
    (funext fun _ => h.1) (funext fun _ => h.2)

/-- The problem for a fixed value of the last parameter. -/
theorem comp_problem {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {R : S.Family (Unit × Λ)} {P : S.Family Unit} {t : Λ} (h : R.AgreesAt ((), t) P ()) :
    (R.problem fun _ _ => ()).comp (fun l => (l, t)) = P.problem fun _ _ => () :=
  comp_problem_of_eq h rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {κ : Type*}
  [Fintype κ] {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε} [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] {R : S.Family (Unit × ℝ)} {x : ∀ k, (N k).CriticalClass}
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]
  {C : Unit × ℝ → (M → PairSpace) → Φ} {c : ℤˣ → (M → PairSpace) → Φ}
  {b : Unit × ℝ → (M → PairSpace) → ℝ} {b' : ℤˣ → (M → PairSpace) → ℝ} {F : ℤˣ → S.Family Unit}

omit [Fintype κ] in
/-- The monopoles with the parameters `1` and `-1` on a path are those of the families at its ends.
If their number is zero, these have the same number of monopoles, since the signs are opposite. -/
private theorem SignSystem.number_eq_of_number_level_eq_zero (hR : R.IsCylindrical W)
    (hC : S.theory.IsCondition C) (hF : ∀ i, (F i).IsCylindrical W)
    (hRF : ∀ i : ℤˣ, ∀ᶠ l in 𝓝 ((i : ℤ) : ℝ),
      R.AgreesAt ((), l) (F i) () ∧ C ((), l) = c i ∧ b ((), l) = b' i)
    {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}
    (σ : W.SignSystem r d o₀)
    (hf : Finite (Quotient (((R.problem C).level (fun p _ => p.2 ^ 2 - 1) 0).setoid
      {z | z ∈ W.ofDimension (R.problem C) x 1 ∧ b z.1 z.2 ∈ Iio 0})))
    (h0 : ((R.problem C).level (fun p _ => p.2 ^ 2 - 1) 0).number
      {z | z ∈ W.ofDimension (R.problem C) x 1 ∧ b z.1 z.2 ∈ Iio 0} (σ.signs hR x).sgn = 0) :
    ((F 1).problem fun _ => c 1).number {z | z.2 ∈ withLimits W.toEnd x ∧ b' 1 z.2 < 0}
        (σ.signs (hF 1) x).sgn =
      ((F (-1)).problem fun _ => c (-1)).number {z | z.2 ∈ withLimits W.toEnd x ∧ b' (-1) z.2 < 0}
        (σ.signs (hF (-1)) x).sgn := by
  obtain ⟨s, hs, h⟩ := exists_signOf_withParameter S.pairs.jets (Lp PairSpace 2 T.volume) Unit Φ
  let P (i : ℤˣ) : Problem S.theory Unit Φ := (F i).problem fun _ => c i
  set R' := (R.problem C).level (fun p _ => p.2 ^ 2 - 1) 0
  set K := {z | z ∈ W.ofDimension (R.problem C) x 1 ∧ b z.1 z.2 ∈ Iio 0}
  let K' (i : ℤˣ) : Set (Unit × (M → PairSpace)) := {z | z.2 ∈ withLimits W.toEnd x ∧ b' i z.2 < 0}
  have hP (i : ℤˣ) (l : Unit) :
      (R.problem C).AgreesNear ((P i).comp Prod.fst) (l, ((i : ℤ) : ℝ)) :=
    ((continuous_snd.tendsto (l, ((i : ℤ) : ℝ))).eventually (hRF i)).mono fun m hm =>
      ⟨hm.1.1, hm.1.2, hm.2.1⟩
  have hb (i : ℤˣ) : b ((), ((i : ℤ) : ℝ)) = b' i := (hRF i).self_of_nhds.2.2
  have hc (i : ℤˣ) : S.theory.IsCondition fun _ : Unit => c i :=
    (hRF i).self_of_nhds.2.1 ▸ hC.precomp (f := fun _ : Unit => ((), ((i : ℤ) : ℝ))) contDiff_const
  have hi (i : ℤˣ) : ((i : ℤ) : ℝ) ^ 2 = 1 ∧ 2 * ((i : ℤ) : ℝ) ≠ 0 ∧
      SignType.sign (2 * ((i : ℤ) : ℝ)) = (i : ℤ) := by
    rcases Int.units_eq_one_or i with rfl | rfl
    · norm_num
    · refine ⟨by norm_num, by norm_num, ?_⟩
      rw [sign_neg (by norm_num)]
      rfl
  have hL (i : ℤˣ) {v : M → PairSpace}
      (p : ((Unit × ℝ) × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ × ℝ) → Prop) :
      (∃ L, R'.IsLinearization (((), ((i : ℤ) : ℝ)), v) L ∧ p L) ↔
        ∃ L, (P i).IsLinearization ((), v) L ∧ p (withParameter L (2 * ((i : ℤ) : ℝ))) :=
    (hP i ()).exists_isLinearization_level_iff (by
      simpa using (hasFDerivAt_snd (𝕜 := ℝ) (p := ((), ((i : ℤ) : ℝ)))).pow 2 |>.sub_const 1)
  have h1 {i : ℤˣ} {v : M → PairSpace} (hv : ((), v) ∈ (P i).solutions (K' i))
      (hr : (P i).IsRegular ((), v)) : (((), ((i : ℤ) : ℝ)), v) ∈ R'.solutions K :=
    Problem.mem_solutions_level.2 ⟨⟨(hP i ()).isSolution_iff.2 hv.1,
      ⟨hv.2.1, (hP i ()).hasDimension_iff.2 hr.hasDimension⟩, (congrFun (hb i) v).trans_lt hv.2.2⟩,
        sub_eq_zero.2 (hi i).1⟩
  have h2 {i : ℤˣ} {v : M → PairSpace} (hv : ((), v) ∈ (P i).solutions (K' i)) :
      ((), v) ∈ (F i).solutions (withLimits W.toEnd x) := ⟨⟨hv.1.1, hv.1.2, rfl⟩, hv.2.1⟩
  have h3 (i : ℤˣ) : (P i).IsCounted (K' i) fun z =>
      s * (i * (σ.signs (hF i) x).sgn z ((P i).linearization z)) := by
    refine Problem.isCounted_of_finite (fun z hz w hw h4 h5 hr =>
      (((σ.isCoherent (hF i)).isInvariant x).sgn_eq (hc i) (h2 hz) (h2 hw) h4 h5 hr).imp_right
        fun h6 => congrArg (fun a : ℤ => s * (i * a)) h6) ?_
    refine .of_injective (fun c => (⟦⟨_, h1 c.1.out.2 c.2⟩⟧ : Quotient (R'.setoid K)))
      fun c c' hc => Subtype.ext ?_
    obtain ⟨-, h5⟩ := Quotient.exact (s := R'.setoid _) hc
    rw [← c.1.out_eq, ← c'.1.out_eq]
    exact Quotient.sound (s := (P i).setoid (K' i)) ⟨rfl, h5⟩
  have h4 := Problem.count_eq_sum_count (P' := R') (K' := K) (K := K')
    (σ' := fun z => (σ.signs hR x).sgn z (R'.linearization z))
    (fun i l => (l, ((i : ℤ) : ℝ))) h3 (fun i z hz hr => ?_) (fun z hz hr => ?_)
    fun i z _ _ j w _ _ h => ⟨Units.ext (Int.cast_injective (congrArg Prod.snd h)), rfl⟩
  · have h5 (i : ℤˣ) : (P i).count (K' i) (fun z => s * (i * (σ.signs (hF i) x).sgn z
        ((P i).linearization z))) = s * (i * (P i).number (K' i) (σ.signs (hF i) x).sgn) := by
      simp only [← mul_assoc]
      rw [Problem.number, Problem.count, Problem.count, ← smul_eq_mul (s * (i : ℤ)), smul_finsum]
      exact finsum_congr fun _ => by split_ifs <;> simp
    simp only [h5] at h4
    rw [← Finset.mul_sum, UnitsInt.univ, Finset.sum_pair (by decide), Units.val_one, Units.val_neg,
      Units.val_one, one_mul, neg_one_mul, ← sub_eq_add_neg] at h4
    exact sub_eq_zero.1 ((mul_eq_zero.1 (h4.symm.trans h0)).resolve_left
      (by rcases hs with rfl | rfl <;> norm_num))
  · obtain ⟨L, hL', hi'⟩ := hr
    obtain ⟨L', hL'', rfl⟩ := (hL i (· = withParameter L (2 * ((i : ℤ) : ℝ)))).2 ⟨L, hL', rfl⟩
    refine ⟨h1 hz ⟨L, hL', hi'⟩, ⟨_, hL'', (isInvertible_withParameter_iff (hi i).2.1).2 hi'⟩, ?_⟩
    rw [hL''.linearization_eq, hL'.linearization_eq]
    have hz' : ((z.1, ((i : ℤ) : ℝ)), z.2) ∈ R.solutions (withLimits W.toEnd x) :=
      ⟨⟨hz.1.1, ((hP i z.1).isSolution_iff.2 hz.1).2, rfl⟩, hz.2.1⟩
    have h4 : (R.problem fun _ _ => ()).AgreesNear (((F i).problem fun _ _ => ()).comp Prod.fst)
        (z.1, ((i : ℤ) : ℝ)) := (hP i z.1).mono fun m hm => ⟨hm.1, hm.2.1, rfl⟩
    have h5 := h (σ.signs hR x) (L := L) (c := 2 * ((i : ℤ) : ℝ)) (z :=
        (⟨((z.1, ((i : ℤ) : ℝ)), z.2), hz'⟩ : T.FieldSpace (R.solutions (withLimits W.toEnd x))))
      ((Family.fst_comp_eq_fieldOperator hL' hz.1.isField).trans h4.fieldOperator_eq.symm) hi'
      (hi i).2.1
    refine (dif_pos hz').trans (h5.trans ?_)
    rw [(hi i).2.2, mul_assoc]
    refine congrArg (fun a : ℤ => s * (i * a)) (Eq.trans ?_ (dif_pos (h2 hz)).symm)
    exact σ.sign_eq hR (hF i) (hRF i).self_of_nhds.1 x hz' (h2 hz) _
  · obtain ⟨⟨⟨⟩, t⟩, v⟩ := z
    obtain ⟨h5, h6⟩ := Problem.mem_solutions_level.1 hz
    obtain ⟨i, rfl⟩ : ∃ i : ℤˣ, ((i : ℤ) : ℝ) = t := by
      rcases sq_eq_one_iff.1 (sub_eq_zero.1 h6) with rfl | rfl
      exacts [⟨1, by norm_num⟩, ⟨-1, by norm_num⟩]
    obtain ⟨L, hL', hi'⟩ := (hL i ContinuousLinearMap.IsInvertible).1 hr
    exact ⟨i, (), rfl, ⟨L, hL', (isInvertible_withParameter_iff (hi i).2.1).1 hi'⟩, fun B hB =>
      ⟨(hP i ()).isSolution_iff.1 (Problem.mem_solutions_level.1 hB).1.1, hB.2.1.1,
        (congrFun (hb i) B).symm.trans_lt hB.2.2⟩⟩

/-- **The number of monopoles at the ends of a path** is the same, if the monopoles of dimension
zero are compact along the path, regular at its ends and regular together with its parameter.  Only
the monopoles in the region `b < 0` are considered. -/
theorem SignSystem.number_eq_of_isCompact_of_condition (hE : finrank ℝ E = 4)
    (hR : R.HasRegularSlices W C) (hb : S.theory.IsCondition b) (hF : ∀ i, (F i).IsCylindrical W)
    (hRF : ∀ i : ℤˣ, ∀ᶠ l in 𝓝 ((i : ℤ) : ℝ),
      R.AgreesAt ((), l) (F i) () ∧ C ((), l) = c i ∧ b ((), l) = b' i)
    (hcompact : ∀ z : ℕ → (Unit × ℝ) × (M → PairSpace), (∀ n, z n ∈ (R.problem C).solutions
        (W.ofDimension (R.problem C) x 1) ∧ (z n).1.2 ∈ Icc (-1) 1 ∧ b (z n).1 (z n).2 < 0) →
      ∃ z' ∈ (R.problem C).solutions (W.ofDimension (R.problem C) x 1), b z'.1 z'.2 < 0 ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ S.TendsToPair (z ∘ φ) z')
    (h1 : ∀ z ∈ (R.problem C).solutions (W.ofDimension (R.problem C) x 1), z.1.2 ∈ Icc (-1) 1 →
      b z.1 z.2 < 0 → Function.Surjective ((R.problem C).linearization z))
    (h0 : ∀ z ∈ (R.problem C).solutions (W.ofDimension (R.problem C) x 1), z.1.2 ^ 2 = 1 →
      b z.1 z.2 < 0 → (R.problem C).IsRegularAt z)
    {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}
    (σ : W.SignSystem r d o₀) :
    ((F 1).problem fun _ => c 1).number {z | z.2 ∈ withLimits W.toEnd x ∧ b' 1 z.2 < 0}
        (σ.signs (hF 1) x).sgn =
      ((F (-1)).problem fun _ => c (-1)).number {z | z.2 ∈ withLimits W.toEnd x ∧ b' (-1) z.2 < 0}
        (σ.signs (hF (-1)) x).sgn := by
  set K : Set ((Unit × ℝ) × (M → PairSpace)) :=
    {z | z ∈ W.ofDimension (R.problem C) x 1 ∧ b z.1 z.2 ∈ Iio 0}
  have hi : (R.problem C).IsInvariant K :=
    W.isInvariant_ofDimension_of_condition hR.isCondition hb x 1 (Iio 0)
  have hs : HasSecondSlices (R.problem C) K := hR.hasSecondSlices_of_condition x 1 hb isOpen_Iio
  let u (p : Unit × ℝ) (_ : M → PairSpace) : ℝ := p.2 ^ 2 - 1
  have hu : S.theory.IsCondition u :=
    S.theory.isCondition_of_contDiff (f := fun p : Unit × ℝ => p.2 ^ 2 - 1) (by fun_prop)
  have hIcc {z : (Unit × ℝ) × (M → PairSpace)} (hz : u z.1 z.2 ≤ 0) : z.1.2 ∈ Icc (-1 : ℝ) 1 :=
    abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (sub_nonpos.1 hz))
  have hr (z) (hz : z ∈ ((R.problem C).level u 0).solutions K) :
      ((R.problem C).level u 0).IsRegular z := by
    obtain ⟨h2, h3⟩ := Problem.mem_solutions_level.1 hz
    replace h3 : z.1.2 ^ 2 = 1 := sub_eq_zero.1 h3
    have h4 := h0 z ⟨h2.1, h2.2.1⟩ h3 h2.2.2
    obtain ⟨⟨⟨⟩, s⟩, v⟩ := z
    obtain ⟨i, rfl⟩ : ∃ i : ℤˣ, ((i : ℤ) : ℝ) = s := by
      rcases sq_eq_one_iff.1 h3 with rfl | rfl
      exacts [⟨1, by norm_num⟩, ⟨-1, by norm_num⟩]
    replace h4 : ((R.problem C).comp fun l => (l, ((i : ℤ) : ℝ))).IsRegular ((), v) := h4
    rw [comp_problem_of_eq (hRF i).self_of_nhds.1 (hRF i).self_of_nhds.2.1] at h4
    obtain ⟨L, hL, hi⟩ := h4
    have h6 : 2 * ((i : ℤ) : ℝ) ≠ 0 := by
      rcases Int.units_eq_one_or i with rfl | rfl <;> norm_num
    have h7 : HasFDerivAt (fun p : Unit × ℝ => p.2 ^ 2 - 1)
        ((2 * ((i : ℤ) : ℝ)) • .snd ℝ Unit ℝ) ((), ((i : ℤ) : ℝ)) := by
      simpa using (hasFDerivAt_snd (𝕜 := ℝ) (p := ((), ((i : ℤ) : ℝ)))).pow 2 |>.sub_const 1
    have h8 : (R.problem C).AgreesNear (((F i).problem fun _ => c i).comp Prod.fst)
        ((), ((i : ℤ) : ℝ)) := ((continuous_snd.tendsto ((), ((i : ℤ) : ℝ))).eventually
          (hRF i)).mono fun m hm => ⟨hm.1.1, hm.1.2, hm.2.1⟩
    exact (h8.exists_isLinearization_level_iff h7
      (p := ContinuousLinearMap.IsInvertible)).2 ⟨L, hL, (isInvertible_withParameter_iff h6).2 hi⟩
  have hcK (z : ℕ → (Unit × ℝ) × (M → PairSpace))
      (hz : ∀ n, z n ∈ (R.problem C).solutions K ∧ u (z n).1 (z n).2 ≤ 0) :
      ∃ z' ∈ (R.problem C).solutions K, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto (fun n => (z (ψ n)).1) atTop (𝓝 z'.1) ∧ ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ n in atTop,
          ∃ v, IsGaugeEquivalent T (z (ψ n)).2 v ∧ S.distance v z'.2 ≤ δ := by
    obtain ⟨z', hz', hzb, φ, hφ, h2, h3⟩ :=
      hcompact z fun n => ⟨⟨(hz n).1.1, (hz n).1.2.1⟩, hIcc (hz n).2, (hz n).1.2.2⟩
    exact ⟨z', ⟨hz'.1, hz'.2, hzb⟩, φ, hφ, h2, h3⟩
  have h2 := sum_number_level_eq_zero (ι := Unit) (b := fun _ => u) (r := fun _ => 0) hE hR
    ((σ.isCoherent hR.toIsCylindrical).isInvariant x) (K := K) (fun z hz => hz.1.1) hs
    (fun _ => hu) (fun _ _ _ _ j hj => absurd (Subsingleton.elim j _) hj) (fun z hz hzu => ?_)
    (fun z hz => hcK z fun n => ⟨(hz n).1, (hz n).2 ()⟩) fun _ => hr
  · rw [Fintype.sum_unique] at h2
    exact σ.number_eq_of_number_level_eq_zero hR.toIsCylindrical hR.isCondition hF hRF
      (finite_quotient_level hE hR hs hu (fun z hz => hcK z fun n => ⟨(hz n).1, (hz n).2.le⟩) hr) h2
  · obtain ⟨L, hL, -, hi⟩ := hz.2.1.2
    have h3 := h1 z ⟨hz.1, hz.2.1⟩ (hIcc (hzu ())) hz.2.2
    rw [hL.linearization_eq] at h3 ⊢
    rw [LinearMap.index_of_surjective (f := L.toLinearMap) h3] at hi
    exact ⟨h3, by exact_mod_cast hi⟩

/-- **The number of all monopoles at the ends of a path** is the same. -/
theorem SignSystem.number_eq_of_isCompact (hE : finrank ℝ E = 4)
    (hR : R.HasRegularSlices W fun _ _ => ()) {F : ℤˣ → S.Family Unit}
    (hF : ∀ i, (F i).IsCylindrical W)
    (hRF : ∀ i : ℤˣ, ∀ᶠ l in 𝓝 ((i : ℤ) : ℝ), R.AgreesAt ((), l) (F i) ())
    (hcompact : ∀ z : ℕ → (Unit × ℝ) × (M → PairSpace), (∀ n, z n ∈
        (R.problem fun _ _ => ()).solutions (W.ofDimension (R.problem fun _ _ => ()) x 1) ∧
          (z n).1.2 ∈ Icc (-1) 1) → ∃ z' ∈
        (R.problem fun _ _ => ()).solutions (W.ofDimension (R.problem fun _ _ => ()) x 1),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ S.TendsToPair (z ∘ φ) z')
    (h1 : ∀ z ∈ (R.problem fun _ _ => ()).solutions
      (W.ofDimension (R.problem fun _ _ => ()) x 1), z.1.2 ∈ Icc (-1) 1 →
        Function.Surjective ((R.problem fun _ _ => ()).linearization z))
    (h0 : ∀ z ∈ (R.problem fun _ _ => ()).solutions
      (W.ofDimension (R.problem fun _ _ => ()) x 1), z.1.2 ^ 2 = 1 →
        (R.problem fun _ _ => ()).IsRegularAt z)
    {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}
    (σ : W.SignSystem r d o₀) : σ.number (hF 1) univ x = σ.number (hF (-1)) univ x := by
  have h2 := σ.number_eq_of_isCompact_of_condition hE hR (c := fun _ _ => ()) (b := fun _ _ => -1)
    (b' := fun _ _ => -1) (S.theory.isCondition_of_contDiff (f := fun _ => (-1 : ℝ)) contDiff_const)
    hF (fun i => (hRF i).mono fun l hl => ⟨hl, rfl, rfl⟩) (fun z hz => ?_)
    (fun z hz hl _ => h1 z hz hl) fun z hz hl _ => h0 z hz hl
  · simpa [SignSystem.number] using h2
  · obtain ⟨z', hz', h2⟩ := hcompact z fun n => ⟨(hz n).1, (hz n).2.1⟩
    exact ⟨z', hz', by norm_num, h2⟩

end FurtherProofs.MonopoleKnot.SpincBundle.Ends
