/-
The monopoles over the sides of a region, in which a homotopy counts monopoles.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SignSystem

/-!
# Sides of a region

A homotopy joins two families of equations, which have the last parameters `1` and `-1`.  It counts
monopoles whose parameters lie in a region.  The boundary of the region consists of two sides, over
which the family is one of the two, if the rest of it does not matter.  The monopoles over the sides
are regular if they are so for the two families, and their number is the difference of the numbers
for these.

## Main results

* `FurtherProofs.InstantonKnot.Problem.IsRegularTo.level_of_eventuallyEq`: regular solutions over
  the sides.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.exists_number_level_eq_of_eventuallyEq`: **the
  number of monopoles over the sides**.
-/

open scoped ContDiff Topology
open Set MeasureTheory

noncomputable section

namespace FurtherProofs

open InstantonKnot

/-- The parameter `t` with `t ^ 2 = 1` is a sign. -/
private theorem exists_cast_eq {t : ℝ} (ht : t ^ 2 - 1 = 0) : ∃ i : ℤˣ, ((i : ℤ) : ℝ) = t := by
  rcases sq_eq_one_iff.1 (sub_eq_zero.1 ht) with rfl | rfl
  exacts [⟨1, by norm_num⟩, ⟨-1, by norm_num⟩]

private theorem two_mul_cast_ne_zero (i : ℤˣ) : 2 * ((i : ℤ) : ℝ) ≠ 0 := by
  rcases Int.units_eq_one_or i with rfl | rfl <;> norm_num

section Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **Regular solutions over the sides of a region**, if the two families at the sides have the
regular problems `P 1` and `P (-1)`.  Near the parameters of these solutions the boundary of the
region is `t ^ 2 - 1 = 0`. -/
theorem InstantonKnot.Problem.IsRegularTo.level_of_eventuallyEq {R : Problem 𝒯 (Λ × ℝ) Φ}
    {P : ℤˣ → Problem 𝒯 Λ Φ} {K : Set ((Λ × ℝ) × (M → V))} (hR : R.IsRegularTo K 1)
    (hP : ∀ i l, R.AgreesNear ((P i).comp Prod.fst) (l, ((i : ℤ) : ℝ))) {φ : Λ × ℝ → ℝ}
    (hφ : ∀ z ∈ (R.level (fun p _ => φ p) 0).solutions K, ∀ d ≤ 1, R.HasDimension z d →
      φ =ᶠ[𝓝 z.1] fun p => p.2 ^ 2 - 1) : (R.level (fun p _ => φ p) 0).IsRegularTo K 0 := by
  rintro ⟨⟨l, t⟩, A⟩ hz L hL hF hd
  obtain ⟨h1, h2⟩ := Problem.mem_solutions_level.1 hz
  have h3 := Problem.HasDimension.of_level ⟨L, hL, hF, rfl⟩
  have h4 := hφ _ hz _ (by linarith) h3
  obtain ⟨i, rfl⟩ := exists_cast_eq (h4.self_of_nhds.symm.trans h2)
  obtain ⟨L', hL', rfl⟩ := ((hP i l).exists_isLinearization_level_iff (c := 2 * ((i : ℤ) : ℝ))
    (p := (· = L)) (.congr_of_eventuallyEq (by simpa using
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (l, ((i : ℤ) : ℝ)))).pow 2 |>.sub_const 1) h4)).1 ⟨L, hL, rfl⟩
  obtain ⟨L₁, hL₁, hF₁, hd₁⟩ := (hP i l).hasDimension_iff.1 h3
  obtain rfl := hL₁.eq hL'
  intro y
  obtain ⟨x, hx⟩ := (hP i l).isRegularTo_iff.1 (hR.mono (singleton_subset_iff.2 h1.2)) (l, A)
    ⟨(hP i l).isSolution_iff.1 h1.1, rfl⟩ L₁ hL₁ hF₁ (hd₁.trans_le hd) (y.1, y.2.1)
  refine ⟨((x.1, (2 * ((i : ℤ) : ℝ))⁻¹ * y.2.2), x.2), ?_⟩
  rw [withParameter_apply]
  exact congrArg₂ (fun (p : Lp D 2 T.volume × Φ) (t : ℝ) => (p.1, p.2, t)) hx
    (mul_inv_cancel_left₀ (two_mul_cast_ne_zero i) y.2.2)

end Problem

namespace MonopoleKnot.SpincBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4}

/-- **The number of monopoles over the sides of a region** of a homotopy is the difference of the
numbers for the two families.  The function `φ` describes the boundary of the region.  Near the
parameters of the monopoles on the boundary it has to be `t ^ 2 - 1`. -/
theorem Family.exists_number_level_eq_of_eventuallyEq (S : SpincBundle T) (Λ Φ : Type*)
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
    ∀ {R : S.Family (Λ × ℝ)} {P : ℤˣ → S.Family Λ} {C : Λ × ℝ → (M → PairSpace) → Φ}
      {c : ℤˣ → Λ → (M → PairSpace) → Φ}, (∀ i, S.theory.IsCondition (c i)) →
      (∀ i l, (R.problem C).AgreesNear (((P i).problem (c i)).comp Prod.fst) (l, ((i : ℤ) : ℝ))) →
      ∀ {V : Set (M → PairSpace)} {K : Set ((Λ × ℝ) × (M → PairSpace))}, (∀ z ∈ K, z.2 ∈ V) →
      ∀ {o : R.Signs V} {o' : ∀ i, (P i).Signs V}, (∀ i, (o' i).IsInvariant) →
      (∀ (i : ℤˣ) l {v} (hv : ((l, ((i : ℤ) : ℝ)), v) ∈ R.solutions V)
        (hv' : (l, v) ∈ (P i).solutions V) {p q : ℕ}
        (L : S.pairs.jets × (Fin p → ℝ) →L[ℝ] Lp PairSpace 2 T.volume × (Fin q → ℝ)),
        o.sign ⟨((l, ((i : ℤ) : ℝ)), v), hv⟩ L = (o' i).sign ⟨(l, v), hv'⟩ L) →
      ∀ {φ : Λ × ℝ → ℝ}, let R' := (R.problem C).level (fun p _ => φ p) 0
      let K' (i : ℤˣ) := {z : Λ × (M → PairSpace) |
        ((z.1, ((i : ℤ) : ℝ)), z.2) ∈ K ∧ φ (z.1, ((i : ℤ) : ℝ)) = 0}
      (∀ z ∈ R'.solutions K, (R.problem C).HasDimension z 1 → φ =ᶠ[𝓝 z.1] fun p => p.2 ^ 2 - 1) →
      Finite (Quotient (R'.setoid {z | z ∈ K ∧ (R.problem C).HasDimension z 1})) →
        R'.number K o.sgn = s * (((P 1).problem (c 1)).number (K' 1) (o' 1).sgn -
          ((P (-1)).problem (c (-1))).number (K' (-1)) (o' (-1)).sgn) := by
  obtain ⟨s, hs, h⟩ := exists_signOf_withParameter S.pairs.jets (Lp PairSpace 2 T.volume) Λ Φ
  refine ⟨s, hs, ?_⟩
  intro R P C c hc hP V K hK o o' ho' hoo' φ R' K' hφ hf
  let P' (i : ℤˣ) : Problem S.theory Λ Φ := (P i).problem (c i)
  have hi (i : ℤˣ) : SignType.sign (2 * ((i : ℤ) : ℝ)) = (i : ℤ) := by
    rcases Int.units_eq_one_or i with rfl | rfl
    · norm_num
    · rw [sign_neg (by norm_num)]
      rfl
  have hL {i : ℤˣ} {l : Λ} {v : M → PairSpace}
      (hl : φ =ᶠ[𝓝 (l, ((i : ℤ) : ℝ))] fun p => p.2 ^ 2 - 1)
      (p : ((Λ × ℝ) × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ × ℝ) → Prop) :
      (∃ L, R'.IsLinearization ((l, ((i : ℤ) : ℝ)), v) L ∧ p L) ↔
        ∃ L, (P' i).IsLinearization (l, v) L ∧ p (withParameter L (2 * ((i : ℤ) : ℝ))) :=
    (hP i l).exists_isLinearization_level_iff (.congr_of_eventuallyEq (by
      simpa using (hasFDerivAt_snd (𝕜 := ℝ) (p := (l, ((i : ℤ) : ℝ)))).pow 2 |>.sub_const 1) hl)
  have h1 {i : ℤˣ} {z} (hz : z ∈ (P' i).solutions (K' i)) (hr : (P' i).IsRegular z) :
      ((z.1, ((i : ℤ) : ℝ)), z.2) ∈ R'.solutions {z | z ∈ K ∧ (R.problem C).HasDimension z 1} :=
    Problem.mem_solutions_level.2 ⟨⟨(hP i z.1).isSolution_iff.2 hz.1, hz.2.1,
      (hP i z.1).hasDimension_iff.2 hr.hasDimension⟩, hz.2.2⟩
  have h2 {i : ℤˣ} {z} (hz : z ∈ (P' i).solutions (K' i)) : z ∈ (P i).solutions V :=
    ⟨⟨hz.1.1, hz.1.2, rfl⟩, hK _ hz.2.1⟩
  have h3 (i : ℤˣ) : (P' i).IsCounted (K' i) fun z =>
      s * (i * (o' i).sgn z ((P' i).linearization z)) := by
    refine Problem.isCounted_of_finite (fun z hz w hw h4 h5 hr =>
      ((ho' i).sgn_eq (hc i) (h2 hz) (h2 hw) h4 h5 hr).imp_right
        fun h6 => congrArg (fun a : ℤ => s * (i * a)) h6) ?_
    refine .of_injective (fun c => (⟦⟨_, h1 c.1.out.2 c.2⟩⟧ : Quotient (R'.setoid _)))
      fun c c' hc => Subtype.ext ?_
    obtain ⟨h4, h5⟩ := Quotient.exact (s := R'.setoid _) hc
    rw [← c.1.out_eq, ← c'.1.out_eq]
    exact Quotient.sound (s := (P' i).setoid (K' i)) ⟨(Prod.ext_iff.1 h4).1, h5⟩
  have h4 := Problem.count_eq_sum_count (P' := R') (K' := K) (K := K')
    (σ' := fun z => o.sgn z (R'.linearization z)) (fun i l => (l, ((i : ℤ) : ℝ))) h3
    (fun i z hz hr => ?_) (fun z hz hr => ?_)
    fun i z _ _ j w _ _ h => ⟨Units.ext (Int.cast_injective (Prod.ext_iff.1 h).2),
      (Prod.ext_iff.1 h).1⟩
  · have h5 (i : ℤˣ) : (P' i).count (K' i) (fun z => s * (i * (o' i).sgn z
        ((P' i).linearization z))) = s * (i * (P' i).number (K' i) (o' i).sgn) := by
      simp only [← mul_assoc]
      rw [Problem.number, Problem.count, Problem.count, ← smul_eq_mul (s * (i : ℤ)), smul_finsum]
      exact finsum_congr fun _ => by split_ifs <;> simp
    simp only [h5] at h4
    rwa [← Finset.mul_sum, UnitsInt.univ, Finset.sum_pair (by decide), Units.val_one, Units.val_neg,
      Units.val_one, one_mul, neg_one_mul, ← sub_eq_add_neg] at h4
  · have h5 := h1 hz hr
    obtain ⟨L, hL', hi'⟩ := hr
    obtain ⟨L', hL'', rfl⟩ := (hL (hφ _ ⟨h5.1, h5.2.1⟩ h5.2.2)
      (· = withParameter L (2 * ((i : ℤ) : ℝ)))).2 ⟨L, hL', rfl⟩
    refine ⟨⟨h5.1, h5.2.1⟩,
      ⟨_, hL'', (isInvertible_withParameter_iff (two_mul_cast_ne_zero i)).2 hi'⟩, ?_⟩
    rw [hL''.linearization_eq, hL'.linearization_eq]
    have hz' : ((z.1, ((i : ℤ) : ℝ)), z.2) ∈ R.solutions V :=
      ⟨⟨hz.1.1, ((hP i z.1).isSolution_iff.2 hz.1).2, rfl⟩, hK _ hz.2.1⟩
    have h4 : (R.problem fun _ _ => ()).AgreesNear (((P i).problem fun _ _ => ()).comp Prod.fst)
        (z.1, ((i : ℤ) : ℝ)) := (hP i z.1).mono fun m hm => ⟨hm.1, hm.2.1, rfl⟩
    have h6 := h o (L := L) (c := 2 * ((i : ℤ) : ℝ))
      (z := (⟨((z.1, ((i : ℤ) : ℝ)), z.2), hz'⟩ : T.FieldSpace (R.solutions V)))
      ((Family.fst_comp_eq_fieldOperator hL' hz.1.isField).trans h4.fieldOperator_eq.symm) hi'
      (two_mul_cast_ne_zero i)
    refine (dif_pos hz').trans (h6.trans ?_)
    rw [hi, mul_assoc]
    refine congrArg (fun a : ℤ => s * (i * a)) (Eq.trans ?_ (dif_pos (h2 hz)).symm)
    exact hoo' i z.1 hz' (h2 hz) _
  · obtain ⟨h5, h6⟩ := Problem.mem_solutions_level.1 hz
    have h7 := hφ z hz hr.hasDimension.of_level
    obtain ⟨⟨l, t⟩, v⟩ := z
    obtain ⟨i, rfl⟩ := exists_cast_eq (h7.self_of_nhds.symm.trans h6)
    obtain ⟨L, hL', hi'⟩ := (hL h7 ContinuousLinearMap.IsInvertible).1 hr
    exact ⟨i, l, rfl, ⟨L, hL', (isInvertible_withParameter_iff (two_mul_cast_ne_zero i)).1 hi'⟩,
      fun B hB => ⟨(hP i l).isSolution_iff.1 (Problem.mem_solutions_level.1 hB).1.1, hB.2, h6⟩⟩

end MonopoleKnot.SpincBundle

end FurtherProofs
