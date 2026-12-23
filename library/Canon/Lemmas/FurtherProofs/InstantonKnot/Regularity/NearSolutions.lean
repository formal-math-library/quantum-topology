/-
Bounds of all derivatives for solutions near a connection.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.InteriorBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Leibniz
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.MiddleProducts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.RoughTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SliceEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SupBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.StripSize
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Perturbation

/-!
# Solutions near a connection

The connection `A + b` solves a perturbed equation of anti-self-duality, and `b` satisfies the gauge
fixing condition of `A`.  If such forms `b` are near a given form in `L⁴`, then they are bounded
with all their derivatives on compact sets, with bounds that do not depend on `b`.  The manifold
need not be compact or complete.

## Main definition

* `FurtherProofs.InstantonKnot.Perturbation.IsNearSolution P A h b`: the equation.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.exists_eLpNorm_orderSize_le`: the derivatives of the
  term of a perturbation on a compact set.
* `FurtherProofs.InstantonKnot.Perturbation.exists_orderSize_le_of_isNearSolution`: the bounds.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Manifold MeasureTheory Module Filter
open FurtherProofs.PropertyP (FormSpace formBracket)

noncomputable section

namespace FurtherProofs.InstantonKnot.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A a₀ h : M → FormSpace} {K : Set M}

/-- The derivatives of the term on a compact set are bounded by those of the connection on a larger
one. -/
theorem exists_eLpNorm_orderSize_le (P : Perturbation F) (hE : finrank ℝ E = 4) (hK : IsCompact K)
    (m : ℕ) : ∃ S, IsCompact S ∧ ∀ B : ℝ≥0, ∃ D : ℝ≥0, ∀ b, F.IsConnection b →
      eLpNorm (F.forms.orderSize m b) 2 (T.volume.restrict S) ≤ B →
        eLpNorm (F.values.orderSize m (P.toFun b)) 2 (T.volume.restrict K) ≤ D := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨K₁, hK₁, hKK⟩ := exists_compact_superset hK
  obtain ⟨L, hL, hLK⟩ := P.exists_isCompact hK₁
  obtain ⟨L', hL', hLL⟩ := exists_compact_superset hL
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞))
    hL.isClosed hLL
  have hχ : ContMDiff I 𝓘(ℝ) ∞ χ := χ.contMDiff
  have hs (b : M → FormSpace) : tsupport (fun x => χ x • b x) ⊆ L' :=
    closure_minimal (fun x hx => by_contra fun h' => hx (by simp [hχ0 x h'])) hL'.isClosed
  obtain ⟨C, hC⟩ := F.forms.exists_orderSize_field_le (F' := F.forms)
    (Y := fun x => χ x • ContinuousLinearMap.id ℝ FormSpace) (fun u hu => hu.smul hχ) hL' m
  refine ⟨L', hL', fun B => ?_⟩
  obtain ⟨D, hD⟩ := P.exists_eLpNorm_orderSize_toFun_le hE m hL' hK (C * B)
  refine ⟨D, fun b hb hB => ?_⟩
  have h1 : F.IsConnection fun x => χ x • b x := hb.smul hχ
  have h2 : eLpNorm (F.forms.orderSize m fun x => χ x • b x) 2 T.volume ≤ (C * B : ℝ≥0) := by
    rw [← eLpNorm_restrict_eq_of_support_subset (s := L') fun x hx => by_contra fun h =>
      hx (MetricBundle.orderSize_eq_zero_of_notMem_tsupport m fun h' => h (hs b h')),
      ENNReal.coe_mul]
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := C)
      (ae_restrict_of_forall_mem hL'.measurableSet fun x hx => ?_) 2).trans (mul_le_mul' le_rfl hB)
    exact hC b hb.1 x hx
  have h3 (x : M) (hx : x ∈ K) : F.values.orderSize m (P.toFun b) x =
      F.values.orderSize m (P.toFun fun x => χ x • b x) x := by
    refine MetricBundle.orderSize_congr_of_eventuallyEq m
      (eventually_of_mem (mem_interior_iff_mem_nhds.1 (hKK hx)) fun y hy => ?_)
    have h4 := enorm_toFun_sub_le (P := P) hb h1 y
    rw [hLK _ 0 (fun z hz => ?_) hy, P.majorant.toFun_zero, Pi.zero_apply, nonpos_iff_eq_zero,
      enorm_eq_zero, sub_eq_zero] at h4
    · exact h4
    · simp [(hχ1.self_of_nhdsSet) z hz]
  refine (eLpNorm_mono_enorm_ae (ae_restrict_of_forall_mem hK.measurableSet fun x hx => ?_)).trans
    (hD _ h1 (hs b) h2)
  rw [h3 x hx]

/-- **The equation near the connection `A`** with gauge fixing and with the right side `h`. -/
structure IsNearSolution (P : Perturbation F) (A h b : M → FormSpace) : Prop where
  isConnection : F.IsConnection b
  equation (x : M) : F.deformation A b x + (1 / 2 : ℝ) • formBracket (b x) (b x) +
    P.toFun (A + b) x = h x

variable {P : Perturbation F}

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- The equation in terms of the symbol. -/
theorem IsNearSolution.sum_deriv_eq {b : M → FormSpace} (hb : P.IsNearSolution A h b) (x : M) :
    ∑ i, valueSymbol ℍ[ℝ] i (F.forms.deriv i b x) = h x - (formBracket (A x) (b x) +
      (1 / 2 : ℝ) • formBracket (b x) (b x) + P.toFun (A + b) x) := by
  rw [← hb.equation x, QuaternionBundle.deformation_eq]
  abel

/-- **Solutions near a form** are bounded on compact sets. -/
theorem exists_norm_le_of_isNearSolution (hA : F.IsConnection A) (ha₀ : F.IsConnection a₀)
    (hh : F.values.IsSmooth h) (hK : IsCompact K) : ∃ ε : ℝ≥0, 0 < ε ∧ ∃ Λ : ℝ≥0, ∀ b,
      P.IsNearSolution A h b → eLpNorm (b - a₀) 4 T.volume ≤ ε → ∀ x ∈ K, ‖b x‖ₑ ≤ Λ := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨K₁, hK₁, hKK⟩ := exists_compact_superset hK
  obtain ⟨α, hα⟩ := hA.1.exists_orderSize_le_of_isCompact hK₁ 0
  obtain ⟨β, hβ⟩ := ha₀.1.exists_orderSize_le_of_isCompact hK₁ 0
  obtain ⟨η, hη⟩ := hh.exists_orderSize_le_of_isCompact hK₁ 0
  obtain ⟨δ, hδ⟩ := ((isParallelSymbol_iff.1 F.isParallelSymbol_valueSymbol).isSmooth
    (MetricBundle.isSmooth_gradient ha₀.1)).exists_orderSize_le_of_isCompact hK₁ 0
  simp only [MetricBundle.orderSize_zero, enorm_le_coe, ← NNReal.coe_le_coe, coe_nnnorm]
    at hα hβ hη hδ
  obtain ⟨ε, hε, h1⟩ := F.isParallelSymbol_valueSymbol.exists_norm_le_of_eLpNorm_le
    isDiracSymbol_valueSymbol hK isOpen_interior hKK
    (B := η + δ + P.bound + 32 * α * (1 + β) + 32 * (1 + β ^ 2)) (by positivity) one_pos
  refine ⟨ε, hε, 1 + β, fun b hb hbε x hx => enorm_le_coe.2 ?_⟩
  have h2 := h1 (b - a₀) (fun y _ => (hb.isConnection.1.sub ha₀.1).isSmoothAt y) (fun y hy => ?_)
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hbε) x hx
  · exact (norm_le_norm_sub_add (b x) (a₀ x)).trans
      (add_le_add h2 (hβ x (interior_subset (hKK hx))))
  have hy' := interior_subset hy
  have h3 : ∑ i, valueSymbol ℍ[ℝ] i (F.forms.deriv i (b - a₀) y) =
      h y - (formBracket (A y) (b y) + (1 / 2 : ℝ) • formBracket (b y) (b y) + P.toFun (A + b) y) -
        symbolMap (valueSymbol ℍ[ℝ]) (F.forms.gradient a₀ y) := by
    have h4 (i : Fin 4) : F.forms.deriv i (b - a₀) y = F.forms.deriv i b y - F.forms.deriv i a₀ y :=
      F.forms.deriv_sub (hb.isConnection.1.isDiffAt y) (ha₀.1.isDiffAt y)
    simp only [h4, map_sub, Finset.sum_sub_distrib, hb.sum_deriv_eq]
    rfl
  have h4 : ‖P.toFun (A + b) y‖ ≤ P.bound := enorm_le_coe.1 (P.enorm_le y (hA.add hb.isConnection))
  have h5 : ‖b y‖ ≤ ‖(b - a₀) y‖ + β := (norm_le_norm_sub_add (b y) (a₀ y)).trans
    (add_le_add le_rfl (hβ y hy'))
  have h6 : ‖formBracket (A y) (b y)‖ ≤ 32 * α * (‖(b - a₀) y‖ + β) :=
    (PropertyP.norm_formBracket_le _ _).trans (by
      rw [mul_assoc]
      gcongr
      exact hα y hy')
  have h7 : ‖(1 / 2 : ℝ) • formBracket (b y) (b y)‖ ≤ 16 * (‖(b - a₀) y‖ + β) ^ 2 := by
    rw [norm_smul, show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num]
    have h8 := PropertyP.norm_formBracket_le (b y) (b y)
    have h9 := mul_self_le_mul_self (norm_nonneg (b y)) h5
    linarith
  rw [h3]
  set r := ‖(b - a₀) y‖
  have hr : 0 ≤ r := norm_nonneg _
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add (hη y hy')
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h6 h7)) h4))))
      (hδ y hy')).trans ?_)
  have h8 := sq_nonneg (r - β)
  have hα0 : (0 : ℝ) ≤ α := α.2
  have hβ0 : (0 : ℝ) ≤ β := β.2
  have hη0 : (0 : ℝ) ≤ η := η.2
  have hδ0 : (0 : ℝ) ≤ δ := δ.2
  have hP0 : (0 : ℝ) ≤ P.bound := P.bound.2
  have h9 : 0 ≤ r + r ^ 2 := by positivity
  have h10 : 32 * α * (r + β) ≤ 32 * α * (1 + β) * (1 + r + r ^ 2) := by
    have : r + β ≤ (1 + β) * (1 + r + r ^ 2) := by nlinarith [mul_nonneg hβ0 h9]
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 32 * (α : ℝ))]
  have h11 : 16 * (r + β) ^ 2 ≤ 32 * (1 + β ^ 2) * (1 + r + r ^ 2) := by
    nlinarith [mul_nonneg (sq_nonneg (β : ℝ)) h9]
  have h12 := mul_nonneg (add_nonneg (add_nonneg hη0 hδ0) hP0) h9
  linarith

omit [SigmaCompactSpace M] in
/-- Bounded functions on a compact set. -/
private theorem exists_eLpNorm_le_of_le (hK : IsCompact K) (Λ : ℝ≥0) : ∃ C : ℝ≥0,
    ∀ f : M → ℝ≥0∞, (∀ x ∈ K, f x ≤ Λ) → eLpNorm f 2 (T.volume.restrict K) ≤ C := by
  have := isFiniteMeasure_restrict.2 (hK.measure_ne_top (μ := T.volume))
  have h := (memLp_const_enorm (μ := T.volume.restrict K) (p := 2) (c := (Λ : ℝ≥0∞)) (by simp)).2.ne
  exact ⟨_, fun f hf => (eLpNorm_mono_enorm_ae (ae_restrict_of_forall_mem hK.measurableSet
    hf)).trans_eq (ENNReal.coe_toNNReal h).symm⟩

/-- The derivatives in the mean. -/
private theorem exists_eLpNorm_orderSize_le_of_isNearSolution (hE : finrank ℝ E = 4)
    (hA : F.IsConnection A) (ha₀ : F.IsConnection a₀) (hh : F.values.IsSmooth h) (m : ℕ)
    (hK : IsCompact K) : ∃ ε : ℝ≥0, 0 < ε ∧ ∃ C : ℝ≥0, ∀ b, P.IsNearSolution A h b →
      eLpNorm (b - a₀) 4 T.volume ≤ ε →
        eLpNorm (F.forms.orderSize m b) 2 (T.volume.restrict K) ≤ C := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  induction m generalizing K with
  | zero =>
    obtain ⟨ε, hε, Λ, hΛ⟩ := exists_norm_le_of_isNearSolution (P := P) hA ha₀ hh hK
    obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_le (T := T) hK Λ
    exact ⟨ε, hε, C, fun b hb hbε => hC _ (hΛ b hb hbε)⟩
  | succ m ih =>
    obtain ⟨K₁, hK₁, hKK⟩ := exists_compact_superset hK
    obtain ⟨K₂, hK₂, hKK₂⟩ := exists_compact_superset hK₁
    obtain ⟨S, hS, hP⟩ := P.exists_eLpNorm_orderSize_le hE hK₁ m
    -- the bounds on a large compact set
    obtain ⟨ε₁, hε₁, Λ, hΛ⟩ := exists_norm_le_of_isNearSolution (P := P) hA ha₀ hh hK₁
    obtain ⟨ε₂, hε₂, B, hB⟩ := ih (hK₂.union hS)
    -- the terms of the equation
    obtain ⟨α, hα⟩ := hA.1.exists_orderSize_le_of_isCompact hS m
    obtain ⟨α', hα'⟩ := exists_eLpNorm_le_of_le (T := T) hS α
    obtain ⟨η, hη⟩ := hh.exists_orderSize_le_of_isCompact hK₁ m
    obtain ⟨η', hη'⟩ := exists_eLpNorm_le_of_le (T := T) hK₁ η
    obtain ⟨D₁, hD₁⟩ := F.forms.exists_orderSize_field_le (F' := F.values)
      (Y := fun x => formBracket (A x))
      (fun u hu => F.isParallelPairing_formBracket.isSmooth hA.1 hu) hK₁ m
    have hβ := F.isParallelPairing_formBracket.const_smul (1 / 2)
    obtain ⟨P', hP'⟩ := hβ.exists_orderSize_le m
    let J : PropertyP.Majorant T.volume :=
      { toFun := fun f => f
        bound := 1
        mono := fun h => h
        add_le := fun _ _ => le_rfl
        smul := fun _ _ _ => rfl
        measurable := fun h => h
        eLpNorm_le := fun _ _ => by simp }
    obtain ⟨D₂, hD₂⟩ := F.forms.exists_eLpNorm_le_of_products hE F.forms J hK₁ hK₂ hKK₂
      (fun _ _ h => h) (Γ := 1) (fun _ => le_rfl) m (α := {u // F.IsConnection u})
      (A := fun u => u.1) (a := fun u => u.1) (fun u => u.2.1) (fun u => u.2.1)
      (b := fun u => F.values.orderSize m fun x =>
        ((1 / 2 : ℝ) • formBracket.toLinearMap₁₂) (u.1 x) (u.1 x))
      (fun K => ⟨P' * K, fun u x _ R Q hR h1 h2 => (hP' _ _ u.2.1 u.2.1 x R K Q
        (by exact_mod_cast hR) h1 h2).trans_eq (by push_cast; rfl)⟩) (Λ + B + 1)
    obtain ⟨D₃, hD₃⟩ := hP (α' + B)
    obtain ⟨C, hC⟩ := F.isParallelSymbol_valueSymbol.exists_eLpNorm_orderSize_succ_le
      isDiracSymbol_valueSymbol hK hK₁ hKK m
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, C * (B + (η' + (D₁ * B + (D₂ * (Λ + B + 1) + D₃)))),
      fun b hb hbε => ?_⟩
    have h1 := hΛ b hb (hbε.trans (by exact_mod_cast min_le_left _ _))
    have h2 := hB b hb (hbε.trans (by exact_mod_cast min_le_right _ _))
    have h3 : eLpNorm (F.forms.orderSize m b) 2 (T.volume.restrict K₁) ≤ B :=
      (eLpNorm_mono_measure _ (Measure.restrict_mono (hKK₂.trans (interior_subset.trans
        subset_union_left)) le_rfl)).trans h2
    have h4 : eLpNorm (F.forms.orderSize m b) 2 (T.volume.restrict K₂) ≤ B :=
      (eLpNorm_mono_measure _ (Measure.restrict_mono subset_union_left le_rfl)).trans h2
    have h5 : eLpNorm (F.forms.orderSize m b) 2 (T.volume.restrict S) ≤ B :=
      (eLpNorm_mono_measure _ (Measure.restrict_mono subset_union_right le_rfl)).trans h2
    have s0 := hb.isConnection.1
    have s1 := F.isParallelPairing_formBracket.isSmooth hA.1 s0
    have s2 := hβ.isSmooth s0 s0
    have s3 := P.isSmooth (hA.add hb.isConnection)
    -- the bounds of the terms
    have t1 : eLpNorm (F.values.orderSize m fun x => formBracket (A x) (b x)) 2
        (T.volume.restrict K₁) ≤ D₁ * B :=
      (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := D₁) (ae_restrict_of_forall_mem
        hK₁.measurableSet fun x hx => hD₁ b hb.isConnection.1 x hx) 2).trans (mul_le_mul' le_rfl h3)
    have t2 : eLpNorm (F.values.orderSize m fun x =>
        ((1 / 2 : ℝ) • formBracket.toLinearMap₁₂) (b x) (b x)) 2 (T.volume.restrict K₁) ≤
          D₂ * (Λ + B + 1 : ℝ≥0) := by
      have h6 : (Λ : ℝ≥0∞) ≤ (Λ + B + 1 : ℝ≥0) :=
        ENNReal.coe_le_coe.2 (le_self_add.trans le_self_add)
      have h7 : (B : ℝ≥0∞) ≤ (Λ + B + 1 : ℝ≥0) :=
        ENNReal.coe_le_coe.2 (le_add_self.trans le_self_add)
      exact hD₂ ⟨b, hb.isConnection⟩ (Λ + B + 1) (by positivity)
        (fun x hx => ⟨(h1 x hx).trans h6, (h1 x hx).trans h6⟩) (h4.trans h7) (h4.trans h7)
    have t3 : eLpNorm (F.values.orderSize m (P.toFun (A + b))) 2 (T.volume.restrict K₁) ≤ D₃ := by
      refine hD₃ _ (hA.add hb.isConnection) ?_
      refine (eLpNorm_mono_enorm fun x => MetricBundle.orderSize_add_le m hA.1 s0 x).trans
        ((eLpNorm_add_le (MetricBundle.measurable_orderSize m hA.1).aestronglyMeasurable
          (MetricBundle.measurable_orderSize m s0).aestronglyMeasurable one_le_two).trans ?_)
      rw [ENNReal.coe_add]
      exact add_le_add (hα' _ hα) h5
    refine (hC b hb.isConnection.1).trans ?_
    push_cast
    refine mul_le_mul' le_rfl (add_le_add h3 ?_)
    set f₂ := fun x => ((1 / 2 : ℝ) • formBracket.toLinearMap₁₂) (b x) (b x)
    have s4 := s2.add s3
    have s5 := s1.add s4
    have h6 : (fun x => ∑ i, valueSymbol ℍ[ℝ] i (F.forms.deriv i b x)) = fun x => h x +
        (-1 : ℝ) • (formBracket (A x) (b x) + (f₂ x + P.toFun (A + b) x)) := by
      funext x
      rw [hb.sum_deriv_eq, neg_one_smul, ← sub_eq_add_neg, ← add_assoc]
      rfl
    have h7 (x : M) : F.values.orderSize m (fun x => h x +
        (-1 : ℝ) • (formBracket (A x) (b x) + (f₂ x + P.toFun (A + b) x))) x ≤
          F.values.orderSize m h x + (F.values.orderSize m (fun x => formBracket (A x) (b x)) x +
            (F.values.orderSize m f₂ x + F.values.orderSize m (P.toFun (A + b)) x)) := by
      refine (MetricBundle.orderSize_add_le m hh (s5.const_smul (-1)) x).trans
        (add_le_add le_rfl ?_)
      rw [MetricBundle.orderSize_const_smul m s5, enorm_neg, enorm_one, one_mul]
      exact (MetricBundle.orderSize_add_le m s1 s4 x).trans
        (add_le_add le_rfl (MetricBundle.orderSize_add_le m s2 s3 x))
    rw [h6]
    have q {f : M → FormSpace} (hf : F.values.IsSmooth f) :=
      (MetricBundle.measurable_orderSize m hf).aestronglyMeasurable (μ := T.volume.restrict K₁)
    refine (eLpNorm_mono_enorm h7).trans ((eLpNorm_add_le (q hh) ((q s1).add ((q s2).add (q s3)))
      one_le_two).trans (add_le_add (hη' _ hη) ((eLpNorm_add_le (q s1) ((q s2).add (q s3))
        one_le_two).trans (add_le_add t1 ((eLpNorm_add_le (q s2) (q s3) one_le_two).trans
          (add_le_add (t2.trans_eq ?_) t3))))))
    push_cast
    rfl

/-- **Solutions near a form** have bounded derivatives of all orders on compact sets. -/
theorem exists_orderSize_le_of_isNearSolution (hE : finrank ℝ E = 4) (hA : F.IsConnection A)
    (ha₀ : F.IsConnection a₀) (hh : F.values.IsSmooth h) (m : ℕ) (hK : IsCompact K) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∃ C : ℝ≥0, ∀ b, P.IsNearSolution A h b → eLpNorm (b - a₀) 4 T.volume ≤ ε →
      ∀ x ∈ K, F.forms.orderSize m b x ≤ C := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨K₁, hK₁, hKK⟩ := exists_compact_superset hK
  obtain ⟨ε, hε, B, hB⟩ := exists_eLpNorm_orderSize_le_of_isNearSolution (P := P) hE hA ha₀ hh
    (m + 4) hK₁
  obtain ⟨D, hD⟩ := F.forms.exists_orderSize_le_eLpNorm hK hKK m
  refine ⟨ε, hε, D * B, fun b hb hbε x hx => (hD b hb.isConnection.1 x hx).trans ?_⟩
  rw [hE, ENNReal.coe_mul]
  exact mul_le_mul' le_rfl (hB b hb hbε)

end FurtherProofs.InstantonKnot.Perturbation
