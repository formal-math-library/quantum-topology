/-
Stability of the standard connection on the projective plane for other metrics and perturbations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Transgression
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.CurvatureSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Stability
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Near

/-!
# Stability for other metrics and perturbations

On the projective plane a connection which is almost anti-self-dual is close to the standard one.
The same holds for a metric close to that of Fubini and Study and for the equation with a small
term, if this equation has a solution.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_gaugeTransform_near_of_term`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (IsNearOne selfDual selfDualForm rotated)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Pointwise

variable {V : Type*} [NormedAddCommGroup V]

/-- The squared length of a sum of three vectors. -/
private theorem norm_add_add_sq_le (a b c : V) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add₃_le (a := a) (b := b) (c := c)) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

/-- A matrix close to one changes the self-dual part of a two-form little. -/
private theorem sum_norm_selfDual_rotated_sub_sq_le [NormedSpace ℝ V]
    {S : Matrix (Fin 4) (Fin 4) ℝ} {δ : ℝ} (hS : IsNearOne S δ) (hδ : δ ≤ 1)
    (Φ : Fin 4 → Fin 4 → V) : ∑ i, ‖selfDual (rotated S Φ) i - selfDual Φ i‖ ^ 2 ≤
      1728 * δ ^ 2 * ∑ k, ∑ l, ‖Φ k l‖ ^ 2 := by
  set N : ℝ := ∑ k, ∑ l, ‖Φ k l‖ with hN
  have h1 (i : Fin 3) : ‖selfDual (rotated S Φ) i - selfDual Φ i‖ ≤ 6 * δ * N := by
    refine (congrArg norm (add_sub_add_comm _ _ _ _)).trans_le ((norm_add_le _ _).trans ?_)
    linarith [hS.norm_rotated_sub_le hδ Φ 0 i.succ,
      hS.norm_rotated_sub_le hδ Φ (i + 1).succ (i + 2).succ]
  have h2 : N ^ 2 ≤ 16 * ∑ k, ∑ l, ‖Φ k l‖ ^ 2 := by
    have h (a : Fin 4 → ℝ) : (∑ k, a k) ^ 2 ≤ 4 * ∑ k, a k ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
    refine (h _).trans ?_
    have h' := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h fun l => ‖Φ k l‖
    rw [← Finset.mul_sum] at h'
    linarith
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h1 i) 2).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg δ)]

end Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

namespace QuaternionBundle

/-- The self-dual part of the curvature for another metric. -/
private theorem selfDualCurvature_stretch (G : T.Stretch) (hA : F.IsConnection A) (i : Fin 3)
    (x : M) : (F.stretch G).selfDualCurvature (G.components A) i x =
      selfDual (rotated (G.toFun x) fun a b => F.curvature A a b x) i := by
  simp only [selfDualCurvature, F.curvature_stretch G (hA.1.isSmoothAt x)]

variable [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- The self-dual part of the curvature is square integrable. -/
private theorem memLp_selfDualCurvature {T : MetricFrame I M 4} {F : QuaternionBundle T}
    {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hA : F.IsConnection A) (μ : Measure M)
    [IsFiniteMeasure μ] (i : Fin 3) : MemLp (F.selfDualCurvature A i) 2 μ := by
  have h := isSmooth_selfDualCurvature hA.1
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuous_norm.continuousOn
  refine MemLp.of_bound (C := C) ?_ (.of_forall fun x => ?_)
  · exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i.succ).continuous.comp_stronglyMeasurable
      h.stronglyMeasurable).aestronglyMeasurable
  · exact (PiLp.norm_apply_le _ i.succ).trans (by simpa using hC x (mem_univ x))

omit [TopologicalSpace M] [BorelSpace M] [CompactSpace M] in
/-- A finite sum of squares of square integrable functions. -/
private theorem integrable_sum_norm_sq {g : Fin 3 → M → ℍ[ℝ]} {μ : Measure M}
    (hg : ∀ i, MemLp (g i) 2 μ) : Integrable (fun x => ∑ i, ‖g i x‖ ^ 2) μ :=
  integrable_finsetSum _ fun i _ => (hg i).integrable_norm_pow two_ne_zero

variable [MeasurableSpace E] [BorelSpace E] [T2Space M]

/-- The self-dual part of the curvature is small if it is small for a metric close to the given one,
up to a small perturbation. -/
private theorem integral_selfDualCurvature_le {G : T.Stretch} {δ : ℝ}
    (hG : ∀ x, IsNearOne (G.toFun x) δ) (h0 : 0 ≤ δ) (hδ : δ ≤ 1 / 144) (hA : F.IsConnection A)
    {τ : Fin 3 → M → ℍ[ℝ]} (hτ : ∀ i, MemLp (τ i) 2 T.volume) :
    ∫ x, ∑ i, ‖F.selfDualCurvature A i x‖ ^ 2 ∂T.volume ≤
      6 * ∫ x, ∑ i, ‖(F.stretch G).selfDualCurvature (G.components A) i x + τ i x‖ ^ 2 ∂T.volume +
        6 * ∫ x, ∑ i, ‖τ i x‖ ^ 2 ∂T.volume +
          288 * δ * |∫ x, F.chargeDensity 0 x ∂T.volume| := by
  have : IsFiniteMeasure T.volume := CompactSpace.isFiniteMeasure
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hi {g : M → ℝ} (hg : Continuous g) : Integrable g T.volume :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hc (B) (hB : F.IsConnection B) : Integrable (F.chargeDensity B) T.volume :=
    hi (continuous_chargeDensity hB)
  have h1 : ∫ x, F.chargeDensity A x ∂T.volume = ∫ x, F.chargeDensity 0 x ∂T.volume := by
    have h := (integral_chargeDensity_sub_eq_zero F.isConnection_zero hA
      (HasCompactSupport.of_compactSpace _)).2
    rwa [integral_sub (hc _ hA) (hc _ F.isConnection_zero), sub_eq_zero] at h
  have he := hi (continuous_energyDensity hA)
  set p : M → ℝ := fun x => ∑ i, ‖F.selfDualCurvature A i x‖ ^ 2
  have hp : Integrable p T.volume := integrable_sum_norm_sq (memLp_selfDualCurvature hA _)
  have h3 : ∫ x, F.energyDensity A x ∂T.volume =
      ∫ x, p x ∂T.volume + 2 * ∫ x, F.chargeDensity 0 x ∂T.volume := by
    rw [← h1, ← integral_const_mul, ← integral_add hp ((hc A hA).const_mul 2)]
    exact integral_congr_ae (.of_forall fun x => F.energyDensity_eq A x)
  set q : M → ℝ := fun x =>
    ∑ i, ‖(F.stretch G).selfDualCurvature (G.components A) i x + τ i x‖ ^ 2
  set t : M → ℝ := fun x => ∑ i, ‖τ i x‖ ^ 2
  have hq : Integrable q T.volume := integrable_sum_norm_sq fun i =>
    (memLp_selfDualCurvature ((F.isConnection_components G).2 hA) _ i).add (hτ i)
  have ht : Integrable t T.volume := integrable_sum_norm_sq hτ
  have h4 (x : M) : p x ≤ 3 * (q x + t x + 3456 * δ ^ 2 * F.energyDensity A x) := by
    have h5 : ∑ i, ‖(F.stretch G).selfDualCurvature (G.components A) i x -
        F.selfDualCurvature A i x‖ ^ 2 ≤ 1728 * δ ^ 2 * (2 * F.energyDensity A x) := by
      rw [F.two_mul_energyDensity]
      simp only [selfDualCurvature_stretch G hA]
      exact sum_norm_selfDual_rotated_sub_sq_le (hG x) (by linarith) _
    have h6 (a b t : ℍ[ℝ]) : ‖b‖ ^ 2 ≤ 3 * (‖a + t‖ ^ 2 + ‖t‖ ^ 2 + ‖a - b‖ ^ 2) := by
      have h := norm_add_add_sq_le (a + t) (-t) (-(a - b))
      rwa [show a + t + -t + -(a - b) = b by abel, norm_neg, norm_neg] at h
    calc p x ≤ ∑ i, 3 * (‖(F.stretch G).selfDualCurvature (G.components A) i x + τ i x‖ ^ 2 +
          ‖τ i x‖ ^ 2 + ‖(F.stretch G).selfDualCurvature (G.components A) i x -
            F.selfDualCurvature A i x‖ ^ 2) := Finset.sum_le_sum fun i _ => h6 _ _ _
      _ = 3 * (q x + t x + ∑ i, ‖(F.stretch G).selfDualCurvature (G.components A) i x -
            F.selfDualCurvature A i x‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ _ := by linarith
  have h5 := integral_mono hp (((hq.add ht).add (he.const_mul (3456 * δ ^ 2))).const_mul 3) h4
  rw [integral_const_mul, integral_add' (hq.add ht) (he.const_mul _), integral_add' hq ht,
    integral_const_mul, h3] at h5
  have h6 : 0 ≤ ∫ x, p x ∂T.volume :=
    integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have h7 : δ ^ 2 ≤ 1 / 144 * δ := by nlinarith
  have h8 := mul_le_mul_of_nonneg_right (h7.trans
    (mul_le_mul_of_nonneg_left hδ (by norm_num))) h6
  have h9 := mul_le_mul_of_nonneg_left (le_abs_self (∫ x, F.chargeDensity 0 x ∂T.volume))
    (sq_nonneg δ)
  have h10 := mul_le_mul_of_nonneg_right h7 (abs_nonneg (∫ x, F.chargeDensity 0 x ∂T.volume))
  linarith

variable (hA : F.IsConnection A) (hB : F.IsConnection B)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] in
/-- The difference of the curvatures of two connections, as a map of homomorphisms, is a part of the
second covariant derivative. -/
private theorem sum_norm_curvature_mul_sub_sq_le {f : M → ℍ[ℝ]} (hf : F.IsSmooth f) (x : M) :
    ∑ a, ∑ b, ‖F.curvature A a b x * f x - f x * F.curvature B a b x‖ ^ 2 ≤
      4 * ‖(F.between hA hB).forms.gradient (F.defect A B f) x‖ ^ 2 := by
  set D : Fin 4 → Fin 4 → ℍ[ℝ] := fun a b => (F.between hA hB).forms.deriv a (F.defect A B f) x b
  have h1 (a b : Fin 4) :
      F.curvature A a b x * f x - f x * F.curvature B a b x = D a b - D b a := by
    have hf' : (F.between hA hB).IsSmoothAt f x := hf.isSmoothAt x
    rw [← curvatureMap_between hA hB, ← MetricBundle.extDeriv_gradient hf', gradient_between]
    rfl
  have h2 : ‖(F.between hA hB).forms.gradient (F.defect A B f) x‖ ^ 2 = ∑ a, ∑ b, ‖D a b‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun a _ => PiLp.norm_sq_eq_of_L2 _ _
  have h3 (a b : ℍ[ℝ]) : ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  simp only [h1, h2]
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h3 (D a b) (D b a)).trans ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => ‖D b a‖ ^ 2)]
  linarith

/-- The self-dual parts of the curvatures of two connections, as maps of homomorphisms, if the
self-dual parts for a metric close to the given one are small, up to small perturbations. -/
private theorem integral_selfDualCurvature_mul_sub_le {G : T.Stretch} {δ ε : ℝ}
    (hG : ∀ x, IsNearOne (G.toFun x) δ) (h0 : 0 ≤ δ) (hδ : δ ≤ 1 / 144)
    {τ τ' : Fin 3 → M → ℍ[ℝ]} (hτ : ∀ i, MemLp (τ i) 2 T.volume ∧ MemLp (τ' i) 2 T.volume)
    (hB' : ∀ i x, (F.stretch G).selfDualCurvature (G.components B) i x + τ' i x = 0)
    (hε : ∫ x, ∑ i, ‖(F.stretch G).selfDualCurvature (G.components A) i x + τ i x‖ ^ 2 ∂T.volume ≤
      ε) {f : M → ℍ[ℝ]} {s : ℝ} (hf : F.IsSmooth f) (hs : ∀ x, ‖f x‖ ≤ s)
    (h : ∫ x, ∑ i, ‖τ i x * f x - f x * τ' i x‖ ^ 2 ∂T.volume ≤
      δ * ∫ x, (‖F.defect A B f x‖ ^ 2 +
        ‖(F.between hA hB).forms.gradient (F.defect A B f) x‖ ^ 2) ∂T.volume) :
    ∫ x, ∑ i, ‖F.selfDualCurvature A i x * f x - f x * F.selfDualCurvature B i x‖ ^ 2 ∂T.volume ≤
      3 * ε * s ^ 2 + 147 * δ * ∫ x, (‖F.defect A B f x‖ ^ 2 +
        ‖(F.between hA hB).forms.gradient (F.defect A B f) x‖ ^ 2) ∂T.volume := by
  have : IsFiniteMeasure T.volume := CompactSpace.isFiniteMeasure
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set d : M → ℝ := fun x => ‖F.defect A B f x‖ ^ 2
  set g : M → ℝ := fun x => ‖(F.between hA hB).forms.gradient (F.defect A B f) x‖ ^ 2
  set q : M → ℝ := fun x =>
    ∑ i, ‖(F.stretch G).selfDualCurvature (G.components A) i x + τ i x‖ ^ 2
  set t : M → ℝ := fun x => ∑ i, ‖τ i x * f x - f x * τ' i x‖ ^ 2
  have hdef : (F.between hA hB).forms.IsSmooth (F.defect A B f) := isSmooth_defect hA.1 hB.1 hf
  have hd : Integrable d T.volume :=
    (hdef.memLp 2 (HasCompactSupport.of_compactSpace _)).integrable_norm_pow two_ne_zero
  have hg : Integrable g T.volume :=
    (hdef.memLp_gradient (HasCompactSupport.of_compactSpace _) 2).integrable_norm_pow two_ne_zero
  have hq : Integrable q T.volume := integrable_sum_norm_sq fun i =>
    (memLp_selfDualCurvature ((F.isConnection_components G).2 hA) _ i).add (hτ i).1
  have hfm : AEStronglyMeasurable f T.volume := hf.stronglyMeasurable.aestronglyMeasurable
  have ht : Integrable t T.volume := integrable_sum_norm_sq fun i => by
    refine MemLp.sub ((hτ i).1.of_le_mul (c := s) ((hτ i).1.aestronglyMeasurable.mul hfm)
      (.of_forall fun x => ?_)) ((hτ i).2.of_le_mul (c := s)
        (hfm.mul (hτ i).2.aestronglyMeasurable) (.of_forall fun x => ?_))
    · rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hs x) (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hs x) (norm_nonneg _)
  have h1 (x : M) : ∑ i, ‖F.selfDualCurvature A i x * f x - f x * F.selfDualCurvature B i x‖ ^ 2 ≤
      3 * (s ^ 2 * q x + t x + 6912 * δ ^ 2 * g x) := by
    set Φ : Fin 4 → Fin 4 → ℍ[ℝ] := fun a b =>
      F.curvature A a b x * f x - f x * F.curvature B a b x
    have e1 (i : Fin 3) : F.selfDualCurvature A i x * f x - f x * F.selfDualCurvature B i x =
        selfDual Φ i := by
      simp only [selfDualCurvature, selfDual, Φ]
      noncomm_ring
    have e2 (i : Fin 3) : selfDual (rotated (G.toFun x) Φ) i =
        ((F.stretch G).selfDualCurvature (G.components A) i x + τ i x) * f x -
          (τ i x * f x - f x * τ' i x) := by
      have h : selfDual (rotated (G.toFun x) Φ) i =
          (F.stretch G).selfDualCurvature (G.components A) i x * f x -
            f x * (F.stretch G).selfDualCurvature (G.components B) i x := by
        simp only [selfDualCurvature_stretch G hA, selfDualCurvature_stretch G hB, selfDual,
          rotated, Φ, smul_sub, Finset.sum_sub_distrib, add_mul, mul_add, Finset.sum_mul,
          Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
        abel
      rw [h, eq_neg_of_add_eq_zero_left (hB' i x)]
      noncomm_ring
    have e3 := (sum_norm_selfDual_rotated_sub_sq_le (hG x) (by linarith) Φ).trans
      (mul_le_mul_of_nonneg_left (sum_norm_curvature_mul_sub_sq_le hA hB hf x) (by positivity))
    have e4 (i : Fin 3) : ‖selfDual Φ i‖ ^ 2 ≤
        3 * (s ^ 2 * ‖(F.stretch G).selfDualCurvature (G.components A) i x + τ i x‖ ^ 2 +
          ‖τ i x * f x - f x * τ' i x‖ ^ 2 + ‖selfDual (rotated (G.toFun x) Φ) i -
            selfDual Φ i‖ ^ 2) := by
      have h6 {a b v w : ℍ[ℝ]} (hv : v = a - b) :
          ‖w‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖v - w‖ ^ 2) := by
        have h := norm_add_add_sq_le a (-b) (-(v - w))
        rwa [show a + -b + -(v - w) = w by rw [hv]; abel, norm_neg, norm_neg] at h
      have h := h6 (w := selfDual Φ i) (e2 i)
      rw [norm_mul, mul_pow] at h
      have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hs x) 2)
        (sq_nonneg ‖(F.stretch G).selfDualCurvature (G.components A) i x + τ i x‖)
      linarith
    simp only [e1]
    refine (Finset.sum_le_sum fun i _ => e4 i).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (e3.trans_eq ?_)) (by norm_num)
    ring
  have h2 := integral_mono_of_nonneg (.of_forall fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
    ((((hq.const_mul (s ^ 2)).add ht).add (hg.const_mul (6912 * δ ^ 2))).const_mul 3)
      (.of_forall h1)
  refine h2.trans ?_
  rw [integral_const_mul, integral_add' ((hq.const_mul _).add ht) (hg.const_mul _),
    integral_add' (hq.const_mul _) ht, integral_const_mul, integral_const_mul]
  have h3 : ∫ x, g x ∂T.volume ≤ ∫ x, (d x + g x) ∂T.volume :=
    integral_mono hg (hd.add hg) fun x => le_add_of_nonneg_left (sq_nonneg _)
  have h4 : 0 ≤ ∫ x, g x ∂T.volume := integral_nonneg fun x => sq_nonneg _
  have h5 := mul_le_mul_of_nonneg_left hε (sq_nonneg s)
  have h6 : δ ^ 2 ≤ 1 / 144 * δ := by nlinarith
  have h7 := (mul_le_mul_of_nonneg_right h6 h4).trans
    (mul_le_mul_of_nonneg_left h3 (by positivity))
  linarith

/-- **Stability of the standard connection on the projective plane** for metrics close to that of
Fubini and Study and small perturbations: if the connection `B` solves the equation, then a
connection which solves it up to a small error is close to `B` in some gauge. -/
theorem exists_gaugeTransform_near_of_term [SigmaCompactSpace M] [PreconnectedSpace M]
    (hT : T.IsFubiniStudy) (hr : ∀ p, ∃ r, T.IsCosineSq p r) (hF : F.IsKaehler) :
    ∃ η > 0, ∃ C : ℝ, ∀ (G : T.Stretch),
      (∀ x i j, |G.toFun x i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| ≤ η) →
      ∀ {A B} (hA : F.IsConnection A) (hB : F.IsConnection B) {τ τ' : Fin 3 → M → ℍ[ℝ]},
      (∀ i, MemLp (τ i) 2 T.volume ∧ MemLp (τ' i) 2 T.volume) →
      ∫ x, ∑ i, (‖τ i x‖ ^ 2 + ‖τ' i x‖ ^ 2) ∂T.volume ≤ η →
      (∀ f, F.IsSmooth f → ∫ x, ∑ i, ‖τ i x * f x - f x * τ' i x‖ ^ 2 ∂T.volume ≤
        η * ∫ x, (‖F.defect A B f x‖ ^ 2 +
          ‖(F.between hA hB).forms.gradient (F.defect A B f) x‖ ^ 2) ∂T.volume) →
      (∀ i x, (F.stretch G).selfDualCurvature (G.components B) i x + τ' i x = 0) →
      ∀ ε ≤ η, ∫ x, ∑ i, ‖(F.stretch G).selfDualCurvature (G.components A) i x +
        τ i x‖ ^ 2 ∂T.volume ≤ ε →
      ∃ u ∈ F.gaugeGroup,
        ∫ x, ∑ i, ∑ j, ‖F.curvature (F.gaugeTransform u A) i j x - F.curvature B i j x‖ ^ 2
          ∂T.volume ≤ C * ε ∧
        ∫ x, ‖F.gaugeTransform u A x - B x‖ ^ 2 ∂T.volume ≤ C * ε ∧
        ∫ x, ‖F.gaugeTransform u A x - B x‖ ^ 4 ∂T.volume ≤ C * ε ^ 2 := by
  have : IsFiniteMeasure T.volume := CompactSpace.isFiniteMeasure
  obtain ⟨κ, hκ, C, h⟩ := exists_gaugeTransform_near hT hr hF
  set c := |∫ x, F.chargeDensity 0 x ∂T.volume|
  have hc : 0 ≤ c := abs_nonneg _
  have hη : 0 < min (1 / 144) (κ / (147 + 576 * c)) := by positivity
  refine ⟨_, hη, 9 * |C|, fun G hG A B hA hB τ τ' hτ hτ' hττ' hB' ε hε hAε => ?_⟩
  set η := min (1 / 144) (κ / (147 + 576 * c))
  have hη1 : η ≤ 1 / 144 := min_le_left _ _
  have hη2 : η * (147 + 576 * c) ≤ κ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hε0 : 0 ≤ ε := (integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _).trans hAε
  have h0 : ∫ x, ∑ i, (‖F.selfDualCurvature A i x‖ ^ 2 + ‖F.selfDualCurvature B i x‖ ^ 2)
      ∂T.volume ≤ κ := by
    have hi {τ : Fin 3 → M → ℍ[ℝ]} (hτ : ∀ i, MemLp (τ i) 2 T.volume) := integrable_sum_norm_sq hτ
    simp only [Finset.sum_add_distrib] at hτ' ⊢
    rw [integral_add (hi fun i => (hτ i).1) (hi fun i => (hτ i).2)] at hτ'
    rw [integral_add (hi (memLp_selfDualCurvature hA _)) (hi (memLp_selfDualCurvature hB _))]
    have h1 := integral_selfDualCurvature_le hG hη.le hη1 hA fun i => (hτ i).1
    have h2 := integral_selfDualCurvature_le hG hη.le hη1 hB fun i => (hτ i).2
    simp only [hB', norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, integral_zero, mul_zero, zero_add] at h2
    linarith
  obtain ⟨u, hu, h1, h2, h3⟩ := h hA hB h0 (3 * ε) (by positivity) fun f s hf hs =>
    (integral_selfDualCurvature_mul_sub_le hA hB hG hη.le hη1 hτ hB' hAε hf hs (hττ' f hf)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by nlinarith)
        (integral_nonneg fun x => by positivity)))
  have h4 := mul_le_mul_of_nonneg_right (le_abs_self C) hε0
  have h5 := mul_nonneg (abs_nonneg C) hε0
  refine ⟨u, hu, h1.trans (by linarith), h2.trans (by linarith), h3.trans ?_⟩
  linarith [mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg ε)]

end QuaternionBundle

end FurtherProofs.InstantonKnot
