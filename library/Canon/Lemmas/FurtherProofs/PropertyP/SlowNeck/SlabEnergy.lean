/-
The energy of solutions between two times of a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Energy
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Pairing

/-!
# The energy of solutions between two times

On a product end let the perturbation be the gradient of a bounded function of the connections on
the slices, multiplied by a function of the time which grows, up to a further term.  Then the charge
of a solution bounds its energy between any two times, up to the bounds of the function and of the
perturbation.

## Main results

* `FurtherProofs.PropertyP.IsConnectionOver.neg_le_integral_chargeDensity`,
  `FurtherProofs.PropertyP.Perturbation.IsEndTerm.neg_le_setIntegral_chargeDensity`: the charge
  between two times is bounded below.
* `FurtherProofs.PropertyP.Perturbation.IsEndTerm.setIntegral_energyDensity_le`: the energy.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [BoundarylessManifold J N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {B : Fin 4 → ℝ × N → ℍ[ℝ]} {O : Set ℝ}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E ∞ f univ}

/-- **The charge between two times** of a connection on the cylinder which solves the equation with
a slice term up to an error.  The function of the slice term is bounded by `β`, and `F` is the
square of the error. -/
theorem IsConnectionOver.neg_le_integral_chargeDensity (hB : IsConnectionOver J q O B)
    (S : SliceTerm hf q) (hO : IsOpen O) {a b : ℝ} (hab : a ≤ b) (habO : Icc a b ⊆ O) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hρm : Monotone ρ) (hρa : 0 ≤ ρ a) {β : ℝ}
    (hβ : ∀ A, IsConnection J q A → |S.function A| ≤ β) {F : ℝ × N → ℝ}
    (hF : ∀ p, p.1 ∈ Icc a b → ContinuousAt F p)
    (h : ∀ t ∈ Icc a b, ∀ y, ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ
      (t, y) + curvature (isLocalFrameOn_cylinderFrame hf) B (i + 1).succ (i + 2).succ (t, y) +
        ρ t • S.toFun (fun i y => B i.succ (t, y)) i y‖ ^ 2 = F (t, y)) :
    -(2 * β * ρ b + (∫ t in a..b, ∫ y, F (t, y) ∂frameVolume f) / 4) ≤
      ∫ t in a..b, ∫ y, chargeDensity (isLocalFrameOn_cylinderFrame hf) B (t, y)
        ∂frameVolume f := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have h0 (i k) (p : ℝ × N) (hp : p.1 ∈ Icc a b) := hB.continuousAt_curvature hf hO (habO hp) i k
  have h1 : IntegrableOn (fun t => ∫ y, chargeDensity (isLocalFrameOn_cylinderFrame hf) B (t, y)
      ∂frameVolume f) (Ioc a b) := (integrable_restrict_prod hf fun p hp =>
        (tendsto_finsetSum _ fun i _ => (h0 _ _ p hp).inner (h0 _ _ p hp)).neg).integral_prod_left
  have hF1 : IntegrableOn (fun t => (∫ y, F (t, y) ∂frameVolume f) / 4) (Ioc a b) :=
    (integrable_restrict_prod hf hF).integral_prod_left.div_const 4
  set w : ℝ → ℝ := fun s => S.function fun i y => B i.succ (s, y)
  have hw (t) (ht : t ∈ Icc a b) := hB.hasDerivAt_function S hO (habO ht)
  have hi {F : N → ℝ} (hF : Continuous F) : Integrable F (frameVolume f) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc (t) (ht : t ∈ Icc a b) : IsConnection J q fun (i : Fin 3) y => B i.succ (t, y) :=
    (hB.isConnectionPath (φ := fun _ => t) contDiff_const fun _ => habO ht).isConnection 0
  have hwβ (t) (ht : t ∈ Icc a b) := abs_le.1 (hβ _ (hc t ht))
  have h2 (t) (ht : t ∈ Icc a b) : ρ t * (∫ y, ∑ i, ⟪S.toFun (fun i y => B i.succ (t, y)) i y,
      curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (t, y)⟫ ∂frameVolume f) ≤
        (∫ y, chargeDensity (isLocalFrameOn_cylinderFrame hf) B (t, y) ∂frameVolume f) +
          (∫ y, F (t, y) ∂frameVolume f) / 4 := by
    have h3 {F : ℝ × N → ℝ} (hF : ∀ p, p.1 ∈ Icc a b → ContinuousAt F p) :
        Continuous fun y => F (t, y) :=
      continuous_iff_continuousAt.2 fun y => (hF (t, y) ht).comp (by fun_prop)
    have h4 (i) := (S.isConnection (hc t ht) i).1.continuous
    have h5 (i k) : Continuous fun y =>
        curvature (isLocalFrameOn_cylinderFrame hf) B i k (t, y) :=
      continuous_iff_continuousAt.2 fun y => (h0 i k (t, y) ht).comp (by fun_prop)
    have h6 : Continuous fun y => chargeDensity (isLocalFrameOn_cylinderFrame hf) B (t, y) :=
      (continuous_finsetSum _ fun i _ => (h5 _ _).inner (h5 _ _)).neg
    rw [← integral_div, ← integral_const_mul, ← integral_add (hi h6) ((hi (h3 hF)).div_const 4)]
    refine integral_mono (hi (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (h4 i).inner (h5 _ _)))) (hi (h6.add ((h3 hF).div_const 4))) fun y => ?_
    have h7 : ∀ u v s : ℍ[ℝ], ρ t * ⟪s, u⟫ ≤ -⟪u, v⟫ + ‖u + v + ρ t • s‖ ^ 2 / 4 := fun u v s => by
      have h8 := norm_sub_sq_real u ((2 : ℝ)⁻¹ • (u + v + ρ t • s))
      rw [norm_smul, inner_smul_right, inner_add_right, inner_add_right, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm s u] at h8
      norm_num at h8
      nlinarith [sq_nonneg ‖u - (2 : ℝ)⁻¹ • (u + v + ρ t • s)‖]
    refine (Finset.mul_sum _ _ _).trans_le ((Finset.sum_le_sum fun i _ => h7 _
      (curvature (isLocalFrameOn_cylinderFrame hf) B (i + 1).succ (i + 2).succ (t, y)) _).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_div, h t ht y]
    rfl
  have h3 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab
    (g := fun t => ρ t * w t - β * ρ t) (φ := fun t => (∫ y, chargeDensity
      (isLocalFrameOn_cylinderFrame hf) B (t, y) ∂frameVolume f) +
        (∫ y, F (t, y) ∂frameVolume f) / 4)
    (fun t ht => ContinuousAt.continuousWithinAt (((hρ.continuous.continuousAt.mul
      (hw t ht).continuousAt).sub (hρ.continuous.const_mul β).continuousAt)))
    (fun t ht => ((((hρ.differentiable one_ne_zero t).hasDerivAt.mul
      (hw t (Ioo_subset_Icc_self ht))).sub
        ((hρ.differentiable one_ne_zero t).hasDerivAt.const_mul β)).hasDerivWithinAt))
    ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).2 (h1.add hF1)) fun t ht => ?_
  · rw [intervalIntegral.integral_add ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 h1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hF1),
      intervalIntegral.integral_div] at h3
    nlinarith [mul_le_mul_of_nonneg_left (hwβ a (left_mem_Icc.2 hab)).2 hρa,
      mul_le_mul_of_nonneg_left (hwβ b (right_mem_Icc.2 hab)).1 (hρa.trans (hρm hab))]
  · have ht' := Ioo_subset_Icc_self ht
    refine le_trans ?_ (h2 t ht')
    nlinarith [mul_le_mul_of_nonneg_left (hwβ t ht').2 (hρm.deriv_nonneg (x := t))]

end Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [BoundarylessManifold J N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {he : IsLocalFrameOn I E ∞ e univ} {hf : IsLocalFrameOn J E' ∞ f univ} {S : SliceTerm hf q}
  {P Q : Perturbation (I := I) e q} {A : Fin 4 → M → ℍ[ℝ]} {ρ : ℝ → ℝ} {β : ℝ}
  (hP : P.IsEndTerm S τ R j ρ) (h : IsProductEnd G f e τ R j) (ht : IsTwist e q)
  (ht' : IsTwist f q) (hτ : Measurable τ) (hρ : ContDiff ℝ 1 ρ) (hρm : Monotone ρ)
  (hρ01 : ∀ t, ρ t ∈ Icc 0 1) (hβ : ∀ A, IsConnection J q A → |S.function A| ≤ β)
include hP h ht ht' hτ hρ hρm hρ01 hβ

/-- **The charge between two times** of a connection on a manifold with a product end. -/
theorem Perturbation.IsEndTerm.neg_le_setIntegral_chargeDensity (hA : IsConnection I q A) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    -(2 * β + (∫ x in τ ⁻¹' Ioc a b, ‖selfDualForm (selfDualCurvature he A + P.toFun A) x‖ ^ 2
      ∂frameVolume e) / 4) ≤ ∫ x in τ ⁻¹' Ioc a b, chargeDensity he A x ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have habO : Icc a b ⊆ Ioi 0 := fun t ht => ha.trans_le ht.1
  have hB := h.isProductPart.isConnectionOver he ht ht' hA
  have hd (k x) : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A k) x := (hA k).1.mdifferentiable (by simp) _
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans (hβ _ ((h.isConnectionPath he ht ht' hA
    (φ := fun _ => 1) contDiff_const fun _ => one_pos).isConnection 0))
  set F : M → ℝ := fun x => ‖selfDualForm (selfDualCurvature he A + P.toFun A) x‖ ^ 2
  have hF : Continuous F := by
    have h1 := fun i j => (contMDiff_curvature he (fun i => (hA i).1) i j).continuous
    exact (continuous_selfDualForm fun i => ((h1 _ _).add (h1 _ _)).add
      (P.contMDiff i hA).continuous).norm.pow 2
  have hj {F : M → ℝ} (hF : Continuous F) (p : ℝ × N) (hp : p.1 ∈ Icc a b) :
      ContinuousAt (fun p => F (j p)) p :=
    hF.continuousAt.comp (h.isProductPart.contMDiffAt (habO hp)).continuousAt
  obtain ⟨hm, h1⟩ := h.isProductPart.map_prod_restrict hf he measurableSet_Ioc
    (Ioc_subset_Icc_self.trans habO) hτ
  have h2 {F : M → ℝ} (hF : Continuous F) : ∫ x in τ ⁻¹' Ioc a b, F x ∂frameVolume e =
      ∫ t in a..b, ∫ y, F (j (t, y)) ∂frameVolume f := by
    rw [← h1, integral_map hm hF.aestronglyMeasurable,
      integral_prod _ (integrable_restrict_prod hf (hj hF)), intervalIntegral.integral_of_le hab]
  rw [h2 hF, h2 hA.continuous_chargeDensity]
  refine le_trans ?_ ((hB.neg_le_integral_chargeDensity S isOpen_Ioi hab habO hρ hρm (hρ01 a).1 hβ
    (hj hF) fun t hs y => ?_).trans_eq ?_)
  · nlinarith [(hρ01 b).2]
  · have h3 := h.isProductPart.selfDualCurvature_productForm (p := (t, y)) hf he (habO hs)
      (fun k => hd k _)
    refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (‖·‖ ^ 2) ?_)
      ((sum_norm_selfDualTurn_sq (h.turn_mem y) fun k =>
        (selfDualCurvature he A + P.toFun A) k (j (t, y))).trans ?_)
    · refine (congrArg₂ (· + ·) (h3 i) (hP.toFun_eq i y hA (habO hs)).symm).trans ?_
      simp [smul_add, Finset.sum_add_distrib]
    · simp [F, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, selfDualForm]
  · rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun t hs => integral_congr_ae (.of_forall ?_)
    exact fun y => h.isProductPart.chargeDensity_productForm (p := (t, y)) hf he
      (habO (Ioc_subset_Icc_self hs)) fun k => hd k _

/-- **The energy of a solution between two times**, if the perturbation `Q` is nearly the slice term
`P` on the end and vanishes before some time. -/
theorem Perturbation.IsEndTerm.setIntegral_energyDensity_le (hA : IsSolution he Q A) {t₁ : ℝ}
    (ht₁ : 0 < t₁) (hQ0 : ∀ i x, τ x ≤ t₁ → Q.toFun A i x = 0)
    (hQP : MemLp (selfDualForm (Q.toFun A - P.toFun A)) 2 (frameVolume e)) {a b : ℝ}
    (hab : a ≤ b) :
    ∫ x in τ ⁻¹' Ioc a b, energyDensity he A x ∂frameVolume e ≤
      4 * Real.pi ^ 2 * charge he A + 8 * β +
        ∫ x in τ ⁻¹' Ioc a b, ‖selfDualForm (Q.toFun A) x‖ ^ 2 ∂frameVolume e +
          (∫ x, ‖selfDualForm (Q.toFun A - P.toFun A) x‖ ^ 2 ∂frameVolume e) / 2 := by
  have hi := hA.integrable_chargeDensity
  have hF : selfDualCurvature he A = -Q.toFun A := funext fun k => funext fun x =>
    eq_neg_of_add_eq_zero_left (hA.selfDualCurvature_add k x)
  set D : M → ℝ := fun x => ‖selfDualForm (Q.toFun A - P.toFun A) x‖ ^ 2
  have hDi : Integrable D (frameVolume e) := hQP.integrable_norm_pow (by simp)
  have hD0 : ∀ x, 0 ≤ D x := fun x => by positivity
  have hDF : ∀ x, ‖selfDualForm (selfDualCurvature he A + P.toFun A) x‖ ^ 2 = D x := fun x => by
    rw [hF, neg_add_eq_sub, selfDualForm_sub, norm_sub_rev, ← selfDualForm_sub]
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans (hβ _ ((h.isConnectionPath he ht ht' hA.isConnection
    (φ := fun _ => 1) contDiff_const fun _ => one_pos).isConnection 0))
  have hun : ∀ {Z Z' : Set ℝ} {F : M → ℝ}, Integrable F (frameVolume e) → Disjoint Z Z' →
      MeasurableSet Z' → ∫ x in τ ⁻¹' (Z ∪ Z'), F x ∂frameVolume e =
        ∫ x in τ ⁻¹' Z, F x ∂frameVolume e + ∫ x in τ ⁻¹' Z', F x ∂frameVolume e :=
    fun hi hZ hm => by
      rw [preimage_union, setIntegral_union (hZ.preimage τ) (hτ hm) hi.integrableOn hi.integrableOn]
  -- the charge and the error in a set of times
  set X : Set ℝ → ℝ := fun Z => ∫ x in τ ⁻¹' Z, chargeDensity he A x ∂frameVolume e +
    (∫ x in τ ⁻¹' Z, D x ∂frameVolume e) / 4
  have hX : ∀ {Z Z' : Set ℝ}, Disjoint Z Z' → MeasurableSet Z' → X (Z ∪ Z') = X Z + X Z' :=
    fun hZ hm => by
      simp only [X, hun hi hZ hm, hun hDi hZ hm]
      ring
  have h1 : ∀ a b, t₁ ≤ a → a ≤ b → -(2 * β) ≤ X (Ioc a b) := fun a b ha hab => by
    have h2 := hP.neg_le_setIntegral_chargeDensity (he := he) h ht ht' hτ hρ hρm hρ01 hβ
      hA.isConnection (ht₁.trans_le ha) hab
    simp only [hDF] at h2
    simp only [X]
    linarith
  have h2 : ∀ b, t₁ ≤ b → -(2 * β) ≤ X (Ioi b) := fun b hb => by
    have h3 : Monotone fun n : ℕ => Ioc b (b + n) := fun m n hmn =>
      Ioc_subset_Ioc le_rfl (by gcongr)
    have h5 : ⋃ n : ℕ, Ioc b (b + n) = Ioi b := iUnion_Ioc_eq_Ioi_self_iff.2 fun x _ =>
      (exists_nat_ge (x - b)).imp fun n hn => by linarith
    have h4 := fun {F : M → ℝ} (hF : Integrable F (frameVolume e)) =>
      tendsto_setIntegral_of_monotone (fun n => hτ measurableSet_Ioc)
        (fun m n hmn => preimage_mono (h3 hmn)) hF.integrableOn
    simp only [← preimage_iUnion, h5] at h4
    exact ge_of_tendsto' ((h4 hi).add ((h4 hDi).div_const 4)) fun n => h1 _ _ hb (by simp)
  -- the charge before the first time
  have h3 : ∀ Z ⊆ Iic t₁, MeasurableSet Z → 0 ≤ X Z := fun Z hZ hZm =>
    add_nonneg (setIntegral_nonneg (hτ hZm) fun x hx => by
      have h4 := energyDensity_eq he A x
      simp only [hF, Pi.neg_apply, hQ0 _ x (hZ hx), neg_zero, norm_zero] at h4
      have h5 := energyDensity_nonneg he A x
      norm_num at h4
      linarith) (div_nonneg (setIntegral_nonneg (hτ hZm) fun x _ => hD0 x) zero_le_four)
  have h4 : -(2 * β) ≤ X (Iic a) := by
    rcases le_total a t₁ with ha | ha
    · linarith [h3 _ (Iic_subset_Iic.2 ha) measurableSet_Iic]
    · rw [← Iic_union_Ioc_eq_Iic ha, hX (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
      linarith [h3 _ Subset.rfl measurableSet_Iic, h1 _ _ le_rfl ha]
  have h5 : -(2 * β) ≤ X (Ioi b) := by
    rcases le_total t₁ b with hb | hb
    · exact h2 b hb
    · rw [← Ioc_union_Ioi_eq_Ioi hb, hX (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi]
      linarith [h3 (Ioc b t₁) Ioc_subset_Iic_self measurableSet_Ioc, h2 _ le_rfl]
  -- the perturbation
  have hp : ∀ x, energyDensity he A x = ‖selfDualForm (Q.toFun A) x‖ ^ 2 +
      2 * chargeDensity he A x := fun x => by
    rw [energyDensity_eq]
    simp [hF, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, selfDualForm]
  have hip : Integrable (fun x => ‖selfDualForm (Q.toFun A) x‖ ^ 2) (frameVolume e) :=
    (hA.integrable.sub (hi.const_mul 2)).congr (.of_forall fun x => sub_eq_iff_eq_add.2 (hp x))
  have h7 : ∫ x, chargeDensity he A x ∂frameVolume e = 2 * Real.pi ^ 2 * charge he A := by
    rw [charge, mul_inv_cancel_left₀ (by positivity)]
  have h8 := hX (Z := Iic a) (Z' := Ioc a b) (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
  have h9 := hX (Z := Iic b) (Z' := Ioi b) (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
  rw [Iic_union_Ioc_eq_Iic hab] at h8
  rw [Iic_union_Ioi, h8] at h9
  simp only [hp]
  rw [integral_add hip.integrableOn (hi.const_mul 2).integrableOn, integral_const_mul]
  have h10 : X univ = 2 * Real.pi ^ 2 * charge he A + (∫ x, D x ∂frameVolume e) / 4 := by
    simp only [X, preimage_univ, setIntegral_univ, h7]
  have h11 : 0 ≤ (∫ x in τ ⁻¹' Ioc a b, D x ∂frameVolume e) / 4 :=
    div_nonneg (setIntegral_nonneg (hτ measurableSet_Ioc) fun x _ => hD0 x) zero_le_four
  rw [h10] at h9
  simp only [X] at h9 h4 h5
  linarith

end FurtherProofs.PropertyP
