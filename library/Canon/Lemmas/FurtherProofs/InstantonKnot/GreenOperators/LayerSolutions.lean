/-
Solutions on a wide strip whose right-hand sides live in the layers.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.WideStrip
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Adjoint

/-!
# Right-hand sides in the layers of a wide strip

An operator on the strip `[0, 1] × ℝ` is continued to a wider strip, with walls in thin layers. The
solutions of its equation are small if the right-hand side vanishes on `[0, 1] × ℝ`.

## Main results

* `FurtherProofs.InstantonKnot.inner_timeGreen`: adjoints of Green operators.
* `FloerAnalysis.exists_isSlowTerm_solution`: the estimate.
-/

open scoped BoundedContinuousFunction RealInnerProductSpace InnerProduct
open MeasureTheory Set
open FloerAnalysis (fibreMul)
open ContinuousLinearMap (adjoint)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {G : H →L[ℝ] H}

omit [CompleteSpace H] in
private theorem neg_compLpL (x : SquarePaths H) :
    (-G).compLpL 2 volume x = -G.compLpL 2 volume x :=
  congrArg (fun T : SquarePaths H →L[ℝ] SquarePaths H => T x)
    (map_neg (ContinuousLinearMap.compLpL₂ 2 volume (.id ℝ (H →L[ℝ] H))) G)

omit [CompleteSpace H] in
private theorem isSymmetric_neg (hG : G.toLinearMap.IsSymmetric) :
    (-G).toLinearMap.IsSymmetric := fun a b => by
  simpa using hG a b

/-- **The adjoint of a Green operator** is the one with the time reversed. -/
theorem inner_timeGreen (hG : G.toLinearMap.IsSymmetric) (x z : SquarePaths H) :
    ⟪timeGreen G x, z⟫ = -⟪x, timeGreen (-G) z⟫ := by
  have h1 := (isTimeDeriv_timeGreen hG x).inner_add (isTimeDeriv_timeGreen (isSymmetric_neg hG) z)
  have h2 : ⟪timeGreen G x, staticInverse (-G) z⟫ = -⟪staticInverse G x, timeGreen (-G) z⟫ := by
    rw [timeGreen_apply hG, timeGreen_apply (isSymmetric_neg hG), inner_compLpL hG, neg_compLpL,
      inner_neg_right, neg_neg]
  rw [inner_sub_right, inner_sub_left, h2] at h1
  linarith

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- A path which is orthogonal to all right-hand sides, up to the solutions, solves the adjoint
equation. -/
private theorem exists_isTimeDeriv (hG : G.toLinearMap.IsSymmetric) {b : ℝ →ᵇ H →L[ℝ] H}
    {v z : SquarePaths H}
    (h : ∀ x, ⟪v, greenOperator (timeGreen G) b x⟫ = ⟪z, timeGreen G x⟫) :
    ∃ v' y, IsTimeDeriv v v' ∧ G.compLpL 2 volume y = v ∧
      -v' + (y + fibreMul volume 2 (adjointTerm b) v) = z := by
  obtain ⟨w, hw⟩ : ∃ w, w = z - fibreMul volume 2 (adjointTerm b) v := ⟨_, rfl⟩
  have h2 : v = -timeGreen (-G) w := by
    refine ext_inner_right ℝ fun x => ?_
    have h3 : ⟪v, greenOperator (timeGreen G) b x⟫ =
        ⟪v, x⟫ + ⟪fibreMul volume 2 (adjointTerm b) v, timeGreen G x⟫ := by
      rw [← adjoint_fibreMul, ContinuousLinearMap.adjoint_inner_left]
      exact inner_add_right _ _ _
    have h4 := inner_timeGreen hG x w
    rw [real_inner_comm, hw, inner_sub_left, ← hw, ← h, h3, add_sub_cancel_right] at h4
    rw [h4, inner_neg_left, real_inner_comm]
  refine ⟨-(w - staticInverse (-G) w), staticInverse (-G) w, ?_, ?_, ?_⟩
  · rw [h2]
    exact (HasDerivAt.neg (isTimeDeriv_timeGreen (isSymmetric_neg hG) w)).congr_of_eventuallyEq
      (.of_forall fun c => map_neg (cutPath 1 c) _)
  · rw [h2, timeGreen_apply (isSymmetric_neg hG), neg_compLpL, neg_neg]
  · rw [neg_neg, ← add_assoc, sub_add_cancel, hw, sub_add_cancel]

/-- The functional `⟪u, Q x⟫` is given by a vector. -/
private theorem exists_inner_eq {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {Q : X →L[ℝ] Y} {C : ℝ}
    (hC : 0 ≤ C) (hQ : ∀ x, ‖Q x‖ ≤ C * ‖x‖) (u : Y) :
    ∃ v : X, (∀ x, ⟪u, Q x⟫ = ⟪v, x⟫) ∧ ‖v‖ ≤ C * ‖u‖ := by
  refine ⟨(InnerProductSpace.toDual ℝ X).symm (innerSL ℝ u ∘L Q), fun x => ?_, ?_⟩
  · rw [InnerProductSpace.toDual_symm_apply]
    rfl
  · rw [LinearIsometryEquiv.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    refine (norm_inner_le_norm u (Q x)).trans ?_
    rw [mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hQ x) (norm_nonneg u)

/-- The value of a solution with a clock at a path `u`, in terms of the right-hand side. -/
private theorem exists_dual (hG : G.toLinearMap.IsSymmetric) {b : ℝ →ᵇ H →L[ℝ] H}
    {θ : SquarePaths H →L[ℝ] F} (hT : (clockOperator (timeGreen G) b θ).IsInvertible) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ x, ‖timeGreen G x‖ ≤ C * ‖clockOperator (timeGreen G) b θ x‖)
    (u : SquarePaths H) : ∃ (v v' y : SquarePaths H) (e : F), IsTimeDeriv v v' ∧
      G.compLpL 2 volume y = v ∧ ‖v‖ ≤ C * ‖u‖ ∧ ‖e‖ ≤ C * ‖u‖ ∧
      -v' + (y + fibreMul volume 2 (adjointTerm b) v) = u - adjoint θ e ∧
      ∀ x, ⟪u, timeGreen G x⟫ = ⟪v, greenOperator (timeGreen G) b x⟫ + ⟪e, θ (timeGreen G x)⟫ := by
  obtain ⟨E, hE⟩ := hT
  have hE' (x : SquarePaths H) : E x = (greenOperator (timeGreen G) b x, θ (timeGreen G x)) :=
    congrArg (fun T : SquarePaths H →L[ℝ] SquarePaths H × F => T x) hE
  have hQ (p : SquarePaths H × F) : ‖timeGreen G (E.symm p)‖ ≤ C * ‖p‖ := by
    refine (hC (E.symm p)).trans_eq ?_
    rw [← hE]
    exact congrArg (C * ‖·‖) (E.apply_symm_apply p)
  let Q : SquarePaths H × F →L[ℝ] SquarePaths H := timeGreen G ∘L E.symm.toContinuousLinearMap
  obtain ⟨v, hv, hvu⟩ := exists_inner_eq (Q := Q ∘L .inl ℝ _ F) hC0
    (fun x => (hQ (x, 0)).trans_eq (by simp)) u
  obtain ⟨e, he, heu⟩ := exists_inner_eq (Q := Q ∘L .inr ℝ (SquarePaths H) _) hC0
    (fun x => (hQ (0, x)).trans_eq (by simp)) u
  have h1 (x : SquarePaths H) :
      ⟪u, timeGreen G x⟫ = ⟪v, greenOperator (timeGreen G) b x⟫ + ⟪e, θ (timeGreen G x)⟫ := by
    rw [← hv, ← he, ← inner_add_right]
    change _ = ⟪u, Q (greenOperator (timeGreen G) b x, 0) + Q (0, θ (timeGreen G x))⟫
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, ← hE']
    exact congrArg (⟪u, timeGreen G ·⟫) (E.symm_apply_apply x).symm
  obtain ⟨v', y, h2, h3, h4⟩ := exists_isTimeDeriv hG (b := b) (v := v) (z := u - adjoint θ e)
    fun x => by
      rw [inner_sub_left, h1, ContinuousLinearMap.adjoint_inner_left, add_sub_cancel_right]
  exact ⟨v, v', y, e, h2, h3, hvu, heu, h4, h1⟩

end FurtherProofs.InstantonKnot

namespace FloerAnalysis

open FurtherProofs.InstantonKnot

variable {d : ℕ} {a b α β : ℝ}

/-- Restriction is adjoint to continuation by zero. -/
theorem inner_changeInterval (f : IntervalFunctions d a b) (g : IntervalFunctions d α β) :
    ⟪changeInterval a b α β f, g⟫ = ⟪f, changeInterval α β a b g⟫ := by
  have h1 : ∫ s in Icc α β, ⟪changeInterval a b α β f s, g s⟫ =
      ∫ s in Icc α β ∩ Icc a b, ⟪f s, g s⟫ := by
    rw [← setIntegral_indicator measurableSet_Icc]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_changeInterval (α := α) (β := β) f] with s h
    rw [h]
    by_cases hs : s ∈ Icc a b
    · rw [indicator_of_mem hs, indicator_of_mem hs]
    · rw [indicator_of_notMem hs, indicator_of_notMem hs, inner_zero_left]
  have h2 : ∫ s in Icc a b, ⟪f s, changeInterval α β a b g s⟫ =
      ∫ s in Icc α β ∩ Icc a b, ⟪f s, g s⟫ := by
    rw [inter_comm, ← setIntegral_indicator measurableSet_Icc]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_changeInterval (α := a) (β := b) g] with s h
    rw [h]
    by_cases hs : s ∈ Icc α β
    · rw [indicator_of_mem hs, indicator_of_mem hs]
    · rw [indicator_of_notMem hs, indicator_of_notMem hs, inner_zero_right]
  rw [L2.inner_def, L2.inner_def]
  exact h1.trans h2.symm

/-- Restriction of paths is adjoint to their continuation by zero. -/
private theorem inner_changeInterval_compLpL (x : SquarePaths (IntervalFunctions d a b))
    (y : SquarePaths (IntervalFunctions d α β)) :
    ⟪(changeInterval a b α β).compLpL 2 volume x, y⟫ =
      ⟪x, (changeInterval α β a b).compLpL 2 volume y⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(changeInterval a b α β).coeFn_compLpL (p := 2) x,
    (changeInterval α β a b).coeFn_compLpL (p := 2) y] with t h1 h2
  rw [h1, h2]
  exact inner_changeInterval _ _

private theorem changeInterval_self (f : IntervalFunctions d a b) : changeInterval a b a b f = f :=
  Lp.ext <| by
    filter_upwards [coeFn_changeInterval (α := a) (β := b) f, ae_restrict_mem measurableSet_Icc]
      with s h hs
    rw [h, indicator_of_mem hs]

/-- The potentials on both strips agree on `[0, 1] × ℝ`, up to the masses. -/
private theorem changeInterval_pageStripTerm (hI : Icc 0 1 ⊆ Icc α β)
    (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)) (t : ℝ)
    (x : IntervalFunctions d 0 1) :
    changeInterval α β 0 1 (pageStripTerm α β S t (changeInterval 0 1 α β x)) -
      pageStripTerm 0 1 S t x = (intervalMass 0 1 - intervalMass α β) • x := by
  simp only [pageStripTerm_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_sub, map_smul, changeInterval_changeInterval hI,
    changeInterval_self]
  module

private theorem le_of_sq_le_mul {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ x * y) : x ≤ y :=
  not_lt.1 fun h' => by nlinarith

private theorem abs_intervalMass_le {L : ℝ} (hα : α ∈ Icc (-L) 0) (hβ : β ∈ Icc 1 (1 + L)) :
    |intervalMass α β| ≤ 4 ∧ |intervalMass 0 1 - intervalMass α β| ≤ 4 * L := by
  have h1 : 1 ≤ β - α := by linarith [hα.2, hβ.1]
  have h2 : β - α ≤ 1 + 2 * L := by linarith [hα.1, hβ.2]
  have h3 := Real.pi_pos
  have h4 := Real.pi_le_four
  have h5 : intervalMass 0 1 - intervalMass α β = Real.pi * (β - α - 1) / (2 * (β - α)) := by
    rw [intervalMass, intervalMass]
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · rw [intervalMass, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    linarith
  · rw [h5, abs_of_nonneg (div_nonneg (mul_nonneg h3.le (by linarith)) (by linarith)),
      div_le_iff₀ (by positivity)]
    nlinarith

/-- **Solutions with right-hand sides in the layers** of a wide strip are small. -/
theorem exists_isSlowTerm_solution (d : ℕ) {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (A : ℝ)
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {ε : ℝ}
    (hε : 0 < ε) : ∃ L₀ > 0,
    ∀ {r L α β : ℝ} {B : Fin d → Set ℝ} {m m' c c' : Fin d → ℝ × ℝ →ᵇ ℝ}
      {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
      {θ : SquarePaths (IntervalFunctions d 0 1) →L[ℝ] F}, 0 < r → L ≤ L₀ →
      α ∈ Icc (-L) 0 → β ∈ Icc 1 (1 + L) →
      (∀ j, IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j)) → ‖θ‖ ≤ A → ‖S‖ ≤ A →
      (clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 S) θ).IsInvertible →
      (∀ x, ‖x‖ ≤ A * ‖clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 S) θ x‖) →
        ∀ h : SquarePaths (IntervalFunctions d α β),
          (changeInterval α β 0 1).compLpL 2 volume h = 0 →
          ∃ x, greenOperator (timeGreen (intervalInverse α β))
              (sliceTerm α β (wallField m c) + pageStripTerm α β S) x = h ∧
            ‖timeGreen (intervalInverse α β) x‖ ≤ ε * ‖h‖ := by
  have hF : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨C, L₁, hL₁, h1⟩ := exists_isInvertible_clockOperator d hK hκ (|A| + 4) F
  let N : ℝ := max C 0
  have hN : 0 ≤ N := le_max_right _ _
  obtain ⟨C', h2⟩ := exists_norm_timeDeriv_le d hK hκ (A := |A| + 4) (by positivity)
  obtain ⟨L₂, hL₂, h2⟩ := h2 (ε / (1 + (|A| + 4) * N + N)) (by positivity)
  obtain ⟨C'', -, h3⟩ := exists_isSlowTerm d hK hκ
  obtain ⟨L₃, hL₃, h3⟩ := h3 1 one_pos
  refine ⟨min L₁ (min L₂ L₃), by positivity,
    fun {r L α β B m m' c c' S θ} hr hL hα hβ hw hθ hS hT hTA h hh => ?_⟩
  simp only [le_min_iff] at hL
  have hL0 : 0 ≤ L := by linarith [hα.1, hα.2]
  have hαβ : α < β := by linarith [hα.2, hβ.1]
  have hA : A ≤ |A| + 4 := (le_abs_self A).trans (le_add_of_nonneg_right (by norm_num))
  have hS' : ‖S‖ ≤ |A| := hS.trans (le_abs_self A)
  obtain ⟨hm, hm'⟩ := abs_intervalMass_le hα hβ
  have hb : ‖pageStripTerm α β S‖ ≤ |A| + 4 :=
    (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _).trans
      (add_le_add hS' hm)
  obtain ⟨hT', hC⟩ := h1 (b := pageStripTerm α β S) (b' := pageStripTerm 0 1 S) (θ := θ) hr hL.1 hα
    hβ hw (hθ.trans hA) (fun t => ((pageStripTerm α β S).norm_coe_le_norm t).trans hb)
    (fun t x => by
      rw [changeInterval_pageStripTerm (Icc_subset_Icc hα.2 hβ.1), norm_smul]
      refine mul_le_mul_of_nonneg_right (hm'.trans ?_) (norm_nonneg x)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg A)) hL0) hT
    fun x => (hTA x).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  obtain ⟨x, hx⟩ := hT'.surjective (h, 0)
  have hx1 : greenOperator (timeGreen (intervalInverse α β))
      (sliceTerm α β (wallField m c) + pageStripTerm α β S) x = h := congrArg Prod.fst hx
  refine ⟨x, hx1, ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, u = timeGreen (intervalInverse α β) x := ⟨_, rfl⟩
  obtain ⟨v, v', y, e, h4, h5, hvu, heu, h6, h7⟩ := exists_dual
    (isSymmetric_intervalInverse hαβ subset_rfl) hT' hN (fun x => (hC x).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))) u
  have h8 : adjointTerm (sliceTerm α β (wallField m c) + pageStripTerm α β S) =
      sliceTerm α β (wallField m c) + adjointTerm (pageStripTerm α β S) := by
    have h9 := (h3 hr hL.2.2 hα hβ hw 1 (by simp)).isSymmetric
    rw [one_smul] at h9
    refine BoundedContinuousFunction.ext fun t => (map_add adjoint _ _).trans ?_
    rw [(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (h9 t)).adjoint_eq]
    rfl
  have h9 := (h2 (b := adjointTerm (pageStripTerm α β S)) (σ := -1) hr hL.2.1 hα hβ hw
    (fun t => (LinearIsometryEquiv.norm_map adjoint _).trans_le
      (((pageStripTerm α β S).norm_coe_le_norm t).trans hb)) h4 h5 (by norm_num)).2
  rw [neg_one_smul, ← h8, h6] at h9
  have h10 : ‖adjoint (θ ∘L (changeInterval α β 0 1).compLpL 2 volume) e‖ ≤
      (|A| + 4) * (N * ‖u‖) := by
    refine (ContinuousLinearMap.le_opNorm _ e).trans (mul_le_mul ?_ heu (norm_nonneg e)
      (by positivity))
    rw [LinearIsometryEquiv.norm_map]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul (hθ.trans hA) ((ContinuousLinearMap.norm_compLpL_le _).trans
      norm_changeInterval_le) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have h11 : ‖u‖ ^ 2 = ⟪v - (changeInterval 0 1 α β).compLpL 2 volume
      ((changeInterval α β 0 1).compLpL 2 volume v), h⟫ := by
    have h12 : θ ((changeInterval α β 0 1).compLpL 2 volume
      (timeGreen (intervalInverse α β) x)) = 0 := congrArg Prod.snd hx
    have h13 := h7 x
    rw [hx1, ContinuousLinearMap.comp_apply, h12, inner_zero_right, add_zero, ← hu,
      real_inner_self_eq_norm_sq] at h13
    rw [inner_sub_left, inner_changeInterval_compLpL, hh, inner_zero_right, sub_zero, h13]
  rw [← hu]
  generalize adjoint (θ ∘L (changeInterval α β 0 1).compLpL 2 volume) e = w at h9 h10
  have h12 : ‖u - w‖ + ‖v‖ ≤ (1 + (|A| + 4) * N + N) * ‖u‖ := by
    linarith [norm_sub_le u w]
  have h13 := (h11.trans_le (real_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_right (h9.trans (mul_le_mul_of_nonneg_left h12 (by positivity)))
      (norm_nonneg h))
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity), mul_assoc, mul_left_comm] at h13
  exact le_of_sq_le_mul (mul_nonneg hε.le (norm_nonneg h)) h13

end FloerAnalysis
