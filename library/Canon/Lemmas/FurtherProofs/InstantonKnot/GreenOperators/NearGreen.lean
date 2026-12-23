/-
Green operators over the cylinders over near slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.NearSlices

/-!
# Green operators over near cylinders

If two metric bundles over a closed manifold are near each other, and so are the bundles over the
cylinders, then the inverses of the operators over the cylinders are near each other as operators on
paths of sections.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.IsLineGreen F G γ L e β R`: the operator on paths `R`
  is the inverse of an operator over the cylinder.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_isInvertible_diracOperator`: operators over
  near cylinders are invertible together.
* `FurtherProofs.InstantonKnot.MetricBundle.IsLineGreen.exists_norm_operatorEquiv_sub_le`: **the
  inverses are near each other.**
* `FurtherProofs.InstantonKnot.MetricBundle.isLineGreen_lineGreen`: they exist.
-/

open scoped ContDiff NNReal BoundedContinuousFunction
open MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

private theorem apply_const_sub {H X Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : (ℝ →ᵇ H) →L[ℝ] X →L[ℝ] X) (A : X →L[ℝ] Y) (b β : H) (x : X) :
    A (Φ (.const ℝ (b - β)) x) = A (Φ (.const ℝ b) x) - A (Φ (.const ℝ β) x) :=
  (congrArg (fun Ψ : X →L[ℝ] X => A (Ψ x)) (map_sub Φ (.const ℝ b) (.const ℝ β))).trans
    (map_sub A _ _)

private theorem exists_norm_apply_const_le {H X Y Z : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (Φ : (ℝ →ᵇ H) →L[ℝ] X →L[ℝ] X)
    (A : X →L[ℝ] Y) (C : Z →L[ℝ] X) :
    ∃ c : ℝ≥0, ∀ b z, ‖A (Φ (.const ℝ b) (C z))‖ ≤ c * ‖b‖ * ‖z‖ := by
  refine ⟨‖A‖₊ * ‖Φ‖₊ * ‖C‖₊, fun b z => ?_⟩
  have h1 := Φ.le_opNorm_of_le (BoundedContinuousFunction.norm_const_le (α := ℝ) b)
  refine (A.le_opNorm_of_le ((Φ (.const ℝ b)).le_of_opNorm_le_of_le h1 (C.le_opNorm z))).trans_eq ?_
  show ‖A‖ * (‖Φ‖ * ‖b‖ * (‖C‖ * ‖z‖)) = ‖A‖ * ‖Φ‖ * ‖C‖ * ‖b‖ * ‖z‖
  ring

private theorem norm_comp_sub_le_iff {X X' Y Y' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] (A : X ≃L[ℝ] X') (B : Y ≃L[ℝ] Y') (P : X' →L[ℝ] Y')
    (D : X →L[ℝ] Y) {c : ℝ} (hc : 0 ≤ c) :
    ‖B.symm.toContinuousLinearMap ∘L P ∘L A.toContinuousLinearMap - D‖ ≤ c ↔
      ∀ x, ‖B.symm (P (A x)) - D x‖ ≤ c * ‖x‖ :=
  ContinuousLinearMap.opNorm_le_iff hc

/-- Operators which are given by the inverses of others depend continuously on them. -/
private theorem exists_norm_sub_le {X Y S S' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup S]
    [NormedSpace ℝ S] [NormedAddCommGroup S'] [NormedSpace ℝ S'] {T : X →L[ℝ] Y}
    (hT : T.IsInvertible) (C : Y ≃L[ℝ] S) (B : X →L[ℝ] S') {R : S →L[ℝ] S'}
    (hR : ∀ x, R (C (T x)) = B x) {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, ∀ T' : X →L[ℝ] Y, ‖T' - T‖ ≤ ρ →
      ∀ R' : S →L[ℝ] S', (∀ x, R' (C (T' x)) = B x) → ‖R' - R‖ ≤ ε := by
  have h1 {T' : X →L[ℝ] Y} (hT' : T'.IsInvertible) {R' : S →L[ℝ] S'}
      (hR' : ∀ x, R' (C (T' x)) = B x) :
      R' = B ∘L T'.inverse ∘L C.symm.toContinuousLinearMap := by
    obtain ⟨e, rfl⟩ := hT'
    refine ContinuousLinearMap.ext fun s => ?_
    have h2 := hR' (e.symm (C.symm s))
    simpa using h2
  obtain ⟨e, rfl⟩ := hT
  have h2 : ContinuousAt (fun T' : X →L[ℝ] Y =>
      B ∘L T'.inverse ∘L C.symm.toContinuousLinearMap) e :=
    continuousAt_const.clm_comp
      ((contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) e).continuousAt.clm_comp continuousAt_const)
  have h3 := (h2.eventually (Metric.closedBall_mem_nhds _ hε)).and e.nhds
  obtain ⟨ρ, hρ, h4⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h3
  refine ⟨ρ, hρ, fun T' hT' R' hR' => ?_⟩
  have h5 := h4 (mem_closedBall_iff_norm.2 hT')
  rw [h1 h5.2 hR', h1 ⟨e, rfl⟩ hR]
  exact mem_closedBall_iff_norm.1 h5.1

/-- Operators near an invertible one are invertible. -/
private theorem exists_isInvertible {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : X →L[ℝ] Y}
    (hT : T.IsInvertible) : ∃ ρ > 0, ∀ {X' Y' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X']
      [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] (A : X ≃L[ℝ] X') (B : Y ≃L[ℝ] Y')
      (P : X' →L[ℝ] Y'), ‖B.symm.toContinuousLinearMap ∘L P ∘L A.toContinuousLinearMap - T‖ ≤ ρ →
        P.IsInvertible := by
  obtain ⟨e, rfl⟩ := hT
  obtain ⟨ρ, hρ, h1⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 e.nhds
  refine ⟨ρ, hρ, fun A B P hP => ?_⟩
  have h2 : (B.symm.toContinuousLinearMap ∘L P ∘L A.toContinuousLinearMap).IsInvertible :=
    h1 (mem_closedBall_iff_norm.2 hP)
  rwa [ContinuousLinearMap.isInvertible_equiv_comp,
    ContinuousLinearMap.isInvertible_comp_equiv] at h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T T' : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {δ δ' : ℝ≥0}
variable {V' W : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {G : MetricBundle T.cylinder V'}

/-- The operator `R` on paths of sections over the slice is the inverse of the operator over the
cylinder with the constant slice term `β`. -/
structure MetricBundle.IsLineGreen (F : MetricBundle T V) (G : MetricBundle T.cylinder V')
    (γ : Fin (n + 1) → V' →L[ℝ] W) (L : V' →L[ℝ] V) (e : V ≃L[ℝ] W)
    (β : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))
    (R : SquarePaths (Completion (SmoothSection F)) →L[ℝ]
      SquarePaths (Completion (SmoothSection F))) : Prop where
  isInvertible : (G.diracOperator γ (e.toContinuousLinearMap.compLpL 2 _ ∘L
    F.sliceTerm (.const ℝ β) ∘L L.compLpL 2 _)).IsInvertible
  apply_eq (J : G.jets) : R (F.sliceEquiv (e.symm.compLpL _ 2 (G.diracOperator γ
    (e.toContinuousLinearMap.compLpL 2 _ ∘L F.sliceTerm (.const ℝ β) ∘L L.compLpL 2 _) J))) =
      F.sliceEquiv (L.compLpL 2 _ (G.jetValue J))

namespace MetricBundle

variable {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {e : V ≃L[ℝ] W}
  {β : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}

/-- The difference of the operators over near cylinders. -/
private theorem lpEquiv_symm_diracOperator_sub {F' : MetricBundle T' V}
    {G' : MetricBundle T'.cylinder V'} {δ'' : ℝ≥0} (h : F.IsNear F' δ)
    (hF : F.cylinder.IsNear F'.cylinder δ') (hG : G.IsNear G' δ'') (L' : V →L[ℝ] W)
    (β : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))
    (β' : Completion (SmoothSection F') →L[ℝ] Completion (SmoothSection F')) (J : G.jets) :
    (hG.lpEquiv W).symm (G'.diracOperator γ (L'.compLpL 2 _ ∘L F'.sliceTerm (.const ℝ β') ∘L
        L.compLpL 2 _) (hG.jetEquiv J)) -
      G.diracOperator γ (L'.compLpL 2 _ ∘L F.sliceTerm (.const ℝ β) ∘L L.compLpL 2 _) J =
    ((hG.lpEquiv W).symm (G'.diracOperator γ 0 (hG.jetEquiv J)) - G.diracOperator γ 0 J) +
      L'.compLpL 2 _ (F.sliceTerm
        (.const ℝ (h.sliceChange.symm.arrowCongr h.sliceChange.symm β' - β))
          (L.compLpL 2 _ (G.jetValue J))) := by
  have h4 := h.lpEquiv_symm_diracOperator hF hG γ L L'
    (b := .const ℝ (h.sliceChange.symm.arrowCongr h.sliceChange.symm β')) (b' := .const ℝ β')
      (fun _ => ((h.sliceChange.arrowCongr h.sliceChange).apply_symm_apply β').symm) J
  have h6 := G.diracOperator_eq_add (γ := γ)
    (B := L'.compLpL 2 _ ∘L F.sliceTerm (.const ℝ β) ∘L L.compLpL 2 _) J
  refine (congrArg₂ (· - ·) h4 h6).trans ((add_sub_add_comm _ _ _ _).trans (congrArg _ ?_))
  exact (apply_const_sub F.sliceTerm (L'.compLpL 2 _) _ _ _).symm

/-- **Operators over near cylinders** are near each other. -/
private theorem exists_norm_diracOperator_sub_le (L' : V →L[ℝ] W)
    (β : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ {T' : MetricFrame I N n} {F' : MetricBundle T' V}
      {G' : MetricBundle T'.cylinder V'} {δ δ' : ℝ≥0} (h : F.IsNear F' δ),
      F.cylinder.IsNear F'.cylinder δ' → ∀ (hG : G.IsNear G' ρ)
      {β' : Completion (SmoothSection F') →L[ℝ] Completion (SmoothSection F')},
      ‖h.sliceChange.symm.arrowCongr h.sliceChange.symm β' - β‖ ≤ ρ →
      ‖(hG.lpEquiv W).symm.toContinuousLinearMap ∘L G'.diracOperator γ
          (L'.compLpL 2 _ ∘L F'.sliceTerm (.const ℝ β') ∘L L.compLpL 2 _) ∘L
            hG.jetEquiv.toContinuousLinearMap - G.diracOperator γ
              (L'.compLpL 2 _ ∘L F.sliceTerm (.const ℝ β) ∘L L.compLpL 2 _)‖ ≤ ε := by
  obtain ⟨c, hc⟩ := exists_norm_apply_const_le F.sliceTerm (L'.compLpL 2 T.cylinder.volume)
    (L.compLpL 2 _ ∘L G.jetValue)
  have h0 : 0 < 2 * ‖symbolMap γ‖₊ + c + 1 := by positivity
  refine ⟨ε.toNNReal / (2 * ‖symbolMap γ‖₊ + c + 1), div_pos (Real.toNNReal_pos.2 hε) h0,
    fun {T' F' G' δ δ'} h hF hG {β'} hβ' => (norm_comp_sub_le_iff _ _ _ _ hε.le).2 fun J => ?_⟩
  set ρ := ε.toNNReal / (2 * ‖symbolMap γ‖₊ + c + 1)
  have h1 : 2 * ‖symbolMap γ‖ * ρ + c * ρ ≤ ε := by
    have h2 : (ρ : ℝ) * (2 * ‖symbolMap γ‖ + c + 1) = ε := by
      rw [← Real.coe_toNNReal _ hε.le]
      exact congrArg NNReal.toReal (div_mul_cancel₀ ε.toNNReal h0.ne')
    nlinarith [ρ.coe_nonneg]
  have h2 := (norm_comp_sub_le_iff _ _ _ _ (by positivity)).1 (hG.norm_diracOperator_sub_le γ) J
  have h3 := (hc (h.sliceChange.symm.arrowCongr h.sliceChange.symm β' - β) J).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ' c.coe_nonneg) (norm_nonneg J))
  exact (le_of_eq_of_le (congrArg norm (lpEquiv_symm_diracOperator_sub h hF hG L' β β' J))
    (norm_add_le_of_le h2 h3)).trans ((add_mul _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg J)))

/-- **Operators over near cylinders** are invertible together. -/
theorem exists_isInvertible_diracOperator {L' : V →L[ℝ] W}
    (hβ : (G.diracOperator γ (L'.compLpL 2 _ ∘L F.sliceTerm (.const ℝ β) ∘L
      L.compLpL 2 _)).IsInvertible) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ {T' : MetricFrame I N n} {F' : MetricBundle T' V}
      {G' : MetricBundle T'.cylinder V'} {δ δ' : ℝ≥0} (h : F.IsNear F' δ),
      F.cylinder.IsNear F'.cylinder δ' → G.IsNear G' ρ →
      ∀ {β' : Completion (SmoothSection F') →L[ℝ] Completion (SmoothSection F')},
      ‖h.sliceChange.symm.arrowCongr h.sliceChange.symm β' - β‖ ≤ ρ →
      (G'.diracOperator γ (L'.compLpL 2 _ ∘L F'.sliceTerm (.const ℝ β') ∘L
        L.compLpL 2 _)).IsInvertible := by
  obtain ⟨r, hr, h1⟩ := exists_isInvertible hβ
  exact (exists_norm_diracOperator_sub_le (G := G) (γ := γ) (L := L) L' β hr).imp fun ρ h2 =>
    ⟨h2.1, fun {T' F' G' δ δ'} h hF hG {β'} hβ' =>
      h1 hG.jetEquiv (hG.lpEquiv W) _ (h2.2 h hF hG hβ')⟩

/-- The Green operator over a near cylinder. -/
private theorem IsLineGreen.operatorEquiv_apply_eq {F' : MetricBundle T' V}
    {G' : MetricBundle T'.cylinder V'} {δ'' : ℝ≥0} (h : F.IsNear F' δ)
    (hF : F.cylinder.IsNear F'.cylinder δ') (hG : G.IsNear G' δ'')
    {β' : Completion (SmoothSection F') →L[ℝ] Completion (SmoothSection F')}
    {R' : SquarePaths (Completion (SmoothSection F')) →L[ℝ]
      SquarePaths (Completion (SmoothSection F'))} (hR' : F'.IsLineGreen G' γ L e β' R')
    (J : G.jets) :
    operatorEquiv h.sliceChange.symm R' (F.sliceEquiv (e.symm.compLpL _ 2 ((hG.lpEquiv W).symm
      (G'.diracOperator γ (e.toContinuousLinearMap.compLpL 2 _ ∘L F'.sliceTerm (.const ℝ β') ∘L
        L.compLpL 2 _) (hG.jetEquiv J))))) = F.sliceEquiv (L.compLpL 2 _ (G.jetValue J)) := by
  have h1 (f : Lp V 2 T.cylinder.volume) :
      pathEquiv h.sliceChange.symm (F'.sliceEquiv (hF.lpEquiv V f)) = F.sliceEquiv f :=
    (congrArg _ (h.sliceEquiv_lpEquiv hF f)).trans ((pathEquiv h.sliceChange).symm_apply_apply _)
  have h2 (w : Lp W 2 T'.cylinder.volume) :
      hF.lpEquiv V (e.symm.compLpL _ 2 ((hG.lpEquiv W).symm w)) = e.symm.compLpL _ 2 w :=
    (IsNear.compLpL_lpEquiv hG hF e.symm.toContinuousLinearMap _).symm.trans
      (congrArg _ ((hG.lpEquiv W).apply_symm_apply w))
  have h3 : L.compLpL 2 _ (G'.jetValue (hG.jetEquiv J)) =
      hF.lpEquiv V (L.compLpL 2 _ (G.jetValue J)) :=
    (congrArg _ (hG.jetValue_jetEquiv J)).trans (IsNear.compLpL_lpEquiv hG hF L _)
  rw [← h1, h2, operatorEquiv_apply_pathEquiv, hR'.apply_eq, h3, h1]

/-- **Green operators over near cylinders** are near each other. -/
theorem IsLineGreen.exists_norm_operatorEquiv_sub_le
    {R : SquarePaths (Completion (SmoothSection F)) →L[ℝ]
      SquarePaths (Completion (SmoothSection F))} (hR : F.IsLineGreen G γ L e β R) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ {T' : MetricFrame I N n} {F' : MetricBundle T' V}
      {G' : MetricBundle T'.cylinder V'} {δ δ' : ℝ≥0} (h : F.IsNear F' δ),
      F.cylinder.IsNear F'.cylinder δ' → G.IsNear G' ρ →
      ∀ {β' : Completion (SmoothSection F') →L[ℝ] Completion (SmoothSection F')},
      ‖h.sliceChange.symm.arrowCongr h.sliceChange.symm β' - β‖ ≤ ρ →
      ∀ {R' : SquarePaths (Completion (SmoothSection F')) →L[ℝ]
        SquarePaths (Completion (SmoothSection F'))}, F'.IsLineGreen G' γ L e β' R' →
      ‖operatorEquiv h.sliceChange.symm R' - R‖ ≤ ε := by
  obtain ⟨r, hr, h1⟩ := exists_norm_sub_le hR.isInvertible
    ((e.symm.compLpL _ 2).trans F.sliceEquiv.toContinuousLinearEquiv)
    (F.sliceEquiv.toContinuousLinearEquiv.toContinuousLinearMap ∘L L.compLpL 2 _ ∘L G.jetValue)
    hR.apply_eq hε
  obtain ⟨ρ, hρ, h2⟩ := exists_norm_diracOperator_sub_le (G := G) (γ := γ) (L := L)
    e.toContinuousLinearMap β hr
  refine ⟨ρ, hρ, fun {T' F' G' δ δ'} h hF hG {β'} hβ' {R'} hR' => ?_⟩
  have h3 := h1 _ (h2 h hF hG hβ') (operatorEquiv h.sliceChange.symm R')
  exact h3 fun J => hR'.operatorEquiv_apply_eq h hF hG J

/-- The inverse of an operator over the cylinder. -/
theorem isLineGreen_lineGreen {M : Type*} {E₀ H₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace M] [ChartedSpace H₀ M]
    [IsManifold I₀ ∞ M] {T : MetricFrame I₀ M (n + 1)} {Ψ : T.End I} {F : MetricBundle Ψ.frame V}
    {G : MetricBundle Ψ.frame.cylinder V'}
    {β : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hβ : (F.lineOperator G γ L e (.const ℝ β)).IsInvertible) :
    F.IsLineGreen G γ L e β (F.lineGreen G γ L e β) :=
  ⟨hβ, lineGreen_valuePaths hβ⟩

end MetricBundle

end FurtherProofs.InstantonKnot
