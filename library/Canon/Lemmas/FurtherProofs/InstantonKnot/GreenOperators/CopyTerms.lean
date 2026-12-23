/-
Two coupled operators on the way to their complex linear part.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CopyCouplings
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CouplingTerms

/-!
# Two copies which become complex linear

Two coupled operators stand beside each other, and a complex structure exchanges them. While the
equations become complex linear, they stay bounded below.

## Main definition

* `FurtherProofs.InstantonKnot.firstPaths`: the projection to the first path of each copy.

## Main results

* `FurtherProofs.InstantonKnot.norm_lpPairs_le`, `FurtherProofs.InstantonKnot.norm_le_lpPairs`:
  the norms of the components.
* `FurtherProofs.InstantonKnot.exists_norm_le_linearised_coupled`: **two coupled operators** stay
  bounded below.
-/

open ContinuousLinearMap FloerAnalysis MeasureTheory Set
open scoped BoundedContinuousFunction RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

universe u

variable {H₁ H₂ H₃ H₄ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [NormedAddCommGroup H₃]
  [InnerProductSpace ℝ H₃] [CompleteSpace H₃] [NormedAddCommGroup H₄] [InnerProductSpace ℝ H₄]
  [CompleteSpace H₄]

omit [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃] [CompleteSpace H₄] in
/-- The components of a path are not larger than the path. -/
theorem norm_lpPairs_le (f : SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄)))) :
    ‖(lpPairs H₁ H₂ H₃ H₄ f).1.1‖ ≤ ‖f‖ ∧ ‖(lpPairs H₁ H₂ H₃ H₄ f).1.2‖ ≤ ‖f‖ ∧
      ‖(lpPairs H₁ H₂ H₃ H₄ f).2.1‖ ≤ ‖f‖ ∧ ‖(lpPairs H₁ H₂ H₃ H₄ f).2.2‖ ≤ ‖f‖ := by
  have h := norm_sq_lpPairs f
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine le_of_sq_le_sq ?_ (norm_nonneg f) <;> rw [h] <;> nlinarith [
    sq_nonneg ‖(lpPairs H₁ H₂ H₃ H₄ f).1.1‖, sq_nonneg ‖(lpPairs H₁ H₂ H₃ H₄ f).1.2‖,
    sq_nonneg ‖(lpPairs H₁ H₂ H₃ H₄ f).2.1‖, sq_nonneg ‖(lpPairs H₁ H₂ H₃ H₄ f).2.2‖]

omit [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃] [CompleteSpace H₄] in
/-- A path is not larger than the sum of its components. -/
theorem norm_le_lpPairs (f : SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄)))) :
    ‖f‖ ≤ ‖(lpPairs H₁ H₂ H₃ H₄ f).1.1‖ + ‖(lpPairs H₁ H₂ H₃ H₄ f).1.2‖ +
      (‖(lpPairs H₁ H₂ H₃ H₄ f).2.1‖ + ‖(lpPairs H₁ H₂ H₃ H₄ f).2.2‖) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_lpPairs]
  have h1 := norm_nonneg (lpPairs H₁ H₂ H₃ H₄ f).1.1
  have h2 := norm_nonneg (lpPairs H₁ H₂ H₃ H₄ f).1.2
  have h3 := norm_nonneg (lpPairs H₁ H₂ H₃ H₄ f).2.1
  have h4 := norm_nonneg (lpPairs H₁ H₂ H₃ H₄ f).2.2
  nlinarith [mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h1 h4, mul_nonneg h2 h3,
    mul_nonneg h2 h4, mul_nonneg h3 h4]

variable (N N' : SquarePaths H₁ →L[ℝ] SquarePaths H₂) (n n' : SquarePaths H₃ →L[ℝ] SquarePaths H₄)

/-- The adjoint of two couplings. -/
private theorem adjoint_pathCoupling :
    adjoint (greenSum (pathCoupling N N') (pathCoupling n n')) =
      greenSum (pathCoupling (-N') (-N)) (pathCoupling (-n') (-n)) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun p q => ?_).symm
  rw [inner_lpPairs, inner_lpPairs p, lpPairs_pathCoupling, lpPairs_pathCoupling]
  generalize lpPairs H₁ H₂ H₃ H₄ p = p
  generalize lpPairs H₁ H₂ H₃ H₄ q = q
  simp only [map_neg, neg_apply, neg_neg, inner_neg_left, inner_neg_right, adjoint_inner_left,
    adjoint_inner_right]
  ring

/-- The first components of two pairs of paths. -/
def firstPaths : PathOperator (WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄))) :=
  greenSum (greenSum (.id ℝ _) 0) (greenSum (.id ℝ _) 0)

omit [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃] [CompleteSpace H₄] in
private theorem lpPairs_firstPaths
    (q : SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄)))) :
    lpPairs H₁ H₂ H₃ H₄ (firstPaths q) =
      (((lpPairs H₁ H₂ H₃ H₄ q).1.1, 0), (lpPairs H₁ H₂ H₃ H₄ q).2.1, 0) :=
  lpPairs_greenSum _ _ _ _ q

omit [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃] [CompleteSpace H₄] in
private theorem norm_firstPaths_le :
    ‖firstPaths (H₁ := H₁) (H₂ := H₂) (H₃ := H₃) (H₄ := H₄)‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun q => ?_
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg q)
  rw [norm_sq_lpPairs, norm_sq_lpPairs q, lpPairs_firstPaths]
  simp only [norm_zero]
  nlinarith [sq_nonneg ‖(lpPairs H₁ H₂ H₃ H₄ q).1.2‖, sq_nonneg ‖(lpPairs H₁ H₂ H₃ H₄ q).2.2‖]

variable {N N' n n'} {C : ℝ}

private theorem norm_adjoint_le {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {N : H →L[ℝ] K} (h : ‖N‖ ≤ C) (x : K) : ‖adjoint N x‖ ≤ C * ‖x‖ :=
  (adjoint N).le_of_opNorm_le (by rwa [LinearIsometryEquiv.norm_map]) x

private theorem norm_firstPaths_comp_le (hC : 0 ≤ C) (hN' : ‖N'‖ ≤ C) (hn' : ‖n'‖ ≤ C) :
    ‖firstPaths ∘L greenSum (pathCoupling N N') (pathCoupling n n')‖ ≤ 2 * C := by
  refine opNorm_le_bound _ (by positivity) fun q => ?_
  refine (norm_le_lpPairs _).trans ?_
  obtain ⟨-, h1, -, h2⟩ := norm_lpPairs_le q
  rw [ContinuousLinearMap.comp_apply, lpPairs_firstPaths, lpPairs_pathCoupling]
  simp only [norm_neg, norm_zero, add_zero]
  linarith [norm_adjoint_le hN' (lpPairs H₁ H₂ H₃ H₄ q).1.2,
    norm_adjoint_le hn' (lpPairs H₁ H₂ H₃ H₄ q).2.2, mul_le_mul_of_nonneg_left h1 hC,
    mul_le_mul_of_nonneg_left h2 hC]

private theorem norm_adjoint_sub_le (hC : 0 ≤ C) (hN' : ‖N'‖ ≤ C) (hn' : ‖n'‖ ≤ C) :
    ‖adjoint (greenSum (pathCoupling N N') (pathCoupling n n')) -
      firstPaths ∘L adjoint (greenSum (pathCoupling N N') (pathCoupling n n'))‖ ≤ 2 * C := by
  refine opNorm_le_bound _ (by positivity) fun q => ?_
  refine (norm_le_lpPairs _).trans ?_
  obtain ⟨h1, -, h2, -⟩ := norm_lpPairs_le q
  rw [sub_apply, ContinuousLinearMap.comp_apply, map_sub, lpPairs_firstPaths, adjoint_pathCoupling,
    lpPairs_pathCoupling]
  simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, zero_add, sub_zero, neg_apply,
    norm_neg]
  linarith [N'.le_of_opNorm_le hN' (lpPairs H₁ H₂ H₃ H₄ q).1.1,
    n'.le_of_opNorm_le hn' (lpPairs H₁ H₂ H₃ H₄ q).2.1, mul_le_mul_of_nonneg_left h1 hC,
    mul_le_mul_of_nonneg_left h2 hC]

/-- **The size of two couplings**, if the operators `N` and `n` are bounded by the values `u`. -/
theorem norm_pathCoupling_le (hC : 0 ≤ C) (hN' : ‖N'‖ ≤ C) (hn' : ‖n'‖ ≤ C)
    {q u : SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄)))}
    (hN : ‖N (lpPairs H₁ H₂ H₃ H₄ q).1.1‖ ≤
      C * (‖(lpPairs H₁ H₂ H₃ H₄ q).1.1‖ + ‖(lpPairs H₁ H₂ H₃ H₄ u).1.1‖))
    (hn : ‖n (lpPairs H₁ H₂ H₃ H₄ q).2.1‖ ≤
      C * (‖(lpPairs H₁ H₂ H₃ H₄ q).2.1‖ + ‖(lpPairs H₁ H₂ H₃ H₄ u).2.1‖)) :
    ‖greenSum (pathCoupling N N') (pathCoupling n n') q‖ ≤ 4 * C * (‖q‖ + ‖firstPaths u‖) := by
  refine (norm_le_lpPairs _).trans ?_
  obtain ⟨h1, h2, h3, h4⟩ := norm_lpPairs_le q
  obtain ⟨h5, -, h6, -⟩ := norm_lpPairs_le (firstPaths u)
  rw [lpPairs_firstPaths] at h5 h6
  rw [lpPairs_pathCoupling]
  simp only [norm_neg]
  have h7 := add_le_add (mul_le_mul_of_nonneg_left h1 hC) (mul_le_mul_of_nonneg_left h5 hC)
  have h8 := add_le_add (mul_le_mul_of_nonneg_left h3 hC) (mul_le_mul_of_nonneg_left h6 hC)
  dsimp only at h7 h8
  linarith [norm_adjoint_le hN' (lpPairs H₁ H₂ H₃ H₄ q).1.2,
    norm_adjoint_le hn' (lpPairs H₁ H₂ H₃ H₄ q).2.2, mul_le_mul_of_nonneg_left h2 hC,
    mul_le_mul_of_nonneg_left h4 hC, mul_nonneg hC (norm_nonneg (firstPaths u))]

omit [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃] [CompleteSpace H₄] in
/-- The second components. -/
theorem norm_le_sub_firstPaths
    (v : SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄)))) :
    ‖(lpPairs H₁ H₂ H₃ H₄ v).1.2‖ ≤ ‖v - firstPaths v‖ ∧
      ‖(lpPairs H₁ H₂ H₃ H₄ v).2.2‖ ≤ ‖v - firstPaths v‖ := by
  obtain ⟨-, h1, -, h2⟩ := norm_lpPairs_le (v - firstPaths v)
  rw [map_sub, lpPairs_firstPaths] at h1 h2
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero] at h1 h2
  exact ⟨h1, h2⟩

section Coupled

variable {K H H' : Type u} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] [CompleteSpace H'] {R₁ : PathOperator K} {R : PathOperator H}
  {R' : PathOperator H'} {N N' : SquarePaths K →L[ℝ] SquarePaths H}
  {n n' : SquarePaths K →L[ℝ] SquarePaths H'} {b₁ b₁' : ℝ →ᵇ K →L[ℝ] K} {b : ℝ →ᵇ H →L[ℝ] H}
  {b' : ℝ →ᵇ H' →L[ℝ] H'} {κ : ℝ}

omit [CompleteSpace K] [CompleteSpace H] [CompleteSpace H'] in
/-- The components of a column. -/
theorem lpPairs_column (a : SquarePaths H) :
    lpPairs K H K H' ((lpProd _ _ volume).symm ((lpProd K H volume).symm (0, a), 0)) =
      ((0, a), 0, 0) := by
  refine (congrArg ((lpProd K H volume).prodCongr (lpProd K H' volume))
    ((lpProd (WithLp 2 (K × H)) (WithLp 2 (K × H')) volume).apply_symm_apply _)).trans ?_
  exact Prod.ext ((lpProd K H volume).apply_symm_apply _) (map_zero (lpProd K H' volume))

omit [CompleteSpace K] [CompleteSpace H] [CompleteSpace H'] in
private theorem norm_column_le (a : SquarePaths H) :
    ‖(lpProd (WithLp 2 (K × H)) (WithLp 2 (K × H')) volume).symm
      ((lpProd K H volume).symm (0, a), 0)‖ ≤ ‖a‖ := by
  refine (norm_le_lpPairs _).trans_eq ?_
  rw [lpPairs_column]
  simp

/-- Coupled operators have the form `1 + B R`. -/
private theorem exists_coupledOperator_eq : ∃ B, coupledOperator R₁ R N N' b₁ b κ =
    .id ℝ _ + B ∘L greenSum R₁ (adjoint R) :=
  ⟨greenSum (fibreMul volume 2 b₁) (fibreMul volume 2 (adjointTerm b)) + κ • pathCoupling N N', by
    rw [coupledOperator, greenOperator, greenOperator, greenSum_id_add_comp, add_assoc,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp]⟩

end Coupled

/-- **Two coupled operators** which a complex structure exchanges become complex linear. -/
theorem exists_norm_le_linearised_coupled {κ C C₁ : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) :
    ∃ ε > 0, ∀ {K H H' : Type u} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H']
      [InnerProductSpace ℝ H'] [CompleteSpace H'] {R₁ : PathOperator K} {R : PathOperator H}
      {R' : PathOperator H'} {N N' : SquarePaths K →L[ℝ] SquarePaths H}
      {n n' : SquarePaths K →L[ℝ] SquarePaths H'} {b₁ b₁' : ℝ →ᵇ K →L[ℝ] K} {b : ℝ →ᵇ H →L[ℝ] H}
      {b' : ℝ →ᵇ H' →L[ℝ] H'} {β : WithLp 2 (K × H') →L[ℝ] WithLp 2 (K × H')}
      {J J' : WithLp 2 (WithLp 2 (K × H) × WithLp 2 (K × H')) →L[ℝ]
        WithLp 2 (WithLp 2 (K × H) × WithLp 2 (K × H'))} {m : ℕ} {a : Fin m → SquarePaths H}
      {𝒮 𝒯 : Set (SquarePaths (WithLp 2 (WithLp 2 (K × H) × WithLp 2 (K × H'))))},
      let G := greenSum (greenSum R₁ (adjoint R)) (greenSum R₁ (adjoint R'))
      let T := greenSum (greenSum (greenOperator R₁ b₁) (greenOperator (adjoint R) (adjointTerm b)))
        (greenSum (greenOperator R₁ b₁') (greenOperator (adjoint R') (adjointTerm b')))
      let c (i : Fin m) : SquarePaths (WithLp 2 (WithLp 2 (K × H) × WithLp 2 (K × H'))) :=
        (lpProd _ _ volume).symm ((lpProd K H volume).symm (0, a i), 0)
      greenOperator (greenSum R₁ (adjoint R')) (.const ℝ β) = coupledOperator R₁ R' n n' b₁' b' κ →
      IsComplexFor G J J' → DenseRange G → Dense 𝒮 → Dense 𝒯 → AreLinearColumns J ε c →
      ∑ i, ‖a i‖ ≤ C₁ → ‖N'‖ ≤ C₁ → ‖n'‖ ≤ C₁ → ∀ z : unitInterval,
      (∃ S v, ‖S‖ ≤ 4 * C₁ ∧ ∀ f ∈ 𝒮, ∃ u d, HasLinearTerms κ C (4 * C₁) ε (z / 2) G T
        (greenSum (pathCoupling N N') (pathCoupling n n')) firstPaths (J.compLpL 2 volume)
          (onUnknowns G J J') S c 𝒯 v f u d) →
      ∀ x, ‖G x.1‖ + ‖x.2‖ ≤ 4 * (2 * C + 1) * ‖linearised G J J' z (greenTogether
        (withColumns (coupledOperator R₁ R N N' b₁ b κ) fun i => (lpProd K H volume).symm (0, a i))
        (withoutBorder (greenOperator (greenSum R₁ (adjoint R')) (.const ℝ β)))) x‖ := by
  obtain ⟨ε₀, hε₀, h0⟩ := exists_norm_le_linearised_add.{u, u} hκ hC
    (by positivity : 0 ≤ 4 * C₁)
  refine ⟨ε₀, hε₀, ?_⟩
  intro K H H' _ _ _ _ _ _ _ _ _ R₁ R R' N N' n n' b₁ b₁' b b' β J J' m a 𝒮 𝒯 G T c hβ hJ hG h𝒮 h𝒯
    ha ha' hN' hn' z h1
  obtain ⟨B, hB⟩ := exists_coupledOperator_eq (R₁ := R₁) (R := R) (N := N) (N' := N') (b₁ := b₁)
    (b := b) (κ := κ)
  refine h0 hB hJ hG h𝒮 h𝒯 ha ?_ ?_ norm_firstPaths_le
    ((norm_firstPaths_comp_le hC₁ hN' hn').trans (by linarith))
    ((norm_adjoint_sub_le hC₁ hN' hn').trans (by linarith)) z h1
  · refine (Finset.sum_le_sum fun i _ => norm_column_le (a i)).trans (ha'.trans (by linarith))
  · rw [hβ, greenSum_coupledOperator]
    exact fun f => rfl

end FurtherProofs.InstantonKnot
