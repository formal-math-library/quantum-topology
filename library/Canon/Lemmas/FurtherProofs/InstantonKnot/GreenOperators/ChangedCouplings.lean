/-
Static ends of coupled operators with other couplings.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointCouplings
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.BoundedPartners

/-!
# Static ends with other couplings

Let the coupled operators with the static limits `s` have bounded inverses, also while they become
complex linear beside a static operator.  Then this is so for all couplings which differ little from
those of `s`: after the Green operators, the operators bound the difference.

## Main definition

* `FurtherProofs.InstantonKnot.CoupledEnd.AreNearCouplings`: these couplings.

## Main results

* `FurtherProofs.InstantonKnot.isSmallTermWith_adjoint`: terms with small products have small
  adjoints.
* `FurtherProofs.InstantonKnot.IsNearlyLinear.add`: bounded terms are nearly complex linear.
* `FurtherProofs.InstantonKnot.exists_isBoundedEnd_of_areNearCouplings`: **ends with other
  couplings** have bounded inverses, too.
-/

open ContinuousLinearMap (adjoint)
open MeasureTheory Set
open scoped RealInnerProductSpace
open private lpProd_pathCoupling norm_coupling_le norm_sq_eq_lpProd from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledOperators
open private adjoint_compLpL from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SmallTerms
open private isInvertible_path norm_smul_coupling_le norm_termSum_le path_eq_add from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.BoundedPartners
open private termSum_add_smul_fst from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SmallEnds

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

universe u v

/-- Terms with small products with the values of `R` and its adjoint have **small adjoints.** -/
theorem isSmallTermWith_adjoint {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {R B E : X →L[ℝ] X} {ε M : ℝ} (hε : 0 ≤ ε) (hM : 1 ≤ M) (hE : ‖E‖ ≤ M)
    (h : ∀ f g, M * |⟪adjoint R f, E (R g)⟫| ≤ ε * ((‖adjoint R f‖ +
      ‖f + adjoint B (adjoint R f)‖) * (‖R g‖ + ‖g + B (R g)‖))) :
    IsSmallTermWith ε M (adjoint R) (adjoint B) (adjoint E) := by
  have h1 : ‖adjoint E‖ ≤ M := by rwa [LinearIsometryEquiv.norm_map]
  refine ⟨hM, fun f => ⟨?_, fun g => ?_⟩⟩
  · exact ((adjoint E).le_of_opNorm_le h1 _).trans (le_add_of_nonneg_left (by positivity))
  · rw [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
    exact h f g

section Nearly

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {K L : ℝ}
  {R : PathOperator H} {J C β δ : H →L[ℝ] H}

omit [CompleteSpace H] in
/-- What a further term adds. -/
private theorem norm_greenOperator_le (hδ : ‖δ‖ ≤ L) (f : SquarePaths H) :
    ‖greenOperator R (.const ℝ β) f‖ ≤
      ‖greenOperator R (.const ℝ (β + δ)) f‖ + L * ‖R f‖ := by
  have h1 := greenOperator_add_const R (.const ℝ β) δ f
  have h2 : greenOperator R (.const ℝ β) f =
      greenOperator R (.const ℝ (β + δ)) f - δ.compLpL 2 volume (R f) :=
    eq_sub_of_add_eq h1.symm
  rw [h2]
  exact (norm_sub_le _ _).trans (add_le_add_right (ContinuousLinearMap.le_of_opNorm_le _
    ((ContinuousLinearMap.norm_compLpL_le δ).trans hδ) _) _)

/-- Nearly complex linear operators with a **bounded term.** -/
theorem IsNearlyLinear.add {j : ℝ} (h : IsNearlyLinear K R J C β) (hJ : ‖J‖ ≤ j)
    (hδ : ‖δ‖ ≤ L) : IsNearlyLinear (K + 2 * L + j * L * j) R J C (β + δ) := by
  have hj := (norm_nonneg J).trans hJ
  have hL := (norm_nonneg δ).trans hδ
  have h1 : β + δ - conjugateTerm J C (β + δ) = β - conjugateTerm J C β + (δ + J ∘L δ ∘L J) := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [conjugateTerm, add_apply, neg_apply, sub_apply, ContinuousLinearMap.comp_apply,
      map_add]
    abel
  have h2 : ‖δ + J ∘L δ ∘L J‖ ≤ L + j * L * j := by
    refine (norm_add_le _ _).trans (add_le_add hδ ?_)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [mul_assoc]
    gcongr
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    gcongr
  have h3 {A B : H →L[ℝ] H} (hB : ‖B‖ ≤ L + j * L * j) (f : SquarePaths H) :
      ‖(A + B).compLpL 2 volume f‖ ≤ ‖A.compLpL 2 volume f‖ + (L + j * L * j) * ‖f‖ := by
    rw [ContinuousLinearMap.add_compLpL]
    refine (norm_add_le (A.compLpL 2 volume f) (B.compLpL 2 volume f)).trans (add_le_add_right ?_ _)
    exact ContinuousLinearMap.le_of_opNorm_le _ ((ContinuousLinearMap.norm_compLpL_le B).trans hB) _
  refine ⟨fun f => ?_, fun g => ?_⟩
  · rw [h1]
    refine (h3 h2 _).trans ?_
    linarith [h.norm_le f, norm_greenOperator_le (R := R) (β := β) hδ f]
  · have h4 : ‖adjoint δ‖ ≤ L := by rwa [LinearIsometryEquiv.norm_map]
    rw [h1, map_add, map_add adjoint β]
    refine (h3 ((LinearIsometryEquiv.norm_map adjoint _).trans_le h2) _).trans ?_
    linarith [h.norm_adjoint_le g, norm_greenOperator_le (R := adjoint R) (β := adjoint β) h4 g]

theorem IsNearlyLinear.mono (h : IsNearlyLinear K R J C β) (hKL : K ≤ L) :
    IsNearlyLinear L R J C β :=
  ⟨fun f => (h.norm_le f).trans (by gcongr), fun g => (h.norm_adjoint_le g).trans (by gcongr)⟩

end Nearly

section Coupled

variable {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- The couplings `n` and `n'` differ little from those of the static limits `s`: after the Green
operator of the first space and its adjoint, the first operator bounds the differences up to `ε`. -/
structure CoupledEnd.AreNearCouplings (ε : ℝ) (R₁ : PathOperator H₁) (s : CoupledEnd H₁ H₂)
    (n n' : H₁ →L[ℝ] H₂) : Prop where
  norm_sub_le (f : SquarePaths H₁) : ‖(n - s.n).compLpL 2 volume (R₁ f)‖ ≤
    ε * (‖R₁ f‖ + ‖greenOperator R₁ (.const ℝ s.β₁) f‖)
  norm_sub_le' (f : SquarePaths H₁) : ‖(n' - s.n').compLpL 2 volume (adjoint R₁ f)‖ ≤
    ε * (‖adjoint R₁ f‖ + ‖greenOperator (adjoint R₁) (.const ℝ (adjoint s.β₁)) f‖)

variable {R₁ : PathOperator H₁} {R₂ : PathOperator H₂} {s : CoupledEnd H₁ H₂} {n n' : H₁ →L[ℝ] H₂}
  {ε K κ : ℝ}

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private theorem norm_lpProd_le (f : SquarePaths (WithLp 2 (H₁ × H₂))) :
    ‖(lpProd H₁ H₂ volume f).1‖ ≤ ‖f‖ ∧ ‖(lpProd H₁ H₂ volume f).2‖ ≤ ‖f‖ ∧
      ‖f‖ ≤ ‖(lpProd H₁ H₂ volume f).1‖ + ‖(lpProd H₁ H₂ volume f).2‖ := by
  have h1 := norm_sq_eq_lpProd f
  have h2 := norm_nonneg (lpProd H₁ H₂ volume f).1
  have h3 := norm_nonneg (lpProd H₁ H₂ volume f).2
  refine ⟨(sq_le_sq₀ h2 (norm_nonneg _)).1 ?_, (sq_le_sq₀ h3 (norm_nonneg _)).1 ?_,
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg h2 h3)).1 ?_⟩
  · linarith [sq_nonneg ‖(lpProd H₁ H₂ volume f).2‖]
  · linarith [sq_nonneg ‖(lpProd H₁ H₂ volume f).1‖]
  · linarith [mul_nonneg h2 h3]

private theorem adjoint_termSum (A : H₁ →L[ℝ] H₁) (B : H₂ →L[ℝ] H₂) :
    adjoint (termSum A B) = termSum (adjoint A) (adjoint B) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
  have h1 (x y : WithLp 2 (H₁ × H₂)) : ⟪x, y⟫ = ⟪x.fst, y.fst⟫ + ⟪x.snd, y.snd⟫ :=
    WithLp.prod_inner_apply x y
  rw [h1, h1]
  exact congrArg₂ (· + ·) (ContinuousLinearMap.adjoint_inner_left A _ _)
    (ContinuousLinearMap.adjoint_inner_left B _ _)

private theorem abs_neg_inner_add_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y x' y' : E} {P Q : ℝ} (hε : 0 ≤ ε) (hx : ‖x‖ ≤ ε * P) (hy : ‖y‖ ≤ Q) (hx' : ‖x'‖ ≤ P)
    (hy' : ‖y'‖ ≤ ε * Q) : |-⟪x, y⟫ + ⟪x', y'⟫| ≤ 2 * ε * (P * Q) := by
  have hQ := (norm_nonneg _).trans hy
  have hP := (norm_nonneg _).trans hx'
  calc |-⟪x, y⟫ + ⟪x', y'⟫| ≤ ‖x‖ * ‖y‖ + ‖x'‖ * ‖y'‖ := (abs_add_le _ _).trans (add_le_add
        ((abs_neg _).trans_le (abs_real_inner_le_norm _ _)) (abs_real_inner_le_norm _ _))
    _ ≤ ε * P * Q + P * (ε * Q) := by gcongr
    _ = 2 * ε * (P * Q) := by ring

private theorem inner_coupling (m m' : H₁ →L[ℝ] H₂) (f g : SquarePaths (WithLp 2 (H₁ × H₂))) :
    ⟪f, (coupling m m').compLpL 2 volume g⟫ =
      -⟪m'.compLpL 2 volume (lpProd H₁ H₂ volume f).1, (lpProd H₁ H₂ volume g).2⟫ +
        ⟪(lpProd H₁ H₂ volume f).2, m.compLpL 2 volume (lpProd H₁ H₂ volume g).1⟫ := by
  rw [← pathCoupling_compLpL, inner_eq_add_inner_lpProd, lpProd_pathCoupling, inner_neg_right,
    ContinuousLinearMap.adjoint_inner_right]

/-- The first operator bounds the difference of the first couplings, and so do the coupled ones. -/
private theorem norm_sub_apply_le (h : s.AreNearCouplings ε R₁ n n') (hε : 0 ≤ ε)
    (g : SquarePaths (WithLp 2 (H₁ × H₂))) :
    ‖(n - s.n).compLpL 2 volume (lpProd H₁ H₂ volume (greenSum R₁ (adjoint R₂) g)).1‖ ≤
      ε * (‖greenSum R₁ (adjoint R₂) g‖ +
        ‖greenOperator (greenSum R₁ (adjoint R₂)) (.const ℝ (s.path κ 0)) g‖) := by
  have h1 := (norm_lpProd_le (greenSum R₁ (adjoint R₂) g)).1
  have h2 := (norm_lpProd_le (greenOperator (greenSum R₁ (adjoint R₂))
    (.const ℝ (s.path κ 0)) g)).1
  rw [CoupledEnd.path_zero,
    lpProd_greenOperator (b := .const ℝ s.β₁) (b' := .const ℝ (adjoint s.β₂)) fun _ => rfl] at h2
  rw [CoupledEnd.path_zero]
  rw [lpProd_greenSum] at h1 ⊢
  exact (h.norm_sub_le _).trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hε)

/-- The same for the second couplings and the adjoint operators. -/
private theorem norm_sub_apply_le' (h : s.AreNearCouplings ε R₁ n n') (hε : 0 ≤ ε)
    (f : SquarePaths (WithLp 2 (H₁ × H₂))) :
    ‖(n' - s.n').compLpL 2 volume
        (lpProd H₁ H₂ volume (adjoint (greenSum R₁ (adjoint R₂)) f)).1‖ ≤
      ε * (‖adjoint (greenSum R₁ (adjoint R₂)) f‖ + ‖greenOperator (adjoint
        (greenSum R₁ (adjoint R₂))) (.const ℝ (adjoint (s.path κ 0))) f‖) := by
  have h1 := (norm_lpProd_le (greenSum (adjoint R₁) (adjoint (adjoint R₂)) f)).1
  have h2 := (norm_lpProd_le (greenOperator (greenSum (adjoint R₁) (adjoint (adjoint R₂)))
    (.const ℝ (termSum (adjoint s.β₁) (adjoint (adjoint s.β₂)))) f)).1
  rw [lpProd_greenOperator (b := .const ℝ (adjoint s.β₁))
    (b' := .const ℝ (adjoint (adjoint s.β₂))) fun _ => rfl] at h2
  rw [CoupledEnd.path_zero, adjoint_greenSum, adjoint_termSum]
  rw [lpProd_greenSum] at h1 ⊢
  exact (h.norm_sub_le' _).trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hε)

/-- The products of the difference of the couplings. -/
private theorem abs_inner_coupling_le (h : s.AreNearCouplings ε R₁ n n') (hε : 0 ≤ ε)
    (f g : SquarePaths (WithLp 2 (H₁ × H₂))) :
    |⟪adjoint (greenSum R₁ (adjoint R₂)) f,
        (coupling (n - s.n) (n' - s.n')).compLpL 2 volume (greenSum R₁ (adjoint R₂) g)⟫| ≤
      2 * ε * ((‖adjoint (greenSum R₁ (adjoint R₂)) f‖ + ‖greenOperator (adjoint
          (greenSum R₁ (adjoint R₂))) (.const ℝ (adjoint (s.path κ 0))) f‖) *
        (‖greenSum R₁ (adjoint R₂) g‖ +
          ‖greenOperator (greenSum R₁ (adjoint R₂)) (.const ℝ (s.path κ 0)) g‖)) := by
  rw [inner_coupling]
  exact abs_neg_inner_add_le hε (norm_sub_apply_le' h hε f)
    ((norm_lpProd_le _).2.1.trans (le_add_of_nonneg_right (norm_nonneg _)))
    ((norm_lpProd_le _).2.1.trans (le_add_of_nonneg_right (norm_nonneg _)))
    (norm_sub_apply_le h hε g)

private theorem path_add_smul (θ : ℝ) (z : unitInterval) : CoupledEnd.path
    { s with n := s.n + θ • (n - s.n), n' := s.n' + θ • (n' - s.n') } κ z =
      s.path κ z + θ • ((z * κ : ℝ) • coupling (n - s.n) (n' - s.n')) := by
  have h1 : coupling (s.n + θ • (n - s.n)) (s.n' + θ • (n' - s.n')) =
      coupling s.n s.n' + θ • coupling (n - s.n) (n' - s.n') := by
    refine ContinuousLinearMap.ext fun x => WithLp.ofLp_injective 2 (Prod.ext ?_ rfl)
    change -adjoint (s.n' + θ • (n' - s.n')) x.snd =
      -adjoint s.n' x.snd + θ • -adjoint (n' - s.n') x.snd
    rw [map_add, map_smul, add_apply, smul_apply, smul_neg, neg_add]
  rw [CoupledEnd.path, CoupledEnd.path, h1, smul_add, smul_comm θ, add_assoc]

private theorem norm_smul_coupling_sub_le (hκ : 0 ≤ κ) (hs : κ * (‖s.n‖ + ‖s.n'‖) ≤ K)
    (hn : κ * (‖n‖ + ‖n'‖) ≤ K) (z : unitInterval) :
    ‖(z * κ : ℝ) • coupling (n - s.n) (n' - s.n')‖ ≤ 2 * K := by
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg z.2.1 hκ)]
  calc z * κ * ‖coupling (n - s.n) (n' - s.n')‖ ≤ 1 * κ * (‖n - s.n‖ + ‖n' - s.n'‖) := by
        gcongr
        exacts [z.2.2, norm_coupling_le _ _]
    _ ≤ κ * (‖n‖ + ‖s.n‖ + (‖n'‖ + ‖s.n'‖)) := by
        rw [one_mul]
        gcongr <;> exact norm_sub_le _ _
    _ ≤ 2 * K := by linarith

private theorem mul_le_of_le {k p a b c a' b' c' : ℝ} (hε : 0 ≤ ε) (hK : 1 ≤ K) (hk : k ≤ K)
    (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hc' : 0 ≤ c')
    (h : p ≤ 2 * ε * ((a + c) * (a' + c'))) (h₁ : c ≤ b + K * a) (h₂ : c' ≤ b' + K * a') :
    2 * K * (k * p) ≤ 16 * K ^ 4 * ε * ((a + b) * (a' + b')) := by
  have h1 : a + c ≤ 2 * K * (a + b) := by nlinarith
  have h2 : a' + c' ≤ 2 * K * (a' + b') := by nlinarith
  calc 2 * K * (k * p) ≤ 2 * K * (K * (2 * ε * (2 * K * (a + b) * (2 * K * (a' + b'))))) := by
        gcongr
        exact h.trans (by gcongr)
    _ = _ := by ring

/-- The difference of the couplings has a small adjoint. -/
private theorem isSmallTermWith_coupling_sub (h : s.AreNearCouplings ε R₁ n n') (hε : 0 ≤ ε)
    (hK : 1 ≤ K) (hκ : κ ∈ Icc 0 K) (hs : κ * (‖s.n‖ + ‖s.n'‖) ≤ K) (hn : κ * (‖n‖ + ‖n'‖) ≤ K)
    (z : unitInterval) :
    IsSmallTermWith (16 * K ^ 4 * ε) (2 * K) (adjoint (greenSum R₁ (adjoint R₂)))
      (adjoint ((s.path κ z).compLpL 2 volume))
      (adjoint (((z * κ : ℝ) • coupling (n - s.n) (n' - s.n')).compLpL 2 volume)) := by
  have h0 := norm_smul_coupling_sub_le hκ.1 hs hn z
  refine isSmallTermWith_adjoint (by positivity) (by linarith)
    ((ContinuousLinearMap.norm_compLpL_le _).trans h0) fun f g => ?_
  have h1 := norm_greenOperator_le (R := greenSum R₁ (adjoint R₂)) (β := s.path κ 0)
    (norm_smul_coupling_le hκ.1 hs z) g
  have h2 := norm_greenOperator_le (R := adjoint (greenSum R₁ (adjoint R₂)))
    (β := adjoint (s.path κ 0)) (δ := adjoint ((z * κ : ℝ) • coupling s.n s.n'))
      ((LinearIsometryEquiv.norm_map _ _).trans_le (norm_smul_coupling_le hκ.1 hs z)) f
  rw [← path_eq_add] at h1
  rw [← map_add, ← path_eq_add] at h2
  have h3 : f + adjoint ((s.path κ z).compLpL 2 volume) (adjoint (greenSum R₁ (adjoint R₂)) f) =
      greenOperator (adjoint (greenSum R₁ (adjoint R₂))) (.const ℝ (adjoint (s.path κ z))) f := by
    rw [← adjoint_compLpL]
    exact congrArg (f + ·) (fibreMul_const _ _).symm
  have h4 : g + (s.path κ z).compLpL 2 volume (greenSum R₁ (adjoint R₂) g) =
      greenOperator (greenSum R₁ (adjoint R₂)) (.const ℝ (s.path κ z)) g :=
    congrArg (g + ·) (fibreMul_const _ _).symm
  rw [h3, h4, ContinuousLinearMap.smul_compLpL, smul_apply, inner_smul_right, abs_mul,
    abs_of_nonneg (mul_nonneg z.2.1 hκ.1)]
  exact mul_le_of_le hε hK ((mul_le_of_le_one_left hκ.1 z.2.2).trans hκ.2) (abs_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (abs_inner_coupling_le h hε f g) h2 h1

end Coupled

/-- **Ends with other couplings** have bounded inverses, too. -/
theorem exists_isBoundedEnd_of_areNearCouplings {K : ℝ} (hK : 1 ≤ K) : ∃ ε > 0, ∀ {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {H' : Type v} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] [CompleteSpace H'] {R₁ : PathOperator H₁} {R₂ : PathOperator H₂}
    {R' : PathOperator H'} {κ : ℝ}
    {J C : WithLp 2 (WithLp 2 (H₁ × H₂) × H') →L[ℝ] WithLp 2 (WithLp 2 (H₁ × H₂) × H')}
    {s : CoupledEnd H₁ H₂} {β' : H' →L[ℝ] H'} {n n' : H₁ →L[ℝ] H₂},
    IsComplexFor (greenSum (greenSum R₁ (adjoint R₂)) R') J C → ‖J‖ ≤ K → κ ∈ Icc 0 K →
    (greenOperator R' (.const ℝ β')).IsInvertible → IsBoundedEnd K R₁ R₂ R' J C κ s β' →
    κ * (‖n‖ + ‖n'‖) ≤ K → s.AreNearCouplings ε R₁ n n' →
    ∀ θ ∈ Icc (0 : ℝ) 1, IsBoundedEnd (7 * K ^ 3) R₁ R₂ R' J C κ
      { s with n := s.n + θ • (n - s.n), n' := s.n' + θ • (n' - s.n') } β' := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_norm_le_add_smul.{u} (K := K) (by linarith)
  obtain ⟨ε₂, hε₂, h2⟩ := exists_norm_le_linearTerm.{max u v} hK
  obtain ⟨ε, hε, e1, e2⟩ : ∃ ε > 0, 16 * K ^ 4 * ε ≤ ε₁ ∧ 16 * K ^ 4 * ε ≤ ε₂ := by
    refine ⟨min ε₁ ε₂ / (16 * K ^ 4), by positivity, ?_, ?_⟩ <;>
      rw [mul_div_cancel₀ _ (by positivity)]
    exacts [min_le_left _ _, min_le_right _ _]
  refine ⟨ε, hε, ?_⟩
  intro H₁ H₂ _ _ _ _ _ _ H' _ _ _ R₁ R₂ R' κ J C s β' n n' hJ hJK hκ hi' hs hn h θ hθ
  have h3 (z) : IsSmallTerm _ _ _ _ :=
    ⟨_, isSmallTermWith_coupling_sub (R₂ := R₂) h hε.le hK hκ hs.norm_coupling_le hn z⟩
  have h4 := isInvertible_path hs.isInvertible_fst hs.isInvertible_snd hs.norm_le
  have hK3 : K ≤ K ^ 3 := le_self_pow₀ hK (by norm_num)
  refine ⟨hs.isInvertible_fst, hs.isInvertible_snd, ?_, fun z f => ?_, ?_, fun z f => ?_⟩
  · have h5 (a b : H₁ →L[ℝ] H₂) : ‖a + θ • (b - a)‖ ≤ 2 * ‖a‖ + ‖b‖ := by
      have h6 := (norm_smul_le θ (b - a)).trans (mul_le_of_le_one_left (norm_nonneg _)
        ((Real.norm_of_nonneg hθ.1).trans_le hθ.2))
      linarith [norm_add_le a (θ • (b - a)), norm_sub_le b a]
    have h6 := mul_le_mul_of_nonneg_left (add_le_add (h5 s.n n) (h5 s.n' n')) hκ.1
    linarith [hs.norm_coupling_le]
  · rw [path_add_smul]
    exact (h1 (h4 z) (hs.norm_le z) ((h3 z).mono e1) θ hθ f).trans (by gcongr; linarith)
  · rw [path_add_smul, termSum_add_smul_fst]
    refine (hs.isNearlyLinear.add hJK (L := 2 * K) ?_).mono (by nlinarith)
    refine (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      ((Real.norm_of_nonneg hθ.1).trans_le hθ.2)).trans ?_)
    exact norm_termSum_le (norm_smul_coupling_sub_le hκ.1 hs.norm_coupling_le hn 1)
      (by rw [norm_zero]; linarith)
  · rw [path_add_smul, termSum_add_smul_fst]
    exact (h2 hJ (isInvertible_greenOperator_termSum (h4 1) hi') hJK hs.isNearlyLinear
      hs.norm_le_linearTerm (((h3 1).fst (by positivity)).mono e2) θ hθ z f).trans
        (by gcongr; linarith)

end FurtherProofs.InstantonKnot
