/-
Bounds for operators over a line which are known on a part of the slice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledRatios
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LineEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Patches
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedSums

/-!
# Operators which are known on a part of the slice

A static operator is bounded below, also while it becomes complex linear.  Another operator agrees
with it on a part of the slice, and elsewhere it has a large mass.  Then this is bounded below as
well.

## Main definition

* `FurtherProofs.InstantonKnot.AgreeOff R R₀ A M γ γ₀ c ε`: operators which agree where `M` is
  zero.

## Main results

* `FurtherProofs.InstantonKnot.AgreeOff.norm_apply_le`: **bounds** for operators which agree with
  known ones.
* `FurtherProofs.InstantonKnot.AgreeOff.norm_apply_le_linearTerm`: bounds while they become
  complex linear.
* `FurtherProofs.InstantonKnot.AgreeOff.coupled`: coupled operators which agree.
-/

open MeasureTheory WithLp
open AffineMap (lineMap_apply_module')
open ContinuousLinearMap (adjoint)
open scoped RealInnerProductSpace
open private greenOperator_const_apply from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Patches

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H H₀ H' H₀' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] [NormedAddCommGroup H₀'] [InnerProductSpace ℝ H₀']

/-- The static operators `1 + γ R` and `1 + γ₀ R₀` agree where `M` is zero: there the map `A` of the
values carries one to the other.  The operator `1 + γ R` has a large mass elsewhere. -/
structure AgreeOff (R : PathOperator H) (R₀ : PathOperator H₀) (A : H →L[ℝ] H₀) (M γ : H →L[ℝ] H)
    (γ₀ : H₀ →L[ℝ] H₀) (c ε : ℝ) : Prop where
  exists_hasCommutator : ∃ A', HasCommutator R R₀ A A' ∧
    ∀ x, ‖(A' + γ₀ ∘L A - A ∘L γ) x‖ ≤ c * ‖M x‖
  norm_le (x : H) : ‖x‖ ≤ c * (‖A x‖ + ‖M x‖)
  norm_part_le (f : SquarePaths H) : ‖M.compLpL 2 volume (R f)‖ ≤
    ε * (‖M.compLpL 2 volume (greenOperator R (.const ℝ γ) f)‖ + ‖R f‖)

variable {R : PathOperator H} {R₀ : PathOperator H₀} {A : H →L[ℝ] H₀} {M γ : H →L[ℝ] H}
  {γ₀ : H₀ →L[ℝ] H₀} {R' : PathOperator H'} {R₀' : PathOperator H₀'} {A' : H' →L[ℝ] H₀'}
  {M' γ' : H' →L[ℝ] H'} {γ₀' : H₀' →L[ℝ] H₀'} {c ε : ℝ}

section Sum

private theorem sq_add_sq_le {x y a a' m m' α μ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ c * (a + m)) (h' : y ≤ c * (a' + m')) (hα : 0 ≤ α) (hμ : 0 ≤ μ)
    (hα' : α ^ 2 = a ^ 2 + a' ^ 2) (hμ' : μ ^ 2 = m ^ 2 + m' ^ 2) :
    x ^ 2 + y ^ 2 ≤ (c * (α + μ)) ^ 2 := by
  have h1 : a * m + a' * m' ≤ α * μ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hα', hμ']
    nlinarith [sq_nonneg (a * m' - a' * m)]
  have h2 := mul_self_le_mul_self hx h
  have h3 := mul_self_le_mul_self hy h'
  have h4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
  nlinarith

private theorem norm_sq_blockTerm (x : WithLp 2 (H × H')) :
    ‖blockTerm A 0 0 A' x‖ ^ 2 = ‖A x.fst‖ ^ 2 + ‖A' x.snd‖ ^ 2 := by
  refine (prod_norm_sq_eq_of_L2 _).trans ?_
  change ‖A x.fst + 0‖ ^ 2 + ‖0 + A' x.snd‖ ^ 2 = _
  rw [add_zero, zero_add]

private theorem norm_sq_path (f : SquarePaths (WithLp 2 (H × H'))) :
    ‖f‖ ^ 2 = ‖(lpProd H H' volume f).1‖ ^ 2 + ‖(lpProd H H' volume f).2‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]
  exact inner_eq_add_inner_lpProd f f

private theorem zero_compLpL_apply (f : SquarePaths H) :
    (0 : H →L[ℝ] H₀).compLpL 2 volume f = 0 := by
  simpa using add_compLpL_apply (0 : H →L[ℝ] H₀) 0 f

private theorem hasCommutator_zero : HasCommutator R R₀ 0 0 := fun f => by
  rw [zero_compLpL_apply, zero_compLpL_apply, map_zero, sub_zero]

/-- **Direct sums** agree off both parts. -/
theorem AgreeOff.sum (h : AgreeOff R R₀ A M γ γ₀ c ε) (h' : AgreeOff R' R₀' A' M' γ' γ₀' c ε)
    (hc : 0 ≤ c) (hε : 0 ≤ ε) : AgreeOff (greenSum R R') (greenSum R₀ R₀') (blockTerm A 0 0 A')
      (termSum M M') (termSum γ γ') (termSum γ₀ γ₀') c ε where
  exists_hasCommutator := by
    obtain ⟨B, hB, h1⟩ := h.exists_hasCommutator
    obtain ⟨B', hB', h1'⟩ := h'.exists_hasCommutator
    refine ⟨_, hB.blockTerm hasCommutator_zero hasCommutator_zero hB', fun x => ?_⟩
    have h2 : blockTerm B 0 0 B' + termSum γ₀ γ₀' ∘L blockTerm A 0 0 A' - blockTerm A 0 0 A' ∘L
        termSum γ γ' = blockTerm (B + γ₀ ∘L A - A ∘L γ) 0 0 (B' + γ₀' ∘L A' - A' ∘L γ') := by
      refine ContinuousLinearMap.ext fun p => ofLp_injective 2 (Prod.ext ?_ ?_)
      · change B p.fst + 0 + γ₀ (A p.fst + 0) - (A (γ p.fst) + 0) =
          B p.fst + γ₀ (A p.fst) - A (γ p.fst) + 0
        simp only [add_zero]
      · change 0 + B' p.snd + γ₀' (0 + A' p.snd) - (0 + A' (γ' p.snd)) =
          0 + (B' p.snd + γ₀' (A' p.snd) - A' (γ' p.snd))
        simp only [zero_add]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    have h3 : ‖termSum M M' x‖ ^ 2 = ‖M x.fst‖ ^ 2 + ‖M' x.snd‖ ^ 2 := prod_norm_sq_eq_of_L2 _
    rw [h2, norm_sq_blockTerm, mul_pow, h3, mul_add, ← mul_pow, ← mul_pow]
    gcongr
    exacts [h1 _, h1' _]
  norm_le x := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [prod_norm_sq_eq_of_L2]
    exact sq_add_sq_le (norm_nonneg _) (norm_nonneg _) (h.norm_le _) (h'.norm_le _) (norm_nonneg _)
      (norm_nonneg _) (norm_sq_blockTerm x) (prod_norm_sq_eq_of_L2 _)
  norm_part_le f := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [norm_sq_path, lpProd_compLpL_termSum, lpProd_greenSum]
    refine sq_add_sq_le (norm_nonneg _) (norm_nonneg _) (h.norm_part_le _) (h'.norm_part_le _)
      (norm_nonneg _) (norm_nonneg _) ?_ ?_
    · rw [norm_sq_path, lpProd_compLpL_termSum, lpProd_greenOperator (b := .const ℝ γ)
        (b' := .const ℝ γ') fun _ => rfl]
      rfl
    · rw [norm_sq_path, lpProd_greenSum]
      rfl

/-- Operators agree with themselves. -/
theorem AgreeOff.refl (R : PathOperator H) (γ : H →L[ℝ] H) (hc : 1 ≤ c) (hε : 0 ≤ ε) :
    AgreeOff R R (.id ℝ H) 0 γ γ c ε where
  exists_hasCommutator := by
    refine ⟨0, fun f => ?_, fun x => by simp⟩
    have h1 (f : SquarePaths H) : (ContinuousLinearMap.id ℝ H).compLpL 2 volume f = f :=
      Lp.ext ((ContinuousLinearMap.id ℝ H).coeFn_compLpL f)
    rw [h1, h1, zero_compLpL_apply, map_zero, sub_self]
  norm_le x := by simpa using le_mul_of_one_le_left (norm_nonneg x) hc
  norm_part_le f := by
    rw [zero_compLpL_apply, norm_zero]
    positivity

/-- **Further terms** which agree. -/
theorem AgreeOff.add {k : H →L[ℝ] H} {k₀ : H₀ →L[ℝ] H₀} (h : AgreeOff R R₀ A M γ γ₀ c ε)
    (hk : k₀ ∘L A = A ∘L k) (hM : M ∘L k = 0) : AgreeOff R R₀ A M (γ + k) (γ₀ + k₀) c ε where
  exists_hasCommutator := by
    refine h.exists_hasCommutator.imp fun B hB => ⟨hB.1, fun x => ?_⟩
    have h1 : B + (γ₀ + k₀) ∘L A - A ∘L (γ + k) = B + γ₀ ∘L A - A ∘L γ := by
      rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hk]
      abel
    rw [h1]
    exact hB.2 x
  norm_le := h.norm_le
  norm_part_le f := by
    rw [greenOperator_const_apply, add_compLpL_apply, ← add_assoc, ← greenOperator_const_apply,
      map_add, compLpL_compLpL, hM, zero_compLpL_apply, add_zero]
    exact h.norm_part_le f

end Sum

section Bounds

variable {C₀ e : ℝ}

/-- **Bounds for operators** which agree with known ones. -/
theorem AgreeOff.norm_apply_le (h : AgreeOff R R₀ A M γ γ₀ c ε) (hc : 0 ≤ c) (hC₀ : 0 ≤ C₀)
    (hε₀ : 0 ≤ ε) (hM : ‖M‖ ≤ 1)
    (h3 : ∀ h, ‖R₀ h‖ ≤ C₀ * ‖greenOperator R₀ (.const ℝ γ₀) h‖)
    (hε : 2 * c * (c * C₀ + 1) * ε ≤ 1) (f : SquarePaths H) :
    ‖R f‖ ≤ (2 * c * C₀ * ‖A‖ + 1) * ‖greenOperator R (.const ℝ γ) f‖ := by
  obtain ⟨B, hB, h2⟩ := h.exists_hasCommutator
  refine hB.norm_le_of_part hc hC₀ h.norm_le h2 h3 ((h.norm_part_le f).trans ?_) hε
  gcongr
  exact ((M.compLpL 2 volume).le_of_opNorm_le (M.norm_compLpL_le.trans hM) _).trans_eq (one_mul _)

/-- **Bounds while the operators become complex linear.** -/
theorem AgreeOff.norm_apply_le_linearTerm {J C : H →L[ℝ] H} {J₀ C' : H₀ →L[ℝ] H₀}
    (h : AgreeOff R R₀ A M γ γ₀ c ε) (hR : DenseRange R) (hR₀ : Function.Injective R₀)
    (hJ : IsComplexFor R J C) (hJ₀ : IsComplexFor R₀ J₀ C') (hAJ : J₀ ∘L A = A ∘L J) (hc : 0 ≤ c)
    (hC₀ : 0 ≤ C₀) (hε₀ : 0 ≤ ε) (hM : ‖M‖ ≤ 1) (hMJ : ∀ x, ‖M (J x)‖ ≤ ‖M x‖) (hJ1 : ‖J₀‖ ≤ 1)
    (he : ∀ x, ‖M ((γ - conjugateTerm J C γ) x)‖ ≤ e * ‖M x‖) (he₀ : 0 ≤ e) (hεe : ε * e ≤ 1)
    {z : unitInterval}
    (h3 : ∀ h, ‖R₀ h‖ ≤ C₀ * ‖greenOperator R₀ (.const ℝ (linearTerm J₀ C' z γ₀)) h‖)
    (hε : 4 * c * (c * C₀ + 1) * ε ≤ 1) (f : SquarePaths H) :
    ‖R f‖ ≤ (2 * c * C₀ * ‖A‖ + 1) * ‖greenOperator R (.const ℝ (linearTerm J C z γ)) f‖ := by
  obtain ⟨B, hB, h2⟩ := h.exists_hasCommutator
  refine hB.norm_le_linearTerm_of_part hR hR₀ hJ hJ₀ hAJ hc hC₀ h.norm_le h2 hMJ hJ1 h3
    (ε := 2 * ε) ?_ (by linarith)
  have h4 : greenOperator R (.const ℝ γ) f = greenOperator R (.const ℝ (linearTerm J C z γ)) f +
      (z / 2 : ℝ) • (γ - conjugateTerm J C γ).compLpL 2 volume (R f) := by
    have h5 : γ = linearTerm J C z γ + (z / 2 : ℝ) • (γ - conjugateTerm J C γ) := by
      rw [linearTerm, lineMap_apply_module']
      module
    rw [greenOperator_const_apply, greenOperator_const_apply, add_assoc]
    congr 1
    conv_lhs => rw [h5]
    rw [add_compLpL_apply, ContinuousLinearMap.smul_compLpL]
    rfl
  have h5 := norm_compLpL_le_add (X := M ∘L (γ - conjugateTerm J C γ)) (Y := M)
    (Z := (0 : H →L[ℝ] H)) (fun x => by simpa using he x) he₀ (R f)
  rw [zero_compLpL_apply, norm_zero, add_zero, ← compLpL_compLpL] at h5
  have h7 := h.norm_part_le f
  rw [h4, map_add, map_smul] at h7
  have h8 := norm_add_le (M.compLpL 2 volume (greenOperator R (.const ℝ (linearTerm J C z γ)) f))
    ((z / 2 : ℝ) • M.compLpL 2 volume ((γ - conjugateTerm J C γ).compLpL 2 volume (R f)))
  rw [norm_smul, Real.norm_of_nonneg (by have := z.2.1; positivity)] at h8
  have h9 : ‖M.compLpL 2 volume (greenOperator R (.const ℝ (linearTerm J C z γ)) f)‖ ≤
      ‖greenOperator R (.const ℝ (linearTerm J C z γ)) f‖ :=
    ((M.compLpL 2 volume).le_of_opNorm_le (M.norm_compLpL_le.trans hM) _).trans_eq (one_mul _)
  have h10 : (z / 2 : ℝ) * ‖M.compLpL 2 volume ((γ - conjugateTerm J C γ).compLpL 2 volume (R f))‖ ≤
      1 / 2 * (e * ‖M.compLpL 2 volume (R f)‖) :=
    mul_le_mul (by linarith [z.2.2]) h5 (norm_nonneg _) (by norm_num)
  have h11 := mul_le_mul_of_nonneg_left (h8.trans (add_le_add h9 h10)) hε₀
  have h12 := mul_le_mul_of_nonneg_right hεe (norm_nonneg (M.compLpL 2 volume (R f)))
  linarith

/-- **Further terms** which `M` does not see have no part there that is not complex linear. -/
theorem apply_sub_conjugateTerm_add {J C k : H →L[ℝ] H} (hMJ : ∀ x, ‖M (J x)‖ ≤ ‖M x‖)
    (hk : M ∘L k = 0) (x : H) : M ((γ + k - conjugateTerm J C (γ + k)) x) =
      M ((γ - conjugateTerm J C γ) x) := by
  have h1 (x : H) : M (k x) = 0 := DFunLike.congr_fun hk x
  have h2 : M (J (k (J x))) = 0 := norm_le_zero_iff.1 ((hMJ _).trans_eq (by rw [h1, norm_zero]))
  have h3 : (γ + k - conjugateTerm J C (γ + k)) x =
      (γ - conjugateTerm J C γ) x + k x + J (k (J x)) := by
    simp only [conjugateTerm, sub_apply, add_apply, neg_apply, ContinuousLinearMap.comp_apply,
      map_add]
    abel
  rw [h3, map_add, map_add, h1, h2, add_zero, add_zero]

end Bounds

section Coupled

universe u

variable {H S S₀ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S] [NormedAddCommGroup S₀]
  [InnerProductSpace ℝ S₀] [CompleteSpace S₀] {G : PathOperator S} {G₀ : PathOperator S₀}
  {X : S →L[ℝ] S₀} {θ : S →L[ℝ] S} {s : CoupledEnd H S} {s₀ : CoupledEnd H S₀} {c ε : ℝ}

/-- **Coupled operators which agree** where `θ` is zero, with couplings which `θ` does not see. -/
theorem AgreeOff.coupled (h : AgreeOff G G₀ X θ (adjoint s.β₂) (adjoint s₀.β₂) c ε) (hc : 1 ≤ c)
    (hε : 0 ≤ ε) (R : PathOperator H) (hβ : s₀.β₁ = s.β₁) (hn : X ∘L s.n = s₀.n)
    (hn' : adjoint s₀.n' ∘L X = adjoint s.n') (hθ : θ ∘L s.n = 0) (κ : ℝ) (z : unitInterval) :
    AgreeOff (greenSum R G) (greenSum R G₀) (blockTerm (.id ℝ H) 0 0 X) (termSum 0 θ) (s.path κ z)
      (s₀.path κ z) c ε := by
  rw [CoupledEnd.path, CoupledEnd.path, hβ]
  refine ((AgreeOff.refl R s.β₁ hc hε).sum h (zero_le_one.trans hc) hε).add ?_ ?_
  · refine ContinuousLinearMap.ext fun x => ofLp_injective 2 (Prod.ext ?_ ?_)
    · change (z * κ : ℝ) • -adjoint s₀.n' (0 + X x.snd) =
        (z * κ : ℝ) • -adjoint s.n' x.snd + 0
      rw [zero_add, add_zero, ← hn']
      rfl
    · change (z * κ : ℝ) • s₀.n (x.fst + 0) = 0 + X ((z * κ : ℝ) • s.n x.fst)
      rw [zero_add, add_zero, ← hn, map_smul]
      rfl
  · refine ContinuousLinearMap.ext fun x => ofLp_injective 2 (Prod.ext rfl ?_)
    change θ ((z * κ : ℝ) • s.n x.fst) = 0
    rw [map_smul, ← ContinuousLinearMap.comp_apply, hθ]
    exact smul_zero _

end Coupled

end FurtherProofs.InstantonKnot
