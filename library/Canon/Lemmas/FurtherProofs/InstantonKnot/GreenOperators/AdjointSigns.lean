/-
Signs of adjoint operators over a line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Adjoint
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SkewTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Sum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SplitCarried
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SumSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedMoving.Glueing

/-!
# Signs of adjoint operators over a line

Let operators over a line have coherent signs.  Then their adjoints have such signs.  If an operator
has `p` further unknowns and `q` further equations, its adjoint has `q` unknowns and `p` equations,
and the two signs have the product `(-1) ^ (p + d * (p + q))`, where `d` is the degree of the first
limit.  An operator beside its adjoint is skew-adjoint, and so the signs of such pairs are known.

## Main definitions

* `FurtherProofs.InstantonKnot.exchangeValues H`: exchanges the values of a pair, with a sign.
* `FurtherProofs.InstantonKnot.AreAdjoint R b S₁ S₂`: the operator `S₂` is the adjoint of `S₁`,
  with further unknowns and equations.

## Main results

* `FurtherProofs.InstantonKnot.AreAdjoint.isInvertible`: the adjoint of an invertible operator.
* `FurtherProofs.InstantonKnot.IsSignedLine.exists_adjoint`: **signs of adjoint operators over a
  line.**
-/

open scoped Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter MeasureTheory WithLp
open FloerAnalysis (fibreMul)
open ContinuousLinearMap (adjoint)
open private exists_eq_termSum from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Sum
open private sign_reorder sign_finAddFlip flip_apply from
  Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Together

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Pair

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H']

/-- The inner product of two pairs of paths. -/
theorem inner_eq_add_inner_lpProd (f g : SquarePaths (WithLp 2 (H × H'))) :
    ⟪f, g⟫ = ⟪(lpProd H H' volume f).1, (lpProd H H' volume g).1⟫ +
      ⟪(lpProd H H' volume f).2, (lpProd H H' volume g).2⟫ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [(fstL 2 ℝ H H').coeFn_compLpL (p := 2) f,
    (fstL 2 ℝ H H').coeFn_compLpL (p := 2) g, (sndL 2 ℝ H H').coeFn_compLpL (p := 2) f,
    (sndL 2 ℝ H H').coeFn_compLpL (p := 2) g] with t h1 h2 h3 h4
  refine (prod_inner_apply _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · exact (congrArg₂ (inner ℝ) h1 h2).symm
  · exact (congrArg₂ (inner ℝ) h3 h4).symm

end Pair

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable (H) in
/-- The values of a pair are exchanged, the new second one with the other sign. -/
def exchangeValues : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) :=
  (prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.snd ℝ H H).prod (-.fst ℝ H H) ∘L
      (prodContinuousLinearEquiv 2 ℝ H H).toContinuousLinearMap

theorem lpProd_exchangeValues (f : SquarePaths (WithLp 2 (H × H))) :
    lpProd H H volume ((exchangeValues H).compLpL 2 volume f) =
      ((lpProd H H volume f).2, -(lpProd H H volume f).1) := by
  refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
  · filter_upwards [(fstL 2 ℝ H H).coeFn_compLpL (p := 2) ((exchangeValues H).compLpL 2 volume f),
      (exchangeValues H).coeFn_compLpL (p := 2) f, (sndL 2 ℝ H H).coeFn_compLpL (p := 2) f]
      with t h1 h2 h3
    exact h1.trans ((congrArg (fstL 2 ℝ H H) h2).trans h3.symm)
  · filter_upwards [(sndL 2 ℝ H H).coeFn_compLpL (p := 2) ((exchangeValues H).compLpL 2 volume f),
      (exchangeValues H).coeFn_compLpL (p := 2) f, (fstL 2 ℝ H H).coeFn_compLpL (p := 2) f,
      Lp.coeFn_neg ((fstL 2 ℝ H H).compLpL 2 volume f)] with t h1 h2 h3 h4
    exact h1.trans ((congrArg (sndL 2 ℝ H H) h2).trans ((congrArg Neg.neg h3).symm.trans h4.symm))

variable [CompleteSpace H] {R : SquarePaths H →L[ℝ] SquarePaths H}

variable (R) in
/-- **An operator beside its adjoint** is skew-adjoint. -/
theorem isSkewBy_greenSum_adjoint : IsSkewBy (greenSum R (adjoint R)) (exchangeValues H) where
  norm_map x := by
    have h1 := prod_norm_sq_eq_of_L2 (exchangeValues H x)
    change _ = ‖x.snd‖ ^ 2 + ‖-x.fst‖ ^ 2 at h1
    rw [norm_neg, add_comm, ← prod_norm_sq_eq_of_L2] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  inner_eq_zero f := by
    rw [inner_eq_add_inner_lpProd, lpProd_exchangeValues, lpProd_greenSum]
    change ⟪_, adjoint R (lpProd H H volume f).2⟫ + ⟪_, -R (lpProd H H volume f).1⟫ = 0
    rw [ContinuousLinearMap.adjoint_inner_right, inner_neg_right, real_inner_comm, add_neg_cancel]

/-- A term beside its adjoint is skew-adjoint. -/
theorem inner_termSum_adjoint (β : H →L[ℝ] H) (x : WithLp 2 (H × H)) :
    ⟪termSum β (adjoint β) x, exchangeValues H x⟫ = 0 := by
  refine (prod_inner_apply _ _).trans ?_
  change ⟪β x.fst, x.snd⟫ + ⟪adjoint β x.snd, -x.fst⟫ = 0
  rw [ContinuousLinearMap.adjoint_inner_left, map_neg, inner_neg_right, real_inner_comm,
    add_neg_cancel]

/-- **The adjoint of an invertible operator** with further unknowns and equations is invertible. -/
theorem isInvertible_of_adjoint {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {R B : X →L[ℝ] X} {p q : ℕ} {e : Fin p → X} {c : Fin q → X}
    {S₁ : X × (Fin p → ℝ) →L[ℝ] X × (Fin q → ℝ)} {S₂ : X × (Fin q → ℝ) →L[ℝ] X × (Fin p → ℝ)}
    (h₁ : ∀ x, S₁ x = (x.1 + B (R x.1) + ∑ i, x.2 i • e i, fun j => ⟪c j, R x.1⟫))
    (h₂ : ∀ x, S₂ x = (x.1 + adjoint B (adjoint R x.1) + ∑ j, x.2 j • c j,
      fun i => -⟪e i, adjoint R x.1⟫)) (h : S₁.IsInvertible) : S₂.IsInvertible := by
  have h3 (x : X × (Fin p → ℝ)) (y : X × (Fin q → ℝ)) :
      ⟪(S₁ x).1, adjoint R y.1⟫ + ∑ j, y.2 j * (S₁ x).2 j =
        ⟪R x.1, (S₂ y).1⟫ - ∑ i, x.2 i * (S₂ y).2 i := by
    rw [h₁, h₂, inner_add_left, inner_add_left, inner_add_right, inner_add_right, sum_inner,
      inner_sum, ContinuousLinearMap.adjoint_inner_right R,
      ContinuousLinearMap.adjoint_inner_right B]
    simp only [real_inner_smul_left, real_inner_smul_right, real_inner_comm (R x.1), mul_neg,
      Finset.sum_neg_distrib]
    ring
  have h4 : S₂.ker = ⊥ := LinearMap.ker_eq_bot'.2 fun y hy => by
    obtain ⟨x, hx⟩ := h.surjective (adjoint R y.1, y.2)
    have h5 : S₂ y = 0 := hy
    have h6 := h3 x y
    rw [hx, h5, real_inner_self_eq_norm_sq] at h6
    simp only [Prod.fst_zero, Prod.snd_zero, inner_zero_right, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, sub_zero, ← sq] at h6
    obtain ⟨h7, h8⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun i _ => sq_nonneg (y.2 i))).1 h6
    have h9 : y.2 = 0 := funext fun i => sq_eq_zero_iff.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (y.2 i)).1 h8 i (Finset.mem_univ i))
    have h10 := (h₂ y).symm.trans h5
    rw [norm_eq_zero.1 (sq_eq_zero_iff.1 h7), h9] at h10
    exact Prod.ext (by simpa using congrArg Prod.fst h10) h9
  have h5 : S₂.range = ⊤ := LinearMap.range_eq_top.2 fun ⟨u, v⟩ => by
    obtain ⟨T, hT⟩ := h
    let ℓ : X × (Fin q → ℝ) →L[ℝ] ℝ := ((innerSL ℝ u ∘L R).coprod
      (-∑ i, v i • ContinuousLinearMap.proj i)) ∘L T.symm.toContinuousLinearMap
    obtain ⟨w, hw⟩ : ∃ w, ∀ x, ℓ (x, 0) = ⟪w, x⟫ :=
      ⟨(InnerProductSpace.toDual ℝ X).symm (ℓ ∘L .inl ℝ _ _), fun x =>
        (InnerProductSpace.toDual_symm_apply (y := ℓ ∘L .inl ℝ _ _)).symm⟩
    obtain ⟨y, hy⟩ : ∃ y : Fin q → ℝ, ∀ z, ℓ (0, z) = ∑ j, y j * z j :=
      ⟨_, fun z => (LinearMap.pi_apply_eq_sum_univ (ℓ ∘L .inr ℝ X _).toLinearMap z).trans
        (Finset.sum_congr rfl fun i _ => mul_comm _ _)⟩
    have h6 (x : X × (Fin p → ℝ)) : ⟪u, R x.1⟫ - ∑ i, v i * x.2 i =
        ⟪w, x.1 + B (R x.1) + ∑ i, x.2 i • e i⟫ + ∑ j, y j * ⟪c j, R x.1⟫ := by
      have h7 : T x = _ := (DFunLike.congr_fun hT x).trans (h₁ x)
      rw [← hw, ← hy, ← map_add, Prod.mk_add_mk, add_zero, zero_add, ← h7]
      have h8 : ℓ (T x) = _ := congrArg ((innerSL ℝ u ∘L R).coprod
        (-∑ i, v i • ContinuousLinearMap.proj i)) (T.symm_apply_apply x)
      rw [h8]
      simp [sub_eq_add_neg]
    have h7 : adjoint R (u - adjoint B w - ∑ j, y j • c j) = w := by
      refine ext_inner_right ℝ fun f => ?_
      have h8 := h6 (f, 0)
      simp only [Pi.zero_apply, mul_zero, zero_smul, Finset.sum_const_zero, add_zero,
        sub_zero] at h8
      rw [ContinuousLinearMap.adjoint_inner_left, inner_sub_left, inner_sub_left,
        ContinuousLinearMap.adjoint_inner_left, sum_inner, h8, inner_add_right]
      simp only [real_inner_smul_left]
      ring
    refine ⟨(u - adjoint B w - ∑ j, y j • c j, y), (h₂ _).trans (Prod.ext ?_ (funext fun i => ?_))⟩
    · dsimp only
      rw [h7, sub_right_comm, sub_add_cancel, sub_add_cancel]
    · have h8 := h6 (0, Pi.single i 1)
      dsimp only
      rw [h7, real_inner_comm]
      simpa [Pi.single_apply, neg_eq_iff_eq_neg] using h8.symm
  exact ⟨.ofBijective S₂ h4 h5, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

section Together

variable {p q : ℕ} {b : ℝ →ᵇ H →L[ℝ] H} {b' : ℝ →ᵇ WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)}
  {S₁ : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}
  {S₂ : SquarePaths H × (Fin q → ℝ) →L[ℝ] SquarePaths H × (Fin p → ℝ)}

variable (R b S₁ S₂) in
/-- The operator `S₁` is `1 + b R` with further unknowns and equations, and `S₂` is its adjoint: the
unknowns of the one are the equations of the other one, up to a sign. -/
def AreAdjoint : Prop :=
  ∃ (e : Fin p → SquarePaths H) (c : Fin q → SquarePaths H),
    (∀ x, S₁ x = (greenOperator R b x.1 + ∑ i, x.2 i • e i, fun j => ⟪c j, R x.1⟫)) ∧
      ∀ x, S₂ x = (greenOperator (adjoint R) (adjointTerm b) x.1 + ∑ j, x.2 j • c j,
        fun i => -⟪e i, adjoint R x.1⟫)

/-- The vectors of the further unknowns of an operator beside its adjoint. -/
private def pairVectors (e : Fin p → SquarePaths H) (c : Fin q → SquarePaths H) :
    Fin (p + q) → SquarePaths (WithLp 2 (H × H)) :=
  Fin.append (fun i => (lpProd H H volume).symm (e i, 0)) fun j => (lpProd H H volume).symm (0, c j)

/-- The unknowns of an operator beside its adjoint. -/
private theorem carried_together_fst (hb : ∀ t, b' t = termSum (b t) (adjoint (b t)))
    {e : Fin p → SquarePaths H} {c : Fin q → SquarePaths H}
    (h₁ : ∀ x, (S₁ x).1 = greenOperator R b x.1 + ∑ i, x.2 i • e i)
    (h₂ : ∀ x, (S₂ x).1 = greenOperator (adjoint R) (adjointTerm b) x.1 + ∑ j, x.2 j • c j)
    (x : SquarePaths (WithLp 2 (H × H)) × (Fin (p + q) → ℝ)) :
    (carried (lpProd H H volume).symm (lpProd H H volume).symm (together S₁ S₂) x).1 =
      greenOperator (greenSum R (adjoint R)) b' x.1 + ∑ i, x.2 i • pairVectors e c i := by
  obtain ⟨f, y⟩ := x
  obtain ⟨⟨a, y⟩, rfl⟩ := (append p q).surjective y
  refine (lpProd H H volume).injective ?_
  refine ((lpProd H H volume).apply_symm_apply _).trans ((congrArg Prod.fst
    (together_apply (S₁ := S₁) (S₂ := S₂) (lpProd H H volume f) a y)).trans ?_)
  rw [map_add, map_sum, lpProd_greenOperator (b' := adjointTerm b) hb, h₁, h₂, Fin.sum_univ_add]
  simp only [append_apply, pairVectors, Fin.append_left, Fin.append_right, map_smul,
    ContinuousLinearEquiv.apply_symm_apply]
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum]

/-- The equations of an operator beside its adjoint, those of the adjoint in front. -/
private theorem flip_carried_together_snd
    {e : Fin p → SquarePaths H} {c : Fin q → SquarePaths H}
    (h₁ : ∀ x, (S₁ x).2 = fun j => ⟪c j, R x.1⟫)
    (h₂ : ∀ x, (S₂ x).2 = fun i => -⟪e i, adjoint R x.1⟫)
    (x : SquarePaths (WithLp 2 (H × H)) × (Fin (p + q) → ℝ)) (i : Fin (p + q)) :
    (carried (lpProd H H volume).symm (lpProd H H volume).symm (together S₁ S₂) x).2
      (finAddFlip i) = -⟪pairVectors e c i,
        (exchangeValues H).compLpL 2 volume (greenSum R (adjoint R) x.1)⟫ := by
  obtain ⟨f, y⟩ := x
  obtain ⟨⟨a, y⟩, rfl⟩ := (append p q).surjective y
  have h3 := congrArg Prod.snd
    (together_apply (S₁ := S₁) (S₂ := S₂) (lpProd H H volume f) a y)
  have h4 (g : SquarePaths H × SquarePaths H) : ⟪(lpProd H H volume).symm g,
      (exchangeValues H).compLpL 2 volume (greenSum R (adjoint R) f)⟫ =
        ⟪g.1, adjoint R (lpProd H H volume f).2⟫ - ⟪g.2, R (lpProd H H volume f).1⟫ := by
    rw [inner_eq_add_inner_lpProd, lpProd_exchangeValues, lpProd_greenSum,
      ContinuousLinearEquiv.apply_symm_apply, inner_neg_right, ← sub_eq_add_neg]
    rfl
  refine (congrFun h3 _).trans ?_
  dsimp only
  rw [append_apply, h₁, h₂]
  refine i.addCases (fun i => ?_) fun j => ?_
  · rw [finAddFlip_apply_castAdd, Fin.append_right, pairVectors, Fin.append_left, h4,
      inner_zero_left, sub_zero]
  · rw [finAddFlip_apply_natAdd, Fin.append_left, pairVectors, Fin.append_right, h4,
      inner_zero_left, zero_sub, neg_neg]

private theorem greenOperator_adjointTerm (R : SquarePaths H →L[ℝ] SquarePaths H)
    (b : ℝ →ᵇ H →L[ℝ] H) (f : SquarePaths H) : greenOperator (adjoint R) (adjointTerm b) f =
      f + adjoint (fibreMul volume 2 b) (adjoint R f) := by
  rw [adjoint_fibreMul]
  rfl

theorem AreAdjoint.corner_fst (h : AreAdjoint R b S₁ S₂) : corner S₁ = greenOperator R b := by
  obtain ⟨e, c, h1, -⟩ := h
  exact ContinuousLinearMap.ext fun f => (congrArg Prod.fst (h1 (f, 0))).trans (by simp)

theorem AreAdjoint.corner_snd (h : AreAdjoint R b S₁ S₂) :
    corner S₂ = greenOperator (adjoint R) (adjointTerm b) := by
  obtain ⟨e, c, -, h1⟩ := h
  exact ContinuousLinearMap.ext fun f => (congrArg Prod.fst (h1 (f, 0))).trans (by simp)

/-- The adjoint of an invertible operator is invertible. -/
theorem AreAdjoint.isInvertible (h : AreAdjoint R b S₁ S₂) (h₁ : S₁.IsInvertible) :
    S₂.IsInvertible := by
  obtain ⟨e, c, h2, h3⟩ := h
  exact isInvertible_of_adjoint (B := fibreMul volume 2 b) h2 (fun x => by
    rw [h3, greenOperator_adjointTerm]) h₁

/-- **An operator beside its adjoint** is skew-adjoint, with the equations of the adjoint in
front. -/
private theorem AreAdjoint.exists_skew (hb : ∀ t, b' t = termSum (b t) (adjoint (b t)))
    (h : AreAdjoint R b S₁ S₂) (h₁ : S₁.IsInvertible) :
    ∃ (ψ : Fin (p + q) → SquarePaths (WithLp 2 (H × H)))
      (S : SquarePaths (WithLp 2 (H × H)) × (Fin (p + q) → ℝ) →L[ℝ]
        SquarePaths (WithLp 2 (H × H)) × (Fin (p + q) → ℝ)),
      (∀ x, (S x).1 = greenOperator (greenSum R (adjoint R)) b' x.1 + ∑ i, x.2 i • ψ i) ∧
      (∀ x i, (S x).2 i =
        -⟪ψ i, (exchangeValues H).compLpL 2 volume (greenSum R (adjoint R) x.1)⟫) ∧
      S.IsInvertible ∧ corner S = greenOperator (greenSum R (adjoint R)) b' ∧
      ∀ {𝒟 σ}, Orients 𝒟 σ → corner S ∈ 𝒟 →
        σ (carried (lpProd H H volume).symm (lpProd H H volume).symm (together S₁ S₂)) =
          σ S * (-1) ^ (p * q) := by
  have h2 := h.isInvertible h₁
  obtain ⟨e, c, hc, hc'⟩ := h
  have h3 := isInvertible_carried (a := (lpProd H H volume).symm) (b := (lpProd H H volume).symm)
    (isInvertible_together h₁ h2)
  have h4 := carried_together_fst hb (fun x => congrArg Prod.fst (hc x))
    fun x => congrArg Prod.fst (hc' x)
  have h5 := flip_carried_together_snd (fun x => congrArg Prod.snd (hc x))
    fun x => congrArg Prod.snd (hc' x)
  obtain ⟨B, hB⟩ : ∃ B : (Fin (q + p) → ℝ) ≃L[ℝ] (Fin (p + q) → ℝ),
      ∀ v i, B v i = v (finAddFlip i) := ⟨_, flip_apply q p⟩
  generalize carried (lpProd H H volume).symm (lpProd H H volume).symm (together S₁ S₂) = S at *
  have h6 := sign_reorder h3 rfl (add_comm q p) (Equiv.refl _) finAddFlip
    (A := .refl ℝ (Fin (p + q) → ℝ)) (fun _ _ => rfl) hB
  have h7 : corner S = greenOperator (greenSum R (adjoint R)) b' :=
    ContinuousLinearMap.ext fun f => (h4 (f, 0)).trans (by simp)
  have h8 := ((isInvertible_id (SquarePaths (WithLp 2 (H × H)))).prodMap ⟨B, rfl⟩).comp h3
  refine ⟨_, (ContinuousLinearMap.id ℝ _).prodMap B.toContinuousLinearMap ∘L S, h4, fun x i =>
    (hB _ _).trans (h5 x i), h8, h7, fun {𝒟 σ} hσ h𝒟 => ?_⟩
  have h9 := hσ.eq_mul_sign (S := S) h𝒟 h𝒟 h3 h8
  have h10 : sign S ((ContinuousLinearMap.id ℝ _).prodMap B.toContinuousLinearMap ∘L S) =
      (-1) ^ (p * q) := h6.trans (by
    rw [sign_finAddFlip]
    simp)
  rw [h10] at h9
  linear_combination -(-1) ^ (p * q) * h9 - σ S * neg_one_pow_mul_self (p * q)

/-- **The adjoint of an invertible operator** without further equations. -/
theorem isInvertible_greenOperator_adjoint (h : (greenOperator R b).IsInvertible) :
    (greenOperator (adjoint R) (adjointTerm b)).IsInvertible := by
  have h1 : AreAdjoint R b (withoutBorder (greenOperator R b))
      (withoutBorder (greenOperator (adjoint R) (adjointTerm b))) :=
    ⟨Fin.elim0, Fin.elim0, fun x => Prod.ext (add_zero _).symm (Subsingleton.elim _ _), fun x =>
      Prod.ext (add_zero _).symm (Subsingleton.elim _ _)⟩
  have h2 := h1.isInvertible (isInvertible_withoutBorder h)
  exact .comp ⟨ContinuousLinearEquiv.prodUnique ℝ (SquarePaths H) (Fin 0 → ℝ), rfl⟩
    (h2.comp ⟨(ContinuousLinearEquiv.prodUnique ℝ (SquarePaths H) (Fin 0 → ℝ)).symm, rfl⟩)

/-- **An operator beside its adjoint** is invertible if the operator is. -/
private theorem isInvertible_greenSum {β : H →L[ℝ] H}
    (h : (greenOperator R (.const ℝ β)).IsInvertible) : (greenOperator (greenSum R (adjoint R))
      (.const ℝ (termSum β (adjoint β)))).IsInvertible := by
  have h1 := isInvertible_greenOperator_adjoint h
  have h2 : greenOperator (greenSum R (adjoint R)) (.const ℝ (termSum β (adjoint β))) =
      (lpProd H H volume).symm.toContinuousLinearMap ∘L ((greenOperator R (.const ℝ β)).prodMap
        (greenOperator (adjoint R) (adjointTerm (.const ℝ β)))) ∘L
          (lpProd H H volume).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun f => (lpProd H H volume).eq_symm_apply.2
      (lpProd_greenOperator (fun _ => rfl) f)
  rw [h2]
  exact .comp ⟨_, rfl⟩ ((h.prodMap h1).comp ⟨_, rfl⟩)

end Together

private theorem tendsto_termSum_adjoint {b : ℝ →ᵇ H →L[ℝ] H} {σ : ℝ}
    {b' : ℝ →ᵇ WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)}
    (hb : ∀ t, b' t = termSum (b t) (adjoint (b t))) {l : Filter ℝ} {β : H →L[ℝ] H}
    (h : Tendsto (fun t => b (σ * t)) l (𝓝 β)) :
    Tendsto (fun t => b' (σ * t)) l (𝓝 (termSum β (adjoint β))) := by
  simp only [hb]
  have h1 : Continuous fun β : H →L[ℝ] H => termSum β (adjoint β) :=
    continuous_termSum continuous_id (adjoint (𝕜 := ℝ) (E := H) (F := H)).continuous
  exact (h1.tendsto β).comp h

/-- **An operator beside its adjoint** is skew-adjoint.  If the operator has no further unknowns,
then the further unknowns and equations of the pair are adjoint to each other. -/
theorem AreAdjoint.exists_skew_pair {n : ℕ} {b : ℝ →ᵇ H →L[ℝ] H} {σ : ℝ} {β₀ β₁ : H →L[ℝ] H}
    {S₁ : SquarePaths H × (Fin 0 → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)}
    {S₂ : SquarePaths H × (Fin n → ℝ) →L[ℝ] SquarePaths H × (Fin 0 → ℝ)}
    (h : AreAdjoint R b S₁ S₂) (hb₀ : Tendsto (fun t => b (σ * t)) atBot (𝓝 β₀))
    (hb₁ : Tendsto (fun t => b (σ * t)) atTop (𝓝 β₁)) :
    ∃ (b' : ℝ →ᵇ WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H))
      (ψ : Fin (0 + n) → SquarePaths (WithLp 2 (H × H))),
      Tendsto (fun t => b' (σ * t)) atBot (𝓝 (termSum β₀ (adjoint β₀))) ∧
      Tendsto (fun t => b' (σ * t)) atTop (𝓝 (termSum β₁ (adjoint β₁))) ∧
      (∀ t x, ⟪b' t x, exchangeValues H x⟫ = 0) ∧
      (∀ x, (carried (lpProd H H volume).symm (lpProd H H volume).symm (together S₁ S₂) x).1 =
        greenOperator (greenSum R (adjoint R)) b' x.1 + ∑ i, x.2 i • ψ i) ∧
      ∀ x i, (carried (lpProd H H volume).symm (lpProd H H volume).symm (together S₁ S₂) x).2
        (i.cast (zero_add n)) =
          -⟪ψ i, (exchangeValues H).compLpL 2 volume (greenSum R (adjoint R) x.1)⟫ := by
  obtain ⟨e, c, hc, hc'⟩ := h
  obtain ⟨b', hb'⟩ := exists_eq_termSum b (adjointTerm b)
  refine ⟨b', pairVectors e c, tendsto_termSum_adjoint hb' hb₀, tendsto_termSum_adjoint hb' hb₁,
    fun t x => hb' t ▸ inner_termSum_adjoint (b t) x,
    carried_together_fst hb' (fun x => congrArg Prod.fst (hc x)) fun x => congrArg Prod.fst (hc' x),
    fun x i => ?_⟩
  have h1 : (finAddFlip i : Fin (n + 0)) = i.cast (zero_add n) := by
    refine i.addCases (fun i => i.elim0) fun j => ?_
    rw [finAddFlip_apply_natAdd]
    exact Fin.ext (zero_add _).symm
  rw [← flip_carried_together_snd (fun x => congrArg Prod.snd (hc x))
    (fun x => congrArg Prod.snd (hc' x)) x i, h1]

/-- Operators beside operators like their adjoints. -/
private def pairOperators (σ : ℝ) (R : SquarePaths H →L[ℝ] SquarePaths H) (β₀ β₁ : H →L[ℝ] H) :
    Set (SquarePaths H × SquarePaths H →L[ℝ] SquarePaths H × SquarePaths H) :=
  carriedClass (lpProd H H volume) (lpProd H H volume) (greenOperators σ (greenSum R (adjoint R))
    (termSum β₀ (adjoint β₀)) (termSum β₁ (adjoint β₁)))

variable {σ : ℝ} {𝓛 : Type*} {β : 𝓛 → H →L[ℝ] H}

/-- **Coherent signs of operators beside their adjoints.** -/
private theorem exists_isSignedLine_pairs (hR : IsGreen R) (hσ : σ * σ = 1)
    (hi : ∀ s, (greenOperator R (.const ℝ (β s))).IsInvertible) :
    (∀ s t, HasParity (pairOperators σ R (β s) (β t)) 0) ∧
      ∃ τ, IsSignedLine atTop
        (fun i j : Ioi (0 : ℝ) => (timePieces hσ i j).beside (timePieces hσ i j))
        (fun s t => pairOperators σ R (β s) (β t)) τ ∧
          ∀ {s t b p q S₁ S₂}, Tendsto (fun t => b (σ * t)) atBot (𝓝 (β s)) →
            Tendsto (fun t => b (σ * t)) atTop (𝓝 (β t)) → AreAdjoint (p := p) (q := q) R b S₁ S₂ →
              S₁.IsInvertible → τ s t (together S₁ S₂) = (-1) ^ (p * q) := by
  have hG := hR.sum hR.adjoint
  have hi' (s) := isInvertible_greenSum (hi s)
  obtain ⟨hp, τ, hτ, h2⟩ := (isSkewBy_greenSum_adjoint R).exists_isSignedLine hG hσ
    (fun s => inner_termSum_adjoint (β s)) hi'
  refine ⟨fun s t p q S hS hSi => hp s t (corner_carried_symm_mem hS) (isInvertible_carried hSi),
    fun s t => (τ s t).carried (lpProd H H volume) (lpProd H H volume),
    hτ.carried (fun r s t => .of_forall fun a => (hG.isGlueing hσ a (hi' r) (hi' s)
      (hi' t)).carried ((isExhausting_timePieces hσ a).beside (isExhausting_timePieces hσ a))
        (.of_forall fun i => isCarried_timePieces hσ a i)) (fun _ _ => subset_rfl)
      (.of_forall fun a η hη => .of_forall fun i => ?_),
    fun {s t b p q S₁ S₂} hb₀ hb₁ hS hSi => ?_⟩
  · have h3 := isCarried_timePieces (H := H) (H' := H) hσ a i
    refine ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩
    · exact (norm_eq_zero.2 (sub_eq_zero.2 (h3.cut u))).trans_le (by positivity)
    · exact (norm_eq_zero.2 (sub_eq_zero.2 (h3.cutF u))).trans_le (by positivity)
    · exact (norm_eq_zero.2 (sub_eq_zero.2 (h3.glue u))).trans_le (by positivity)
    · exact (norm_eq_zero.2 (sub_eq_zero.2 (h3.glueF u))).trans_le (by positivity)
  · obtain ⟨b', hb'⟩ := exists_eq_termSum b (adjointTerm b)
    obtain ⟨ψ, S, h3, h4, h5, h6, h7⟩ := hS.exists_skew hb' hSi
    have hb₀' := tendsto_termSum_adjoint hb' hb₀
    have hb₁' := tendsto_termSum_adjoint hb' hb₁
    have h9 := h2 hb₀' hb₁' (fun t x => hb' t ▸ inner_termSum_adjoint (b t) x) rfl h3 h4 h5
    refine (h7 (hτ.orients s t) ⟨b', hb₀', hb₁', h6⟩).trans ?_
    rw [h9, one_mul]

/-- The parities of adjoint operators are equal. -/
theorem hasParity_adjoint (hR : IsGreen R) (hσ : σ * σ = 1)
    (hi : ∀ s, (greenOperator R (.const ℝ (β s))).IsInvertible) {s t : 𝓛} {e : ZMod 2}
    (h : HasParity (greenOperators σ R (β s) (β t)) e) :
    HasParity (greenOperators σ (adjoint R) (adjoint (β s)) (adjoint (β t))) e := by
  intro p q S hS hSi
  obtain ⟨p', q', S', hS', hSi'⟩ := (hR.isOperatorClass hσ (hi s) (hi t)).exists_isInvertible
  have h4 := (exists_isSignedLine_pairs hR hσ hi).1 s t (S := together S' S)
    (by rw [corner_together]; exact prodMap_mem_carriedClass_greenSum hS' hS)
    (isInvertible_together hSi' hSi)
  have h5 := h hS' hSi'
  have h6 : (2 : ZMod 2) = 0 := rfl
  push_cast at h4 h5 ⊢
  linear_combination h4 - h5 - e * h6

/-- **Signs of adjoint operators over a line.**  Coherent signs of operators determine such signs of
their adjoints. -/
theorem IsSignedLine.exists_adjoint {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
    {d : 𝓛 → ZMod 2} {hσ : σ * σ = 1}
    (h₁ : IsSignedLine atTop (fun a : Ioi (0 : ℝ) => timePieces hσ a)
      (fun s t => greenOperators σ R (β s) (β t)) σ₁) (hR : IsGreen R)
    (hi : ∀ s, (greenOperator R (.const ℝ (β s))).IsInvertible)
    (hd : ∀ s t, HasParity (greenOperators σ R (β s) (β t)) (d s + d t)) :
    ∃ σ₂, IsSignedLine atTop (fun a : Ioi (0 : ℝ) => timePieces hσ a)
      (fun s t => greenOperators σ (adjoint R) (adjoint (β s)) (adjoint (β t))) σ₂ ∧
        ∀ {s t b p q S₁ S₂}, Tendsto (fun t => b (σ * t)) atBot (𝓝 (β s)) →
          Tendsto (fun t => b (σ * t)) atTop (𝓝 (β t)) → AreAdjoint (p := p) (q := q) R b S₁ S₂ →
            S₁.IsInvertible → σ₁ s t S₁ * σ₂ s t S₂ = (-1) ^ (p + (d s).val * (p + q)) := by
  obtain ⟨hp, τ, hτ, h2⟩ := exists_isSignedLine_pairs hR hσ hi
  have hi' (s) := isInvertible_greenOperator_adjoint (hi s)
  simp only [adjointTerm_const] at hi'
  have hd' (s t : 𝓛) := hasParity_adjoint hR hσ hi (hd s t)
  have h3 {s t T₁ T₂} (hT₁ : T₁ ∈ greenOperators σ R (β s) (β t))
      (hT₂ : T₂ ∈ greenOperators σ (adjoint R) (adjoint (β s)) (adjoint (β t))) :
      T₁.prodMap T₂ ∈ pairOperators σ R (β s) (β t) := prodMap_mem_carriedClass_greenSum hT₁ hT₂
  have hg (r s t) (a : Ioi (0 : ℝ)) := hR.adjoint.isGlueing hσ a (hi' r) (hi' s) (hi' t)
  obtain ⟨σ₂, hσ₂, h4⟩ := hτ.exists_second (Y₁ := fun a : Ioi (0 : ℝ) => timePieces hσ a)
    (Y₂ := fun a : Ioi (0 : ℝ) => timePieces hσ a)
    (𝒟₂ := fun s t => greenOperators σ (adjoint R) (adjoint (β s)) (adjoint (β t))) h₁
    (fun r s t => .of_forall (hg r s t)) h3 hd hd'
  refine ⟨σ₂, hσ₂, fun {s t b p q S₁ S₂} hb₀ hb₁ hS hSi => ?_⟩
  have h5 := h2 hb₀ hb₁ hS hSi
  have hS₁ : corner S₁ ∈ greenOperators σ R (β s) (β t) := ⟨b, hb₀, hb₁, hS.corner_fst⟩
  have hA := (adjoint (𝕜 := ℝ) (E := H) (F := H)).continuous
  have hS₂ : corner S₂ ∈ greenOperators σ (adjoint R) (adjoint (β s)) (adjoint (β t)) :=
    ⟨adjointTerm b, (hA.tendsto _).comp hb₀, (hA.tendsto _).comp hb₁, hS.corner_snd⟩
  have h6 : d s * ((p + q : ℕ) : ZMod 2) = (((d s).val * (p + q) : ℕ) : ZMod 2) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  have h7 : (-1 : ℤ) ^ (p * p) = (-1) ^ p := by
    rcases p.even_or_odd with h7 | h7
    · rw [(h7.mul_right p).neg_one_pow, h7.neg_one_pow]
    · rw [(h7.mul h7).neg_one_pow, h7.neg_one_pow]
  rw [h4 s t S₁ S₂ hS₁ hS₂ hSi (hS.isInvertible hSi), ← hd s t hS₁ hSi, h6, neg_one_pow_val,
    mul_add, pow_add, h7] at h5
  have h8 := neg_one_pow_mul_self (p * q)
  have h9 := neg_one_pow_mul_self p
  have h10 := neg_one_pow_mul_self ((d s).val * (p + q))
  rw [pow_add]
  generalize (-1 : ℤ) ^ (p * q) = x at *
  generalize (-1 : ℤ) ^ p = y at *
  generalize (-1 : ℤ) ^ ((d s).val * (p + q)) = z at *
  linear_combination x * y * z * h5 - σ₁ s t S₁ * σ₂ s t S₂ * (y * y * z * z * h8 + z * z * h9 +
    h10) + y * z * h8

end FurtherProofs.InstantonKnot
