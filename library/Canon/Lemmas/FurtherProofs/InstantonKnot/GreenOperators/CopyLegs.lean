/-
Signs of operators on two copies while the values beside the strips move.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CopySigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.InvertiblePaths

/-!
# Legs of two copies

Two copies of functions on a strip stand beside other values, and the operators on these values are
like the adjoints of operators `g v` and `g' v`.  These operators move along a path, the strips
rest.  Then signs which agree with complex ones do not jump.  So the numbers which compare these
signs with the signs of both copies, at the beginning and at the end of the path, are known from the
signs of operators for `g v` and `g' v` which move along.

## Main definitions

* `FurtherProofs.InstantonKnot.IsLeg A σ G g b T`: operators, limits and invertible operators
  which move along a path, with their adjoints.
* `FurtherProofs.InstantonKnot.AgreeAlong A σ G b f₀ f₁`: signs which agree along a path.
* `FurtherProofs.InstantonKnot.IsCopiesRatio`: a number which compares signs on two copies.

## Main results

* `FurtherProofs.InstantonKnot.IsLeg.mul_eq`: **the signs of a leg**.
* `FurtherProofs.InstantonKnot.AreCopiesSigns.mul_eq`: the same for signs which agree with
  complex ones.
-/

open MeasureTheory
open ContinuousLinearMap (adjoint)
open private lpProd_pairEquiv from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PairedSpaces
open private isInvertible_greenOperator_zero from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CopySigns
open private isInvertible_greenSum from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointSigns

noncomputable section

namespace FurtherProofs.InstantonKnot

section Sums

private theorem carried_carried {E F E' F' E'' F'' U W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [NormedAddCommGroup F''] [NormedSpace ℝ F''] [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F')
    (a' : E' ≃L[ℝ] E'') (b' : F' ≃L[ℝ] F'') (S : E × U →L[ℝ] F × W) :
    carried a' b' (carried a b S) = carried (a.trans a') (b.trans b') S := rfl

variable {H₁ H₂ H₃ H₄ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [NormedAddCommGroup H₃]
  [InnerProductSpace ℝ H₃] [NormedAddCommGroup H₄] [InnerProductSpace ℝ H₄] {p₁ q₁ p₂ q₂ : ℕ}

/-- Direct sums of operators are carried along. -/
private theorem carried_greenTogether (A : H₁ ≃L[ℝ] H₃) (B : H₂ ≃L[ℝ] H₄)
    (S₁ : SquarePaths H₁ × (Fin p₁ → ℝ) →L[ℝ] SquarePaths H₁ × (Fin q₁ → ℝ))
    (S₂ : SquarePaths H₂ × (Fin p₂ → ℝ) →L[ℝ] SquarePaths H₂ × (Fin q₂ → ℝ)) :
    carried (pathEquiv (pairEquiv A B)) (pathEquiv (pairEquiv A B)) (greenTogether S₁ S₂) =
      greenTogether (H₁ := H₃) (H₂ := H₄) (carried (pathEquiv A) (pathEquiv A) S₁)
        (carried (pathEquiv B) (pathEquiv B) S₂) := by
  have h1 : (lpProd H₁ H₂ volume).symm.trans (pathEquiv (pairEquiv A B)) =
      ((pathEquiv A).prodCongr (pathEquiv B)).trans (lpProd H₃ H₄ volume).symm := by
    refine ContinuousLinearEquiv.ext (funext fun f => ?_)
    change pathEquiv (pairEquiv A B) ((lpProd H₁ H₂ volume).symm f) =
      (lpProd H₃ H₄ volume).symm ((pathEquiv A).prodCongr (pathEquiv B) f)
    rw [ContinuousLinearEquiv.eq_symm_apply, lpProd_pairEquiv,
      ContinuousLinearEquiv.apply_symm_apply]
  have h2 := carried_together (pathEquiv A) (pathEquiv A) (pathEquiv B) (pathEquiv B) S₁ S₂
  have h3 := carried_carried (lpProd H₁ H₂ volume).symm (lpProd H₁ H₂ volume).symm
    (pathEquiv (pairEquiv A B)) (pathEquiv (pairEquiv A B)) (together S₁ S₂)
  have h4 := carried_carried ((pathEquiv A).prodCongr (pathEquiv B))
    ((pathEquiv A).prodCongr (pathEquiv B)) (lpProd H₃ H₄ volume).symm (lpProd H₃ H₄ volume).symm
      (together S₁ S₂)
  rw [h1, ← h4, ← h2] at h3
  exact h3

/-- Direct sums of operators depend continuously on both of them. -/
private theorem continuous_greenTogether {X : Type*} [TopologicalSpace X]
    {S₁ : X → SquarePaths H₁ × (Fin p₁ → ℝ) →L[ℝ] SquarePaths H₁ × (Fin q₁ → ℝ)}
    {S₂ : X → SquarePaths H₂ × (Fin p₂ → ℝ) →L[ℝ] SquarePaths H₂ × (Fin q₂ → ℝ)}
    (h₁ : Continuous S₁) (h₂ : Continuous S₂) :
    Continuous fun x => greenTogether (S₁ x) (S₂ x) := by
  unfold greenTogether carried together beside
  exact continuous_const.clm_comp ((continuous_const.clm_comp ((continuous_const.clm_comp
    ((h₁.prod_mapL ℝ h₂).clm_comp continuous_const)).clm_comp continuous_const)).clm_comp
      continuous_const)

private theorem termSum_zero : termSum (0 : H₁ →L[ℝ] H₁) (0 : H₂ →L[ℝ] H₂) = 0 := rfl

private theorem arrowCongr_termSum (A : H₁ ≃L[ℝ] H₃) (B : H₂ ≃L[ℝ] H₄) (a : H₁ →L[ℝ] H₁)
    (b : H₂ →L[ℝ] H₂) : (pairEquiv A B).arrowCongr (pairEquiv A B) (termSum a b) =
      termSum (A.arrowCongr A a) (B.arrowCongr B b) := rfl

private theorem arrowCongr_exchangeValues (A : H₁ ≃L[ℝ] H₂) :
    (pairEquiv A A).arrowCongr (pairEquiv A A) (exchangeValues H₁) = exchangeValues H₂ :=
  ContinuousLinearMap.ext fun _ => WithLp.ofLp_injective 2 (Prod.ext (A.apply_symm_apply _)
    ((map_neg A _).trans (congrArg Neg.neg (A.apply_symm_apply _))))

end Sums

section Leg

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {S : unitInterval → Type*}
  [∀ v, NormedAddCommGroup (S v)] [∀ v, InnerProductSpace ℝ (S v)] {σ : ℝ} {m n : ℕ}

/-- Invertible operators which move, on paths in isomorphic spaces. -/
private theorem exists_continuous_carried [CompleteSpace K] (A : ∀ v, S v ≃L[ℝ] K) (hσ : σ * σ = 1)
    {R : ∀ v, PathOperator (S v)} (hR : Continuous fun v => operatorEquiv (A v) (R v))
    (hG : ∀ v, IsGreen (R v)) {β : ∀ v, S v →L[ℝ] S v}
    (hβ : Continuous fun v => (A v).arrowCongr (A v) (β v))
    (hi : ∀ v, (greenOperator (R v) (.const ℝ (β v))).IsInvertible) :
    ∃ (m n : ℕ) (T : ∀ v, SquarePaths (S v) × (Fin m → ℝ) →L[ℝ] SquarePaths (S v) × (Fin n → ℝ)),
      Continuous (fun v => carried (pathEquiv (A v)) (pathEquiv (A v)) (T v)) ∧
        ∀ v, corner (T v) ∈ greenHull σ (R v) 0 (β v) ∧ (T v).IsInvertible := by
  obtain ⟨m, n, T, hT, h⟩ := exists_continuous_isInvertible hσ hR (fun v => (hG v).congr (A v))
    continuous_const hβ (fun v => isInvertible_greenOperator_zero _)
      fun v => isInvertible_greenOperator_congr (A v) (hi v)
  refine ⟨m, n, fun v => carried (pathEquiv (A v)).symm (pathEquiv (A v)).symm (T v),
    hT.congr fun v => ContinuousLinearMap.ext fun x => by simp [carried, Prod.map],
    fun v => ⟨?_, isInvertible_carried (h v).2⟩⟩
  have h2 := greenHull_subset_carriedClass (A v) (R := R v) (σ := σ) (β₀ := 0) (β₁ := β v)
  rw [map_zero] at h2
  rw [corner_carried, ContinuousLinearEquiv.symm_symm]
  exact h2 (subset_hull _ (h v).1)

variable [∀ v, CompleteSpace (S v)]

/-- The operators `G v` are the adjoints of Green operators `g v`.  Both of them move along a path,
together with limits `b v` and with their adjoints.  The invertible operators `T v` lead from the
limit zero to `b v`, and they move as well. -/
structure IsLeg (A : ∀ v, S v ≃L[ℝ] K) (σ : ℝ) (G g : ∀ v, PathOperator (S v))
    (b : ∀ v, S v →L[ℝ] S v)
    (T : ∀ v, SquarePaths (S v) × (Fin m → ℝ) →L[ℝ] SquarePaths (S v) × (Fin n → ℝ)) : Prop where
  adjoint_eq (v : unitInterval) : adjoint (g v) = G v
  isGreen (v : unitInterval) : IsGreen (g v)
  isInvertible_limit (v : unitInterval) : (greenOperator (g v) (.const ℝ (b v))).IsInvertible
  continuous_green : Continuous fun v => operatorEquiv (A v) (g v)
  continuous_adjoint_green : Continuous fun v => operatorEquiv (A v) (G v)
  continuous_limit : Continuous fun v => (A v).arrowCongr (A v) (b v)
  continuous_adjoint_limit : Continuous fun v => (A v).arrowCongr (A v) (adjoint (b v))
  continuous_operator : Continuous fun v => carried (pathEquiv (A v)) (pathEquiv (A v)) (T v)
  corner_mem (v : unitInterval) : corner (T v) ∈ greenHull σ (g v) 0 (b v)
  isInvertible (v : unitInterval) : (T v).IsInvertible

variable {A : ∀ v, S v ≃L[ℝ] K} {G g : ∀ v, PathOperator (S v)} {b : ∀ v, S v →L[ℝ] S v}
  {T : ∀ v, SquarePaths (S v) × (Fin m → ℝ) →L[ℝ] SquarePaths (S v) × (Fin n → ℝ)}

/-- The distinguished signs of operators beside adjoint ones do not jump. -/
private theorem IsLeg.eq_of_continuous [CompleteSpace K] (h : IsLeg A σ G g b T) (hσ : σ * σ = 1)
    {p q : ℕ} {Z : ∀ v, SquarePaths (WithLp 2 (S v × S v)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (WithLp 2 (S v × S v)) × (Fin q → ℝ)}
    (hZ : Continuous fun v => carried (pathEquiv (pairEquiv (A v) (A v)))
      (pathEquiv (pairEquiv (A v) (A v))) (Z v))
    (hZ' : ∀ v, corner (Z v) ∈ greenHull σ (greenSum (g v) (adjoint (g v)))
      (termSum 0 (adjoint 0)) (termSum (b v) (adjoint (b v)))) (hZi : ∀ v, (Z v).IsInvertible)
    {ω : ∀ v, BorderFunction (SquarePaths (WithLp 2 (S v × S v)))
      (SquarePaths (WithLp 2 (S v × S v)))}
    (hω : ∀ v, IsSkewSign σ (greenSum (g v) (adjoint (g v))) (exchangeValues (S v))
      (termSum 0 (adjoint 0)) (termSum (b v) (adjoint (b v))) (ω v)) : ω 0 (Z 0) = ω 1 (Z 1) := by
  obtain rfl : (fun v => adjoint (g v)) = G := funext h.adjoint_eq
  refine IsSkewSign.eq_of_continuous (fun v => pairEquiv (A v) (A v)) hσ hω
    (fun v => isSkewBy_greenSum_adjoint (g v)) (fun v => (h.isGreen v).sum (h.isGreen v).adjoint)
    ((continuous_greenSum h.continuous_green h.continuous_adjoint_green).congr fun v =>
      (operatorEquiv_greenSum _ _ _ _).symm)
    (continuous_const.congr fun v => (arrowCongr_exchangeValues (A v)).symm)
    (continuous_const.congr (f := fun _ => 0) fun v => ?_)
    ((continuous_termSum h.continuous_limit h.continuous_adjoint_limit).congr fun v =>
      (arrowCongr_termSum _ _ _ _).symm) (fun v => inner_termSum_adjoint _)
    (fun v => inner_termSum_adjoint _)
    (fun v => isInvertible_greenSum (isInvertible_greenOperator_zero _))
    (fun v => isInvertible_greenSum (h.isInvertible_limit v)) hZ hZ' hZi
  rw [arrowCongr_termSum, map_zero, map_zero, map_zero, termSum_zero]

/-- **One copy of a leg.** -/
private theorem IsLeg.exists_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [CompleteSpace K] (h : IsLeg A σ G g b T) (hσ : σ * σ = 1)
    {R : PathOperator H} (hR : IsGreen R) {a : H →L[ℝ] H}
    (ha : (greenOperator R (.const ℝ a)).IsInvertible) :
    ∃ (p q : ℕ) (Θ : ∀ v, SquarePaths (WithLp 2 (H × S v)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (WithLp 2 (H × S v)) × (Fin q → ℝ)),
      Continuous (fun v => carried (pathEquiv (pairEquiv (.refl ℝ H) (A v)))
        (pathEquiv (pairEquiv (.refl ℝ H) (A v))) (Θ v)) ∧
      (∀ v, corner (Θ v) ∈ greenHull σ (greenSum R (adjoint (g v))) 0 (termSum a (adjoint (b v))) ∧
        (Θ v).IsInvertible) ∧
      ∀ {σ₁ σ₂ σ₂' τ τ'}, Orients (greenHull σ R 0 a) σ₁ →
        IsAdjointSum σ R (g 0) 0 a 0 (b 0) σ₁ σ₂ τ → IsAdjointSum σ R (g 1) 0 a 0 (b 1) σ₁ σ₂' τ' →
          τ (Θ 0) * τ' (Θ 1) = σ₂ (T 0) * σ₂' (T 1) := by
  have hG : Continuous fun v => operatorEquiv (A v) (adjoint (g v)) :=
    h.continuous_adjoint_green.congr fun v => by rw [h.adjoint_eq]
  obtain ⟨p, q, P, hP, hPi⟩ :=
    (hR.isOperatorClass hσ (isInvertible_greenOperator_zero R) ha).exists_isInvertible
  obtain ⟨k, l, X, hXc, hX⟩ := exists_continuous_carried A hσ hG
    (fun v => (h.isGreen v).adjoint) h.continuous_adjoint_limit fun v => by
      have h1 := isInvertible_greenOperator_adjoint (h.isInvertible_limit v)
      rwa [adjointTerm_const] at h1
  have hX' (v) : corner (X v) ∈ greenHull σ (adjoint (g v)) (adjoint 0) (adjoint (b v)) := by
    rw [map_zero]
    exact (hX v).1
  have h1 := (continuous_greenTogether continuous_const hXc).congr fun v =>
    (carried_greenTogether (.refl ℝ H) (A v) P (X v)).symm
  have h2 (v) := corner_greenTogether_mem (subset_hull _ hP) (hX v).1
  have h3 (v) := isInvertible_carried (a := (lpProd H (S v) volume).symm)
    (b := (lpProd H (S v) volume).symm) (isInvertible_together hPi (hX v).2)
  refine ⟨p + k, q + l, _, h1, fun v => ⟨h2 v, h3 v⟩, fun {σ₁ σ₂ σ₂' τ τ'} h₁ h2 h3 => ?_⟩
  have h4 (v) : ∃ ω, IsSkewSign σ (greenSum (g v) (adjoint (g v))) (exchangeValues (S v))
      (termSum 0 (adjoint 0)) (termSum (b v) (adjoint (b v))) ω ∧
        Orients (greenHull σ (greenSum (g v) (adjoint (g v))) (termSum 0 (adjoint 0))
          (termSum (b v) (adjoint (b v)))) ω := by
    obtain ⟨ω, hω, h5⟩ := (isSkewBy_greenSum_adjoint (g v)).exists_isGreenLine
      (β := fun s : Bool => cond s (termSum (b v) (adjoint (b v))) (termSum 0 (adjoint 0)))
      ((h.isGreen v).sum (h.isGreen v).adjoint) hσ
      (Bool.forall_bool.2 ⟨inner_termSum_adjoint _, inner_termSum_adjoint _⟩)
      (Bool.forall_bool.2 ⟨isInvertible_greenSum (isInvertible_greenOperator_zero _),
        isInvertible_greenSum (h.isInvertible_limit v)⟩)
    exact ⟨ω false true, h5 false true, hω.isSignedLine.orients false true⟩
  choose ω hω h5 using h4
  have h6 (v) := corner_greenTogether_mem (h.corner_mem v) (hX' v)
  have h7 (v) := isInvertible_carried (a := (lpProd (S v) (S v) volume).symm)
    (b := (lpProd (S v) (S v) volume).symm) (isInvertible_together (h.isInvertible v) (hX v).2)
  have h8 := h.eq_of_continuous hσ ((continuous_greenTogether h.continuous_operator hXc).congr
    fun v => (carried_greenTogether _ _ (T v) (X v)).symm) h6 h7 hω
  have h9 := (h5 1).mul_self (h6 1) (h7 1)
  have h10 := h₁.mul_self (subset_hull _ hP) hPi
  have h11 := neg_one_pow_mul_self ((p + m) * (k + l))
  rw [h2 (hω 0) (subset_hull _ hP) hPi (h.corner_mem 0) (h.isInvertible 0) (hX' 0) (hX 0).2,
    h3 (hω 1) (subset_hull _ hP) hPi (h.corner_mem 1) (h.isInvertible 1) (hX' 1) (hX 1).2, h8]
  linear_combination σ₂ (T 0) * σ₂' (T 1) * (σ₁ P * σ₁ P * ω 1 (greenTogether (T 1) (X 1)) *
    ω 1 (greenTogether (T 1) (X 1)) * h11 + ω 1 (greenTogether (T 1) (X 1)) *
      ω 1 (greenTogether (T 1) (X 1)) * h10 + h9)

end Leg

section Along

/-- The signs `f₀` and `f₁` **agree along a path**: they are equal for invertible operators which
lead from the limit zero to `b v` and move along it. -/
def AgreeAlong {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {S : unitInterval → Type*}
    [∀ v, NormedAddCommGroup (S v)] [∀ v, InnerProductSpace ℝ (S v)] (A : ∀ v, S v ≃L[ℝ] K) (σ : ℝ)
    (G : ∀ v, PathOperator (S v)) (b : ∀ v, S v →L[ℝ] S v)
    (f₀ : BorderFunction (SquarePaths (S 0)) (SquarePaths (S 0)))
    (f₁ : BorderFunction (SquarePaths (S 1)) (SquarePaths (S 1))) : Prop :=
  ∀ ⦃p q : ℕ⦄ ⦃T : ∀ v, SquarePaths (S v) × (Fin p → ℝ) →L[ℝ] SquarePaths (S v) × (Fin q → ℝ)⦄,
    Continuous (fun v => carried (pathEquiv (A v)) (pathEquiv (A v)) (T v)) →
    (∀ v, corner (T v) ∈ greenHull σ (G v) 0 (b v)) → (∀ v, (T v).IsInvertible) →
      f₀ (T 0) * f₁ (T 1) = 1

/-- **Signs which agree with complex ones** agree along each path of linear paths. -/
theorem AreLinearSignsOver.agreeAlong {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {W : Type*} [TopologicalSpace W] {S : W → Type*} [∀ w, NormedAddCommGroup (S w)]
    [∀ w, InnerProductSpace ℝ (S w)] {A : ∀ w, S w ≃L[ℝ] K} {σ : ℝ} {hσ : σ * σ = 1}
    {R : ∀ w, PathOperator (S w)} {J C : ∀ w, S w →L[ℝ] S w}
    {f : ∀ w, (unitInterval → S w →L[ℝ] S w) →
      BorderFunction (SquarePaths (S w)) (SquarePaths (S w))}
    (hf : AreLinearSignsOver A hσ R J C (fun _ => 0) f) {ℓ : unitInterval → W} (hℓ : Continuous ℓ)
    {x : ∀ v, unitInterval → S (ℓ v) →L[ℝ] S (ℓ v)}
    (hx : Continuous fun y : unitInterval × unitInterval =>
      (A (ℓ y.1)).arrowCongr (A (ℓ y.1)) (x y.1 y.2))
    (hp : ∀ v, IsLinearPath (R (ℓ v)) (J (ℓ v)) (C (ℓ v)) (x v)) {b : ∀ v, S (ℓ v) →L[ℝ] S (ℓ v)}
    (hb : ∀ v, x v 0 = b v) : AgreeAlong (fun v => A (ℓ v)) σ (fun v => R (ℓ v)) b
      (f (ℓ 0) (x 0)) (f (ℓ 1) (x 1)) := by
  obtain rfl : (fun v => x v 0) = b := funext hb
  intro p q T hT hT' hTi
  rw [hf.eq_of_continuous hℓ hx hT hp hT' hTi]
  exact ((hf.areLinearSigns (ℓ 1)).orients (hp 1)).mul_self (hT' 1) (hTi 1)

variable {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [NormedAddCommGroup K']
  [InnerProductSpace ℝ K'] {S S' : unitInterval → Type*} [∀ v, NormedAddCommGroup (S v)]
  [∀ v, InnerProductSpace ℝ (S v)] [∀ v, NormedAddCommGroup (S' v)]
  [∀ v, InnerProductSpace ℝ (S' v)] {A : ∀ v, S v ≃L[ℝ] K} {A' : ∀ v, S' v ≃L[ℝ] K'} {σ : ℝ}
  {G : ∀ v, PathOperator (S v)} {G' : ∀ v, PathOperator (S' v)} {b : ∀ v, S v →L[ℝ] S v}
  {b' : ∀ v, S' v →L[ℝ] S' v}

/-- Signs of direct sums which move. -/
private theorem AgreeAlong.mul_eq_mul {f₀ f₁}
    (hf : AgreeAlong (fun v => pairEquiv (A v) (A' v)) σ (fun v => greenSum (G v) (G' v))
      (fun v => termSum (b v) (b' v)) f₀ f₁) {m n m' n' : ℕ}
    {T : ∀ v, SquarePaths (S v) × (Fin m → ℝ) →L[ℝ] SquarePaths (S v) × (Fin n → ℝ)}
    {T' : ∀ v, SquarePaths (S' v) × (Fin m' → ℝ) →L[ℝ] SquarePaths (S' v) × (Fin n' → ℝ)}
    (h : Continuous fun v => carried (pathEquiv (A v)) (pathEquiv (A v)) (T v))
    (h' : Continuous fun v => carried (pathEquiv (A' v)) (pathEquiv (A' v)) (T' v))
    (hT : ∀ v, corner (T v) ∈ greenHull σ (G v) 0 (b v) ∧ (T v).IsInvertible)
    (hT' : ∀ v, corner (T' v) ∈ greenHull σ (G' v) 0 (b' v) ∧ (T' v).IsInvertible)
    {c₀ c₁ d₀ d₁ : ℤ}
    (h₀ : f₀ (greenTogether (T 0) (T' 0)) = c₀ * ((-1) ^ (m * (m' + n')) * d₀))
    (h₁ : f₁ (greenTogether (T 1) (T' 1)) = c₁ * ((-1) ^ (m * (m' + n')) * d₁)) :
    c₀ * c₁ = d₀ * d₁ := by
  have h2 (v) := corner_greenTogether_mem (hT v).1 (hT' v).1
  have h3 (v) := isInvertible_carried (a := (lpProd (S v) (S' v) volume).symm)
    (b := (lpProd (S v) (S' v) volume).symm) (isInvertible_together (hT v).2 (hT' v).2)
  have h4 := (continuous_greenTogether h h').congr fun v =>
    (carried_greenTogether (A v) (A' v) (T v) (T' v)).symm
  have h5 := hf h4 h2 h3
  have h6 := neg_one_pow_mul_self (m * (m' + n'))
  rw [h₀, h₁] at h5
  refine Int.eq_of_mul_eq_one ?_
  linear_combination h5 - c₀ * c₁ * d₀ * d₁ * h6

end Along

section Copies

variable {H H' K K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']

/-- The number `F` compares the signs `f` of operators on two copies with the signs `σ₁` and `σ₁'`
on the strips, and with the signs `σ₂` and `σ₂'` of operators whose adjoints stand beside them. -/
def IsCopiesRatio {S S' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] [CompleteSpace S'] (σ : ℝ)
    (R : PathOperator H) (g : PathOperator S) (R' : PathOperator H') (g' : PathOperator S')
    (a : H →L[ℝ] H) (b : S →L[ℝ] S) (a' : H' →L[ℝ] H') (b' : S' →L[ℝ] S')
    (σ₁ : BorderFunction (SquarePaths H) (SquarePaths H))
    (σ₂ : BorderFunction (SquarePaths S) (SquarePaths S))
    (σ₁' : BorderFunction (SquarePaths H') (SquarePaths H'))
    (σ₂' : BorderFunction (SquarePaths S') (SquarePaths S'))
    (f : BorderFunction (SquarePaths (Copies H S H' S')) (SquarePaths (Copies H S H' S')))
    (F : ℤ) : Prop :=
  ∃ τ τ', IsAdjointSum σ R g 0 a 0 b σ₁ σ₂ τ ∧ IsAdjointSum σ R' g' 0 a' 0 b' σ₁' σ₂' τ' ∧
    ∀ ⦃p₁ q₁ p₂ q₂ : ℕ⦄
      ⦃Θ : SquarePaths (WithLp 2 (H × S)) × (Fin p₁ → ℝ) →L[ℝ]
        SquarePaths (WithLp 2 (H × S)) × (Fin q₁ → ℝ)⦄
      ⦃Θ' : SquarePaths (WithLp 2 (H' × S')) × (Fin p₂ → ℝ) →L[ℝ]
        SquarePaths (WithLp 2 (H' × S')) × (Fin q₂ → ℝ)⦄,
      corner Θ ∈ greenHull σ (greenSum R (adjoint g)) 0 (termSum a (adjoint b)) →
      corner Θ' ∈ greenHull σ (greenSum R' (adjoint g')) 0 (termSum a' (adjoint b')) →
      Θ.IsInvertible → Θ'.IsInvertible →
        f (greenTogether Θ Θ') = F * ((-1) ^ (p₁ * (p₂ + q₂)) * (τ Θ * τ' Θ'))

variable [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] [NormedAddCommGroup K']
  [InnerProductSpace ℝ K'] [CompleteSpace K'] {σ : ℝ} {R : PathOperator H} {R' : PathOperator H'}
  {a : H →L[ℝ] H} {a' : H' →L[ℝ] H'} {m n m' n' : ℕ}

/-- **The signs of a leg.**  The numbers `F₀` and `F₁` compare signs at both ends of the leg which
agree along it. -/
theorem IsLeg.mul_eq {S S' : unitInterval → Type*} [∀ v, NormedAddCommGroup (S v)]
    [∀ v, InnerProductSpace ℝ (S v)] [∀ v, CompleteSpace (S v)] [∀ v, NormedAddCommGroup (S' v)]
    [∀ v, InnerProductSpace ℝ (S' v)] [∀ v, CompleteSpace (S' v)] {A : ∀ v, S v ≃L[ℝ] K}
    {A' : ∀ v, S' v ≃L[ℝ] K'} {G g : ∀ v, PathOperator (S v)} {G' g' : ∀ v, PathOperator (S' v)}
    {b : ∀ v, S v →L[ℝ] S v} {b' : ∀ v, S' v →L[ℝ] S' v}
    {T : ∀ v, SquarePaths (S v) × (Fin m → ℝ) →L[ℝ] SquarePaths (S v) × (Fin n → ℝ)}
    {T' : ∀ v, SquarePaths (S' v) × (Fin m' → ℝ) →L[ℝ] SquarePaths (S' v) × (Fin n' → ℝ)}
    (h : IsLeg A σ G g b T) (h' : IsLeg A' σ G' g' b' T') (hσ : σ * σ = 1) (hR : IsGreen R)
    (hR' : IsGreen R') (ha : (greenOperator R (.const ℝ a)).IsInvertible)
    (ha' : (greenOperator R' (.const ℝ a')).IsInvertible) {f₀ f₁}
    (hf : AgreeAlong (fun v => copiesEquiv H H' (A v) (A' v)) σ
      (fun v => copiesGreen R (G v) R' (G' v))
      (fun v => termSum (termSum a (adjoint (b v))) (termSum a' (adjoint (b' v)))) f₀ f₁)
    {σ₁ σ₁' σ₂ σ₂' ρ₂ ρ₂'} (hσ₁ : Orients (greenHull σ R 0 a) σ₁)
    (hσ₁' : Orients (greenHull σ R' 0 a') σ₁') {F₀ F₁ : ℤ}
    (h₀ : IsCopiesRatio σ R (g 0) R' (g' 0) a (b 0) a' (b' 0) σ₁ σ₂ σ₁' σ₂' f₀ F₀)
    (h₁ : IsCopiesRatio σ R (g 1) R' (g' 1) a (b 1) a' (b' 1) σ₁ ρ₂ σ₁' ρ₂' f₁ F₁) :
    F₀ * F₁ = σ₂ (T 0) * ρ₂ (T 1) * (σ₂' (T' 0) * ρ₂' (T' 1)) := by
  obtain ⟨p, q, Θ, hΘ, h2, h3⟩ := h.exists_sum hσ hR ha
  obtain ⟨p', q', Θ', hΘ', h2', h3'⟩ := h'.exists_sum hσ hR' ha'
  obtain ⟨τ, τ', h4, h4', h5⟩ := h₀
  obtain ⟨υ, υ', h6, h6', h7⟩ := h₁
  have h8 := h5 (h2 0).1 (h2' 0).1 (h2 0).2 (h2' 0).2
  have h9 := h7 (h2 1).1 (h2' 1).1 (h2 1).2 (h2' 1).2
  simp only [h.adjoint_eq] at h2
  simp only [h'.adjoint_eq] at h2'
  rw [← h3 hσ₁ h4 h6, ← h3' hσ₁' h4' h6', mul_mul_mul_comm]
  exact hf.mul_eq_mul hΘ hΘ' h2 h2' h8 h9

/-- **The signs of a leg** which agree with complex signs. -/
theorem AreCopiesSigns.mul_eq {W : Type*} [TopologicalSpace W] {S S' : W → Type*}
    [∀ w, NormedAddCommGroup (S w)] [∀ w, InnerProductSpace ℝ (S w)] [∀ w, CompleteSpace (S w)]
    [∀ w, NormedAddCommGroup (S' w)] [∀ w, InnerProductSpace ℝ (S' w)] [∀ w, CompleteSpace (S' w)]
    {A : ∀ w, S w ≃L[ℝ] K} {A' : ∀ w, S' w ≃L[ℝ] K'} {hσ : σ * σ = 1} {G : ∀ w, PathOperator (S w)}
    {G' : ∀ w, PathOperator (S' w)}
    {J C : ∀ w, Copies H (S w) H' (S' w) →L[ℝ] Copies H (S w) H' (S' w)}
    {f : ∀ w, (unitInterval → Copies H (S w) H' (S' w) →L[ℝ] Copies H (S w) H' (S' w)) →
      BorderFunction (SquarePaths (Copies H (S w) H' (S' w)))
        (SquarePaths (Copies H (S w) H' (S' w)))}
    (hf : AreCopiesSigns A A' hσ R G R' G' J C f) {ℓ : unitInterval → W} (hℓ : Continuous ℓ)
    {g : ∀ v, PathOperator (S (ℓ v))} {g' : ∀ v, PathOperator (S' (ℓ v))}
    {b : ∀ v, S (ℓ v) →L[ℝ] S (ℓ v)} {b' : ∀ v, S' (ℓ v) →L[ℝ] S' (ℓ v)}
    {T : ∀ v, SquarePaths (S (ℓ v)) × (Fin m → ℝ) →L[ℝ] SquarePaths (S (ℓ v)) × (Fin n → ℝ)}
    {T' : ∀ v, SquarePaths (S' (ℓ v)) × (Fin m' → ℝ) →L[ℝ] SquarePaths (S' (ℓ v)) × (Fin n' → ℝ)}
    (h : IsLeg (fun v => A (ℓ v)) σ (fun v => G (ℓ v)) g b T)
    (h' : IsLeg (fun v => A' (ℓ v)) σ (fun v => G' (ℓ v)) g' b' T') (hR : IsGreen R)
    (hR' : IsGreen R') (ha : (greenOperator R (.const ℝ a)).IsInvertible)
    (ha' : (greenOperator R' (.const ℝ a')).IsInvertible)
    {x : ∀ v, unitInterval → Copies H (S (ℓ v)) H' (S' (ℓ v)) →L[ℝ]
      Copies H (S (ℓ v)) H' (S' (ℓ v))}
    (hx : Continuous fun y : unitInterval × unitInterval =>
      (copiesEquiv H H' (A (ℓ y.1)) (A' (ℓ y.1))).arrowCongr
        (copiesEquiv H H' (A (ℓ y.1)) (A' (ℓ y.1))) (x y.1 y.2))
    (hp : ∀ v, IsLinearPath (copiesGreen R (G (ℓ v)) R' (G' (ℓ v))) (J (ℓ v)) (C (ℓ v)) (x v))
    (hx₀ : ∀ v, x v 0 = termSum (termSum a (adjoint (b v))) (termSum a' (adjoint (b' v))))
    {σ₁ σ₁' σ₂ σ₂' ρ₂ ρ₂'} (hσ₁ : Orients (greenHull σ R 0 a) σ₁)
    (hσ₁' : Orients (greenHull σ R' 0 a') σ₁') {F₀ F₁ : ℤ}
    (h₀ : IsCopiesRatio σ R (g 0) R' (g' 0) a (b 0) a' (b' 0) σ₁ σ₂ σ₁' σ₂' (f (ℓ 0) (x 0)) F₀)
    (h₁ : IsCopiesRatio σ R (g 1) R' (g' 1) a (b 1) a' (b' 1) σ₁ ρ₂ σ₁' ρ₂' (f (ℓ 1) (x 1)) F₁) :
    F₀ * F₁ = σ₂ (T 0) * ρ₂ (T 1) * (σ₂' (T' 0) * ρ₂' (T' 1)) :=
  h.mul_eq h' hσ hR hR' ha ha' (hf.agreeAlong hℓ hx hp hx₀) hσ₁ hσ₁' h₀ h₁

end Copies

end FurtherProofs.InstantonKnot
