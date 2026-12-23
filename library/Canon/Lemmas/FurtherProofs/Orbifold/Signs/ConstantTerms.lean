/-
Operators of order zero over a cylinder which do not depend on the time.
-/
import Canon.Lemmas.MeasureTheory.LpHilbertEquiv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Module
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Terms which do not depend on the time

The operators on the values of square integrable functions of the time act on these functions.  This
action is multiplicative and injective.  So the laws of complex structures of operators over a
cylinder are laws of their values.

## Main definitions and results

* `FurtherProofs.Orbifold.constTerm`: the action.
* `FurtherProofs.Orbifold.injective_constTerm`: it is injective.
* `FurtherProofs.Orbifold.comp_eq_comp_iff`: the terms of complex linear operators.
-/

open scoped BoundedContinuousFunction RealInnerProductSpace
open Set MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

section Constant

variable {L C : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [NormedAddCommGroup C]
  [InnerProductSpace ℝ C] (e : L ≃ₗᵢ[ℝ] Lp C 2 (volume : Measure ℝ))

/-- The operators on square integrable functions of the time which do not depend on the time. -/
def constTerm : (C →L[ℝ] C) →ₐ[ℝ] L →L[ℝ] L :=
  AlgHom.ofLinearMap
    { toFun b := (e.symm.toContinuousLinearEquiv : Lp C 2 (volume : Measure ℝ) →L[ℝ] L) ∘L
        b.compLpL 2 volume ∘L (e.toContinuousLinearEquiv : L →L[ℝ] Lp C 2 (volume : Measure ℝ))
      map_add' b b' := by
        ext f
        simp [ContinuousLinearMap.add_compLpL]
      map_smul' r b := by
        ext f
        simp [ContinuousLinearMap.smul_compLpL] }
    (by
      ext f
      refine e.injective (Lp.ext ?_)
      simpa using (1 : C →L[ℝ] C).coeFn_compLpL (e f))
    (fun b b' ↦ by
      ext f
      refine e.injective (Lp.ext ?_)
      filter_upwards [(b * b').coeFn_compLpL (e f), b.coeFn_compLpL (b'.compLpL 2 volume (e f)),
        b'.coeFn_compLpL (e f)] with t h1 h2 h3
      simp [h1, h2, h3])

theorem apply_constTerm (b : C →L[ℝ] C) (f : L) :
    e (constTerm e b f) = b.compLpL 2 volume (e f) :=
  e.apply_symm_apply _

/-- The inner products of the operators are those of their values. -/
theorem inner_of_inner_constTerm [CompleteSpace C] {b b' : C →L[ℝ] C}
    (h : ∀ f g, ⟪constTerm e b f, g⟫ = ⟪f, constTerm e b' g⟫) (x y : C) : ⟪b x, y⟫ = ⟪x, b' y⟫ := by
  have hs : (volume : Measure ℝ) (Icc 0 1) ≠ ⊤ := measure_Icc_lt_top.ne
  let i (x : C) : Lp C 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hs x
  have h1 (b : C →L[ℝ] C) (x : C) : b.compLpL 2 volume (i x) = i (b x) := by
    refine Lp.ext ?_
    filter_upwards [b.coeFn_compLpL (i x), indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc)
      (hμs := hs) (c := x), indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc)
      (hμs := hs) (c := b x)] with t h1 h2 h3
    rw [h1, h2, h3]
    exact Set.indicator_comp_of_zero (s := Icc 0 1) (f := fun _ : ℝ ↦ x) (map_zero b) |>.symm ▸ rfl
  have h2 (x y : C) : ⟪i x, i y⟫ = ⟪x, y⟫ := by
    rw [L2.inner_indicatorConstLp_indicatorConstLp]
    simp
  have h3 := h (e.symm (i x)) (e.symm (i y))
  rw [← e.inner_map_map, ← e.inner_map_map (e.symm (i x)), apply_constTerm, apply_constTerm,
    e.apply_symm_apply, e.apply_symm_apply, h1, h1, h2, h2] at h3
  exact h3

theorem injective_constTerm [CompleteSpace C] : Function.Injective (constTerm e) := by
  refine (injective_iff_map_eq_zero _).2 fun b hb ↦ ContinuousLinearMap.ext fun x ↦ ?_
  refine ext_inner_right ℝ fun y ↦ (inner_of_inner_constTerm e (b' := 0) ?_ x y).trans ?_ <;>
    simp [hb]

theorem mul_self_of_constTerm [CompleteSpace C] {p : C →L[ℝ] C}
    (h : ∀ f, constTerm e p (constTerm e p f) = -f) : p * p = -1 :=
  injective_constTerm e <| ContinuousLinearMap.ext fun f ↦ by
    rw [map_mul, map_neg, map_one]
    exact h f

theorem inner_of_constTerm [CompleteSpace C] {p : C →L[ℝ] C}
    (h : ∀ f g, ⟪constTerm e p f, g⟫ = -⟪f, constTerm e p g⟫) (x y : C) : ⟪p x, y⟫ = -⟪x, p y⟫ := by
  rw [← inner_neg_right]
  refine inner_of_inner_constTerm e (b' := -p) (fun f g ↦ ?_) x y
  rw [map_neg, neg_apply, inner_neg_right, h]

/-- Composition with an isometry of the values. -/
private def isometryLp {X V W : Type*} [MeasurableSpace X] (μ : Measure X) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V ≃ₗᵢ[ℝ] W) :
    Lp V 2 μ ≃ₗᵢ[ℝ] Lp W 2 μ where
  toLinearEquiv := (L.toContinuousLinearEquiv.compLpL μ 2).toLinearEquiv
  norm_map' f := by
    rw [Lp.norm_def, Lp.norm_def]
    refine congrArg _ (eLpNorm_congr_norm_ae ?_)
    filter_upwards [L.toContinuousLinearEquiv.coeFn_compLpL μ 2 f] with x hx
    exact (congrArg norm hx).trans (L.norm_map _)

/-- Square integrable sections over a cylinder are functions of the time, also after an isometry of
the values. -/
theorem exists_eq_constTerm {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L : V ≃ₗᵢ[ℝ] W) (s : Lp W 2 μ ≃ₗᵢ[ℝ] Lp C 2 (volume : Measure ℝ))
    {t : (ℝ →ᵇ C →L[ℝ] C) → Lp W 2 μ →L[ℝ] Lp W 2 μ}
    (ht : ∀ b f, s (t b f) =ᵐ[volume] fun r ↦ b r (s f r)) :
    ∃ e : Lp V 2 μ ≃ₗᵢ[ℝ] Lp C 2 (volume : Measure ℝ), ∀ b : C →L[ℝ] C,
      ((L.symm.toContinuousLinearEquiv : W →L[ℝ] V).compLpL 2 μ ∘L t (.const ℝ b) ∘L
        (L.toContinuousLinearEquiv : V →L[ℝ] W).compLpL 2 μ) = constTerm e b := by
  refine ⟨(isometryLp μ L).trans s, fun b ↦ ContinuousLinearMap.ext fun f ↦
    ((isometryLp μ L).trans s).injective ?_⟩
  rw [apply_constTerm]
  refine Lp.ext ?_
  have h1 : ((isometryLp μ L).trans s) (((L.symm.toContinuousLinearEquiv : W →L[ℝ] V).compLpL 2 μ ∘L
      t (.const ℝ b) ∘L (L.toContinuousLinearEquiv : V →L[ℝ] W).compLpL 2 μ) f) =
        s (t (.const ℝ b) (isometryLp μ L f)) :=
    congrArg s ((isometryLp μ L).apply_symm_apply _)
  rw [h1]
  exact (ht _ _).trans (b.coeFn_compLpL _).symm

end Constant

section Structure

variable {A L R : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup L]
  [NormedSpace ℝ L] [Ring R] [Algebra ℝ R] {c : R →ₐ[ℝ] L →L[ℝ] L} {j D : A →L[ℝ] L}
  {J : A →L[ℝ] A} {p q : R}

/-- An operator of order zero is determined by its values on a dense subspace. -/
theorem eq_of_apply_jet (hc : Function.Injective c) (hj : DenseRange j) {a b : R}
    (h : ∀ K, c a (j K) = c b (j K)) : a = b :=
  hc (ContinuousLinearMap.ext fun f ↦
    congrFun (hj.equalizer (c a).continuous (c b).continuous (funext h)) f)

theorem comp_self_of_mul_self (hj : Function.Injective j) (h1 : ∀ K, j (J K) = c p (j K))
    (hp : p * p = -1) : J ∘L J = -.id ℝ A := by
  refine ContinuousLinearMap.ext fun K ↦ hj ?_
  have h2 : c p (c p (j K)) = -j K := by
    rw [← mul_apply_eq_comp, ← map_mul, hp]
    simp
  simpa [h1] using h2

/-- The commutator with a complex structure anticommutes with it. -/
theorem mul_eq_neg_mul (hc : Function.Injective c) (hj : DenseRange j)
    (h1 : ∀ K, j (J K) = c p (j K)) (hJ : J ∘L J = -.id ℝ A) (hp : p * p = -1)
    (h2 : ∀ K, D (J K) = c p (D K) + c q (j K)) : p * q = -(q * p) := by
  refine eq_of_apply_jet hc hj fun K ↦ ?_
  have h3 := h2 (J K)
  have h4 : c p (c p (D K)) = -D K := by
    rw [← mul_apply_eq_comp, ← map_mul, hp]
    simp
  rw [← ContinuousLinearMap.comp_apply J, hJ, h1, h2, map_add, h4] at h3
  rw [neg_apply, ContinuousLinearMap.id_apply, map_neg, add_assoc, left_eq_add] at h3
  simpa [eq_neg_iff_add_eq_zero] using h3

/-- An operator is complex linear if the commutator with its term is the given one. -/
theorem comp_eq_comp_iff (hc : Function.Injective c) (hj : DenseRange j)
    (h1 : ∀ K, j (J K) = c p (j K)) (h2 : ∀ K, D (J K) = c p (D K) + c q (j K)) {β : R}
    {D' : A →L[ℝ] L} (h3 : ∀ K, D' K = D K + c β (j K)) {P : L →L[ℝ] L} (h4 : P = c p) :
    D' ∘L J = P ∘L D' ↔ p * β - β * p = q := by
  subst h4
  have h5 (K : A) : (D' ∘L J) K = (c p ∘L D') K ↔ c (p * β - β * p) (j K) = c q (j K) := by
    simp only [ContinuousLinearMap.comp_apply, h3, h1, h2, map_add, map_sub, map_mul, sub_apply,
      mul_apply_eq_comp]
    rw [add_assoc, add_right_inj, sub_eq_iff_eq_add, eq_comm]
  exact ⟨fun h ↦ eq_of_apply_jet hc hj fun K ↦ (h5 K).1 (by rw [h]), fun h ↦
    ContinuousLinearMap.ext fun K ↦ (h5 K).2 (by rw [h])⟩

/-- The complex linear part of a term of order zero. -/
theorem mul_complexPart (hp : p * p = -1)
    (hpq : p * q = -(q * p)) (β : R) :
    p * ((1 / 2 : ℝ) • (β - p * (β * p) - p * q)) -
      (1 / 2 : ℝ) • (β - p * (β * p) - p * q) * p = q := by
  have h1 (a : R) : p * (p * a) = -a := by rw [← mul_assoc, hp, neg_one_mul]
  have h2 (a : R) : a * p * p = -a := by rw [mul_assoc, hp, mul_neg_one]
  have h3 : p * q * p = q := by rw [hpq, neg_mul, h2, neg_neg]
  have h4 : p * (β * p) * p = -(p * β) := by rw [← mul_assoc, h2]
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, mul_sub, h1, h1, sub_mul, sub_mul, h3, h4]
  module

/-- The complex linear part of a symmetric term is symmetric. -/
theorem inner_complexPart {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    {p q β : C →L[ℝ] C} (hp : ∀ x y, ⟪p x, y⟫ = -⟪x, p y⟫) (hq : ∀ x y, ⟪q x, y⟫ = ⟪x, q y⟫)
    (hpq : p * q = -(q * p)) (hβ : ∀ x y, ⟪β x, y⟫ = ⟪x, β y⟫) (x y : C) :
    ⟪((1 / 2 : ℝ) • (β - p * (β * p) - p * q)) x, y⟫ =
      ⟪x, ((1 / 2 : ℝ) • (β - p * (β * p) - p * q)) y⟫ := by
  have h1 : p (q y) = -q (p y) := DFunLike.congr_fun hpq y
  rw [smul_apply, smul_apply, real_inner_smul_left, real_inner_smul_right]
  congr 1
  simp [inner_sub_left, inner_add_right, inner_sub_right, hp, hq, hβ, h1]

end Structure

end FurtherProofs.Orbifold
