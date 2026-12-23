/-
Quadratic systems of Dirac type and the systems which their linearised solutions satisfy.
-/
import Canon.Lemmas.Analysis.DiracBootstrap.Interior
import Canon.Lemmas.Analysis.DiracSystem.Inhomogeneous
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Quadratic systems of Dirac type

A quadratic system of Dirac type is an equation `∑ i, a i (∂ᵢ u) = c₀ + c₁ u + c₂ (u, u)` with a
symbol of Dirac type on an open set.  A solution together with a solution of the linearised
equation solves a quadratic system again.

## Main definitions

* `FurtherProofs.PropertyP.Interior.IsQuadraticSystem`: the coefficients of such an equation.
* `FurtherProofs.PropertyP.Interior.IsQuadraticSolution`: its smooth solutions.
* `FurtherProofs.PropertyP.Interior.IsLinearisedSolution`: the smooth solutions of the
  linearised equation.

## Main results

* `FurtherProofs.PropertyP.Interior.IsQuadraticSystem.tangent`: the system of the pairs.
* `FurtherProofs.PropertyP.Interior.IsQuadraticSolution.tangent`: its solutions.
-/

open Module Set DiracSystem
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace FurtherProofs.PropertyP.Interior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι : Type*} [Fintype ι]

/-- The coefficients of a quadratic equation `∑ i, a i (∂ᵢ u) = c₀ + c₁ u + c₂ (u, u)` of Dirac
type on `U`. -/
structure IsQuadraticSystem (b : Basis ι ℝ E) (a : ι → E → F →L[ℝ] F) (g : ι → ι → E → ℝ)
    (U : Set E) (c₀ : E → F) (c₁ : E → F →L[ℝ] F) (c₂ : E → F →L[ℝ] F →L[ℝ] F) : Prop
    extends IsDiracSystemOn b a g U where
  contDiffOn_zero : ContDiffOn ℝ ∞ c₀ U
  contDiffOn_one : ContDiffOn ℝ ∞ c₁ U
  contDiffOn_two : ContDiffOn ℝ ∞ c₂ U

/-- The smooth solutions on `U` of a quadratic equation. -/
structure IsQuadraticSolution (b : Basis ι ℝ E) (a : ι → E → F →L[ℝ] F) (U : Set E) (c₀ : E → F)
    (c₁ : E → F →L[ℝ] F) (c₂ : E → F →L[ℝ] F →L[ℝ] F) (u : E → F) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ u U
  eq : ∀ x ∈ U, applySystem b a u x = c₀ x + c₁ x (u x) + c₂ x (u x) (u x)

/-- The smooth solutions on `U` of the equation linearised at `u`. -/
structure IsLinearisedSolution (b : Basis ι ℝ E) (a : ι → E → F →L[ℝ] F) (U : Set E)
    (c₁ : E → F →L[ℝ] F) (c₂ : E → F →L[ℝ] F →L[ℝ] F) (u l : E → F) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ l U
  eq : ∀ x ∈ U, applySystem b a l x = c₁ x (l x) + c₂ x (u x) (l x) + c₂ x (l x) (u x)

variable {b : Basis ι ℝ E} {a : ι → E → F →L[ℝ] F} {g : ι → ι → E → ℝ} {U : Set E}
  {c₀ : E → F} {c₁ : E → F →L[ℝ] F} {c₂ : E → F →L[ℝ] F →L[ℝ] F}

variable (F) in
/-- The inclusion of the first component. -/
def pairInl : F →L[ℝ] WithLp 2 (F × F) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ F F).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℝ F F

variable (F) in
/-- The inclusion of the second component. -/
def pairInr : F →L[ℝ] WithLp 2 (F × F) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ F F).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℝ F F

theorem pairInl_apply (p : F) : pairInl F p = WithLp.toLp 2 (p, 0) := rfl

theorem pairInr_apply (p : F) : pairInr F p = WithLp.toLp 2 (0, p) := rfl

/-- The quadratic term of the pairs: `((u, l), (v, m)) ↦ (B (u, v), B (u, m) + B (l, v))`. -/
def pairTwo (B : F →L[ℝ] F →L[ℝ] F) :
    WithLp 2 (F × F) →L[ℝ] WithLp 2 (F × F) →L[ℝ] WithLp 2 (F × F) :=
  ContinuousLinearMap.compL ℝ _ _ _ (pairInl F) ∘L
      B.bilinearComp (WithLp.fstL 2 ℝ F F) (WithLp.fstL 2 ℝ F F) +
    ContinuousLinearMap.compL ℝ _ _ _ (pairInr F) ∘L
      (B.bilinearComp (WithLp.fstL 2 ℝ F F) (WithLp.sndL 2 ℝ F F) +
        B.bilinearComp (WithLp.sndL 2 ℝ F F) (WithLp.fstL 2 ℝ F F))

theorem pairTwo_apply (B : F →L[ℝ] F →L[ℝ] F) (p q : WithLp 2 (F × F)) :
    pairTwo B p q = WithLp.toLp 2 (B p.fst q.fst, B p.fst q.snd + B p.snd q.fst) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
    simp [pairTwo, pairInl_apply, pairInr_apply]

/-- **The system of the pairs** of a solution and a solution of the linearised equation. -/
theorem IsQuadraticSystem.tangent [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (h : IsQuadraticSystem b a g U c₀ c₁ c₂) :
    IsQuadraticSystem b (fun i x => pairMap (a i x) 0 (a i x)) g U (fun x => pairInl F (c₀ x))
      (fun x => pairMap (c₁ x) 0 (c₁ x)) fun x => pairTwo (c₂ x) where
  isOpen := h.isOpen
  contDiffOn i := contDiffOn_pairMap (h.contDiffOn i) contDiffOn_const (h.contDiffOn i)
  contDiffOn_form := h.contDiffOn_form
  symm i j x hx p q := by
    simp only [pairMap_apply, WithLp.prod_inner_apply, _root_.zero_apply, add_zero]
    have h1 := h.symm i j x hx p.fst q.fst
    have h2 := h.symm i j x hx p.snd q.snd
    simp only [WithLp.fst, WithLp.snd] at h1 h2 ⊢
    linear_combination h1 + h2
  pos x hx p hp := by
    have hnn : ∀ r : ι → F, 0 ≤ ∑ i, ∑ j, g i j x * ⟪r i, r j⟫ := fun r => by
      rcases eq_or_ne r 0 with rfl | hr
      · simp
      · exact (h.pos x hx r hr).le
    have hsum : ∑ i, ∑ j, g i j x * ⟪p i, p j⟫ =
        (∑ i, ∑ j, g i j x * ⟪(p i).fst, (p j).fst⟫) +
          ∑ i, ∑ j, g i j x * ⟪(p i).snd, (p j).snd⟫ := by
      simp only [WithLp.prod_inner_apply, mul_add, Finset.sum_add_distrib]
      rfl
    rw [hsum]
    by_cases h1 : (fun i => (p i).fst) = 0
    · refine add_pos_of_nonneg_of_pos (hnn _) (h.pos x hx (fun i => (p i).snd) fun h2 => hp ?_)
      exact funext fun i => WithLp.ofLp_injective 2 (Prod.ext (congrFun h1 i) (congrFun h2 i))
    · exact add_pos_of_pos_of_nonneg (h.pos x hx _ h1) (hnn _)
  contDiffOn_zero := (pairInl F).contDiff.comp_contDiffOn h.contDiffOn_zero
  contDiffOn_one := contDiffOn_pairMap h.contDiffOn_one contDiffOn_const h.contDiffOn_one
  contDiffOn_two := by
    refine contDiffOn_clm_apply.2 fun p => contDiffOn_clm_apply.2 fun q => ?_
    simp only [pairTwo_apply]
    have h2 : ∀ v w : F, ContDiffOn ℝ ∞ (fun x => c₂ x v w) U := fun v w =>
      (h.contDiffOn_two.clm_apply contDiffOn_const).clm_apply contDiffOn_const
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ F F).symm.contDiff.comp_contDiffOn
      ((h2 _ _).prodMk ((h2 _ _).add (h2 _ _)))

/-- **The pairs** of a solution and a solution of the linearised equation solve the system of the
pairs. -/
theorem IsQuadraticSolution.tangent (hU : IsOpen U) {u l : E → F}
    (hu : IsQuadraticSolution b a U c₀ c₁ c₂ u) (hl : IsLinearisedSolution b a U c₁ c₂ u l) :
    IsQuadraticSolution b (fun i x => pairMap (a i x) 0 (a i x)) U (fun x => pairInl F (c₀ x))
      (fun x => pairMap (c₁ x) 0 (c₁ x)) (fun x => pairTwo (c₂ x))
      fun x => WithLp.toLp 2 (u x, l x) where
  contDiffOn := (WithLp.prodContinuousLinearEquiv 2 ℝ F F).symm.contDiff.comp_contDiffOn
    (hu.contDiffOn.prodMk hl.contDiffOn)
  eq x hx := by
    have hd : ∀ v, fderiv ℝ (fun x => WithLp.toLp 2 (u x, l x)) x v =
        WithLp.toLp 2 (fderiv ℝ u x v, fderiv ℝ l x v) := fun v => by
      have h1 := (hu.contDiffOn.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      have h2 := (hl.contDiffOn.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      exact congrArg (· v) ((WithLp.prodContinuousLinearEquiv 2 ℝ F F).symm.toContinuousLinearMap
        |>.hasFDerivAt.comp x (h1.hasFDerivAt.prodMk h2.hasFDerivAt)).fderiv
    have h1 := hu.eq x hx
    have h2 := hl.eq x hx
    simp only [applySystem] at h1 h2 ⊢
    simp only [hd, pairMap_apply, pairTwo_apply, pairInl_apply, _root_.zero_apply, add_zero]
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · simpa [Prod.fst_sum] using h1
    · simpa [Prod.snd_sum, add_assoc] using h2

/-- Linear combinations of solutions of the linearised equation. -/
theorem IsLinearisedSolution.sum_smul {κ : Type*} [Fintype κ] (hU : IsOpen U) {u : E → F}
    {l : κ → E → F} (hl : ∀ j, IsLinearisedSolution b a U c₁ c₂ u (l j)) (t : κ → ℝ) :
    IsLinearisedSolution b a U c₁ c₂ u fun x => ∑ j, t j • l j x where
  contDiffOn := ContDiffOn.sum fun j _ => contDiffOn_const.smul (hl j).contDiffOn
  eq x hx := by
    have hd := fun j => ((hl j).contDiffOn.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have h1 : applySystem b a (fun y => ∑ j, t j • l j y) x =
        ∑ j, t j • applySystem b a (l j) x := by
      have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (hd j).hasFDerivAt.fun_const_smul (t j)
      simp only [applySystem, h2.fderiv, Finset.smul_sum]
      rw [Finset.sum_comm]
      simp
    rw [h1]
    simp only [(hl _).eq x hx, smul_add, Finset.sum_add_distrib, map_sum, map_smul,
      _root_.sum_apply, _root_.smul_apply]

end FurtherProofs.PropertyP.Interior
