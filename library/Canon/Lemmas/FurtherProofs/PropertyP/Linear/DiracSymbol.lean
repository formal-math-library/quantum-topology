/-
Symbols of Dirac type between two spaces, their adjoints and their doubles.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Symbols of Dirac type

A symbol of Dirac type is a family `γ i` of linear maps from `V` onto `W` with the relations
`(γ i)† γ j + (γ j)† γ i = 2 δ i j`.  On a manifold with frame `e` it gives the elliptic operator
`∑ i, γ i (e i u)`, for instance the operator `(d^*, d^+)` on one-forms of a framed
four-manifold.  The formal adjoint has the symbol `-(γ i)†`, and the double
`(p, q) ↦ (-(γ i)† q, γ i p)` on `V × W` is skew with the Clifford relations, the form in which
`Manifold.FrameDiracType` treats such systems.

## Main definitions

* `FurtherProofs.PropertyP.IsDiracSymbol`: symbols of Dirac type.
* `FurtherProofs.PropertyP.doubleSymbol`: the double.

## Main results

* `FurtherProofs.PropertyP.IsDiracSymbol.adjoint`: the adjoint of a symbol is one.
* `FurtherProofs.PropertyP.doubleSymbol_skew`, `FurtherProofs.PropertyP.doubleSymbol_anticomm`:
  the double is skew with the Clifford relations.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {ι : Type*} [DecidableEq ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A symbol of Dirac type: maps `γ i` from `V` onto `W` with
`(γ i)† γ j + (γ j)† γ i = 2 δ i j`. -/
structure IsDiracSymbol (γ : ι → V →L[ℝ] W) : Prop where
  inner_add_inner : ∀ i j p q,
    ⟪γ i p, γ j q⟫ + ⟪γ j p, γ i q⟫ = if i = j then 2 * ⟪p, q⟫ else 0
  surjective : ∀ i, Function.Surjective (γ i)

variable {γ : ι → V →L[ℝ] W}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Each map of the symbol preserves the inner product. -/
theorem IsDiracSymbol.inner_map_map (h : IsDiracSymbol γ) (i : ι) (p q : V) :
    ⟪γ i p, γ i q⟫ = ⟪p, q⟫ := by
  have h1 := h.inner_add_inner i i p q
  rw [if_pos rfl] at h1
  linarith

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Each map of the symbol preserves the norm. -/
theorem IsDiracSymbol.norm_map (h : IsDiracSymbol γ) (i : ι) (p : V) : ‖γ i p‖ = ‖p‖ := by
  rw [@norm_eq_sqrt_real_inner _ _ _ (γ i p), @norm_eq_sqrt_real_inner _ _ _ p, h.inner_map_map]

/-- The adjoint is the inverse. -/
theorem IsDiracSymbol.adjoint_apply_apply (h : IsDiracSymbol γ) (i : ι) (p : V) :
    ContinuousLinearMap.adjoint (γ i) (γ i p) = p :=
  ext_inner_right ℝ fun q => by
    rw [ContinuousLinearMap.adjoint_inner_left, h.inner_map_map]

/-- The adjoint is the inverse. -/
theorem IsDiracSymbol.apply_adjoint_apply (h : IsDiracSymbol γ) (i : ι) (q : W) :
    γ i (ContinuousLinearMap.adjoint (γ i) q) = q := by
  obtain ⟨p, rfl⟩ := h.surjective i q
  rw [h.adjoint_apply_apply]

/-- The relations of the symbol, with adjoints. -/
theorem IsDiracSymbol.adjoint_apply_add (h : IsDiracSymbol γ) (i j : ι) (p : V) :
    ContinuousLinearMap.adjoint (γ i) (γ j p) + ContinuousLinearMap.adjoint (γ j) (γ i p) =
      (if i = j then (2 : ℝ) else 0) • p :=
  ext_inner_right ℝ fun q => by
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left, add_comm, h.inner_add_inner, real_inner_smul_left]
    split_ifs <;> simp

/-- The relations of the adjoint symbol. -/
theorem IsDiracSymbol.apply_adjoint_add (h : IsDiracSymbol γ) (i j : ι) (q : W) :
    γ i (ContinuousLinearMap.adjoint (γ j) q) + γ j (ContinuousLinearMap.adjoint (γ i) q) =
      (if i = j then (2 : ℝ) else 0) • q := by
  obtain ⟨p, rfl⟩ := h.surjective i q
  have h1 := h.adjoint_apply_add j i p
  rw [h.adjoint_apply_apply, eq_sub_of_add_eq h1, map_sub, h.apply_adjoint_apply, map_smul,
    sub_add_cancel]
  simp only [eq_comm]

/-- **The negative adjoint of a symbol of Dirac type is one.** -/
theorem IsDiracSymbol.adjoint (h : IsDiracSymbol γ) :
    IsDiracSymbol fun i => -ContinuousLinearMap.adjoint (γ i) where
  inner_add_inner i j p q := by
    simp only [_root_.neg_apply, inner_neg_neg]
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
      ← inner_add_right, h.apply_adjoint_add, real_inner_smul_right]
    split_ifs <;> simp
  surjective i p := ⟨-γ i p, by simp [h.adjoint_apply_apply]⟩

/-- The double `(p, q) ↦ (-(γ i)† q, γ i p)` of a symbol. -/
def doubleSymbol (γ : ι → V →L[ℝ] W) (i : ι) : WithLp 2 (V × W) →L[ℝ] WithLp 2 (V × W) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.toContinuousLinearMap ∘L
    ((-ContinuousLinearMap.adjoint (γ i) ∘L ContinuousLinearMap.snd ℝ V W).prod
      (γ i ∘L ContinuousLinearMap.fst ℝ V W)) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ V W).toContinuousLinearMap

omit [DecidableEq ι] in
/-- Its first component. -/
@[simp]
theorem doubleSymbol_fst (γ : ι → V →L[ℝ] W) (i : ι) (x : WithLp 2 (V × W)) :
    (doubleSymbol γ i x).fst = -ContinuousLinearMap.adjoint (γ i) x.snd := rfl

omit [DecidableEq ι] in
/-- Its second component. -/
@[simp]
theorem doubleSymbol_snd (γ : ι → V →L[ℝ] W) (i : ι) (x : WithLp 2 (V × W)) :
    (doubleSymbol γ i x).snd = γ i x.fst := rfl

omit [DecidableEq ι] in
/-- **The double is skew.** -/
theorem doubleSymbol_skew (γ : ι → V →L[ℝ] W) (i : ι) (x y : WithLp 2 (V × W)) :
    ⟪doubleSymbol γ i x, y⟫ = -⟪x, doubleSymbol γ i y⟫ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  show ⟪-ContinuousLinearMap.adjoint (γ i) x.snd, y.fst⟫ + ⟪γ i x.fst, y.snd⟫ =
    -(⟪x.fst, -ContinuousLinearMap.adjoint (γ i) y.snd⟫ + ⟪x.snd, γ i y.fst⟫)
  rw [inner_neg_left, inner_neg_right, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]
  ring

/-- **The double satisfies the Clifford relations.** -/
theorem doubleSymbol_anticomm (h : IsDiracSymbol γ) (i j : ι) (x : WithLp 2 (V × W)) :
    doubleSymbol γ i (doubleSymbol γ j x) + doubleSymbol γ j (doubleSymbol γ i x) =
      (if i = j then (-2 : ℝ) else 0) • x := by
  refine (WithLp.equiv 2 (V × W)).injective (Prod.ext ?_ ?_)
  · have h1 := h.adjoint_apply_add i j x.fst
    show (doubleSymbol γ i (doubleSymbol γ j x)).fst + (doubleSymbol γ j (doubleSymbol γ i x)).fst =
      (if i = j then (-2 : ℝ) else 0) • x.fst
    rw [doubleSymbol_fst, doubleSymbol_fst, doubleSymbol_snd, doubleSymbol_snd, ← neg_add, h1]
    split_ifs <;> simp
  · have h1 := h.apply_adjoint_add i j x.snd
    show (doubleSymbol γ i (doubleSymbol γ j x)).snd + (doubleSymbol γ j (doubleSymbol γ i x)).snd =
      (if i = j then (-2 : ℝ) else 0) • x.snd
    rw [doubleSymbol_snd, doubleSymbol_snd, doubleSymbol_fst, doubleSymbol_fst, map_neg, map_neg,
      ← neg_add, h1]
    split_ifs <;> simp

end FurtherProofs.PropertyP
