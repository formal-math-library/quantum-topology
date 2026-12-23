/-
Operators of the values which commute with Green operators up to terms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Linear
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SlowTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Sum

/-!
# Commutators with operators over a line

Let `R` be the inverse of an operator `d/dt + A` over the line. Functions on the slice, and other
operators of the values, commute with `d/dt + A` up to bounded terms: a derivation. So a complex
structure which is made of such operators is one for `R`.

## Main definitions

* `FurtherProofs.InstantonKnot.HasCommutator R R' X X'`: the operator `X` of the values commutes
  with the two operators up to the term `X'`.
* `FurtherProofs.InstantonKnot.blockTerm A B C D`: the operator on pairs with the given entries.

## Main results

* `FurtherProofs.InstantonKnot.HasCommutator.comp`: the rule of Leibniz.
* `FurtherProofs.InstantonKnot.HasCommutator.isComplexFor`: **complex structures.**
* `FurtherProofs.InstantonKnot.HasCommutator.blockTerm`: operators on pairs.
* `FurtherProofs.InstantonKnot.hasCommutator_timeGreen`: operators which do not depend on the
  time.
-/

open scoped RealInnerProductSpace
open MeasureTheory Set WithLp

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H₁ H₂ H₃ H₄ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]
  [NormedAddCommGroup H₄] [InnerProductSpace ℝ H₄] {R₁ : PathOperator H₁} {R₂ : PathOperator H₂}
  {R₃ : PathOperator H₃} {R₄ : PathOperator H₄}

/-- The operator `X` of the values takes `R₁⁻¹` to `R₂⁻¹`, up to the term `X'`. -/
def HasCommutator (R₁ : PathOperator H₁) (R₂ : PathOperator H₂) (X X' : H₁ →L[ℝ] H₂) : Prop :=
  ∀ f, X.compLpL 2 volume (R₁ f) - R₂ (X.compLpL 2 volume f) = R₂ (X'.compLpL 2 volume (R₁ f))

theorem add_compLpL_apply (X Y : H₁ →L[ℝ] H₂) (f : SquarePaths H₁) :
    (X + Y).compLpL 2 volume f = X.compLpL 2 volume f + Y.compLpL 2 volume f :=
  DFunLike.congr_fun (ContinuousLinearMap.add_compLpL X Y) f

private theorem zero_compLpL (f : SquarePaths H₁) : (0 : H₁ →L[ℝ] H₂).compLpL 2 volume f = 0 := by
  simpa using add_compLpL_apply (0 : H₁ →L[ℝ] H₂) 0 f

theorem injective_compLpL {X : H₁ →L[ℝ] H₂} (hX : Function.Injective X) :
    Function.Injective (X.compLpL 2 (volume : Measure ℝ)) := fun x y h => by
  refine Lp.ext ?_
  filter_upwards [X.coeFn_compLpL (p := 2) x, X.coeFn_compLpL (p := 2) y] with t h1 h2
  rw [h, h2] at h1
  exact (hX h1).symm

open ContinuousLinearMap (adjoint) in
theorem inner_adjoint_compLpL [CompleteSpace H₁] [CompleteSpace H₂] (A : H₁ →L[ℝ] H₂)
    (f : SquarePaths H₁) (g : SquarePaths H₂) :
    ⟪(adjoint A).compLpL 2 volume g, f⟫ = ⟪g, A.compLpL 2 volume f⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [A.coeFn_compLpL (p := 2) f, (adjoint A).coeFn_compLpL (p := 2) g] with t h1 h2
  rw [h1, h2, ContinuousLinearMap.adjoint_inner_left]

namespace HasCommutator

variable {X X' Y Y' : H₁ →L[ℝ] H₂}

private theorem neg_id : HasCommutator R₁ R₁ (-.id ℝ H₁) 0 := fun f => by
  have h1 (f : SquarePaths H₁) : (-ContinuousLinearMap.id ℝ H₁).compLpL 2 volume f = -f := by
    rw [neg_compLpL, neg_inj]
    exact Lp.ext ((ContinuousLinearMap.id ℝ H₁).coeFn_compLpL f)
  rw [h1, h1, zero_compLpL, map_neg, map_zero, sub_self]

theorem add (h : HasCommutator R₁ R₂ X X') (h' : HasCommutator R₁ R₂ Y Y') :
    HasCommutator R₁ R₂ (X + Y) (X' + Y') := fun f => by
  rw [add_compLpL_apply, add_compLpL_apply, add_compLpL_apply, map_add, map_add, ← h f, ← h' f]
  abel

theorem neg (h : HasCommutator R₁ R₂ X X') : HasCommutator R₁ R₂ (-X) (-X') := fun f => by
  rw [neg_compLpL, neg_compLpL, neg_compLpL, map_neg, map_neg, ← h f]
  abel

/-- **The rule of Leibniz.** -/
theorem comp {Z Z' : H₂ →L[ℝ] H₃} (h : HasCommutator R₂ R₃ Z Z') (h' : HasCommutator R₁ R₂ X X') :
    HasCommutator R₁ R₃ (Z ∘L X) (Z' ∘L X + Z ∘L X') := fun f => by
  have h1 := h (X.compLpL 2 volume f)
  have h2 := h (X'.compLpL 2 volume (R₁ f))
  have h3 := congrArg (Z.compLpL 2 volume) (h' f)
  have h4 := congrArg (fun g => R₃ (Z'.compLpL 2 volume g)) (h' f)
  simp only [map_sub] at h3 h4
  simp only [← compLpL_compLpL, add_compLpL_apply, map_add]
  linear_combination (norm := abel) h1 + h2 + h3 - h4

/-- The term is unique if `R₁` and `R₂` are the inverses of operators. -/
theorem eq (hR₁ : DenseRange R₁) (hR₂ : Function.Injective R₂) (h : HasCommutator R₁ R₂ X X')
    (h' : HasCommutator R₁ R₂ X Y') : X' = Y' := by
  have h1 : X'.compLpL 2 (volume : Measure ℝ) = Y'.compLpL 2 volume := by
    refine ContinuousLinearMap.ext fun g => hR₁.induction_on
      (p := fun g => X'.compLpL 2 volume g = Y'.compLpL 2 volume g) g
      (isClosed_eq (by fun_prop) (by fun_prop)) fun f => hR₂ ((h f).symm.trans (h' f))
  refine ContinuousLinearMap.ext fun v => ?_
  have h2 := DFunLike.congr_fun h1 (indicatorConstLp 2 measurableSet_Icc
    (measure_Icc_lt_top (a := (0 : ℝ)) (b := 1)).ne v)
  have h3 : ∀ᵐ t : ℝ, t ∈ Icc (0 : ℝ) 1 → X' v = Y' v := by
    filter_upwards [X'.coeFn_compLpL (p := 2) (indicatorConstLp 2 measurableSet_Icc
        (measure_Icc_lt_top (a := (0 : ℝ)) (b := 1)).ne v),
      Y'.coeFn_compLpL (p := 2) (indicatorConstLp 2 measurableSet_Icc
        (measure_Icc_lt_top (a := (0 : ℝ)) (b := 1)).ne v),
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc)
        (hμs := (measure_Icc_lt_top (a := (0 : ℝ)) (b := 1)).ne) (c := v)] with t h3 h4 h5 ht
    rw [h2, h4, h5, indicator_of_mem ht] at h3
    exact h3.symm
  have : (ae (volume.restrict (Icc (0 : ℝ) 1))).NeBot := ae_restrict_neBot.2 (by simp)
  exact ((ae_restrict_iff' measurableSet_Icc).2 h3).exists.choose_spec

/-- **Complex structures** which commute up to a term. -/
theorem isComplexFor {J C : H₁ →L[ℝ] H₁} (hR : Function.Injective R₁) (hR' : DenseRange R₁)
    (h : HasCommutator R₁ R₁ J C) (hJ : J ∘L J = -.id ℝ H₁) : IsComplexFor R₁ J C where
  comp_self := hJ
  comp_comm := eq_neg_of_add_eq_zero_left <| (hJ ▸ h.comp h).eq hR' hR neg_id
  comm := h

open ContinuousLinearMap (adjoint) in
/-- The adjoint operators. -/
theorem adjoint [CompleteSpace H₁] [CompleteSpace H₂] (h : HasCommutator R₁ R₂ X X') :
    HasCommutator (adjoint R₂) (adjoint R₁) (adjoint X) (-adjoint X') := fun g => by
  refine ext_inner_right ℝ fun f => ?_
  have h2 := congrArg (fun z => ⟪g, z⟫) (h f)
  simp only [inner_sub_right] at h2
  simp only [neg_compLpL, map_neg, inner_sub_left, inner_neg_left, inner_adjoint_compLpL,
    ContinuousLinearMap.adjoint_inner_left]
  linarith

/-- It is enough to know the commutator on a dense set of test functions. -/
theorem of_denseRange {𝒱 𝒱' : Type*} {f p : 𝒱 → SquarePaths H₁} {f' p' : 𝒱' → SquarePaths H₂}
    (hf : DenseRange f) (hp : ∀ V, R₁ (f V) = p V) (hp' : ∀ V, R₂ (f' V) = p' V) (A : 𝒱 → 𝒱')
    (hA : ∀ V, X.compLpL 2 volume (p V) = p' (A V))
    (hc : ∀ V, f' (A V) = X.compLpL 2 volume (f V) + X'.compLpL 2 volume (p V)) :
    HasCommutator R₁ R₂ X X' := fun g => by
  refine hf.induction_on (p := fun g => X.compLpL 2 volume (R₁ g) - R₂ (X.compLpL 2 volume g) =
    R₂ (X'.compLpL 2 volume (R₁ g))) g (isClosed_eq (by fun_prop) (by fun_prop)) fun V => ?_
  rw [hp, hA, ← hp', hc, map_add, add_sub_cancel_left]

end HasCommutator

section Sum

theorem injective_greenSum (h₁ : Function.Injective R₁) (h₂ : Function.Injective R₂) :
    Function.Injective (greenSum R₁ R₂) :=
  (lpProd H₁ H₂ volume).symm.injective.comp ((h₁.prodMap h₂).comp (lpProd H₁ H₂ volume).injective)

theorem denseRange_greenSum (h₁ : DenseRange R₁) (h₂ : DenseRange R₂) :
    DenseRange (greenSum R₁ R₂) :=
  (lpProd H₁ H₂ volume).symm.surjective.denseRange.comp ((h₁.prodMap h₂).comp
    (lpProd H₁ H₂ volume).surjective.denseRange (by fun_prop)) (by fun_prop)

/-- The operator `(a, b) ↦ (A a + B b, C a + D b)` on pairs. -/
def blockTerm (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (C : H₁ →L[ℝ] H₄) (D : H₂ →L[ℝ] H₄) :
    WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₃ × H₄) :=
  (prodContinuousLinearEquiv 2 ℝ H₃ H₄).symm.toContinuousLinearMap ∘L
    (A.coprod B).prod (C.coprod D) ∘L (prodContinuousLinearEquiv 2 ℝ H₁ H₂).toContinuousLinearMap

theorem blockTerm_comp {H₅ H₆ : Type*} [NormedAddCommGroup H₅] [InnerProductSpace ℝ H₅]
    [NormedAddCommGroup H₆] [InnerProductSpace ℝ H₆] (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃)
    (C : H₁ →L[ℝ] H₄) (D : H₂ →L[ℝ] H₄) (A' : H₃ →L[ℝ] H₅) (B' : H₄ →L[ℝ] H₅) (C' : H₃ →L[ℝ] H₆)
    (D' : H₄ →L[ℝ] H₆) : blockTerm A' B' C' D' ∘L blockTerm A B C D =
      blockTerm (A' ∘L A + B' ∘L C) (A' ∘L B + B' ∘L D) (C' ∘L A + D' ∘L C)
        (C' ∘L B + D' ∘L D) := by
  refine ContinuousLinearMap.ext fun p => ofLp_injective 2 (Prod.ext ?_ ?_)
  · change A' (A p.fst + B p.snd) + B' (C p.fst + D p.snd) =
      A' (A p.fst) + B' (C p.fst) + (A' (B p.snd) + B' (D p.snd))
    simp only [map_add]
    abel
  · change C' (A p.fst + B p.snd) + D' (C p.fst + D p.snd) =
      C' (A p.fst) + D' (C p.fst) + (C' (B p.snd) + D' (D p.snd))
    simp only [map_add]
    abel

theorem lpProd_blockTerm (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (C : H₁ →L[ℝ] H₄) (D : H₂ →L[ℝ] H₄)
    (f : SquarePaths (WithLp 2 (H₁ × H₂))) :
    lpProd H₃ H₄ volume ((blockTerm A B C D).compLpL 2 volume f) =
      (A.compLpL 2 volume (lpProd H₁ H₂ volume f).1 + B.compLpL 2 volume (lpProd H₁ H₂ volume f).2,
        C.compLpL 2 volume (lpProd H₁ H₂ volume f).1 +
          D.compLpL 2 volume (lpProd H₁ H₂ volume f).2) := by
  refine Prod.ext ?_ ?_
  · refine (compLpL_compLpL (fstL 2 ℝ H₃ H₄) (blockTerm A B C D) f).trans ?_
    have h1 : fstL 2 ℝ H₃ H₄ ∘L blockTerm A B C D =
        A ∘L fstL 2 ℝ H₁ H₂ + B ∘L sndL 2 ℝ H₁ H₂ := rfl
    rw [h1, add_compLpL_apply, ← compLpL_compLpL, ← compLpL_compLpL]
    rfl
  · refine (compLpL_compLpL (sndL 2 ℝ H₃ H₄) (blockTerm A B C D) f).trans ?_
    have h1 : sndL 2 ℝ H₃ H₄ ∘L blockTerm A B C D =
        C ∘L fstL 2 ℝ H₁ H₂ + D ∘L sndL 2 ℝ H₁ H₂ := rfl
    rw [h1, add_compLpL_apply, ← compLpL_compLpL, ← compLpL_compLpL]
    rfl

/-- **Operators on pairs.** -/
theorem HasCommutator.blockTerm {A A' : H₁ →L[ℝ] H₃} {B B' : H₂ →L[ℝ] H₃} {C C' : H₁ →L[ℝ] H₄}
    {D D' : H₂ →L[ℝ] H₄} (hA : HasCommutator R₁ R₃ A A') (hB : HasCommutator R₂ R₃ B B')
    (hC : HasCommutator R₁ R₄ C C') (hD : HasCommutator R₂ R₄ D D') :
    HasCommutator (greenSum R₁ R₂) (greenSum R₃ R₄) (blockTerm A B C D)
      (blockTerm A' B' C' D') := fun f => by
  refine (lpProd H₃ H₄ volume).injective ?_
  simp only [map_sub, lpProd_greenSum, lpProd_blockTerm]
  generalize lpProd H₁ H₂ volume f = p
  refine Prod.ext ?_ ?_
  · change A.compLpL 2 volume (R₁ p.1) + B.compLpL 2 volume (R₂ p.2) -
      R₃ (A.compLpL 2 volume p.1 + B.compLpL 2 volume p.2) =
        R₃ (A'.compLpL 2 volume (R₁ p.1) + B'.compLpL 2 volume (R₂ p.2))
    rw [map_add, map_add, ← hA, ← hB]
    abel
  · change C.compLpL 2 volume (R₁ p.1) + D.compLpL 2 volume (R₂ p.2) -
      R₄ (C.compLpL 2 volume p.1 + D.compLpL 2 volume p.2) =
        R₄ (C'.compLpL 2 volume (R₁ p.1) + D'.compLpL 2 volume (R₂ p.2))
    rw [map_add, map_add, ← hC, ← hD]
    abel

end Sum

section Static

variable [CompleteSpace H₁] {G₁ : H₁ →L[ℝ] H₁} (hG₁ : G₁.toLinearMap.IsSymmetric)

include hG₁

/-- **Operators which do not depend on the time.** -/
theorem hasCommutator_timeGreen [CompleteSpace H₂] {G₂ : H₂ →L[ℝ] H₂}
    (hG₂ : G₂.toLinearMap.IsSymmetric) {X X' : H₁ →L[ℝ] H₂}
    (h : X ∘L G₁ - G₂ ∘L X = G₂ ∘L X' ∘L G₁) :
    HasCommutator (timeGreen G₁) (timeGreen G₂) X X' := fun y => by
  refine induction_staticMap hG₁ (P := fun y => X.compLpL 2 volume (timeGreen G₁ y) -
    timeGreen G₂ (X.compLpL 2 volume y) =
      timeGreen G₂ (X'.compLpL 2 volume (timeGreen G₁ y)))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun x x' hx => ?_) y
  have h1 (u : SquarePaths H₁) := congrArg (ContinuousLinearMap.compLpL 2 volume · u) h
  simp only [sub_compLpL, ← compLpL_compLpL] at h1
  have h2 := (hx.compLpL X).staticInverse_eq hG₂
  have h3 := ((hx.compLpL G₁).compLpL X').staticInverse_eq hG₂
  have h4 := hx.staticInverse_eq hG₁
  have h5 := congrArg (G₂.compLpL 2 volume) h2
  have h6 := congrArg (G₂.compLpL 2 volume) h3
  rw [← timeGreen_apply hG₂, map_add] at h5 h6
  rw [timeGreen_apply hG₁, h4, map_add, map_add]
  linear_combination (norm := skip) h1 x - h5 - h6 - congrArg (timeGreen G₂) (h1 x')
  simp only [map_sub]
  abel

theorem injective_timeGreen (hG : Function.Injective G₁) :
    Function.Injective (timeGreen G₁) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h1 := isTimeDeriv_timeGreen hG₁ x
  have h2 : staticInverse G₁ x = 0 := injective_compLpL hG (by
    rw [← timeGreen_apply hG₁, hx, map_zero])
  rw [hx, h2, sub_zero] at h1
  refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : SquarePaths H₁)).congr_of_eventuallyEq ?_)
  exact .of_forall fun c => map_zero (cutPath 1 c)

theorem denseRange_timeGreen (hG : Function.Injective G₁) : DenseRange (timeGreen G₁) := by
  have h0 : (timeGreen G₁).range.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro z hz
    refine injective_compLpL hG (ext_inner_left ℝ fun x => ?_)
    refine induction_staticMap (G := (0 : H₁ →L[ℝ] H₁)) (fun _ _ => by simp)
      (P := fun x => ⟪x, G₁.compLpL 2 volume z⟫ = ⟪x, G₁.compLpL 2 volume 0⟫)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun x x' hx => ?_) x
    rw [zero_compLpL, add_zero, map_zero, inner_zero_right, ← inner_compLpL hG₁]
    refine hz _ ⟨x + G₁.compLpL 2 volume x', ?_⟩
    exact (timeGreen_apply hG₁ _).trans (congrArg _ (hx.staticInverse_eq hG₁))
  intro x
  have h1 : x ∈ (timeGreen G₁).range.topologicalClosure := h0 ▸ Submodule.mem_top
  exact h1

end Static

end FurtherProofs.InstantonKnot
