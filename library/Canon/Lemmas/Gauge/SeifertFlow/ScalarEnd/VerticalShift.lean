/-
The calculus with the derivative moved along the fibre, and the invariant kernel of a flat calculus.
-/
import Canon.Lemmas.Gauge.CircleInvariant.Algebra
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Vertical shifts and the invariant kernel

Moving `d` by `η ∧ J` with `J` commuting with all operations adds `J` to the Lie derivative and
keeps the horizontal parts. For a flat calculus whose closed one-forms are exact, the common
kernel of the fibre and the horizontal part consists of the pairs `(η f, ⋆ h)` with `f` and `h`
parallel.

## Main results

* `Gauge.CircleCalculus.IsVerticalShift`: the shift, with its consequences for the parts.
* `Gauge.CircleCalculus.exists_parallel`: the invariant kernel.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace Gauge.CircleCalculus

variable {F : ℕ → Type*} [∀ k, AddCommGroup (F k)] [∀ k, Module ℝ (F k)]

/-- The calculus `C` is `C₀` with the derivative moved by the product of `η` with `J`. -/
structure IsVerticalShift (C C₀ : CircleCalculus F) (J : ∀ k, F k →ₗ[ℝ] F k) : Prop where
  /-- The contractions agree. -/
  contract_eq : C.contract = C₀.contract
  /-- The products with `η` agree. -/
  wedge_eq : C.wedge = C₀.wedge
  /-- The products with `dη` agree. -/
  curv_eq : C.curv = C₀.curv
  /-- The stars agree. -/
  star_eq : C.star = C₀.star
  /-- The derivative moves by `η ∧ J`. -/
  d_apply : ∀ k β, C.d k β = C₀.d k β + C₀.wedge k (J k β)
  /-- `J` commutes with the contraction. -/
  contract_apply : ∀ k β, C₀.contract k (J (k + 1) β) = J k (C₀.contract k β)
  /-- `J` commutes with the product with `η`. -/
  wedge_apply : ∀ k β, C₀.wedge k (J k β) = J (k + 1) (C₀.wedge k β)
  /-- `J` commutes with the star. -/
  star_apply : ∀ k l β, C₀.star k l (J k β) = J l (C₀.star k l β)

namespace IsVerticalShift

variable {C C₀ : CircleCalculus F} {J : ∀ k, F k →ₗ[ℝ] F k} (h : C.IsVerticalShift C₀ J)
include h

/-- The Lie derivative on functions moves by `J`. -/
theorem lieZero_apply (f : F 0) : C.lieZero f = C₀.lieZero f + J 0 f := by
  simp only [lieZero, LinearMap.comp_apply, h.contract_eq, h.d_apply, map_add,
    C₀.contract_wedge_zero]

/-- The Lie derivative moves by `J`. -/
theorem lie_apply (k : ℕ) (β : F (k + 1)) : C.lie k β = C₀.lie k β + J (k + 1) β := by
  have e : C₀.contract (k + 1) (C₀.wedge (k + 1) (J (k + 1) β)) +
      C₀.wedge k (J k (C₀.contract k β)) = J (k + 1) β := by
    rw [← h.contract_apply]
    exact C₀.contract_wedge k (J (k + 1) β)
  simp only [lie, LinearMap.add_apply, LinearMap.comp_apply, h.contract_eq, h.d_apply, map_add]
  conv_rhs => rw [← e]
  abel

/-- The horizontal derivative of functions does not move. -/
theorem horizontalZero_eq : C.horizontalZero = C₀.horizontalZero := by
  refine LinearMap.ext fun f => ?_
  simp only [horizontalZero, LinearMap.sub_apply, LinearMap.comp_apply, h.lieZero_apply, h.d_apply,
    h.wedge_eq, map_add]
  abel

/-- The horizontal derivative does not move. -/
theorem horizontal_eq (k : ℕ) : C.horizontal k = C₀.horizontal k := by
  refine LinearMap.ext fun β => ?_
  simp only [horizontal, LinearMap.sub_apply, LinearMap.comp_apply, h.lie_apply, h.d_apply,
    h.wedge_eq, h.curv_eq, h.contract_eq, map_add]
  abel

/-- The Lie derivative of pairs moves by `J`. -/
theorem liePair_apply (v : F 1 × F 3) :
    C.liePair v = C₀.liePair v + (J 1).prodMap (J 3) v :=
  Prod.ext (h.lie_apply 0 v.1) (h.lie_apply 2 v.2)

/-- The symbol does not move. -/
theorem symbol_eq : C.symbol = C₀.symbol := by
  simp only [symbol, h.wedge_eq, h.star_eq]

/-- The horizontal part does not move. -/
theorem horizontalPart_eq : C.horizontalPart = C₀.horizontalPart := by
  simp only [horizontalPart, h.star_eq, h.horizontalZero_eq, h.horizontal_eq]

/-- The curvature part does not move. -/
theorem curvaturePart_eq : C.curvaturePart = C₀.curvaturePart := by
  simp only [curvaturePart, h.star_eq, h.curv_eq, h.contract_eq]

/-- The star stays invariant. -/
theorem isStarInvariant (hC : C₀.IsStarInvariant) : C.IsStarInvariant where
  lie_star_one a := by
    rw [h.lie_apply, h.lie_apply, h.star_eq, hC.lie_star_one, map_add, h.star_apply]
  lieZero_star b := by
    rw [h.lieZero_apply, h.lie_apply, h.star_eq, hC.lieZero_star, map_add, h.star_apply]

omit h in
/-- Along the multiples of one shift the fibre part is affine. -/
theorem symbol_liePair_apply {t : ℝ} (h : C.IsVerticalShift C₀ fun k => t • J k) (v : F 1 × F 3) :
    C.symbol (C.liePair v) =
      C₀.symbol (C₀.liePair v) + t • C₀.symbol ((J 1).prodMap (J 3) v) := by
  rw [h.symbol_eq, h.liePair_apply, map_add, ← map_smul]
  rfl

end IsVerticalShift

variable (C : CircleCalculus F)

/-- The symbol is injective. -/
theorem eq_zero_of_symbol_eq_zero {v : F 1 × F 3} (h : C.symbol v = 0) : v = 0 := by
  have := C.symbol_symbol v
  rw [h, map_zero] at this
  exact neg_eq_zero.mp this.symm

/-- The contraction of `⋆(η f)` is zero. -/
theorem contract_star_wedge_zero (f : F 0) : C.contract 1 (C.star 1 2 (C.wedge 0 f)) = 0 := by
  rw [← C.star_star 0 3 f rfl, C.wedge_star_three, C.star_star 2 1 _ rfl, C.contract_contract]

/-- The symbol on a vertical function. -/
theorem symbol_wedge (f : F 0) : C.symbol (C.wedge 0 f, 0) = (0, C.star 0 3 f) := by
  have h : C.wedge 2 (C.star 1 2 (C.wedge 0 f)) = C.star 0 3 f := by
    conv_lhs => rw [← C.star_star 0 3 f rfl, C.wedge_star_three, C.star_star 2 1 _ rfl]
    exact C.wedge_contract_three _
  simp only [symbol, LinearMap.prod_apply, Function.prod_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, C.wedge_wedge, h, map_zero,
    sub_zero]

/-- The symbol on the star of a function. -/
theorem symbol_star (f : F 0) : C.symbol (0, C.star 0 3 f) = (-C.wedge 0 f, 0) := by
  simp only [symbol, LinearMap.prod_apply, Function.prod_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, map_zero,
    C.star_star 0 3 f rfl, zero_sub]

/-- The curvature part has no three-form. -/
theorem curvaturePart_snd (v : F 1 × F 3) : (C.curvaturePart v).2 = 0 := by
  refine C.eq_zero_of_contract_eq_zero ?_
  simp only [curvaturePart, LinearMap.prod_apply, Function.prod_apply, LinearMap.comp_apply,
    LinearMap.fst_apply]
  rw [C.contract_curv 0, C.contract_contract 0, map_zero]

/-- The curvature part kills the forms without vertical component. -/
theorem curvaturePart_eq_zero {v : F 1 × F 3} (h : C.contract 0 v.1 = 0) :
    C.curvaturePart v = 0 :=
  Prod.ext (by simp [curvaturePart, h]) (C.curvaturePart_snd v)

/-- The horizontal part of a vertical function. -/
theorem horizontalPart_wedge (f : F 0) :
    C.horizontalPart (C.wedge 0 f, 0) = (C.contract 1 (C.star 1 2 (C.horizontalZero f)), 0) := by
  have h : C.horizontal 1 (C.star 1 2 (C.wedge 0 f)) = 0 := by
    refine C.eq_zero_of_contract_eq_zero ?_
    rw [C.contract_horizontal 0, C.contract_star_wedge_zero, map_zero, neg_zero]
  simp only [horizontalPart, LinearMap.prod_apply, Function.prod_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, C.horizontal_wedge_zero,
    map_neg, C.star_wedge_one, h, map_zero, sub_zero, neg_neg]

/-- The horizontal part of the star of a function. -/
theorem horizontalPart_star (b : F 3) :
    C.horizontalPart (0, b) = (-C.horizontalZero (C.star 3 0 b), 0) := by
  simp [horizontalPart]

/-- The symbol after maps of the values, on the star of a function. -/
theorem symbol_prodMap_star (J₁ : F 1 →ₗ[ℝ] F 1) {J₃ : F 3 →ₗ[ℝ] F 3} {f f' : F 0}
    (h : J₃ (C.star 0 3 f) = C.star 0 3 f') :
    C.symbol (J₁.prodMap J₃ (0, C.star 0 3 f)) = -(C.wedge 0 f', 0) := by
  rw [LinearMap.prodMap_apply, map_zero, h, C.symbol_star, Prod.neg_mk, neg_zero]

/-- The symbol after maps of the values, on a vertical function. -/
theorem symbol_prodMap_wedge {J₁ : F 1 →ₗ[ℝ] F 1} (J₃ : F 3 →ₗ[ℝ] F 3) {f f' : F 0}
    (h : J₁ (C.wedge 0 f) = C.wedge 0 f') :
    C.symbol (J₁.prodMap J₃ (C.wedge 0 f, 0)) = (0, C.star 0 3 f') := by
  rw [LinearMap.prodMap_apply, map_zero, h, C.symbol_wedge]

variable {C}

/-- A horizontal pair in the kernel of the horizontal part splits. -/
theorem horizontalPart_split {v : F 1 × F 3} (hH : C.horizontalPart v = 0) :
    C.horizontalPart (C.wedge 0 (C.contract 0 v.1), 0) + C.horizontalPart (0, v.2) = 0 ∧
      C.horizontalPart (v.1 - C.wedge 0 (C.contract 0 v.1), 0) = 0 := by
  obtain ⟨a, b⟩ := v
  set f := C.contract 0 a
  have hv : (a, b) = (a - C.wedge 0 f, (0 : F 3)) + ((C.wedge 0 f, 0) + (0, b)) := by simp
  rw [hv, map_add, map_add] at hH
  suffices hX : C.horizontalPart (C.wedge 0 f, 0) + C.horizontalPart (0, b) = 0 by
    rw [hX, add_zero] at hH
    exact ⟨hX, hH⟩
  rw [horizontalPart_wedge, horizontalPart_star] at hH ⊢
  refine Prod.ext ?_ (add_zero _)
  change C.contract 1 (C.star 1 2 (C.horizontalZero f)) + -C.horizontalZero (C.star 3 0 b) = 0
  set X := C.contract 1 (C.star 1 2 (C.horizontalZero f)) + -C.horizontalZero (C.star 3 0 b)
  have hι : C.contract 0 X = 0 := by
    simp only [X, map_add, map_neg, C.contract_contract, C.contract_horizontalZero, neg_zero,
      add_zero]
  have hη : C.wedge 1 X = 0 := by
    have h1 : (C.horizontalPart (a - C.wedge 0 f, 0)).1 = -X :=
      eq_neg_of_add_eq_zero_left (congrArg Prod.fst hH)
    have h2 : C.wedge 1 (C.horizontalPart (a - C.wedge 0 f, 0)).1 = 0 := by
      simp only [horizontalPart, LinearMap.prod_apply, Function.prod_apply, LinearMap.sub_apply,
        LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, map_zero, sub_zero]
      rw [← C.star_star 2 1 (C.wedge 1 _) rfl, C.star_wedge_star_two, C.contract_horizontal_one,
        map_sub, C.contract_wedge_zero, sub_self, map_zero, neg_zero, neg_zero, map_zero]
    rw [h1, map_neg, neg_eq_zero] at h2
    exact h2
  rw [← C.contract_wedge 0 X, hη, hι, map_zero, map_zero, add_zero]

/-- An invariant function without horizontal derivative is parallel. -/
theorem d_eq_zero_of_horizontalZero {f : F 0} (hL : C.lieZero f = 0)
    (hH : C.horizontalZero f = 0) : C.d 0 f = 0 := by
  simpa [horizontalZero, hL] using hH

/-- Parallel functions are invariant without horizontal derivative. -/
theorem lieZero_eq_zero_and_horizontalZero {f : F 0} (h : C.d 0 f = 0) :
    C.lieZero f = 0 ∧ C.horizontalZero f = 0 := by
  constructor <;> simp [horizontalZero, lieZero, h]

/-- The parts of the operator on a vertical parallel function. -/
theorem parts_wedge {f : F 0} (h : C.d 0 f = 0) :
    C.liePair (C.wedge 0 f, 0) = 0 ∧ C.horizontalPart (C.wedge 0 f, 0) = 0 := by
  obtain ⟨h1, h2⟩ := lieZero_eq_zero_and_horizontalZero h
  refine ⟨Prod.ext ?_ (map_zero (C.lie 2)), by simp [horizontalPart_wedge, h2]⟩
  simp [liePair, C.lie_wedge_zero, h1]

/-- The parts of the operator on the star of a parallel function. -/
theorem parts_star (hC : C.IsStarInvariant) {f : F 0} (h : C.d 0 f = 0) :
    C.liePair (0, C.star 0 3 f) = 0 ∧ C.horizontalPart (0, C.star 0 3 f) = 0 := by
  obtain ⟨h1, h2⟩ := lieZero_eq_zero_and_horizontalZero h
  refine ⟨Prod.ext (map_zero (C.lie 0)) ?_, by
    simp [horizontalPart_star, C.star_star 0 3 f rfl, h2]⟩
  have e := hC.lieZero_star (C.star 0 3 f)
  rw [C.star_star 0 3 f rfl, h1] at e
  change C.lie 2 (C.star 0 3 f) = 0
  rw [← C.star_star 3 0 (C.lie 2 _) rfl, ← e, map_zero]

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- **The invariant kernel.** If the calculus is flat and its closed one-forms are exact, the
common kernel of the Lie derivative and the horizontal part consists of the pairs of a vertical
and a top form with parallel coefficients. -/
theorem exists_parallel (hC : C.IsStarInvariant) (e : S ≃ₗ[ℝ] F 1 × F 3)
    (hd : ∀ f, C.d 1 (C.d 0 f) = 0) (hexact : ∀ a, C.d 1 a = 0 → ∃ f, C.d 0 f = a)
    (hT : (e.symm.conj (C.stretchedSignature 1)).IsSymmetric)
    (hR : (e.symm.conj C.curvaturePart).IsSymmetric)
    (horth : ∀ p q, (e p).2 = 0 → (e q).1 = 0 → ⟪p, q⟫ = 0)
    {v : F 1 × F 3} (hL : C.liePair v = 0) (hH : C.horizontalPart v = 0) :
    ∃ f h, C.d 0 f = 0 ∧ C.d 0 h = 0 ∧ v = (C.wedge 0 f, C.star 0 3 h) := by
  obtain ⟨hX, hα⟩ := horizontalPart_split hH
  obtain ⟨a, b⟩ := v
  have hla : C.lie 0 a = 0 := congrArg Prod.fst hL
  have hlb : C.lie 2 b = 0 := congrArg Prod.snd hL
  set f := C.contract 0 a with hf
  set h := C.star 3 0 b with hh
  have hlf : C.lieZero f = 0 := by rw [hf, lieZero_contract, hla, map_zero]
  have hlh : C.lieZero h = 0 := by rw [hh, hC.lieZero_star, hlb, map_zero]
  have hbh : C.star 0 3 h = b := C.star_star 3 0 b rfl
  -- the operator on the three summands
  have hone : ∀ x, C.liePair x = 0 →
      C.stretchedSignature 1 x = C.horizontalPart x + C.curvaturePart x := fun x hx => by
    rw [stretchedSignature_eq hC x one_ne_zero, hx, map_zero, smul_zero, zero_add, one_smul]
  have hlu : C.liePair (C.wedge 0 f, 0) = 0 :=
    Prod.ext (by simp [liePair, C.lie_wedge_zero, hlf]) (map_zero (C.lie 2))
  have hlw : C.liePair (0, b) = 0 := Prod.ext (map_zero (C.lie 0)) hlb
  have hTw : C.stretchedSignature 1 (0, b) = C.horizontalPart (0, b) := by
    rw [hone _ hlw, C.curvaturePart_eq_zero (map_zero _), add_zero]
  have hRw : C.curvaturePart (C.horizontalPart (0, b)) = 0 := C.curvaturePart_eq_zero <| by
    rw [horizontalPart_star, map_neg, C.contract_horizontalZero, neg_zero]
  have hTTw : (C.stretchedSignature 1 (C.stretchedSignature 1 (0, b))).1 = 0 := by
    have h1 : C.stretchedSignature 1 (0, b) = (-C.d 0 h, 0) := by
      simp [stretchedSignature, stretch, hh]
    rw [h1]
    simp [stretchedSignature, stretch, hd]
  -- the vertical and the top part do not interact
  have hHw : C.horizontalPart (0, b) = 0 := by
    set p := e.symm (C.horizontalPart (0, b))
    have hp : e.symm (C.horizontalPart (C.wedge 0 f, 0)) = -p := by
      rw [eq_neg_of_add_eq_zero_left hX, map_neg]
    have e1 : ⟪e.symm (C.stretchedSignature 1 (C.wedge 0 f, 0)), p⟫ = 0 := by
      have := hT (e.symm (C.wedge 0 f, 0)) p
      simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
        LinearEquiv.apply_symm_apply, p] at this ⊢
      rw [this]
      refine horth _ _ (by rw [LinearEquiv.apply_symm_apply]) ?_
      rw [LinearEquiv.apply_symm_apply, ← hTw, hTTw]
    have e2 : ⟪e.symm (C.curvaturePart (C.wedge 0 f, 0)), p⟫ = 0 := by
      have := hR (e.symm (C.wedge 0 f, 0)) p
      simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
        LinearEquiv.apply_symm_apply, p] at this ⊢
      rw [this, hRw, map_zero, inner_zero_right]
    rw [hone _ hlu, map_add, inner_add_left, e2, add_zero, hp, inner_neg_left, neg_eq_zero,
      inner_self_eq_zero] at e1
    exact (LinearEquiv.map_eq_zero_iff _).mp e1
  have hdh : C.d 0 h = 0 := by
    refine d_eq_zero_of_horizontalZero hlh (neg_eq_zero.mp ?_)
    rw [horizontalPart_star] at hHw
    exact congrArg Prod.fst hHw
  have hdf : C.d 0 f = 0 := by
    refine d_eq_zero_of_horizontalZero hlf ?_
    have h1 : C.contract 1 (C.star 1 2 (C.horizontalZero f)) = 0 := by
      rw [hHw, add_zero, horizontalPart_wedge] at hX
      exact congrArg Prod.fst hX
    have h2 : C.wedge 1 (C.horizontalZero f) = 0 := by
      rw [← C.star_star 2 1 (C.wedge 1 _) rfl, C.star_wedge_one, h1, neg_zero, map_zero]
    rw [← C.contract_wedge 0 (C.horizontalZero f), h2, C.contract_horizontalZero, map_zero,
      map_zero, add_zero]
  -- the horizontal part is an exact closed form in the kernel
  have hα0 : a - C.wedge 0 f = 0 := by
    set α := a - C.wedge 0 f
    have hTα : C.stretchedSignature 1 (α, 0) = 0 := by
      have hlα : C.liePair (α, 0) = 0 :=
        Prod.ext (by simp [liePair, α, hla, C.lie_wedge_zero, hlf]) (map_zero (C.lie 2))
      rw [hone _ hlα, hα, zero_add]
      refine C.curvaturePart_eq_zero ?_
      simp only [α, map_sub, C.contract_wedge_zero, hf, sub_self]
    have hdα : C.d 1 α = 0 := by
      have h1 : C.star 2 1 (C.d 1 α) = 0 := by
        simpa [stretchedSignature, stretch] using congrArg Prod.fst hTα
      rw [← C.star_star 2 1 (C.d 1 α) rfl, h1, map_zero]
    obtain ⟨g, hg⟩ := hexact α hdα
    have h2 : C.stretchedSignature 1 (0, C.star 0 3 g) = (-α, 0) := by
      simp [stretchedSignature, stretch, C.star_star 0 3 g rfl, hg]
    have h3 := hT (e.symm (α, 0)) (e.symm (0, C.star 0 3 g))
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
      LinearEquiv.apply_symm_apply, hTα, h2, map_zero, inner_zero_left] at h3
    rw [show ((-α, 0) : F 1 × F 3) = -(α, 0) by simp, map_neg, inner_neg_right, zero_eq_neg,
      inner_self_eq_zero] at h3
    exact congrArg Prod.fst ((LinearEquiv.map_eq_zero_iff _).mp h3)
  exact ⟨f, h, hdf, hdh, Prod.ext (sub_eq_zero.mp hα0) hbh.symm⟩

end Gauge.CircleCalculus

end
