/-
Signature of a difference of two sums of squares that live on complementary sets of points.
-/
import Canon.Lemmas.Goeritz.Form
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Signature of a form split by two kinds of points

Let `H` be a finite set of points of two kinds, told apart by `ov : H → Bool`, with a permutation
`φ` and an involution `ω` that keep the kind, and a permutation `ρ` that changes it, commutes with
`ω` and satisfies `ρ ∘ φ = ω ∘ φ⁻¹ ∘ ρ`.  On the functions `x : H → ℝ` that are invariant under `φ`
consider a quadratic form given by `∑ d, ± (x d - x (ω d)) ^ 2`, with the sign `-` at the points
with `ov d = true` and `+` at the others.  Then its signature is the dimension of the space of
invariant functions supported on the points with `ov d = false` minus the dimension of the space of
those supported on the points with `ov d = true` (`Goeritz.sig_eq_finrank_sub_finrank`).

For a link diagram the points are the darts, `φ` runs around the faces, `ω` passes to the opposite
dart and `ρ` to the next dart at a crossing; the hypothesis on `φ` says that the diagram is
alternating.
-/

open QuadraticMap Module

namespace Goeritz

variable {H : Type*}

/-- The functions on `H` that are invariant under `φ` and vanish at the points that are not of the
kind `k`. -/
def kindFunctions (φ : Equiv.Perm H) (ov : H → Bool) (k : Bool) : Submodule ℝ (H → ℝ) where
  carrier := {x | (∀ d, x (φ d) = x d) ∧ ∀ d, ov d ≠ k → x d = 0}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨fun d => ?_, fun d hd => ?_⟩
    · simp only [Pi.add_apply, hx d, hy d]
    · simp only [Pi.add_apply, hx' d hd, hy' d hd, add_zero]
  zero_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    refine ⟨fun d => ?_, fun d hd => ?_⟩
    · simp only [Pi.smul_apply, hx d]
    · simp only [Pi.smul_apply, hx' d hd, smul_zero]

/-- The functions of `kindFunctions φ ov k` that are also invariant under `ω`. -/
def kindFixed (φ : Equiv.Perm H) (ω : H → H) (ov : H → Bool) (k : Bool) :
    Submodule ℝ (H → ℝ) where
  carrier := {x | x ∈ kindFunctions φ ov k ∧ ∀ d, x (ω d) = x d}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨add_mem hx hy, fun d => ?_⟩
    simp only [Pi.add_apply, hx' d, hy' d]
  zero_mem' := ⟨zero_mem _, fun _ => rfl⟩
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    refine ⟨Submodule.smul_mem _ c hx, fun d => ?_⟩
    simp only [Pi.smul_apply, hx' d]

theorem kindFixed_le (φ : Equiv.Perm H) (ω : H → H) (ov : H → Bool) (k : Bool) :
    kindFixed φ ω ov k ≤ kindFunctions φ ov k := fun _ hx => hx.1

/-- The part of a function that lives on the points of the kind `k`. -/
def kindPart (ov : H → Bool) (k : Bool) (x : H → ℝ) : H → ℝ := fun d => if ov d = k then x d else 0

theorem kindPart_mem {φ : Equiv.Perm H} {ov : H → Bool} (hφ : ∀ d, ov (φ d) = ov d) (k : Bool)
    {x : H → ℝ} (hx : x ∈ invSpace φ) : kindPart ov k x ∈ kindFunctions φ ov k := by
  refine ⟨fun d => ?_, fun d hd => ?_⟩
  · unfold kindPart
    rw [hφ d, hx d]
  · unfold kindPart
    rw [if_neg hd]

theorem kindPart_add_kindPart (ov : H → Bool) (x : H → ℝ) :
    kindPart ov true x + kindPart ov false x = x := by
  funext d
  simp only [kindPart, Pi.add_apply]
  cases h : ov d <;> simp

/-- A function invariant under `φ` is the sum of its parts on the two kinds of points. -/
noncomputable def kindSplit {φ : Equiv.Perm H} {ov : H → Bool} (hφ : ∀ d, ov (φ d) = ov d) :
    invSpace φ ≃ₗ[ℝ] kindFunctions φ ov true × kindFunctions φ ov false where
  toFun x := (⟨kindPart ov true x, kindPart_mem hφ true x.2⟩,
    ⟨kindPart ov false x, kindPart_mem hφ false x.2⟩)
  map_add' x y := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
    · funext d
      simp only [kindPart, Submodule.coe_add, Pi.add_apply, Prod.fst_add, Prod.snd_add]
      split_ifs <;> simp
  map_smul' c x := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
    · funext d
      simp only [kindPart, Submodule.coe_smul, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
        RingHom.id_apply, smul_eq_mul]
      split_ifs <;> simp
  invFun p := ⟨(p.1 : H → ℝ) + (p.2 : H → ℝ), fun d => by
    simp only [Pi.add_apply, p.1.2.1 d, p.2.2.1 d]⟩
  left_inv x := Subtype.ext (kindPart_add_kindPart ov x)
  right_inv p := by
    obtain ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ := p
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · funext d
      simp only [kindPart, Pi.add_apply]
      split_ifs with h
      · rw [hz.2 d (by simp [h]), add_zero]
      · rw [hy.2 d h]
    · funext d
      simp only [kindPart, Pi.add_apply]
      split_ifs with h
      · rw [hy.2 d (by simp [h]), zero_add]
      · rw [hz.2 d h]

section Finite

variable [Fintype H]

/-- The value of the sum of the squares of the differences `x d - x (ω d)` over all points `d`. -/
theorem sqForm_one_apply (ω : H → H) (x : H → ℝ) : sqForm ω 1 x = ∑ d, (x d - x (ω d)) ^ 2 := by
  rw [sqForm_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Pi.one_apply, one_mul]

theorem sqForm_one_nonneg (ω : H → H) (x : H → ℝ) : 0 ≤ sqForm ω 1 x := by
  rw [sqForm_one_apply]
  exact Finset.sum_nonneg fun d _ => sq_nonneg _

theorem sqForm_one_eq_zero_iff (ω : H → H) (x : H → ℝ) :
    sqForm ω 1 x = 0 ↔ ∀ d, x (ω d) = x d := by
  rw [sqForm_one_apply, Finset.sum_eq_zero_iff_of_nonneg fun d _ => sq_nonneg _]
  constructor
  · intro h d
    have := h d (Finset.mem_univ d)
    have h2 : x d - x (ω d) = 0 := by simpa using this
    linarith
  · intro h d _
    rw [h d, sub_self]
    simp

/-- The signature of the sum of squares on the functions of one kind. -/
theorem sig_sqForm_one_restrict (φ : Equiv.Perm H) (ω : H → H) (ov : H → Bool) (k : Bool) :
    sig ((sqForm ω 1).restrict (kindFunctions φ ov k)) =
      (finrank ℝ (kindFunctions φ ov k) : ℤ) - finrank ℝ (kindFixed φ ω ov k) := by
  have h := sig_of_nonneg ((sqForm ω 1).restrict (kindFunctions φ ov k))
    (fun x => sqForm_one_nonneg ω x)
    (Submodule.comap (kindFunctions φ ov k).subtype (kindFixed φ ω ov k)) (fun x => by
      rw [Submodule.mem_comap, restrict_apply, sqForm_one_eq_zero_iff]
      exact ⟨fun hx => hx.2, fun hx => ⟨x.2, hx⟩⟩)
  rw [h, (Submodule.comapSubtypeEquivOfLe (kindFixed_le φ ω ov k)).finrank_eq]

omit [Fintype H] in
/-- The functions of the two kinds that are invariant under `ω` form spaces of the same dimension:
composition with `ρ` carries one space onto the other. -/
theorem finrank_kindFixed_eq (φ ρ : Equiv.Perm H) (ω : H → H) (ov : H → Bool)
    (hωω : ∀ d, ω (ω d) = d) (hρ : ∀ d, ov (ρ d) = !ov d) (hρω : ∀ d, ρ (ω d) = ω (ρ d))
    (hρφ : ∀ d, ρ (φ d) = ω (φ.symm (ρ d))) :
    finrank ℝ (kindFixed φ ω ov true) = finrank ℝ (kindFixed φ ω ov false) := by
  have hinv : ∀ {x : H → ℝ}, (∀ d, x (φ d) = x d) → ∀ d, x (φ.symm d) = x d := by
    intro x hx d
    have := hx (φ.symm d)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  -- the relation read backwards
  have hρφ' : ∀ d, ρ.symm (φ d) = φ.symm (ρ.symm (ω d)) := by
    intro d
    have h1 := congrArg ω (hρφ (φ.symm (ρ.symm (ω d))))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hωω, hωω] at h1
    rw [Equiv.symm_apply_eq, ← Equiv.eq_symm_apply]
    exact h1
  have hρω' : ∀ d, ρ.symm (ω d) = ω (ρ.symm d) := by
    intro d
    apply ρ.injective
    rw [Equiv.apply_symm_apply, hρω, Equiv.apply_symm_apply]
  have hρ' : ∀ d, ov (ρ.symm d) = !ov d := by
    intro d
    have := hρ (ρ.symm d)
    rw [Equiv.apply_symm_apply] at this
    rw [this, Bool.not_not]
  have hmap : (kindFixed φ ω ov true).map (LinearEquiv.funCongrLeft ℝ ℝ ρ).toLinearMap =
      kindFixed φ ω ov false := by
    ext z
    constructor
    · rintro ⟨y, ⟨⟨hy1, hy2⟩, hy3⟩, rfl⟩
      refine ⟨⟨fun d => ?_, fun d hd => ?_⟩, fun d => ?_⟩
      · show y (ρ (φ d)) = y (ρ d)
        rw [hρφ, hy3, hinv hy1]
      · show y (ρ d) = 0
        refine hy2 _ ?_
        rw [hρ]
        cases h : ov d <;> simp_all
      · show y (ρ (ω d)) = y (ρ d)
        rw [hρω, hy3]
    · rintro ⟨⟨hz1, hz2⟩, hz3⟩
      refine ⟨fun d => z (ρ.symm d), ⟨⟨fun d => ?_, fun d hd => ?_⟩, fun d => ?_⟩, ?_⟩
      · show z (ρ.symm (φ d)) = z (ρ.symm d)
        rw [hρφ', hinv hz1, hρω', hz3]
      · show z (ρ.symm d) = 0
        refine hz2 _ ?_
        rw [hρ']
        cases h : ov d <;> simp_all
      · show z (ρ.symm (ω d)) = z (ρ.symm d)
        rw [hρω', hz3]
      · funext d
        show z (ρ.symm (ρ d)) = z d
        rw [Equiv.symm_apply_apply]
  rw [← hmap]
  exact (LinearEquiv.finrank_map_eq (LinearEquiv.funCongrLeft ℝ ℝ ρ) _).symm

/-- **Signature of a form split by two kinds of points.**  Let `φ` and the involution `ω` keep the
kind `ov` of a point and let `ρ` change it, with `ρ ∘ ω = ω ∘ ρ` and `ρ ∘ φ = ω ∘ φ⁻¹ ∘ ρ`.  A
quadratic form on the `φ`-invariant functions with values `∑ d, ± (x d - x (ω d)) ^ 2`, the sign
being `-` where `ov d = true` and `+` elsewhere, has signature
`dim (invariant functions on the points with ov = false) -
dim (invariant functions on the points with ov = true)`. -/
theorem sig_eq_finrank_sub_finrank (φ ρ : Equiv.Perm H) (ω : H → H) (ov : H → Bool)
    (hφ : ∀ d, ov (φ d) = ov d) (hω : ∀ d, ov (ω d) = ov d) (hωω : ∀ d, ω (ω d) = d)
    (hρ : ∀ d, ov (ρ d) = !ov d) (hρω : ∀ d, ρ (ω d) = ω (ρ d))
    (hρφ : ∀ d, ρ (φ d) = ω (φ.symm (ρ d))) (Q : QuadraticForm ℝ (invSpace φ))
    (hQ : ∀ x : invSpace φ, Q x =
      ∑ d, (if ov d then (-1 : ℝ) else 1) * ((x : H → ℝ) d - (x : H → ℝ) (ω d)) ^ 2) :
    sig Q = (finrank ℝ (kindFunctions φ ov false) : ℤ) - finrank ℝ (kindFunctions φ ov true) := by
  have key := sig_of_equiv_prod (kindSplit hφ) Q
    (-((sqForm ω 1).restrict (kindFunctions φ ov true)))
    ((sqForm ω 1).restrict (kindFunctions φ ov false)) (fun x => by
      rw [hQ]
      simp only [_root_.neg_apply, restrict_apply, sqForm_one_apply]
      rw [← sub_eq_neg_add, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      show _ = (kindPart ov false x d - kindPart ov false x (ω d)) ^ 2 -
        (kindPart ov true x d - kindPart ov true x (ω d)) ^ 2
      unfold kindPart
      rw [hω d]
      cases h : ov d <;> simp)
  rw [key, sig_neg, sig_sqForm_one_restrict, sig_sqForm_one_restrict,
    finrank_kindFixed_eq φ ρ ω ov hωω hρ hρω hρφ]
  ring

end Finite

end Goeritz
