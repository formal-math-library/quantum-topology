import Canon.LinearAlgebra.MaslovIndex
import Canon.Other.Proofs.Algebra.Symplectic.MaslovIndex
import Canon.Published3.LinearAlgebra.MaslovForm

/-!
# The form behind the Maslov index of a triple

The Maslov form of three subspaces `A`, `B`, `C` is a bilinear form on `C ∩ (A + B)`, defined when
`ω` vanishes on `A` and on `B` (`Published3.maslovForm`). The Maslov index is computed from a
quadratic form on the pairs `(a, b)` in `A × B` with `a + b` in `C`, defined for all subspaces. Some
proofs take its value to be `ω b a` (`Canon.maslovForm`), the definition of the index takes
`ω b (a + b)` (`LinearMap.BilinForm.maslovForm`).

## Main results

* `Published3.Links.maslovForm_comp_maslovSum`: the form of the proofs is the pull-back of the
  bilinear form along the surjective map `(a, b) ↦ a + b`.
* `Published3.Links.maslovSpace_eq`: the two spaces of pairs are equal.
* `Published3.Links.maslovForm_eq`: the two quadratic forms on the pairs are equal when `ω` is
  alternating.
* `Published3.Links.maslovForm_eq_iff`: they are equal exactly when `ω b b = 0` for the second
  components `b` of the pairs.
* `Published3.Links.maslovForm_mul_ne`: they differ for the product of real numbers.
-/

namespace Published3.Links

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
  {A B C : Submodule ℝ V}

/-! ### The bilinear form -/

/-- The map `(a, b) ↦ a + b` from the pairs in `A × B` with sum in `C` to `C ∩ (A + B)`. -/
def maslovSum (A B C : Submodule ℝ V) :
    Canon.maslovSpace A B C →ₗ[ℝ] Published3.maslovSpace A B C :=
  ((LinearMap.fst ℝ V V + LinearMap.snd ℝ V V).comp (Canon.maslovSpace A B C).subtype).codRestrict _
    fun x => ⟨x.2.2, Submodule.add_mem_sup x.2.1.1 x.2.1.2⟩

/-- Every vector of `C ∩ (A + B)` is the sum of a pair. -/
theorem maslovSum_surjective : Function.Surjective (maslovSum A B C) := by
  rintro ⟨v, hC, hv⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  exact ⟨⟨(a, b), ⟨ha, hb⟩, hC⟩, rfl⟩

/-- **The Maslov form.** If `ω` vanishes on `A` and on `B`, the form `(a, b) ↦ ω b a` is the
pull-back of the bilinear form on `C ∩ (A + B)` along `(a, b) ↦ a + b`. -/
theorem maslovForm_comp_maslovSum (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0) :
    (Published3.maslovForm ω hA hB C).toQuadraticMap.comp (maslovSum A B C) =
      Canon.maslovForm ω A B C := by
  refine QuadraticMap.ext fun x => ?_
  have h := (exists_sub_mem (maslovSum A B C x)).choose_spec
  have hx : (maslovSum A B C x : V) - x.1.2 ∈ A := by
    have : (maslovSum A B C x : V) - x.1.2 = x.1.1 := add_sub_cancel_right _ _
    exact this ▸ x.2.1.1
  have e : Published3.maslovForm ω hA hB C (maslovSum A B C x) (maslovSum A B C x) =
      ω x.1.2 (x.1.1 + x.1.2) :=
    apply_eq_of_sub_mem hA hB h.1 h.2 x.2.1.2 hx (maslovSum A B C x).2.2
  exact e.trans (by rw [map_add, hB _ x.2.1.2 _ x.2.1.2, add_zero]; rfl)

/-! ### The quadratic forms on the pairs -/

/-- **The pairs.** Both versions are the pairs in `A × B` whose sum is in `C`. -/
theorem maslovSpace_eq (A B C : Submodule ℝ V) :
    Canon.maslovSpace A B C = LinearMap.BilinForm.maslovDomain A B C :=
  rfl

/-- The form of the index exceeds the form of the proofs by `ω b b`. -/
theorem maslovForm_apply_eq (x : LinearMap.BilinForm.maslovDomain A B C) :
    ω.maslovForm A B C x = Canon.maslovForm ω A B C x + ω x.1.2 x.1.2 :=
  map_add (ω x.1.2) x.1.1 x.1.2

/-- The two forms are equal exactly when `ω b b = 0` for the second components `b` of the pairs on
which they are defined. -/
theorem maslovForm_eq_iff :
    Canon.maslovForm ω A B C = ω.maslovForm A B C ↔
      ∀ x : LinearMap.BilinForm.maslovDomain A B C, ω x.1.2 x.1.2 = 0 := by
  refine ⟨fun h x => ?_, fun h => QuadraticMap.ext fun x => ?_⟩
  · have := maslovForm_apply_eq (ω := ω) x
    rw [← h] at this
    exact left_eq_add.1 this
  · exact (left_eq_add.2 (h x)).trans (maslovForm_apply_eq x).symm

/-- For an alternating form `ω` the form `(a, b) ↦ ω b a` is the form `(a, b) ↦ ω b (a + b)`. -/
theorem maslovForm_eq (hω : ω.IsAlt) (A B C : Submodule ℝ V) :
    Canon.maslovForm ω A B C = ω.maslovForm A B C :=
  maslovForm_eq_iff.2 fun x => hω x.1.2

/-- For the product of real numbers, which is not alternating, and three copies of the line the two
forms differ: at the pair `(0, 1)` they are `0` and `1`. -/
theorem maslovForm_mul_ne :
    Canon.maslovForm (LinearMap.mul ℝ ℝ) ⊤ ⊤ ⊤ ≠
      LinearMap.BilinForm.maslovForm (LinearMap.mul ℝ ℝ) ⊤ ⊤ ⊤ := fun h =>
  one_ne_zero (α := ℝ) ((mul_one (1 : ℝ)).symm.trans
    (maslovForm_eq_iff.1 h ⟨(0, 1), ⟨trivial, trivial⟩, trivial⟩))

end Published3.Links
