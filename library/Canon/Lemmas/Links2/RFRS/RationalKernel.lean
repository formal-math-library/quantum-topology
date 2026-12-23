import Canon.Published2.RFRS
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Data.Real.Basic

/-!
# The common kernel of the real characters

The kernel `Published2.RFRS.rationalKernel G` of the map from a group `G` to its abelianization
modulo torsion is the common kernel of the real characters of `G`.
-/

namespace Published2.Links.RFRS

open Published2.RFRS

/-- The kernel of the map from a group to its abelianization modulo torsion consists of the elements
that all real characters kill. -/
theorem mem_rationalKernel_iff {G : Type*} [Group G] {x : G} :
    x ∈ rationalKernel G ↔ ∀ f : G →* Multiplicative ℝ, f x = 1 := by
  have h : x ∈ rationalKernel G ↔ IsOfFinOrder (Abelianization.of x) :=
    QuotientGroup.eq_one_iff _
  rw [h]
  constructor
  · intro hx f
    obtain ⟨n, hn, hx⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
    have h1 : n • (f x).toAdd = 0 := by
      rw [← toAdd_pow, ← Abelianization.lift_apply_of f x, ← map_pow, hx, map_one, toAdd_one]
    exact Multiplicative.toAdd.injective ((smul_eq_zero.1 h1).resolve_left hn.ne')
  · intro hf
    by_contra hx
    let a : Additive (Abelianization G) := .ofMul (Abelianization.of x)
    have ha : Function.Injective (zmultiplesHom _ a) := by
      refine (injective_iff_map_eq_zero _).2 fun n hn => ?_
      by_contra h0
      exact hx (isOfFinOrder_iff_zpow_eq_one.2 ⟨n, h0, hn⟩)
    obtain ⟨g, hg⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom _ ha
      (Int.castAddHom ℝ)
    have h1 : g a = 1 := by simpa using DFunLike.congr_fun hg 1
    have h0 : g a = 0 := hf ((AddMonoidHom.toMultiplicativeRight g).comp Abelianization.of)
    exact one_ne_zero (h1.symm.trans h0)

/-- A homomorphism maps the kernels of the characters to each other. -/
theorem map_mem_rationalKernel {G H : Type*} [Group G] [Group H] (φ : G →* H) {x : G}
    (hx : x ∈ rationalKernel G) : φ x ∈ rationalKernel H :=
  mem_rationalKernel_iff.2 fun f => mem_rationalKernel_iff.1 hx (f.comp φ)

end Published2.Links.RFRS
