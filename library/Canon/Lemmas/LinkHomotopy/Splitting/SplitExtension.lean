/-
Iterated semidirect products of reduced free groups as iterated split extensions.
-/
import Canon.Knot.DiscStringLink.Splitting
import Mathlib.GroupTheory.GroupExtension.Basic

/-!
# Iterated semidirect products as split extensions

Habegger and Lin obtain the string links on `m + 1` strings, up to link homotopy, from those on `m`
strings by a split extension whose kernel is the reduced free group on `m` letters. Being an
iterated semidirect product of reduced free groups says just this, one step at a time.

## Main results

* `LinkHomotopy.isIteratedReducedFreeSemidirect_succ_iff`: the step as a split extension.
-/

namespace LinkHomotopy

/-- A group is an iterated semidirect product of the reduced free groups on fewer than `m + 1`
letters exactly when it is a split extension, by the reduced free group on `m` letters, of such a
product of those on fewer than `m` letters. -/
theorem isIteratedReducedFreeSemidirect_succ_iff {m : ℕ} {G : Type} [Group G] :
    IsIteratedReducedFreeSemidirect (m + 1) G ↔
      ∃ (Q : Type) (_ : Group Q) (S : GroupExtension (ReducedFreeGroup (Fin m)) G Q),
        Nonempty S.Splitting ∧ IsIteratedReducedFreeSemidirect m Q := by
  constructor
  · rintro ⟨Q, hQ, φ, h, ⟨e⟩⟩
    refine ⟨Q, hQ,
      { inl := e.symm.toMonoidHom.comp SemidirectProduct.inl
        rightHom := SemidirectProduct.rightHom.comp e.toMonoidHom
        inl_injective := e.symm.injective.comp SemidirectProduct.inl_injective
        range_inl_eq_ker_rightHom := ?_
        rightHom_surjective := SemidirectProduct.rightHom_surjective.comp e.surjective },
      ⟨⟨e.symm.toMonoidHom.comp SemidirectProduct.inr, fun q => ?_⟩⟩, h⟩
    · ext g
      have := SetLike.ext_iff.1 (SemidirectProduct.range_inl_eq_ker_rightHom (φ := φ)) (e g)
      simpa [MonoidHom.mem_ker, MonoidHom.mem_range, e.symm_apply_eq] using this
    · simp
  · rintro ⟨Q, hQ, S, ⟨s⟩, h⟩
    exact ⟨Q, hQ, s.conjAct, h, ⟨s.semidirectProductMulEquiv.symm⟩⟩

end LinkHomotopy
