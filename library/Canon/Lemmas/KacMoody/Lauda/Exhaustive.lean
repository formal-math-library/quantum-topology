/-
Every 1-morphism of the idempotent completion of the 2-category of Khovanov and Lauda for `sl₂`
is a retract of a finite direct sum of candidates.
-/
import Canon.Lemmas.KacMoody.Lauda.Family
import Canon.Lemmas.KacMoody.Lauda.WordRetract

/-!
# Every 1-morphism for `sl₂` is a retract of a sum of candidates

For the 2-category of Khovanov and Lauda for `sl₂` over a commutative ring `k`, every object of
the category `KacMoody.Sl2.Cat k n m` of 1-morphisms from the weight `n` to the weight `m` of the
idempotent completion is a retract of a finite direct sum of the 1-morphisms
`E^(a) F^(b) 1_n {s}` (`KacMoody.Sl2.isSumRetract_candEF`), and also of a finite direct sum of
the 1-morphisms `F^(b) E^(a) 1_n {s}` (`KacMoody.Sl2.isSumRetract_candFE`), for every `n` and
`m`. These are the cases of the two orders of the signs of `KacMoody.U.isSumRetract_divObj`.
-/

universe w

open CategoryTheory CategoryTheory.Bicategory

namespace KacMoody.Sl2

attribute [local instance] KacMoody.Sl2.grading KacMoody.Sl2.hasBinaryBiproducts

variable {k : Type w} [CommRing k]

/-- Every object of the category of 1-morphisms from `n` to `m` of the idempotent completion
of `U` for `sl₂` is a retract of a finite direct sum of 1-morphisms `E^(a) F^(b) 1_n {s}`. -/
theorem isSumRetract_candEF (n m : ℤ) (P : Cat k n m) : IsSumRetract (candEF n m) P := by
  refine (U.isSumRetract_divObj k root coroot qmat bubble cartan coroot_root qmat_self
    qmat_homogeneous 0 1 (-1) (by decide) n m P).mono ?_
  rintro ⟨⟨a, b, s⟩, hp⟩
  exact IsSumRetract.of_mem (candEF n m) ⟨(a, b, s), (wtDiv_EF a b n).symm.trans hp⟩

/-- Every object of the category of 1-morphisms from `n` to `m` of the idempotent completion
of `U` for `sl₂` is a retract of a finite direct sum of 1-morphisms `F^(b) E^(a) 1_n {s}`. -/
theorem isSumRetract_candFE (n m : ℤ) (P : Cat k n m) : IsSumRetract (candFE n m) P := by
  refine (U.isSumRetract_divObj k root coroot qmat bubble cartan coroot_root qmat_self
    qmat_homogeneous 0 (-1) 1 (by decide) n m P).mono ?_
  rintro ⟨⟨b, a, s⟩, hp⟩
  exact IsSumRetract.of_mem (candFE n m) ⟨(a, b, s), (wtDiv_FE a b n).symm.trans hp⟩

end KacMoody.Sl2
