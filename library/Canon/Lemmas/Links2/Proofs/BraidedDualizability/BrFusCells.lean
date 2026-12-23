/-
The cells of the Morita 4-category of braided fusion categories.
-/
import Canon.BraidedDualizability.BrFus.Proofs.Closure

/-!
# The cells of the Morita 4-category of braided fusion categories

The proofs describe the 1-, 2- and 3-morphisms of `BrFus` together with their sources and targets.
These are exactly the cells of every sub-4-category that is officially `BrFus`.

## Main results

* `Published2.Links.BrFus.one_iff`
* `Published2.Links.BrFus.two_iff`
* `Published2.Links.BrFus.three_iff`
-/

open CategoryTheory PrTensor BraidedDualizability

universe u

namespace Published2.Links.BrFus

variable {k : Type u} [Field k] {S : SubBrTens k} {A B : BrTensCat k}

/-- **The 1-morphisms.**  A central algebra is a 1-morphism of the official `BrFus` if and only if
it is one for the proofs. -/
theorem one_iff (h : S.IsBrFus) (C : CentralAlg A B) : S.one C ↔ Closure.IsOneCell C := by
  constructor
  · intro hC
    have hA := S.obj_source hC
    have hB := S.obj_target hC
    exact ⟨(h.2.1 A).1 hA, (h.2.1 B).1 hB, (h.2.2.1 (X := ⟨A, hA⟩) (Y := ⟨B, hB⟩) C).1 hC⟩
  · rintro ⟨hA, hB, hC⟩
    exact (h.2.2.1 (X := ⟨A, (h.2.1 A).2 hA⟩) (Y := ⟨B, (h.2.1 B).2 hB⟩) C).2 hC

/-- **The 2-morphisms.**  A centered bimodule category is a 2-morphism of the official `BrFus` if
and only if it is one for the proofs. -/
theorem two_iff (h : S.IsBrFus) {C D : CentralAlg A B} (M : CenteredBimod C D) :
    S.two M ↔ Closure.IsTwoCell M := by
  constructor
  · intro hM
    have hC := S.one_source hM
    have hD := S.one_target hM
    exact ⟨(one_iff h C).1 hC, (one_iff h D).1 hD,
      (h.2.2.2.1 (X := ⟨A, S.obj_source hC⟩) (Y := ⟨B, S.obj_target hC⟩) (C := ⟨C, hC⟩)
        (D := ⟨D, hD⟩) M).1 hM⟩
  · rintro ⟨hC, hD, hM⟩
    have hC' := (one_iff h C).2 hC
    exact (h.2.2.2.1 (X := ⟨A, S.obj_source hC'⟩) (Y := ⟨B, S.obj_target hC'⟩) (C := ⟨C, hC'⟩)
      (D := ⟨D, (one_iff h D).2 hD⟩) M).2 hM

/-- **The 3-morphisms.**  A centered bimodule functor is a 3-morphism of the official `BrFus` if
and only if it is one for the proofs. -/
theorem three_iff (h : S.IsBrFus) {C D : CentralAlg A B} {M N : CenteredBimod C D} (f : M ⟶ N) :
    S.three f ↔ Closure.IsThreeCell f := by
  constructor
  · intro hf
    have hM := S.two_source hf
    have hN := S.two_target hf
    have hC := S.one_source hM
    exact ⟨(two_iff h M).1 hM, (two_iff h N).1 hN,
      (h.2.2.2.2 (X := ⟨A, S.obj_source hC⟩) (Y := ⟨B, S.obj_target hC⟩) (C := ⟨C, hC⟩)
        (D := ⟨D, S.one_target hM⟩) (M := ⟨M, hM⟩) (N := ⟨N, hN⟩) f).1 hf⟩
  · rintro ⟨hM, hN, hf⟩
    have hM' := (two_iff h M).2 hM
    have hC := S.one_source hM'
    exact (h.2.2.2.2 (X := ⟨A, S.obj_source hC⟩) (Y := ⟨B, S.obj_target hC⟩) (C := ⟨C, hC⟩)
      (D := ⟨D, S.one_target hM'⟩) (M := ⟨M, hM'⟩) (N := ⟨N, (two_iff h N).2 hN⟩) f).2 hf

end Published2.Links.BrFus
