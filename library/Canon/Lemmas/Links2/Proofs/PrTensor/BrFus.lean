import Canon.BraidedDualizability.BrFus.Proofs.Closure

/-!
# The sub-4-category of braided fusion categories

The closure theorem for braided fusion categories builds a sub-4-category of the Morita 4-category
of braided tensor categories out of the braided fusion categories and the finite semisimple cells
between them.  It is the only sub-4-category that is `BrFus` in the official sense.

## Main results

* `Published2.Links.BrFus.isBrFus_iff_eq_brFus`
-/

universe u

open PrTensor

namespace Published2.Links.BrFus

open BraidedDualizability.Closure SubBrTens.IsBrFus

variable {k : Type u} [Field k]

/-- A sub-4-category is determined by its objects, 1-morphisms, 2-morphisms and 3-morphisms. -/
theorem subBrTens_ext {S T : SubBrTens k} (h₀ : ∀ X, S.obj X ↔ T.obj X)
    (h₁ : ∀ {A B : BrTensCat k} (C : CentralAlg A B), S.one C ↔ T.one C)
    (h₂ : ∀ {A B : BrTensCat k} {C D : CentralAlg A B} (M : CenteredBimod C D),
      S.two M ↔ T.two M)
    (h₃ : ∀ {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D} (f : M ⟶ N),
      S.three f ↔ T.three f) : S = T := by
  obtain ⟨o, a, b, c, _⟩ := S
  obtain ⟨o', a', b', c', _⟩ := T
  obtain rfl : o = o' := funext fun X => propext (h₀ X)
  obtain rfl : @a = @a' := by
    funext A B C
    exact propext (h₁ C)
  obtain rfl : @b = @b' := by
    funext A B C D M
    exact propext (h₂ M)
  obtain rfl : @c = @c' := by
    funext A B C D M N f
    exact propext (h₃ f)
  rfl

/-- In characteristic zero a sub-4-category of `BrTens` is `BrFus` in the official sense exactly
when it is the sub-4-category that the closure theorem builds. -/
theorem isBrFus_iff_eq_brFus [CharZero k] {S : SubBrTens k} : S.IsBrFus ↔ S = brFus k := by
  refine ⟨fun ⟨_, h₀, h₁, h₂, h₃⟩ => ?_, fun h => h ▸ isBrFus_brFus k⟩
  have e₁ : ∀ {A B : BrTensCat k} (C : CentralAlg A B), S.one C ↔ IsOneCell C := fun {A B} C =>
    ⟨fun h => ⟨(h₀ A).1 (S.obj_source h), (h₀ B).1 (S.obj_target h),
      (h₁ (X := ⟨A, S.obj_source h⟩) (Y := ⟨B, S.obj_target h⟩) C).1 h⟩,
      fun h => (h₁ (X := ⟨A, (h₀ A).2 h.1⟩) (Y := ⟨B, (h₀ B).2 h.2.1⟩) C).2 h.2.2⟩
  have e₂ : ∀ {A B : BrTensCat k} {C D : CentralAlg A B} (M : CenteredBimod C D),
      S.two M ↔ IsTwoCell M := fun {A B C D} M => by
    constructor
    · intro h
      have hC := S.one_source h
      have hD := S.one_target h
      exact ⟨(e₁ C).1 hC, (e₁ D).1 hD, (h₂ (X := ⟨A, S.obj_source hC⟩)
        (Y := ⟨B, S.obj_target hC⟩) (C := ⟨C, hC⟩) (D := ⟨D, hD⟩) M).1 h⟩
    · intro h
      have hC := (e₁ C).2 h.1
      have hD := (e₁ D).2 h.2.1
      exact (h₂ (X := ⟨A, S.obj_source hC⟩) (Y := ⟨B, S.obj_target hC⟩) (C := ⟨C, hC⟩)
        (D := ⟨D, hD⟩) M).2 h.2.2
  refine subBrTens_ext h₀ e₁ e₂ fun {A B C D M N} f => ?_
  constructor
  · intro h
    have hM := S.two_source h
    have hN := S.two_target h
    have hC := S.one_source hM
    exact ⟨(e₂ M).1 hM, (e₂ N).1 hN, (h₃ (X := ⟨A, S.obj_source hC⟩) (Y := ⟨B, S.obj_target hC⟩)
      (C := ⟨C, hC⟩) (D := ⟨D, S.one_target hM⟩) (M := ⟨M, hM⟩) (N := ⟨N, hN⟩) f).1 h⟩
  · intro h
    have hM := (e₂ M).2 h.1
    have hN := (e₂ N).2 h.2.1
    have hC := S.one_source hM
    exact (h₃ (X := ⟨A, S.obj_source hC⟩) (Y := ⟨B, S.obj_target hC⟩) (C := ⟨C, hC⟩)
      (D := ⟨D, S.one_target hM⟩) (M := ⟨M, hM⟩) (N := ⟨N, hN⟩) f).2 h.2.2

end Published2.Links.BrFus
