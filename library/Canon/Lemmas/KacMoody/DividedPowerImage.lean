/-
The divided powers of the category `B` are the images of idempotents.
-/
import Canon.KacMoody.HalfDividedPower

/-!
# The divided power `E_s^(n)` is the image of the idempotent `b_n`

An object of the idempotent completion of the category `B` is isomorphic to the divided power
`KacMoody.B.dividedPowerE` exactly when the idempotent `b_n` of `E_s^n` splits through it.
-/

universe u w

open CategoryTheory CategoryTheory.Idempotents

/-- An object of the idempotent completion of a category is isomorphic to the object `(X, p)`
exactly when the idempotent `p` of `X` splits through it. -/
theorem CategoryTheory.Idempotents.Karoubi.nonempty_iso_iff {C : Type*} [Category C]
    (Y P : Karoubi C) :
    Nonempty (Y ≅ P) ↔ ∃ (i : Y ⟶ (toKaroubi C).obj P.X) (r : (toKaroubi C).obj P.X ⟶ Y),
      i ≫ r = 𝟙 Y ∧ r ≫ i = (toKaroubi C).map P.p := by
  let j : P ⟶ (toKaroubi C).obj P.X := P.decompId_i
  let q : (toKaroubi C).obj P.X ⟶ P := P.decompId_p
  have hj : j ≫ q = 𝟙 P := P.decompId.symm
  have hq : q ≫ j = (toKaroubi C).map P.p := P.decomp_p.symm
  constructor
  · rintro ⟨e⟩
    refine ⟨e.hom ≫ j, q ≫ e.inv, ?_, ?_⟩
    · rw [Category.assoc, reassoc_of% hj, e.hom_inv_id]
    · rw [Category.assoc, e.inv_hom_id_assoc, hq]
  · rintro ⟨i, r, h₁, h₂⟩
    refine ⟨⟨i ≫ q, j ≫ r, ?_, ?_⟩⟩
    · rw [Category.assoc, reassoc_of% hq, ← h₂, Category.assoc, reassoc_of% h₁, h₁]
    · rw [Category.assoc, reassoc_of% h₂, ← hq, Category.assoc, hj, Category.comp_id, hj]

namespace KacMoody.B

variable {I : Type u} (k : Type w) [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- **The divided power `E_s^(n)` is the image of `b_n`.** An object `Y` of the idempotent
completion of the category `B` is isomorphic to `KacMoody.B.dividedPowerE` exactly when it is the
image of the idempotent endomorphism `b_n` of `E_s^n`: there are arrows `i : Y ⟶ E_s^n` and
`r : E_s^n ⟶ Y` with `r ∘ i = 1` and `i ∘ r = b_n`. -/
theorem nonempty_iso_dividedPowerE_iff (s : I) (n : ℕ) (Y : Karoubi (obj k Q ⟶ obj k Q)) :
    Nonempty (Y ≅ dividedPowerE k Q s n) ↔
      ∃ (i : Y ⟶ (toKaroubi (obj k Q ⟶ obj k Q)).obj (power k Q s n))
        (r : (toKaroubi (obj k Q ⟶ obj k Q)).obj (power k Q s n) ⟶ Y),
        i ≫ r = 𝟙 Y ∧ r ≫ i = (toKaroubi (obj k Q ⟶ obj k Q)).map (divIdem k Q s n) :=
  Karoubi.nonempty_iso_iff Y (dividedPowerE k Q s n)

end KacMoody.B
