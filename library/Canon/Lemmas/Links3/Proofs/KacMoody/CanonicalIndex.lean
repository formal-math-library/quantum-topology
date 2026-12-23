/-
The 1-morphisms of the indices of the canonical basis, and the divided powers of `sl₂`.
-/
import Canon.KacMoody.CanonicalObjects
import Canon.Lemmas.KacMoody.CanonicalObjects
import Canon.Lemmas.KacMoody.Lauda.CanonicalShift

/-!
# The 1-morphisms of the canonical basis

Over the integers, the 1-morphism that the proof of the classification of the indecomposables
attaches to the index `(b, a, n)` and a shift `s` is the shift by `s` of the 1-morphism of the
triple `(a, b, n)`.  The divided powers of the proof are the divided powers of the 2-category for
the datum of `sl₂`.

## Main results

* `Published3.Links.exists_idxObj_iso`
* `Published3.Links.divPow_eq_dividedPower`
-/

open CategoryTheory KacMoody KacMoody.Sl2Completion

namespace Published3.Links

attribute [local instance] degree

/-- **The 1-morphism of an index** of the canonical basis is the shifted 1-morphism of its
triple. -/
theorem exists_idxObj_iso (a b : ℕ) (n s : ℤ) : ∃ R : Hom ℤ n (n + 2 * a - 2 * b),
    Sl2.idxObj ℤ (b, a, n) s = ⟨n, n + 2 * a - 2 * b, R⟩ ∧
      Nonempty (R ≅ (shiftBy ℤ n _ s).obj (canonicalObject ℤ a b n)) := by
  rcases le_or_gt n ((b : ℤ) - a) with h | h
  · refine ⟨_, Sl2.idxObj_of_le (k := ℤ) h s, ?_⟩
    obtain ⟨e⟩ : Nonempty (powEF ℤ a b n ≅
        Sl2.candEF (k := ℤ) n (n + 2 * a - 2 * b) ⟨(a, b, 0), rfl⟩) :=
      Sl2.nonempty_karComp_dividedPower (k := ℤ) 1 (-1) a b n _ _ _ _ _
    obtain ⟨e'⟩ := Sl2.nonempty_shift_divObj (k := ℤ) _ n (n + 2 * a - 2 * b)
      (Sl2.wtDiv_EF a b n) 0 s
    rw [zero_add] at e'
    rw [show canonicalObject ℤ a b n = powEF ℤ a b n from if_pos h]
    exact ⟨e'.symm ≪≫ (shiftBy ℤ n _ s).mapIso e.symm⟩
  · refine ⟨_, Sl2.idxObj_of_lt (k := ℤ) h s, ?_⟩
    obtain ⟨e⟩ : Nonempty (powFE ℤ a b n ≅
        Sl2.candFE (k := ℤ) n (n + 2 * a - 2 * b) ⟨(a, b, 0), rfl⟩) :=
      Sl2.nonempty_karComp_dividedPower (k := ℤ) (-1) 1 b a n _ _ _ _ _
    obtain ⟨e'⟩ := Sl2.nonempty_shift_divObj (k := ℤ) _ n (n + 2 * a - 2 * b)
      (Sl2.wtDiv_FE a b n) 0 s
    rw [zero_add] at e'
    rw [show canonicalObject ℤ a b n = powFE ℤ a b n from if_neg (not_le.2 h)]
    exact ⟨e'.symm ≪≫ (shiftBy ℤ n _ s).mapIso e.symm⟩

/-- **The divided powers** of the proof are those of the 2-category for the datum of `sl₂`. -/
theorem divPow_eq_dividedPower (w : List (ℤˣ × Fin 1 × ℕ)) (n m : ℤ)
    (h : n + QuantumGroup.Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) w = m) :
    Sl2.divPow ℤ w n m h =
      U.dividedPower ℤ (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
        (fun _ _ => 1) datum (fun _ _ => rfl) (fun _ => rfl)
        (fun i j hij => absurd (Subsingleton.elim i j) hij) w n m h :=
  rfl

end Published3.Links
