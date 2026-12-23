/-
A dotted cup at one component as a birth followed by a dot.
-/
import Canon.Lemmas.FoamCategories.Kirby.CablingTuples
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.Colimit

/-!
# A dotted cup as a cup and a dot

Among the cables, the dotted cup at a component is the cup to the right of its strands followed by
the dot on the last of them, the two generators whose values a cabling functor prescribes.

## Main results

* `FoamCat.KirbyColour.raiseAt_eq_cupAt_dotAt`.
-/

noncomputable section

open CategoryTheory

namespace FoamCat.KirbyColour

variable {n : ℕ} {k : Type} [Field k]

/-- The shift and numbers of strands after a dotted cup. -/
theorem powers_addPair_eq (m r : Fin n → ℕ) (l : Fin n) :
    powers k ((fun i => -((m i + 2 * r i : ℕ) : ℤ)) - Pi.single l 2)
        (addPair (fun i => m i + 2 * r i) l) =
      cablePowers k m (Function.update r l (r l + 1)) := by
  funext i
  rcases eq_or_ne i l with rfl | hi
  · simp [powers, cablePowers, addPair, mul_add]
    exact congrArg₂ (ShiftedDottedTL.obj k) (by ring) (by ring)
  · simp [powers, cablePowers, addPair, hi]

/-- A dotted cup under other names of the numbers of strands. -/
theorem dottedCup_renamed {t s s' : ℤ} {N b c M : ℕ} {Y : ShiftedDottedTL k} (hb : b = 0)
    (hc : c = 0) (hM : M = N + 2) (hs : s = s') (h : t - s' = 2)
    (e₁ : ShiftedDottedTL.obj k t N = ShiftedDottedTL.obj k t N)
    (e₂ : ShiftedDottedTL.obj k s' (N + 2) = Y) (e₃ : ShiftedDottedTL.obj k s M = Y)
    (p₁ : N + DottedTLGen.cup.dom + b = N) (p₂ : N + DottedTLGen.cup.cod + b = M)
    (p₃ : DottedTLGen.cup.degree = t - t) (q₁ : N + 1 + DottedTLGen.dot.dom + c = M)
    (q₂ : N + 1 + DottedTLGen.dot.cod + c = M) (q₃ : DottedTLGen.dot.degree = t - s) :
    eqToHom e₁ ≫ ShiftedDottedTL.dottedCup N h ≫ eqToHom e₂ =
      ShiftedDottedTL.gen (k := k) .cup N b p₁ p₂ p₃ ≫
        ShiftedDottedTL.gen (t := t) (s := s) .dot (N + 1) c q₁ q₂ q₃ ≫ eqToHom e₃ := by
  subst hb hc hM hs e₂
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, Category.comp_id]
  rfl

/-- **A dotted cup is a cup and a dot.** -/
theorem raiseAt_eq_cupAt_dotAt (m r : Fin n → ℕ) (l : Fin n) :
    raiseAt (k := k) m r (Function.update r l (r l + 1)) l rfl =
      cupAt (k := k) (fun i => -((m i + 2 * r i : ℕ) : ℤ)) (fun i => m i + 2 * r i) l
          (m l + 2 * r l) le_rfl ≫
        dotAt (k := k) _ (addPair (fun i => m i + 2 * r i) l)
          ⟨l, ⟨m l + 2 * r l + 1, by simp [addPair]⟩⟩ ≫
          eqToHom (powers_addPair_eq m r l) := by
  funext i
  refine Eq.trans ?_ (congrArg (fun x => cupAt _ _ l _ _ i ≫ dotAt _ _ _ i ≫ x)
    (eqToHom_component (powers_addPair_eq m r l) i).symm)
  rcases eq_or_ne i l with rfl | hi
  · simp only [raiseAt, cupAt, dotAt, dif_pos, eqToHom_refl]
    exact dottedCup_renamed (by omega) (by simp [addPair]) (by simp [addPair])
      (by simp; ring) _ rfl _ _ _ _ _ _ _ _
  · simp only [raiseAt, cupAt, dotAt, dif_neg hi, eqToHom_trans]

end FoamCat.KirbyColour

end
