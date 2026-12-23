/-
The maps of a functor of tuples with one place inserted.
-/
import Canon.Lemmas.FoamCategories.Kirby.ColouredSlide
import Canon.Lemmas.FoamCategories.Kirby.SatelliteUniqueness.Lines
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OtherColours

/-!
# Tuples with one place inserted

A tuple of powers at the other places with a power inserted is the tuple of the inserted shifts
and numbers of strands, and generators at the other places are generators of that tuple.

## Main results

* `FoamCat.insertPowers_obj_obj`: the values.
* `FoamCat.insertPowers_obj_map_tupleGen`: generators at the other places.
-/

noncomputable section

open CategoryTheory

namespace FoamCat

open ShiftedDottedTL

variable {k : Type} [CommRing k] {n : ℕ} (i : Fin (n + 1)) {D : Type*} [Category D]
  (Φ : (Fin (n + 1) → ShiftedDottedTL k) ⥤ D)

/-- The inserted tuple. -/
theorem colourInsert_powerTuple (t : Fin n → ℤ) (μ : Fin n → ℕ) (x : ℤ) (N : ℕ) :
    (colourInsert i).obj ((otherPlaces _ i).obj (powerTuple k t μ), obj k x N) =
      powerTuple k (i.insertNth x t) (i.insertNth N μ) := by
  funext l
  rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨j, rfl⟩
  · simp [colourInsert_obj_self, powerTuple]
  · rw [colourInsert_obj_other i _ (Fin.succAbove_ne i j)]
    show powerTuple k t μ ((finSuccAboveEquiv i).symm ⟨i.succAbove j, _⟩) = _
    rw [show (finSuccAboveEquiv i).symm ⟨i.succAbove j, Fin.succAbove_ne i j⟩ = j from
      (Equiv.symm_apply_eq _).2 rfl]
    simp [powerTuple]

/-- The values at the inserted tuples. -/
theorem insertPowers_obj_obj (t : Fin n → ℤ) (μ : Fin n → ℕ) (x : ℤ) (N : ℕ) :
    ((insertPowers i Φ).obj (obj k x N)).obj ((otherPlaces _ i).obj (powerTuple k t μ)) =
      Φ.obj (powerTuple k (i.insertNth x t) (i.insertNth N μ)) :=
  congrArg Φ.obj (colourInsert_powerTuple i t μ x N)

/-- **A generator at another place.** -/
theorem insertPowers_obj_map_tupleGen (g : DottedTLGen) (t : Fin n → ℤ) (μ : Fin n → ℕ) (j : Fin n)
    (a b : ℕ) (hn : a + g.dom + b = μ j) (x : ℤ) (N : ℕ) :
    ((insertPowers i Φ).obj (obj k x N)).map ((otherPlaces _ i).map (tupleGen g t μ j a b hn)) =
      eqToHom (insertPowers_obj_obj i Φ t μ x N) ≫
        Φ.map (genAt (t := i.insertNth x t)
          (t' := i.insertNth x (Function.update t j (t j - g.degree)))
          (m := i.insertNth N μ) (m' := i.insertNth N (Function.update μ j (a + g.cod + b)))
          (i.succAbove j) g a b (by simpa using hn) (by simp) (by simp) (fun l hl => by
            rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨j', rfl⟩
            · simp
            · have : j' ≠ j := fun e => hl (e ▸ rfl)
              simp [this])) ≫
      eqToHom (insertPowers_obj_obj i Φ (Function.update t j (t j - g.degree))
        (Function.update μ j (a + g.cod + b)) x N).symm := by
  have e : (colourInsert i).map (Prod.mkHom ((otherPlaces _ i).map (tupleGen g t μ j a b hn))
      (𝟙 (obj k x N))) = eqToHom (colourInsert_powerTuple i t μ x N) ≫
        genAt (t := i.insertNth x t) (t' := i.insertNth x (Function.update t j (t j - g.degree)))
          (m := i.insertNth N μ) (m' := i.insertNth N (Function.update μ j (a + g.cod + b)))
          (i.succAbove j) g a b (by simpa using hn) (by simp) (by simp) (fun l hl => by
            rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨j', rfl⟩
            · simp
            · have : j' ≠ j := fun e => hl (e ▸ rfl)
              simp [this]) ≫
        eqToHom (colourInsert_powerTuple i (Function.update t j (t j - g.degree))
          (Function.update μ j (a + g.cod + b)) x N).symm := by
    funext l
    erw [Pi.comp_apply, Pi.comp_apply, eqToHom_pi_apply, eqToHom_pi_apply]
    rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨j', rfl⟩
    · rw [colourInsert_map_self, genAt_other _ g a b _ _ _ _ (Fin.succAbove_ne _ j).symm]
      erw [Category.id_comp]
      exact (eqToHom_trans _ _).trans
        ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)).symm
    · rw [colourInsert_map_other i _ (Fin.succAbove_ne i j')]
      have e : (finSuccAboveEquiv i).symm ⟨i.succAbove j', Fin.succAbove_ne i j'⟩ = j' :=
        (Equiv.symm_apply_eq _).2 rfl
      show eqToHom _ ≫ tupleGen g t μ j a b hn
        ((finSuccAboveEquiv i).symm ⟨i.succAbove j', Fin.succAbove_ne i j'⟩) ≫ eqToHom _ = _
      rcases eq_or_ne j' j with rfl | hne
      · rw [genAt_self, tupleGen, dif_pos e]
        simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
        rw [eqToHom_comp_iff, comp_eqToHom_iff]
        simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
        exact (eqToHom_gen_eqToHom g a b _ _ _ hn _ _ _ _).symm
      · rw [genAt_other _ g a b _ _ _ _ fun h => hne (Fin.succAbove_right_injective h), tupleGen,
          dif_neg fun h => hne (e.symm.trans h)]
        simp only [eqToHom_trans]
  refine (congrArg Φ.map e).trans ?_
  simp only [Functor.map_comp, eqToHom_map]
  rfl

end FoamCat

end
