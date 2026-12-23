import Canon.FoamCategories.Kirby.DottedTemperleyLieb

/-!
# Vanishing morphisms of the dotted Temperley–Lieb category

Every diagram keeps the parity of the number of strands and has an even degree that is not
negative. So there are no nonzero morphisms between powers of different parity, or of an odd or
negative degree.

## Main results

* `FoamCat.ShiftedDottedTL.eq_zero_of_parity`, `FoamCat.ShiftedDottedTL.eq_zero_of_degree`.
-/

namespace FoamCat

open CategoryTheory PresentedBicategory

variable {k : Type} [CommRing k]

/-- The degree of a diagram is even and not negative. -/
theorem DottedTLGen.layersDeg_spec (d : List (Layer Unit DottedTLGen)) :
    Even (layersDeg DottedTLGen.degree d) ∧ 0 ≤ layersDeg DottedTLGen.degree d := by
  induction d with
  | nil => exact ⟨⟨0, rfl⟩, le_rfl⟩
  | cons l d ih =>
    rw [layersDeg_cons]
    have h : Even l.2.1.degree ∧ 0 ≤ l.2.1.degree := by
      rcases l.2.1 with _ | b
      · exact ⟨⟨1, rfl⟩, Int.le_of_lt two_pos⟩
      · cases b <;> exact ⟨⟨0, rfl⟩, le_rfl⟩
    exact ⟨h.1.add ih.1, add_nonneg h.2 ih.2⟩

/-- A diagram keeps the parity of the number of strands. -/
theorem DottedTL.isDiag_parity : ∀ (d : List (Layer Unit DottedTLGen)) (x y : List Unit),
    IsDiag (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ()) DottedTL.source DottedTL.target
      () x y d → x.length % 2 = y.length % 2
  | [], _, _, h => congrArg (fun w => List.length w % 2) h
  | (u, g, v) :: d, _, _, ⟨_, _, hx, h⟩ => by
    refine Eq.trans ?_ (isDiag_parity d _ _ h)
    subst hx
    rcases g with _ | b
    · rfl
    · cases b <;> simp [DottedTL.source, DottedTL.target, DottedTL.word, DottedTLGen.dom,
        DottedTLGen.cod] <;> omega

/-- A morphism of an odd or negative degree vanishes. -/
theorem ShiftedDottedTL.eq_zero_of_degree {t s : ℤ} {n m : ℕ} (h : Odd (t - s) ∨ t - s < 0)
    (f : ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k s m) : f = 0 := by
  obtain ⟨c, hc, hcn, hη⟩ := (mem_grading_deg_iff _ _).1 f.2
  have h0 : PreCell.homogeneousPart (L := Unit) k DottedTLGen.degree (t - s) = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨he, hn⟩ := DottedTLGen.layersDeg_spec d
    rw [hd] at he hn
    rcases h with h | h
    · exact absurd he (Int.not_even_iff_odd.2 h)
    · exact absurd hn (not_le.2 h)
  rw [h0, Submodule.mem_bot] at hcn
  subst hcn
  exact Subtype.ext hη.symm

/-- There are no morphisms between powers of different parity. -/
theorem ShiftedDottedTL.eq_zero_of_parity {t s : ℤ} {n m : ℕ} (h : n % 2 ≠ m % 2)
    (f : ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k s m) : f = 0 := by
  obtain ⟨c, hc, hη⟩ := PresentedBicategory.exists_cell f.1
  have h0 : c = 0 := by
    have hbot : cells k (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ()) DottedTL.source
        DottedTL.target () (DottedTL.obj k n).1 (DottedTL.obj k m).1 = ⊥ := by
      refine Submodule.span_eq_bot.2 ?_
      rintro _ ⟨d, hd, rfl⟩
      exact absurd (DottedTL.isDiag_parity d _ _ hd)
        (by simpa [DottedTL.obj, DottedTL.word] using h)
    exact (Submodule.mem_bot k).1 (hbot ▸ hc)
  subst h0
  exact Subtype.ext (hη.trans (cell_zero _ _))

end FoamCat
