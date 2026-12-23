/-
Plane webs moved up by some rows.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Drawing
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWebColouring

/-!
# Heights moved up

The heights of a plane web and of its pigments are moved up by some rows. Of a ladder the first rows
move above the ladder.

* `FoamCat.Sl2.raise`: the heights moved up.
* `FoamCat.Sl2.Shows.raise`: the ladder below the first rows.
-/

open PresentedBicategory GlFoam GlFoam.Brick

noncomputable section

namespace FoamCat.Sl2

variable {m N : ℕ} {ℓ : Labels m} {H : ℤ × ℤ →₀ ℤ}

/-- The heights `H` moved up by `k` rows. -/
def raise (k : ℤ) (H : ℤ × ℤ →₀ ℤ) : ℤ × ℤ →₀ ℤ :=
  H.equivMapDomain ((Equiv.refl ℤ).prodCongr (Equiv.subRight k))

/-- The heights moved up. -/
theorem raise_apply (k : ℤ) (H : ℤ × ℤ →₀ ℤ) (i j : ℤ) : raise k H (i, j) = H (i, j + k) := rfl

/-- The changes of heights moved up. -/
theorem jump_raise (k : ℤ) (H : ℤ × ℤ →₀ ℤ) (i j : ℤ) (r : Fin 3) :
    jump (raise k H) ((i, j), r) = jump H ((i, j + k), r) := by
  fin_cases r <;> simp [jump, leftBrick, rightBrick, raise_apply] <;> ring_nf

/-- The heights of the pigments are moved up. -/
theorem isHeightFamily_raise (k : ℤ) {b : Fin N → ℤ × ℤ →₀ ℤ} (hb : IsHeightFamily H b) :
    IsHeightFamily (raise k H) fun x => raise k (b x) := by
  refine ⟨Finsupp.ext fun ⟨i, j⟩ => ?_, ?_⟩
  · simp only [Finsupp.finsetSum_apply, raise_apply, ← hb.1]
  · rintro x ⟨⟨i, j⟩, r⟩
    simpa only [jump_raise] using hb.2 x ((i, j + k), r)

/-- The first rows of a ladder are moved above it. -/
theorem Shows.raise {u w : Rows m} (h : Shows ℓ (u ++ w) H) : Shows ℓ w (raise u.length H) := by
  intro j hj
  obtain ⟨ℓ', h', e⟩ := h (u.length + j) (by simpa using hj)
  obtain ⟨_, -, e₀⟩ := h u.length (by simp)
  refine ⟨ℓ', by rwa [List.drop_length_add_append] at h', fun i hi => ?_⟩
  have h₀ := e₀ 0 (Nat.zero_le _)
  have h₁ := e i hi
  rw [Sl2.raise_apply, Sl2.raise_apply]
  simp_all [add_comm]

end FoamCat.Sl2
