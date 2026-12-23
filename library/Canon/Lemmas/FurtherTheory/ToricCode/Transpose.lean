import Canon.Lemmas.TensorCat.VecG.Rigid

/-!
# Transposes in graded vector spaces

* `FurtherTheory.mat_rightAdjointMate`: in `Vec_G^ω` the transpose of a morphism, for the right
  duals, has the transposed matrix.
-/

universe u v

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG

namespace FurtherTheory

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The transpose of a morphism, for the right duals, has the transposed matrix. -/
theorem mat_rightAdjointMate {X Y : VecG k ω} (f : X ⟶ Y) (b : Y.ι) (a : X.ι) :
    mat (X := VecG.dual Y) (Y := VecG.dual X) (fᘁ) b a = mat f a b := by
  set t : VecG.dual Y ⟶ VecG.dual X := fᘁ with ht
  by_cases hd : X.deg a = Y.deg b
  · have h : t ▷ X ≫ ev X = VecG.dual Y ◁ f ≫ ev Y := rightAdjointMate_comp_evaluation f
    have h' : mat (t ▷ X ≫ ev X) (b, a) PUnit.unit =
        mat (VecG.dual Y ◁ f ≫ ev Y) (b, a) PUnit.unit := by rw [h]
    rw [mat_comp_apply, mat_comp_apply] at h'
    have hL : ∑ q : X.ι × X.ι, mat (t ▷ X) (b, a) q * mat (ev X) q PUnit.unit =
        mat t b a * (evScalar ω (X.deg a) : k) := by
      rw [Finset.sum_eq_single (a, a)]
      · rw [mat_whiskerRight, mat_ev, if_pos rfl, if_pos rfl]
      · rintro ⟨q1, q2⟩ _ hq
        rw [mat_whiskerRight, mat_ev]
        by_cases h1 : a = q2
        · by_cases h2 : q1 = q2
          · exact absurd (by rw [h2, ← h1]) hq
          · simp [h2]
        · simp [h1]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hR : ∑ q : Y.ι × Y.ι, mat (VecG.dual Y ◁ f) (b, a) q * mat (ev Y) q PUnit.unit =
        mat f a b * (evScalar ω (Y.deg b) : k) := by
      rw [Finset.sum_eq_single (b, b)]
      · rw [mat_whiskerLeft, mat_ev, if_pos rfl, if_pos rfl]
      · rintro ⟨q1, q2⟩ _ hq
        rw [mat_whiskerLeft, mat_ev]
        by_cases h1 : b = q1
        · by_cases h2 : q1 = q2
          · exact absurd (by rw [← h2, ← h1]) hq
          · simp [h2]
        · simp [h1]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have h'' := hL.symm.trans (h'.trans hR)
    rw [hd] at h''
    exact (Units.mul_left_inj _).1 h''
  · rw [mat_eq_zero f hd]
    exact mat_eq_zero t fun h => hd (inv_injective h).symm

end FurtherTheory
