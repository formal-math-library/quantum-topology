import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.EntrySum
import Canon.Lemmas.TensorCat.VecG.Unitary
import Canon.TensorCat.OrthonormalFamily

/-!
# Frames of basis vectors for graded vector spaces

For the vector spaces graded by a group the basis vectors of trivial degree are an orthonormal frame
of the morphisms from the unit object.

## Main results

* `FurtherNotions.LevinWen.exists_groupFrame`: these frames.
-/

namespace FurtherNotions.LevinWen

open CategoryTheory MonoidalCategory TensorCat FurtherTheory.StringNet
open scoped Classical

variable {G : Type} [Group G]

/-- A morphism from the unit is its row of entries in the degree of the unit. -/
noncomputable def unitRowEquiv (W : TrivialVecG ℂ G) :
    (𝟙_ (TrivialVecG ℂ G) ⟶ W) ≃ₗ[ℂ] ({p : W.ι // W.deg p = 1} → ℂ) where
  toFun f p := VecG.mat f PUnit.unit p.1
  invFun g := VecG.ofMat (fun _ p => if h : W.deg p = 1 then g ⟨p, h⟩ else 0)
    fun _ _ h => dif_neg (Ne.symm h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := VecG.hom_ext fun u p => by
    change (if h : W.deg p = 1 then VecG.mat f PUnit.unit p else 0) = VecG.mat f u p
    split_ifs with h
    · rfl
    · exact (VecG.mat_eq_zero f (Ne.symm h)).symm
  right_inv g := funext fun p => dif_pos p.2

variable (G) in
/-- **Frames of basis vectors.** They are orthonormal, and have the entry `1` in every line. -/
theorem exists_groupFrame : ∃ B : {B : ∀ W : TrivialVecG ℂ G,
    Fin (Module.finrank ℂ (𝟙_ _ ⟶ W)) → (𝟙_ _ ⟶ W) // ∀ W, IsOrthonormalFamily (B W)},
    ∀ W i, IsLine W → entrySum (B.1 W i) = 1 := by
  let e : ∀ W : TrivialVecG ℂ G, Fin (Module.finrank ℂ (𝟙_ (TrivialVecG ℂ G) ⟶ W)) ≃
      {p : W.ι // W.deg p = 1} := fun W => (Fintype.equivFinOfCardEq
    ((Module.finrank_pi ℂ).symm.trans (unitRowEquiv W).finrank_eq.symm)).symm
  let B : ∀ W : TrivialVecG ℂ G, Fin (Module.finrank ℂ (𝟙_ (TrivialVecG ℂ G) ⟶ W)) →
      (𝟙_ (TrivialVecG ℂ G) ⟶ W) := fun W i => (unitRowEquiv W).symm (Pi.single (e W i) 1)
  have hB : ∀ W i p, VecG.mat (B W i) PUnit.unit p = if p = (e W i).1 then 1 else 0 := by
    intro W i p
    change (if h : W.deg p = 1 then (Pi.single (e W i) 1 : _ → ℂ) ⟨p, h⟩ else 0) = _
    split_ifs with h hp hp
    · subst hp
      exact Pi.single_eq_same _ _
    · exact Pi.single_eq_of_ne (fun he => hp (congrArg Subtype.val he)) _
    · exact absurd (hp ▸ (e W i).2) h
    · rfl
  refine ⟨⟨B, fun W i j => ?_⟩, fun W i hW => ?_⟩
  · apply VecG.hom_ext
    rintro ⟨⟩ ⟨⟩
    rw [VecG.mat_comp_apply]
    change ∑ p, VecG.mat (B W i) PUnit.unit p * Star.star (VecG.mat (B W j) PUnit.unit p) = _
    simp only [hB, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Subtype.val_inj, EmbeddingLike.apply_eq_iff_eq, apply_ite (Star.star : ℂ → ℂ), star_one,
      star_zero]
    rcases eq_or_ne i j with rfl | h
    · rw [if_pos rfl, if_pos rfl]
      exact (VecG.mat_id_apply_self _ _).symm
    · rw [if_neg h, if_neg h]
      rfl
  · obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.1 hW
    change ∑ u : PUnit, ∑ p, VecG.mat (B W i) u p = 1
    simp only [Fintype.sum_unique, Fintype.sum_eq_single a fun p hp => absurd (ha p) hp]
    exact (hB W i a).trans (if_pos (ha _).symm)

end FurtherNotions.LevinWen
