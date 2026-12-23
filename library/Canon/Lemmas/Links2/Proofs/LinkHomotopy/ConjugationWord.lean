/-
The relation words of the proofs about link homotopy and the official words of the pure braid group.
-/
import Canon.Lemmas.Braid.Magnus.LowerCentral
import Canon.Lemmas.LinkHomotopy.Decide.RelationWord
import Canon.Lemmas.Links2.Proofs.LinkHomotopy.PureBraidGenerators
import Canon.Published2.PureBraid.ConjugationWord

/-!
# Relation words

Up to link homotopy the proofs write the conjugate of a chord generator by another one as a word in
the generators of one strand.  The official conjugation relations of the pure braid group give the
word of the conjugate by the inverse.  So the two words describe mutually inverse substitutions.

## Main results

* `Published2.Links.LinkHomotopy.inv_mul_gen_mul`: the official words up to link homotopy.
* `Published2.Links.LinkHomotopy.lift_conjWord`: the words of the proofs invert the official ones.
-/

open LinkHomotopy Braid Braid.PureBraidGroup

noncomputable section

namespace Published2.Links.LinkHomotopy

variable {n : ℕ}

/-- The official conjugation relations, in the pure braid group. -/
theorem inv_mul_pureA_mul {r s i j : Fin n} (hrs : r < s) (hsj : s < j) (hij : i < j) :
    (pureA r s)⁻¹ * pureA i j * pureA r s =
      FreeGroup.lift (fun k => pureA k j) (Published2.PureBraid.conjWord r s i) := by
  refine Subtype.ext ?_
  have h : ∀ k, (pureA k j : BraidGroup n) = A k j := fun k => rfl
  change (A r s)⁻¹ * A i j * A r s = _
  rcases lt_trichotomy i s with his | rfl | hsi
  · rcases lt_trichotomy i r with hir | rfl | hri
    · rw [inv_mul_A_mul_of_nested hir hrs hsj, Published2.PureBraid.conjWord, if_neg his.ne,
        if_neg hir.ne, if_neg fun h => h.1.not_gt hir, FreeGroup.lift_apply_of, h]
    · rw [inv_mul_A_left_mul hrs hsj, Published2.PureBraid.conjWord, if_neg hrs.ne, if_pos rfl]
      simp [h]
    · rw [inv_mul_A_mid_mul hri his hsj, Published2.PureBraid.conjWord, if_neg his.ne,
        if_neg hri.ne', if_pos ⟨hri, his⟩]
      simp [h]
  · rw [inv_mul_A_right_mul hrs hsj, Published2.PureBraid.conjWord, if_pos rfl]
    simp [h]
  · rw [inv_mul_A_mul_of_lt hrs hsi hij, Published2.PureBraid.conjWord, if_neg hsi.ne',
      if_neg (hrs.trans hsi).ne', if_neg fun h => h.2.not_gt hsi, FreeGroup.lift_apply_of, h]

/-- The value of an official word depends on the values of the three strands only. -/
theorem lift_conjWord_congr {ι G : Type*} [LinearOrder ι] [Group G] {f g : ι → G} {r s i : ι}
    (hr : f r = g r) (hs : f s = g s) (hi : f i = g i) :
    FreeGroup.lift f (Published2.PureBraid.conjWord r s i) =
      FreeGroup.lift g (Published2.PureBraid.conjWord r s i) := by
  rw [Published2.PureBraid.conjWord]
  split_ifs <;> simp [hr, hs, hi]

/-- The official generators of the pure braid group give the chord generators. -/
theorem exists_pureBraidHom (n : ℕ) : ∃ ψ : ↥(PureBraidGroup n) →* ConfigClass (stdPoints n),
    ∀ s t, s ≠ t → ψ (pureA s t) = gen (stdPoints n) t s := by
  obtain ⟨Ψ, h⟩ := ChordLoop.exists_mulEquiv n
  refine ⟨(BraidClass.braidClass (stdPoints n)).comp Ψ.toMonoidHom, fun s t hst => ?_⟩
  rw [ChordLoop.pureA_symm]
  exact h t s hst.symm

/-- **The official words in the group of the proofs**: for strands `k < j < m` and `l < m`, the
official word is the conjugate of the chord generator of `m` and `l` by the inverse of the one of
`j` and `k`. -/
theorem inv_mul_gen_mul {j k m l : Fin n} (hk : k < j) (hj : j < m) (hl : l < m) :
    (gen (stdPoints n) j k)⁻¹ * gen (stdPoints n) m l * gen (stdPoints n) j k =
      FreeGroup.lift (gen (stdPoints n) m) (Published2.PureBraid.conjWord k j l) := by
  obtain ⟨ψ, hψ⟩ := exists_pureBraidHom n
  have h := congrArg ψ (inv_mul_pureA_mul hk hj hl)
  rw [map_mul, map_mul, map_inv, hψ _ _ hk.ne, hψ _ _ hl.ne] at h
  rw [h, ← MonoidHom.comp_apply]
  have h1 : ψ.comp (FreeGroup.lift fun i => pureA i m) = FreeGroup.lift fun i => ψ (pureA i m) :=
    FreeGroup.ext_hom _ _ (by simp)
  rw [h1]
  exact lift_conjWord_congr (hψ _ _ (hk.trans hj).ne) (hψ _ _ hj.ne) (hψ _ _ hl.ne)

/-- **The relation words of the proofs are the official words for the opposite conjugation**: for
strands `k < j < m` and `l < m`, substituting the official words for the letters of the word of the
proofs gives the generator of `m` and `l` back. -/
theorem lift_conjWord {j k m l : Fin n} (hk : k < j) (hj : j < m) (hl : l < m) :
    FreeGroup.lift (gen (stdPoints n) m) (FreeGroup.lift (Published2.PureBraid.conjWord k j)
      (wordValue (fun _ i => FreeGroup.of i) (_root_.LinkHomotopy.conjWord j k m l))) =
        gen (stdPoints n) m l := by
  obtain ⟨hrow, hval⟩ := conjWord_spec hk hj hl
  have h : ∀ a i : Fin n, (∃ r, ((a : ℕ), (i : ℕ), r) ∈ _root_.LinkHomotopy.conjWord j k m l) →
      FreeGroup.lift (gen (stdPoints n) m) (FreeGroup.lift (Published2.PureBraid.conjWord k j)
        (FreeGroup.of i)) = MulAut.conj (gen (stdPoints n) j k)⁻¹ (gen (stdPoints n) a i) := by
    rintro a i ⟨r, hr⟩
    obtain ⟨ha, hi⟩ := hrow _ hr
    obtain rfl : a = m := Fin.ext ha
    rw [FreeGroup.lift_apply_of, ← inv_mul_gen_mul hk hj hi, MulAut.conj_apply, inv_inv]
  rw [← MonoidHom.comp_apply, map_wordValue]
  refine (wordValue_congr _ h).trans
    ((map_wordValue _ (MulAut.conj (gen (stdPoints n) j k)⁻¹).toMonoidHom _).symm.trans ?_)
  rw [← hval]
  simp [mul_assoc]

end Published2.Links.LinkHomotopy
