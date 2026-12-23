import Canon.Lemmas.Garside.ArtinEmbedding
import Canon.Published3.Braid.WordComplement

/-!
# Complements and positive equivalence

A complement assigns a word to every pair of letters, the empty word to equal letters. Two words are
positively equivalent when they represent the same element of the monoid that it presents. The proofs
work with bare functions `f : S → S → List S` and the congruence `Garside.equivCon f` instead of the
structure `Published3.WordComplement`. The value of such a function at equal letters plays no role
for the congruence, so a function may be replaced by the complement that agrees with it off the
diagonal.

## Main results

* `Published.Links.Complement.artinComplement_word`: Artin's presentation of the braid monoid has
  one complement.
* `Published.Links.Complement.equivCon_eq_ker`: every function generates the congruence of its
  complement.
* `Published.Links.Complement.equivCon_word`: a complement generates one congruence.
-/

namespace Published.Links.Complement

/-- `Garside.artinCompl m` is `Published3.artinComplement` for the Coxeter matrix of type `A` with
`m` letters, which belongs to the braid monoid on `m + 1` strands: both complements assign the same
word to any two letters. -/
theorem artinComplement_word (m : ℕ) (i j : Fin m) :
    (Published3.artinComplement (CoxeterMatrix.A m)).word i j =
      FreeMonoid.ofList (Garside.artinCompl m i j) := by
  simp only [Published3.artinComplement, Garside.artinCompl, Garside.slCompl, CoxeterMatrix.A,
    Matrix.of_apply]
  congr 1
  by_cases h : i = j
  · simp [h, CoxeterMatrix.alternatingWordFrom]
  · by_cases h' : Garside.finAdj m i j
    · rw [if_neg h, if_pos (Or.symm h'), if_neg h, if_pos h']
      rfl
    · rw [if_neg h, if_neg fun h'' => h' (Or.symm h''), if_neg h, if_neg h']
      rfl

variable {S : Type*}

open Classical in
/-- The complement that agrees with a given function on pairs of different letters. -/
noncomputable def ofFun (f : S → S → List S) : Published3.WordComplement S where
  word x y := if x = y then 1 else FreeMonoid.ofList (f x y)
  word_self _ := if_pos rfl

/-- A complement is recovered from its words. -/
theorem ofFun_word (f : Published3.WordComplement S) :
    ofFun (fun x y => FreeMonoid.toList (f.word x y)) = f := by
  obtain ⟨w, hw⟩ := f
  simp only [ofFun, Published3.WordComplement.mk.injEq]
  funext x y
  split_ifs with h
  · rw [h, hw]
  · rfl

/-- `Garside.equivCon f` is the congruence of the monoid presented by the complement that agrees with
`f` on pairs of different letters: the values of `f` at equal letters do not matter for it. -/
theorem equivCon_eq_ker (f : S → S → List S) :
    Garside.equivCon f = Con.ker (ofFun f).wordClass := by
  ext u v
  refine (Garside.mk_eq_mk_iff_equiv (f := f) (rels := (ofFun f).relation) ?_ ?_ u v).symm
  · rintro _ _ ⟨x, y, rfl, rfl⟩
    by_cases h : x = y
    · rw [h]
      exact .refl _
    · simpa [ofFun, h, Ne.symm h] using Complemented.equiv_rel f x y
  · intro a b
    by_cases h : a = b
    · rw [h]
      exact (conGen _).refl _
    · exact ConGen.Rel.of _ _ ⟨a, b, by simp [ofFun, h], by simp [ofFun, Ne.symm h]⟩

/-- For a complement `f`, two words are related by the congruence `Garside.equivCon` of its words
exactly when they represent the same element of the monoid that `f` presents. -/
theorem equivCon_word (f : Published3.WordComplement S) :
    Garside.equivCon (fun x y => FreeMonoid.toList (f.word x y)) = Con.ker f.wordClass := by
  rw [equivCon_eq_ker, ofFun_word]

end Published.Links.Complement
