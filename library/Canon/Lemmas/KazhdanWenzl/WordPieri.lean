/-
The Pieri system of the comodules of the quantum group of `SL_n`.
-/
import Canon.Lemmas.KazhdanWenzl.HeckeTowerPieri
import Canon.Lemmas.KazhdanWenzl.WordBlocks
import Canon.Lemmas.KazhdanWenzl.WordBraid
import Canon.Lemmas.KazhdanWenzl.WordEndomorphisms

/-!
# The Pieri system of the comodules of `O_q(SL_n)`

Let `q` be a unit of a field such that `q ^ 2` is admissible. The comodules of words over
`O_q(SL_n)`, with the action of the Hecke algebras with parameter `q ^ 2`, form a Hecke tower for
the vector comodule `V` (`QuantumGroup.OqSL.wordTower`). Hence the images of the idempotents of
the standard tableaux with at most `n` rows form a Pieri system for `V`, labelled by the Young
diagrams with at most `n` rows (`QuantumGroup.OqSL.wordPieri`).

* `QuantumGroup.OqSL.wordPieri_hom_eq_zero`: there are no nonzero morphisms between the objects
  of two levels that are not congruent modulo `n`.
* `QuantumGroup.OqSL.exists_iso_wordPieri_of_retract`: a simple comodule that is a retract of a
  comodule of words is isomorphic to an object of the Pieri system.
* `QuantumGroup.OqSL.wordPieriIncl`, `QuantumGroup.OqSL.wordPieriProj`: the object of a diagram
  is the image of the action of the diagonal matrix unit of a standard tableau of its shape on
  the comodule of words.
-/

universe u

namespace QuantumGroup

namespace OqSL

open CategoryTheory MonoidalCategory HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram
  KazhdanWenzl

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ) (ht : Admissible (q ^ 2))

/-- The Hecke tower of the comodules of words over `O_q(SL_n)`: the comodule of words of length
`m` is the `m`-th tensor power of the vector comodule, the Hecke algebra on `m` strands with the
parameter `q ^ 2` maps onto its endomorphisms, and an element acts by zero exactly when its
seminormal matrix vanishes on the tableaux with at most `n` rows. -/
noncomputable def wordTower : HeckeTower ht n (vectorComodule q n) where
  obj := wordComodule q n
  zeroIso := wordZeroIso q n
  succIso := wordSuccIso q n
  swap := fun m => (exists_iso_whiskerRight_comp q n m).choose
  π := heckeEnd q n
  π_incl := heckeEnd_incl q n
  π_swap := fun m => (exists_iso_whiskerRight_comp q n m).choose_spec
  π_surjective := heckeEnd_surjective q n ht
  π_eq_zero_iff := fun _ x => heckeEnd_eq_zero_iff q n ht x

/-- **The Pieri system of the vector comodule of `O_q(SL_n)`**, for `q ^ 2` admissible: the
objects are the images of the diagonal matrix units of standard tableaux on the comodules of
words, labelled by the Young diagrams with at most `n` rows, and tensoring with the vector
comodule on either side adds a box in all possible ways. -/
noncomputable def wordPieri :
    PieriSystem k (vectorComodule q n) (YDn n) (YDn.edge n) :=
  (wordTower q n ht).pieri

variable {n} {m : ℕ}

/-- The inclusion of the object of a diagram into the comodule of words. -/
noncomputable def wordPieriIncl (l : YDn n m) : (wordPieri q n ht).T m l ⟶ wordComodule q n m :=
  (wordTower q n ht).ι l

/-- The projection of the comodule of words onto the object of a diagram. -/
noncomputable def wordPieriProj (l : YDn n m) : wordComodule q n m ⟶ (wordPieri q n ht).T m l :=
  (wordTower q n ht).p l

@[reassoc (attr := simp)]
theorem wordPieriIncl_comp_wordPieriProj (l : YDn n m) :
    wordPieriIncl q ht l ≫ wordPieriProj q ht l = 𝟙 _ :=
  (wordTower q n ht).ι_p l

/-- The object of a diagram `l` is the image of the action of the diagonal matrix unit of the
chosen standard tableau of shape `l`. -/
@[reassoc]
theorem wordPieriProj_comp_wordPieriIncl (l : YDn n m) :
    wordPieriProj q ht l ≫ wordPieriIncl q ht l =
      heckeEnd q n m (matUnit ht (YDn.tab l) (YDn.tab l)) :=
  (wordTower q n ht).p_ι_eq_π l

/-- **Levels that are not congruent modulo `n` do not talk to each other.** -/
theorem wordPieri_hom_eq_zero {m' : ℕ} (hm : ¬ m ≡ m' [MOD n]) (l : YDn n m) (l' : YDn n m')
    (f : (wordPieri q n ht).T m l ⟶ (wordPieri q n ht).T m' l') : f = 0 := by
  have h := hom_wordComodule_eq_zero q n hm (wordPieriProj q ht l ≫ f ≫ wordPieriIncl q ht l')
  have hf : f = wordPieriIncl q ht l ≫ (wordPieriProj q ht l ≫ f ≫ wordPieriIncl q ht l') ≫
      wordPieriProj q ht l' := by
    simp
  rw [hf, h, Limits.zero_comp, Limits.comp_zero]

/-- A simple comodule that is a retract of the comodule of words of length `m` is isomorphic to
the object of a Young diagram with `m` boxes and at most `n` rows. -/
theorem exists_iso_wordPieri_of_retract {Y : FDComod k (OqSL k q n).1} [Simple Y]
    (s : Y ⟶ wordComodule q n m) (r : wordComodule q n m ⟶ Y) (hsr : s ≫ r = 𝟙 Y) :
    ∃ l : YDn n m, Nonempty (Y ≅ (wordPieri q n ht).T m l) :=
  (wordTower q n ht).exists_iso_T_of_retract s r hsr

end OqSL

end QuantumGroup
