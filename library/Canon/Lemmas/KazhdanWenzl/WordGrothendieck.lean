import Canon.Lemmas.Hecke.Seminormal.AdmissibleField
import Canon.Lemmas.KazhdanWenzl.GrothendieckComparison
import Canon.Lemmas.KazhdanWenzl.IsTensor
import Canon.Lemmas.KazhdanWenzl.WordColumn
import Canon.Lemmas.KazhdanWenzl.WordPieriLR
import Canon.Lemmas.KazhdanWenzl.WordSemisimple

/-!
# The Grothendieck ring of the comodules of `O_q(SL_n)` does not depend on `q`

Let `k` be an algebraically closed field of characteristic zero and `q` a unit of `k` such that
`q ^ 2` is admissible (`q` is not a root of unity, or `q ^ 2 = 1`). The simple comodules of
`O_q(SL_n)` are the objects of the Pieri system of the vector comodule, labelled by the Young
diagrams with at most `n` rows; adding a column of `n` cells to a diagram does not change the
comodule, and tensor products decompose by the Littlewood–Richardson numbers. None of this
involves `q`, so that the Grothendieck rings for two such parameters are isomorphic, by an
isomorphism that matches the classes of the simple comodules.

* `QuantumGroup.OqSL.exists_ringEquiv_grothendieckRing_of_admissible`: the isomorphism for two
  parameters, matching the classes of the comodules of equal Young diagrams.
* `QuantumGroup.OqSL.exists_ringEquiv_grothendieckRing`: the Grothendieck ring of the comodules
  of `O_q(SL_n)` is that of the comodules of `O(SL_n)`, the case `q = 1`, with the same set of
  classes of simple objects.
-/

universe u

namespace QuantumGroup

namespace OqSL

open CategoryTheory MonoidalCategory TensorCat HeckeAlgebraB HeckeAlgebraB.ContentRep KazhdanWenzl

variable {k : Type u} [Field k]

/-- Every simple comodule of `O_q(SL_n)`, for `q ^ 2` admissible, is isomorphic to the object of
a Young diagram with at most `n` rows in the Pieri system of the vector comodule. -/
theorem exists_iso_wordPieri_of_simple (q : kˣ) (n : ℕ) (ht : Admissible (q ^ 2))
    (Z : FDComod k (OqSL k q n).1) (hZ : Simple Z) :
    ∃ (m : ℕ) (l : YDn n m), Nonempty (Z ≅ (wordPieri q n ht).T m l) := by
  obtain ⟨m, i, r, hir⟩ := exists_retract_wordComodule q n ht Z
  obtain ⟨l, hl⟩ := exists_iso_wordPieri_of_retract q ht i r hir
  exact ⟨m, l, hl⟩

variable [IsAlgClosed k] [CharZero k] (n : ℕ) [NeZero n]

/-- **The Grothendieck rings of the comodules of `O_q(SL_n)` for two admissible parameters.**
Over an algebraically closed field of characteristic zero, for units `q` and `q'` whose squares
are admissible, there is a ring isomorphism between the Grothendieck rings of the categories of
finite-dimensional comodules of `O_q(SL_n)` and of `O_{q'}(SL_n)` that maps the class of the
simple comodule of a Young diagram with at most `n` rows to the class of the simple comodule of
the same diagram, and the set of classes of simple objects onto the set of classes of simple
objects. -/
theorem exists_ringEquiv_grothendieckRing_of_admissible (q q' : kˣ) (ht : Admissible (q ^ 2))
    (ht' : Admissible (q' ^ 2)) :
    ∃ i : GrothendieckRing (FDComod k (OqSL k q n).1) ≃+*
        GrothendieckRing (FDComod k (OqSL k q' n).1),
      (∀ (m : ℕ) (l : YDn n m), i (GrothendieckRing.mk ((wordPieri q n ht).T m l)) =
        GrothendieckRing.mk ((wordPieri q' n ht').T m l)) ∧
      i '' GrothendieckRing.simpleClasses (FDComod k (OqSL k q n).1) =
        GrothendieckRing.simpleClasses (FDComod k (OqSL k q' n).1) := by
  have := isTensor (k := k) q n
  have := isSemisimple_fdComod q n ht
  have := isTensor (k := k) q' n
  have := isSemisimple_fdComod q' n ht'
  exact PieriSystem.exists_ringEquiv_of_addColumn k (wordPieri q n ht) (wordPieri q' n ht')
    ((wordPieri q n ht).simple_T) ((wordPieri q' n ht').simple_T)
    (exists_iso_wordPieri_of_simple q n ht) (exists_iso_wordPieri_of_simple q' n ht')
    (fun _ l => nonempty_iso_wordPieri_addColumn q ht l)
    (fun _ l => nonempty_iso_wordPieri_addColumn q' ht' l)
    (fun l l' f hm => wordPieri_hom_eq_zero q ht hm l l' f)
    (fun l l' f hm => wordPieri_hom_eq_zero q' ht' hm l l' f)
    lrNumber (fun _ _ l μ => mk_wordPieri_tensor q ht l μ)
    (fun _ _ l μ => mk_wordPieri_tensor q' ht' l μ)

/-- **The Grothendieck ring of the comodules of `O_q(SL_n)` is that of `SL_n`.** Over an
algebraically closed field of characteristic zero, for a unit `q` whose square is admissible,
there is a ring isomorphism from the Grothendieck ring of the category of finite-dimensional
comodules of `O(SL_n)`, the case `q = 1`, onto that of `O_q(SL_n)` which maps the set of classes
of simple objects onto the set of classes of simple objects. -/
theorem exists_ringEquiv_grothendieckRing (q : kˣ) (ht : Admissible (q ^ 2)) :
    ∃ i : GrothendieckRing (FDComod k (OqSL k 1 n).1) ≃+*
        GrothendieckRing (FDComod k (OqSL k q n).1),
      i '' GrothendieckRing.simpleClasses (FDComod k (OqSL k 1 n).1) =
        GrothendieckRing.simpleClasses (FDComod k (OqSL k q n).1) := by
  obtain ⟨i, -, hi⟩ := exists_ringEquiv_grothendieckRing_of_admissible n (1 : kˣ) q
    (admissible_sq_of_sq_eq_one 1 (one_pow 2)) ht
  exact ⟨i, hi⟩

end OqSL

end QuantumGroup
