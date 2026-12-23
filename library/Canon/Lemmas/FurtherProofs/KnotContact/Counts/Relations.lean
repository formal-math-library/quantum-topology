/-
Counts of discs whose signs cancel give differentials and chain maps.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Derivation
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Relations between counts of discs

The ends of the moduli spaces of discs of dimension one give relations: for each letter and each
word a sum of signs over broken discs with this word is zero.  Then the derivation given by a count
of discs squares to zero, and the map given by a count of discs of a cobordism respects such
derivations.

## Main definitions

* `KnotContact.substMap`: the product of classes with elements of the algebra between them.

## Main results

* `KnotContact.wordHom_alternatingWord`, `KnotContact.wordDer_alternatingWord`: maps and derivations
  on the word of a disc.
* `KnotContact.DiscCount.wordDer_value_eq_zero`: differentials.
* `KnotContact.DiscCount.wordHom_value_eq`: chain maps.
-/

noncomputable section

namespace KnotContact

variable {R : Type} [CommRing R] {X Y : Type}

/-- The product `β 0 v 0 β 1 ⋯ v (m - 1) β m` of the classes `β` and the elements `v`, as a
multilinear map of `v`. -/
def substMap {m : ℕ} (β : Fin (m + 1) → Multiplicative (ℤ × ℤ)) :
    MultilinearMap R (fun _ : Fin m => WordAlgebra R X) (WordAlgebra R X) :=
  (LinearMap.mulLeft R (MonoidAlgebra.of R _ (Monoid.Coprod.inl (β 0)))).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin R m (WordAlgebra R X)).compLinearMap fun i =>
      LinearMap.mulRight R (MonoidAlgebra.of R _ (Monoid.Coprod.inl (β i.succ))))

/-- The product of classes and elements as a product over a list. -/
theorem substMap_apply {m : ℕ} (β : Fin (m + 1) → Multiplicative (ℤ × ℤ))
    (v : Fin m → WordAlgebra R X) :
    substMap β v = MonoidAlgebra.of R _ (Monoid.Coprod.inl (β 0)) *
      (List.ofFn fun i => v i * MonoidAlgebra.of R _ (Monoid.Coprod.inl (β i.succ))).prod :=
  rfl

/-- The product of no elements. -/
theorem substMap_zero (β : Fin 1 → Multiplicative (ℤ × ℤ)) (v : Fin 0 → WordAlgebra R X) :
    substMap β v = MonoidAlgebra.of R _ (Monoid.Coprod.inl (β 0)) := by
  simp only [substMap_apply, List.ofFn_zero, List.prod_nil, mul_one]

/-- The first element of a product. -/
theorem substMap_succ {m : ℕ} (β : Fin (m + 2) → Multiplicative (ℤ × ℤ))
    (v : Fin (m + 1) → WordAlgebra R X) :
    substMap β v = MonoidAlgebra.of R _ (Monoid.Coprod.inl (β 0)) *
      (v 0 * substMap (Fin.tail β) (Fin.tail v)) := by
  simp only [substMap_apply, List.ofFn_succ, List.prod_cons, mul_assoc]
  rfl

/-- The product of words is a word. -/
theorem substMap_of {m : ℕ} (β : Fin (m + 1) → Multiplicative (ℤ × ℤ)) (v : Fin m → ChordWord X) :
    substMap β (fun i => MonoidAlgebra.of R _ (v i)) = MonoidAlgebra.of R _ (substWord β v) := by
  simp only [substMap_apply, substWord, map_mul, map_list_prod, List.map_ofFn, Function.comp_def]

/-- The value of a map of algebras of words on the word of a disc. -/
theorem wordHom_alternatingWord (f : X → WordAlgebra R Y) {m : ℕ}
    (β : Fin (m + 1) → Multiplicative (ℤ × ℤ)) (b : Fin m → X) :
    wordHom f (MonoidAlgebra.of R _ (alternatingWord β b)) = substMap β fun i => f (b i) := by
  rw [← substWord_chordLetter, ← substMap_of]
  simp only [substMap_apply, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, wordHom_inl,
    wordHom_chordLetter]

/-- The value of a derivation on the word of a disc. -/
theorem wordDer_alternatingWord (deg : X → ℕ) (d : X → WordAlgebra R X) {m : ℕ}
    (β : Fin (m + 1) → Multiplicative (ℤ × ℤ)) (b : Fin m → X) :
    wordDer deg d (MonoidAlgebra.of R _ (alternatingWord β b)) =
      ∑ j, (-1 : R) ^ (∑ i with i < j, deg (b i)) • substMap β
        (Function.update (fun i => MonoidAlgebra.of R _ (chordLetter (b i))) j (d (b j))) := by
  rw [← substWord_chordLetter, ← substMap_of]
  induction m with
  | zero => rw [substMap_zero, wordDer_inl, Finset.univ_eq_empty, Finset.sum_empty]
  | succ m ih =>
    have h0 : ∑ i : Fin (m + 1) with i < 0, deg (b i) = 0 := by simp
    have hs (j : Fin m) : ∑ i : Fin (m + 1) with i < j.succ, deg (b i) =
        deg (b 0) + ∑ i with i < j, deg (b i.succ) := by
      simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.succ_pos, if_true,
        Fin.succ_lt_succ_iff]
    rw [substMap_succ, wordDer_mul, wordDer_inl, zero_mul, add_zero, wordParity_inl, wordDer_mul,
      wordDer_chordLetter, wordParity_chordLetter, Fin.sum_univ_succ, h0, pow_zero, one_smul,
      mul_add, add_comm]
    congr 1
    · rw [substMap_succ, Function.update_self]
      rfl
    · refine (congrArg (fun a => _ * (_ * a)) (ih (Fin.tail β) (Fin.tail b))).trans ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hs, substMap_succ, pow_add, Function.update_of_ne (Fin.succ_ne_zero j).symm,
        Fin.tail_update_succ, mul_smul_comm, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        smul_smul, mul_comm ((-1 : R) ^ deg (b 0))]
      rfl

namespace DiscCount

/-- The derivation of a count of discs on the value of another count. -/
theorem wordDer_value_eq_sum (F : DiscCount R X Y) (C : DiscCount R Y Y) (deg : Y → ℕ) (c : X) :
    wordDer deg C.value (F.value c) = ∑ u : F.disc c, ∑ j : Fin (F.arity u),
      ∑ E : C.disc (F.chord u j), (F.letterSign deg u j * F.coeff u * C.coeff E) •
        MonoidAlgebra.of R _ (F.wordWith u j (C.word E)) := by
  rw [value, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul, word, wordDer_alternatingWord, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [value, MultilinearMap.map_update_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [MultilinearMap.map_update_smul, smul_smul, smul_smul, wordWith, ← substMap_of, letterSign,
    mul_comm (F.coeff u)]
  congr 2
  exact (Function.comp_update (MonoidAlgebra.of R _) (fun i => chordLetter (F.chord u i)) j _).symm

/-- The map of a count of discs on the value of another count. -/
theorem wordHom_value_eq_sum {X' : Type} (C : DiscCount R X' X) (F : DiscCount R X Y) (c : X') :
    wordHom F.value (C.value c) = ∑ D : C.disc c, ∑ E : ∀ j : Fin (C.arity D), F.disc (C.chord D j),
      (C.coeff D * ∏ j, F.coeff (E j)) •
        MonoidAlgebra.of R _ (substWord (C.arc D) fun j => F.word (E j)) := by
  rw [value, map_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [map_smul, word, wordHom_alternatingWord]
  simp only [value, MultilinearMap.map_sum, Finset.smul_sum, MultilinearMap.map_smul_univ,
    smul_smul, substMap_of]

/-- **Signs that cancel over each word give a differential.** -/
theorem wordDer_value_eq_zero [DecidableEq (ChordWord X)] (C : DiscCount R X X) (deg : X → ℕ)
    (h : ∀ (c : X) (w : ChordWord X),
      ∑ D : C.disc c, ∑ j : Fin (C.arity D), ∑ E : C.disc (C.chord D j),
        (if C.wordWith D j (C.word E) = w then C.letterSign deg D j * C.coeff D * C.coeff E
        else 0) = 0) (c : X) :
    wordDer deg C.value (C.value c) = 0 := by
  refine MonoidAlgebra.ext (Finsupp.ext fun w => ?_)
  rw [C.wordDer_value_eq_sum]
  simpa [Finsupp.single_apply] using h c w

/-- **Ends that cancel over each word give a chain map**, up to a sign that depends on the
letter. -/
theorem wordHom_value_eq [DecidableEq (ChordWord Y)] (C : DiscCount R X X) (C' : DiscCount R Y Y)
    (F : DiscCount R X Y) (deg' : Y → ℕ) (ε : X → R)
    (h : ∀ (c : X) (w : ChordWord Y),
      (∑ D : C.disc c, ∑ E : ∀ j : Fin (C.arity D), F.disc (C.chord D j),
        if substWord (C.arc D) (fun j => F.word (E j)) = w then C.coeff D * ∏ j, F.coeff (E j)
        else 0) =
      ε c * ∑ u : F.disc c, ∑ j : Fin (F.arity u), ∑ E : C'.disc (F.chord u j),
        if F.wordWith u j (C'.word E) = w then F.letterSign deg' u j * F.coeff u * C'.coeff E
        else 0) (c : X) :
    wordHom F.value (C.value c) = ε c • wordDer deg' C'.value (F.value c) := by
  refine MonoidAlgebra.ext (Finsupp.ext fun w => ?_)
  rw [C.wordHom_value_eq_sum, F.wordDer_value_eq_sum]
  simpa [Finsupp.single_apply] using h c w

end DiscCount

end KnotContact

end
