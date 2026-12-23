import Canon.Lemmas.KLR.StandardKernel

/-!
# One black strand and the last red strand

With one black strand with label `i`, a Stendhal triple is `KLR.StendhalTriple.onePos lam i p`,
where `p` counts the red strands on the left of the black strand. This file relates the
positions for a list of weights and for the list without its last weight: a triple whose last
strand is red is the triple of a position `p ≤ ℓ - 1` with the last red strand added, and it is
not the triple with the black strand on the right of all red strands. When the first weight
does not vanish at `i`, the idempotent of every position `p ≥ 1` is not zero in `T^λ`, and
neither is the crossing of the black strand with a red strand that is not the first one.
-/

universe u v

namespace KLR

namespace StendhalTriple

variable {I : Type u} {l : ℕ} {lam : Fin (l + 1) → I → ℕ} {i : I}

/-- A triple with one black strand whose last strand is red, and whose other red strands stand
as in the triple of the position `p ≤ ℓ - 1` for the list without the last weight, is the
triple of the position `p`. -/
theorem eq_onePos_of_kappa_castSucc {p : ℕ} (hp : p ≤ l)
    {t : StendhalTriple lam ({i} : Multiset I)}
    (h1 : ∀ m : Fin l, t.kappa m.castSucc = (onePos (Fin.init lam) i p).kappa m)
    (h2 : t.kappa (Fin.last l) = Fin.last (Multiset.card ({i} : Multiset I))) :
    t = onePos lam i p := by
  have := KLRAlgebra.Seq.subsingleton_of_forall_eq (KLRAlgebra.forall_eq_singleton i)
  refine ext (Subsingleton.elim _ _) (OrderHom.ext _ _ (funext fun m => Fin.ext ?_))
  rw [onePos_kappa]
  induction m using Fin.lastCases with
  | last =>
    rw [h2, if_neg (by simpa using hp)]
    simp
  | cast m =>
    rw [h1, onePos_kappa]
    rfl

/-- A triple with one black strand whose last strand is red is not the triple with the black
strand on the right of all red strands. -/
theorem ne_onePos_of_kappa_last {t : StendhalTriple lam ({i} : Multiset I)}
    (h : t.kappa (Fin.last l) = Fin.last (Multiset.card ({i} : Multiset I))) :
    t ≠ onePos lam i (l + 1) := by
  intro e
  have h1 := onePos_kappa (lam := lam) (i := i) (l + 1) (Fin.last l)
  rw [← e, h, if_pos (by simp)] at h1
  simp at h1

end StendhalTriple

namespace TensorProductAlgebra

open StendhalTriple (onePos)

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin (l + 1) → I → ℕ) (i : I)

/-- With `λ₁^i ≠ 0`, the sum of the first `p ≥ 1` weights at `i` is positive. -/
theorem lamSum_pos_of_ne_zero (h : lam 0 i ≠ 0) {p : ℕ} (hp1 : 1 ≤ p) : 0 < lamSum lam i p := by
  refine lt_of_lt_of_le ?_ (lamSum_mono lam i hp1)
  rw [lamSum_succ lam i (Nat.succ_pos l), lamSum_zero, zero_add]
  exact Nat.pos_of_ne_zero h

/-- With `λ₁^i ≠ 0`, over a ring that is not zero, the idempotent of the diagram with one black
strand with label `i` and `p ≥ 1` red strands on its left is not zero in `T^λ`. -/
theorem idem_onePos_ne_zero_of_ne_zero [Nontrivial k] (h : lam 0 i ≠ 0) {p : ℕ} (hp1 : 1 ≤ p)
    (hp : p ≤ l + 1) : idem Q lam (onePos lam i p) ≠ 0 :=
  idem_onePos_ne_zero Q lam i hp (lamSum_pos_of_ne_zero lam i h hp1)

/-- With `λ₁^i ≠ 0` and two red strands at least, over a ring that is not zero, the sum of the
idempotents of the triples with one black strand with label `i` whose last strand is red is not
zero in `T^λ`: the idempotent of the diagram with one red strand on the left of the black
strand is one of them. -/
theorem sum_idem_kappa_last_ne_zero [Nontrivial k] (lam : Fin (l + 2) → I → ℕ)
    (h : lam 0 i ≠ 0) :
    ∑ t ∈ Finset.univ.filter fun t : StendhalTriple lam ({i} : Multiset I) =>
      t.kappa (Fin.last (l + 1)) = Fin.last (Multiset.card ({i} : Multiset I)),
        idem Q lam t ≠ 0 := by
  intro h0
  have hmem : onePos lam i 1 ∈ Finset.univ.filter fun t : StendhalTriple lam ({i} : Multiset I) =>
      t.kappa (Fin.last (l + 1)) = Fin.last (Multiset.card ({i} : Multiset I)) := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.ext ?_⟩
    rw [StendhalTriple.onePos_kappa]
    simp
  refine idem_onePos_ne_zero_of_ne_zero Q lam i h le_rfl
    (Nat.succ_le_succ (Nat.zero_le (l + 1))) ?_
  calc idem Q lam (onePos lam i 1)
      = idem Q lam (onePos lam i 1) * idem Q lam (onePos lam i 1) := (idem_mul_idem Q lam _).symm
    _ = ∑ t ∈ Finset.univ.filter fun t : StendhalTriple lam ({i} : Multiset I) =>
          t.kappa (Fin.last (l + 1)) = Fin.last (Multiset.card ({i} : Multiset I)),
            idem Q lam t * idem Q lam (onePos lam i 1) :=
        (Finset.sum_eq_single (onePos lam i 1) (fun t _ ht => idem_mul_idem_of_ne Q lam ht)
          fun hn => absurd hmem hn).symm
    _ = (∑ t ∈ Finset.univ.filter fun t : StendhalTriple lam ({i} : Multiset I) =>
          t.kappa (Fin.last (l + 1)) = Fin.last (Multiset.card ({i} : Multiset I)),
            idem Q lam t) * idem Q lam (onePos lam i 1) := (Finset.sum_mul _ _ _).symm
    _ = 0 := by rw [h0, zero_mul]

/-- With `λ₁^i ≠ 0`, over a ring that is not zero, the diagram in which the only black strand,
with label `i`, crosses a red strand other than the first one to the left is not zero in
`T^λ`. -/
theorem mk_up_ne_zero_of_ne_zero [Nontrivial k] (h : lam 0 i ≠ 0) {m : Fin (l + 1)}
    {s t : StendhalTriple lam ({i} : Multiset I)} (hst : s.Step m t) (hm : 1 ≤ (m : ℕ)) :
    mk Q lam (StendhalAlgebra.up Q lam hst) ≠ 0 := by
  rw [StendhalAlgebra.up_eq_upAt]
  exact mk_upAt_ne_zero Q lam i m.isLt (lamSum_pos_of_ne_zero lam i h hm)

end TensorProductAlgebra

end KLR
