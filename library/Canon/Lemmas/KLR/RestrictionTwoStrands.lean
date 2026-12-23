import Canon.Lemmas.KLR.GrothendieckRing
import Canon.Lemmas.KLR.Juxtaposition
import Canon.Lemmas.KLR.Examples
import Canon.Lemmas.KLR.Spanning
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Restriction of `R(i + j)` to `R(i) ⊗ R(j)` for two vertices

For vertices `i ≠ j` with `Q j i (u, v) = Q i j (v, u)`, the algebra `R(i + j)` has the two
sequences `i j` and `j i`, and it acts on the free module of rank two over `k[x] ⊗ k[y]`
(`KLRAlgebra.pairRep`): a dot acts by the variable of the colour of its strand, and the
crossing exchanges the two basis vectors up to the factor `Q i j (x, y)`. Hence placing
diagrams of `R(i) = k[x]` and `R(j) = k[y]` side by side is injective on `R(i) ⊗ R(j)`
(`KLRAlgebra.juxt_pair_injective`), also after multiplication by the crossing
(`KLRAlgebra.juxt_pair_mul_cross_injective`). With the spanning set of `R(i + j)`, the space
`1_{ij} R(i + j) 1_{ij}` is the image of `R(i) ⊗ R(j)` (`KLRAlgebra.exists_juxt_mul_idem_eq`),
and `1_{ij} R(i + j) 1_{ji}` is its image times the crossing
(`KLRAlgebra.exists_juxt_mul_cross_eq`): both are free of rank one over `R(i) ⊗ R(j)`.

Over a field, a module `R(ν + ν') e {m}` whose part `1_{ν,ν'} R(ν + ν') e` is free of rank one
over `R(ν) ⊗ R(ν')` on a homogeneous generator restricts to the outer tensor product of free
modules of rank one (`KLRAlgebra.exists_restriction_decomposition_of_generator`). These are
the two terms `P_i ⊠ P_j` and `P_j ⊠ P_i {-(i · j)}` of the restriction of `P_{ij}` in
Proposition 2.19 of Khovanov and Lauda.
-/

universe u v

open scoped TensorProduct

open Finset

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

section TwoStrands

variable (i j : I)

/-- `i + j` has two strands. -/
theorem card_pairSum : Multiset.card (({i} : Multiset I) + {j}) = 2 := by
  rw [Multiset.card_add, Multiset.card_singleton, Multiset.card_singleton]

/-- The first position of a sequence of `Seq(i + j)`. -/
def pairFst : Fin (Multiset.card (({i} : Multiset I) + {j})) := ⟨0, by rw [card_pairSum]; omega⟩

/-- The second position of a sequence of `Seq(i + j)`. -/
def pairSnd : Fin (Multiset.card (({i} : Multiset I) + {j})) := ⟨1, by rw [card_pairSum]; omega⟩

variable {i j}

/-- A position of a sequence of `Seq(i + j)` is the first or the second. -/
theorem pair_pos_cases (b : Fin (Multiset.card (({i} : Multiset I) + {j}))) :
    b = pairFst i j ∨ b = pairSnd i j := by
  have h := b.2
  have hc := card_pairSum i j
  rcases Nat.lt_or_ge b.1 1 with h1 | h1
  · exact Or.inl (Fin.ext (by simp only [pairFst]; omega))
  · exact Or.inr (Fin.ext (by simp only [pairSnd]; omega))

/-- For `i ≠ j` the two strands of `i + j` have different colours. -/
theorem pairSum_nodup (hij : i ≠ j) : (({i} : Multiset I) + {j}).Nodup := by
  rw [Multiset.singleton_add, Multiset.nodup_cons]
  exact ⟨fun h => hij (Multiset.mem_singleton.1 h), Multiset.nodup_singleton _⟩

/-- For `i ≠ j` a sequence of `Seq(i + j)` is `i j` or `j i`. -/
theorem pairSeq_cases (hij : i ≠ j) (u : Seq (({i} : Multiset I) + {j})) :
    (u (pairFst i j) = i ∧ u (pairSnd i j) = j) ∨
      (u (pairFst i j) = j ∧ u (pairSnd i j) = i) := by
  have h0 := u.mem (pairFst i j)
  have h1 := u.mem (pairSnd i j)
  have hne : u (pairFst i j) ≠ u (pairSnd i j) := fun h => by
    have := congrArg Fin.val (Seq.injective_of_nodup (pairSum_nodup hij) u h)
    simp [pairFst, pairSnd] at this
  rw [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_singleton] at h0 h1
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · exact Or.inl ⟨h0, h1⟩
  · exact Or.inr ⟨h0, h1⟩
  · exact absurd (h0.trans h1.symm) hne

/-- A sequence of `Seq(i + j)` is determined by its two entries. -/
theorem pairSeq_ext {u v : Seq (({i} : Multiset I) + {j})}
    (h0 : u (pairFst i j) = v (pairFst i j)) (h1 : u (pairSnd i j) = v (pairSnd i j)) : u = v :=
  Seq.ext fun b => by
    rcases pair_pos_cases b with rfl | rfl
    · exact h0
    · exact h1

end TwoStrands

section Eval

variable {P : Type*} [CommRing P] [Algebra k P]

/-- In a commutative algebra `evalTwo` is the evaluation of the polynomial. -/
theorem evalTwo_eq_aeval (p : MvPolynomial (Fin 2) k) (e x y : P) :
    evalTwo p e x y = e * MvPolynomial.aeval ![x, y] p := by
  unfold evalTwo
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fin.prod_univ_two, Algebra.smul_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The value of `evalTwo` at diagonal matrices. -/
theorem evalTwo_diagonal {n : Type*} [Fintype n] [DecidableEq n] (p : MvPolynomial (Fin 2) k)
    (e x y : n → P) :
    evalTwo p (Matrix.diagonal e) (Matrix.diagonal x) (Matrix.diagonal y) =
      Matrix.diagonal fun r => e r * MvPolynomial.aeval ![x r, y r] p := by
  have h := map_evalTwo (Matrix.diagonalAlgHom k : (n → P) →ₐ[k] Matrix n n P) p e x y
  rw [Matrix.diagonalAlgHom_apply, Matrix.diagonalAlgHom_apply, Matrix.diagonalAlgHom_apply,
    Matrix.diagonalAlgHom_apply] at h
  rw [← h]
  refine congrArg Matrix.diagonal (funext fun r => ?_)
  have h2 := map_evalTwo (Pi.evalAlgHom k (fun _ : n => P) r) p e x y
  exact h2.trans (evalTwo_eq_aeval _ _ _ _)

end Eval

section Rep

variable (i j : I)

/-- The images of the idempotents in the representation `pairRep`: the projection to the first
coordinate for the sequence `i j`, to the second for `j i`. -/
noncomputable def pairE (u : Seq (({i} : Multiset I) + {j})) :
    Matrix (Fin 2) (Fin 2) (Polynomial k ⊗[k] Polynomial k) :=
  open Classical in if u (pairFst i j) = i then Matrix.diagonal ![1, 0] else Matrix.diagonal ![0, 1]

/-- The images of the dots in the representation `pairRep`: the variable of a strand follows
its colour. -/
noncomputable def pairX (b : Fin (Multiset.card (({i} : Multiset I) + {j}))) :
    Matrix (Fin 2) (Fin 2) (Polynomial k ⊗[k] Polynomial k) :=
  if b.1 = 0 then Matrix.diagonal ![Polynomial.X ⊗ₜ[k] 1, 1 ⊗ₜ[k] Polynomial.X]
  else Matrix.diagonal ![1 ⊗ₜ[k] Polynomial.X, Polynomial.X ⊗ₜ[k] 1]

/-- The polynomial `Q i j (x, y)` in `k[x] ⊗ k[y]`. -/
noncomputable def pairQ : Polynomial k ⊗[k] Polynomial k :=
  MvPolynomial.aeval
    ![(Polynomial.X : Polynomial k) ⊗ₜ[k] (1 : Polynomial k),
      (1 : Polynomial k) ⊗ₜ[k] (Polynomial.X : Polynomial k)] (Q i j)

/-- The image of the crossing in the representation `pairRep`: it takes the second basis vector
to the first, and the first to `Q i j (x, y)` times the second. -/
noncomputable def pairT : Matrix (Fin 2) (Fin 2) (Polynomial k ⊗[k] Polynomial k) :=
  !![0, 1; pairQ Q i j, 0]

variable {i j}

/-- The idempotent of the sequence `i j` goes to the projection to the first coordinate. -/
theorem pairE_of_fst {u : Seq (({i} : Multiset I) + {j})} (h : u (pairFst i j) = i) :
    pairE (k := k) i j u = Matrix.diagonal ![1, 0] := by
  unfold pairE
  rw [if_pos h]

/-- The idempotent of the sequence `j i` goes to the projection to the second coordinate. -/
theorem pairE_of_snd (hij : i ≠ j) {u : Seq (({i} : Multiset I) + {j})}
    (h : u (pairFst i j) = j) : pairE (k := k) i j u = Matrix.diagonal ![0, 1] := by
  unfold pairE
  rw [if_neg (fun h' => hij (h'.symm.trans h))]

/-- The left strand of the only pair of neighbouring strands of `i + j` is the first. -/
theorem lo_pair (a : Fin (Multiset.card (({i} : Multiset I) + {j}) - 1)) : lo a = pairFst i j :=
  Fin.ext (by
    have h := a.2
    have hc := card_pairSum i j
    simp only [lo_val, pairFst]
    omega)

/-- The right strand of the only pair of neighbouring strands of `i + j` is the second. -/
theorem hi_pair (a : Fin (Multiset.card (({i} : Multiset I) + {j}) - 1)) : hi a = pairSnd i j :=
  Fin.ext (by
    have h := a.2
    have hc := card_pairSum i j
    simp only [hi_val, pairSnd]
    omega)

/-- The first entry of a sequence of `Seq(i + j)` with its entries exchanged. -/
theorem pairSeq_swap_fst (a : Fin (Multiset.card (({i} : Multiset I) + {j}) - 1))
    (u : Seq (({i} : Multiset I) + {j})) : (u.swap a) (pairFst i j) = u (pairSnd i j) := by
  have h := Seq.swap_apply_lo a u
  rwa [lo_pair, hi_pair] at h

/-- The second entry of a sequence of `Seq(i + j)` with its entries exchanged. -/
theorem pairSeq_swap_snd (a : Fin (Multiset.card (({i} : Multiset I) + {j}) - 1))
    (u : Seq (({i} : Multiset I) + {j})) : (u.swap a) (pairSnd i j) = u (pairFst i j) := by
  have h := Seq.swap_apply_hi a u
  rwa [lo_pair, hi_pair] at h

/-- The dot on the first strand acts by `x` on the basis vector of `i j` and by `y` on that
of `j i`. -/
theorem pairX_fst : pairX (k := k) i j (pairFst i j) =
    Matrix.diagonal ![Polynomial.X ⊗ₜ[k] 1, 1 ⊗ₜ[k] Polynomial.X] :=
  if_pos rfl

/-- The dot on the second strand acts by `y` on the basis vector of `i j` and by `x` on that
of `j i`. -/
theorem pairX_snd : pairX (k := k) i j (pairSnd i j) =
    Matrix.diagonal ![1 ⊗ₜ[k] Polynomial.X, Polynomial.X ⊗ₜ[k] 1] := by
  unfold pairX
  rw [if_neg (by simp [pairSnd])]

/-- The square of the matrix of the crossing is multiplication by `Q i j (x, y)`. -/
theorem pairT_mul_pairT :
    pairT Q i j * pairT Q i j = Matrix.diagonal ![pairQ Q i j, pairQ Q i j] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pairT, Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrices of `pairRep` satisfy the defining relations of `R(i + j)`, when
`Q j i (u, v) = Q i j (v, u)`. -/
theorem pairRep_rel (hij : i ≠ j)
    (hQ : Q j i = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q i j))
    ⦃p q : FreeAlgebra k (Gen (({i} : Multiset I) + {j}))⦄
    (h : Rel Q (({i} : Multiset I) + {j}) p q) :
    FreeAlgebra.lift k (genMap (pairE (k := k) i j) (pairX i j) (fun _ => pairT Q i j)) p =
      FreeAlgebra.lift k (genMap (pairE (k := k) i j) (pairX i j) (fun _ => pairT Q i j)) q := by
  classical
  have hne : ∀ (u : Seq (({i} : Multiset I) + {j}))
      (a : Fin (Multiset.card (({i} : Multiset I) + {j}) - 1)), u (lo a) ≠ u (hi a) :=
    fun u a h' => lo_ne_hi a (Seq.injective_of_nodup (pairSum_nodup hij) u h')
  have hcard := card_pairSum i j
  have hE : ∀ u, pairE (k := k) i j u * pairE i j u = pairE i j u := fun u => by
    rcases pairSeq_cases hij u with ⟨h0, -⟩ | ⟨h0, -⟩
    · rw [pairE_of_fst h0, Matrix.diagonal_mul_diagonal]
      exact congrArg Matrix.diagonal (funext fun r => by fin_cases r <;> simp)
    · rw [pairE_of_snd hij h0, Matrix.diagonal_mul_diagonal]
      exact congrArg Matrix.diagonal (funext fun r => by fin_cases r <;> simp)
  have hE' : ∀ u v : Seq (({i} : Multiset I) + {j}), u ≠ v →
      pairE (k := k) i j u * pairE i j v = 0 := fun u v huv => by
    rcases pairSeq_cases hij u with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      rcases pairSeq_cases hij v with ⟨h0', h1'⟩ | ⟨h0', h1'⟩
    · exact absurd (pairSeq_ext (h0.trans h0'.symm) (h1.trans h1'.symm)) huv
    · rw [pairE_of_fst h0, pairE_of_snd hij h0', Matrix.diagonal_mul_diagonal]
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    · rw [pairE_of_snd hij h0, pairE_of_fst h0', Matrix.diagonal_mul_diagonal]
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    · exact absurd (pairSeq_ext (h0.trans h0'.symm) (h1.trans h1'.symm)) huv
  have hε : ∑ u : Seq (({i} : Multiset I) + {j}), pairE (k := k) i j u = 1 := by
    obtain ⟨s⟩ := Seq.nonempty (({i} : Multiset I) + {j})
    obtain ⟨a⟩ : Nonempty (Fin (Multiset.card (({i} : Multiset I) + {j}) - 1)) :=
      ⟨⟨0, by omega⟩⟩
    have hs : s.swap a ≠ s := fun h' => by
      have h1 := congrArg (fun t : Seq (({i} : Multiset I) + {j}) => t (lo a)) h'
      simp only [Seq.swap_apply_lo] at h1
      exact hne s a h1.symm
    have hall : ∀ u : Seq (({i} : Multiset I) + {j}), u = s ∨ u = s.swap a := fun u => by
      rcases pairSeq_cases hij u with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
        rcases pairSeq_cases hij s with ⟨h0', h1'⟩ | ⟨h0', h1'⟩
      · exact Or.inl (pairSeq_ext (h0.trans h0'.symm) (h1.trans h1'.symm))
      · exact Or.inr (pairSeq_ext (by rw [pairSeq_swap_fst, h0, h1'])
          (by rw [pairSeq_swap_snd, h1, h0']))
      · exact Or.inr (pairSeq_ext (by rw [pairSeq_swap_fst, h0, h1'])
          (by rw [pairSeq_swap_snd, h1, h0']))
      · exact Or.inl (pairSeq_ext (h0.trans h0'.symm) (h1.trans h1'.symm))
    have huniv : (Finset.univ : Finset (Seq (({i} : Multiset I) + {j}))) = {s, s.swap a} := by
      ext u
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hall u
    rw [huniv, Finset.sum_pair hs.symm]
    rcases pairSeq_cases hij s with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [pairE_of_fst h0, pairE_of_snd hij (by rw [pairSeq_swap_fst, h1])]
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    · rw [pairE_of_snd hij h0, pairE_of_fst (by rw [pairSeq_swap_fst, h1])]
      ext a b
      fin_cases a <;> fin_cases b <;> simp
  have hX : ∀ b u, pairX (k := k) i j b * pairE i j u = pairE i j u * pairX i j b := fun b u => by
    have h1 : ∃ d, pairX (k := k) i j b = Matrix.diagonal d := by
      unfold pairX
      split_ifs
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    have h2 : ∃ d, pairE (k := k) i j u = Matrix.diagonal d := by
      unfold pairE
      split_ifs
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    obtain ⟨d, hd⟩ := h1
    obtain ⟨d', hd'⟩ := h2
    rw [hd, hd', Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun r => mul_comm _ _)
  have hT : ∀ (a : Fin (Multiset.card (({i} : Multiset I) + {j}) - 1)) u,
      pairT Q i j * pairE i j u = pairE i j (u.swap a) * pairT Q i j := fun a u => by
    rcases pairSeq_cases hij u with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [pairE_of_fst h0, pairE_of_snd hij (by rw [pairSeq_swap_fst, h1])]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [pairT, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [pairE_of_snd hij h0, pairE_of_fst (by rw [pairSeq_swap_fst, h1])]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [pairT, Matrix.mul_apply, Fin.sum_univ_two]
  have hXX : ∀ a b u, pairX (k := k) i j a * pairX i j b * pairE i j u =
      pairX i j b * pairX i j a * pairE i j u := fun a b u => by
    have h1 : ∀ b, ∃ d, pairX (k := k) i j b = Matrix.diagonal d := fun b => by
      unfold pairX
      split_ifs
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    obtain ⟨d, hd⟩ := h1 a
    obtain ⟨d', hd'⟩ := h1 b
    rw [hd, hd', Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg (· * _) (congrArg Matrix.diagonal (funext fun r => mul_comm _ _))
  have hswap : (![(1 : Polynomial k) ⊗ₜ[k] (Polynomial.X : Polynomial k),
      (Polynomial.X : Polynomial k) ⊗ₜ[k] (1 : Polynomial k)] ∘ Equiv.swap (0 : Fin 2) 1) =
      ![(Polynomial.X : Polynomial k) ⊗ₜ[k] (1 : Polynomial k),
        (1 : Polynomial k) ⊗ₜ[k] (Polynomial.X : Polynomial k)] := by
    funext r
    fin_cases r <;> simp
  have hTTQ : ∀ (a : Fin (Multiset.card (({i} : Multiset I) + {j}) - 1)) u,
      u (lo a) ≠ u (hi a) → pairT Q i j * pairT Q i j * pairE i j u =
        evalTwo (Q (u (lo a)) (u (hi a))) (pairE (k := k) i j u) (pairX i j (lo a))
          (pairX i j (hi a)) :=
    fun a u _ => by
      rw [lo_pair, hi_pair, pairX_fst, pairX_snd, pairT_mul_pairT]
      rcases pairSeq_cases hij u with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [pairE_of_fst h0, h0, h1, evalTwo_diagonal, Matrix.diagonal_mul_diagonal]
        refine congrArg Matrix.diagonal (funext fun r => ?_)
        fin_cases r
        · simp [pairQ]
        · simp
      · rw [pairE_of_snd hij h0, h0, h1, evalTwo_diagonal, Matrix.diagonal_mul_diagonal]
        refine congrArg Matrix.diagonal (funext (Fin.forall_fin_two.2 ⟨by simp, ?_⟩))
        change pairQ Q i j * 1 = 1 * MvPolynomial.aeval
          ![(1 : Polynomial k) ⊗ₜ[k] (Polynomial.X : Polynomial k),
            (Polynomial.X : Polynomial k) ⊗ₜ[k] (1 : Polynomial k)] (Q j i)
        rw [hQ, MvPolynomial.aeval_rename, hswap, mul_one, one_mul]
        rfl
  have := genMap_rel Q (pairE (k := k) i j) (pairX i j) (fun _ => pairT Q i j) 1 hE hE' hε hX hT
    hXX
    (fun a u h' => absurd h' (hne u a)) hTTQ
    (fun a b _ hab => by exfalso; have := b.2; omega)
    (fun a b _ h1 h2 => by
      exfalso
      rcases pair_pos_cases b with rfl | rfl
      · exact h1 (lo_pair a).symm
      · exact h2 (hi_pair a).symm)
    (fun a u _ => by
      rw [lo_pair, hi_pair, pairX_fst, pairX_snd]
      refine congrArg (· * _) ?_
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [pairT, Matrix.mul_apply, Fin.sum_univ_two, mul_comm])
    (fun a u _ => by
      rw [lo_pair, hi_pair, pairX_fst, pairX_snd]
      refine congrArg (· * _) ?_
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [pairT, Matrix.mul_apply, Fin.sum_univ_two, mul_comm])
    (fun a u h' => absurd h' (hne u a)) (fun a u h' => absurd h' (hne u a))
    (fun a b _ hab _ => by exfalso; have := b.2; omega)
    (fun a b _ hab _ _ => by exfalso; have := b.2; omega) h
  simpa using this

variable (hij : i ≠ j) (hQ : Q j i = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q i j))

/-- A representation of `R(i + j)`, for vertices `i ≠ j` with `Q j i (u, v) = Q i j (v, u)`, on
the free module of rank two over `k[x] ⊗ k[y]`, with one basis vector for each of the sequences
`i j` and `j i`: the dot on a strand acts by the variable of its colour (`x` for `i`, `y` for
`j`), the crossing takes the basis vector of `j i` to that of `i j`, and that of `i j` to
`Q i j (x, y)` times that of `j i`. -/
noncomputable def pairRep : KLRAlgebra Q (({i} : Multiset I) + {j}) →ₐ[k]
    Matrix (Fin 2) (Fin 2) (Polynomial k ⊗[k] Polynomial k) :=
  lift Q _ (pairRep_rel Q hij hQ)

/-- The value of `pairRep` on an idempotent. -/
theorem pairRep_idem (u : Seq (({i} : Multiset I) + {j})) :
    pairRep Q hij hQ (idem Q u) = pairE i j u :=
  lift_idem ..

/-- The value of `pairRep` on a dot. -/
theorem pairRep_dot (b : Fin (Multiset.card (({i} : Multiset I) + {j})))
    (u : Seq (({i} : Multiset I) + {j})) :
    pairRep Q hij hQ (dot Q b u) = pairX i j b * pairE i j u :=
  lift_dot ..

/-- The value of `pairRep` on a crossing. -/
theorem pairRep_cross (a : Fin (Multiset.card (({i} : Multiset I) + {j}) - 1))
    (u : Seq (({i} : Multiset I) + {j})) :
    pairRep Q hij hQ (cross Q a u) = pairT Q i j * pairE i j u :=
  lift_cross ..

end Rep

section OneStrand

variable (i : I)

/-- The homomorphism `R(i) → k[x]` sends a polynomial in the dot to this polynomial. -/
theorem toPolynomial_aeval_dot (a : Fin (Multiset.card ({i} : Multiset I)))
    (s : Seq ({i} : Multiset I)) (p : Polynomial k) :
    toPolynomial Q i (Polynomial.aeval (dot Q a s) p) = p := by
  rw [← Polynomial.aeval_algHom_apply]
  simp [toPolynomial]

/-- `R(i) = k[x]`: the homomorphism that sends the dot to `x` is bijective. -/
theorem toPolynomial_bijective : Function.Bijective (toPolynomial Q i) := by
  obtain ⟨s⟩ := Seq.nonempty ({i} : Multiset I)
  let a : Fin (Multiset.card ({i} : Multiset I)) := ⟨0, by simp⟩
  have hb := aeval_dot_bijective Q i a s
  refine ⟨fun x y h => ?_, fun p => ⟨_, toPolynomial_aeval_dot Q i a s p⟩⟩
  obtain ⟨p, rfl⟩ := hb.2 x
  obtain ⟨p', rfl⟩ := hb.2 y
  rw [toPolynomial_aeval_dot, toPolynomial_aeval_dot] at h
  rw [h]

/-- `R(i) = k[x]`, as a linear equivalence. -/
noncomputable def polyEquiv : KLRAlgebra Q ({i} : Multiset I) ≃ₗ[k] Polynomial k :=
  LinearEquiv.ofBijective (toPolynomial Q i).toLinearMap (toPolynomial_bijective Q i)

/-- The linear equivalence `R(i) = k[x]` is the homomorphism that sends the dot to `x`. -/
theorem polyEquiv_apply (r : KLRAlgebra Q ({i} : Multiset I)) :
    polyEquiv Q i r = toPolynomial Q i r := rfl

end OneStrand

section Corner

variable {P : Type*} [CommRing P] [Algebra k P]

/-- The non-unital homomorphism from a commutative algebra to its `2 × 2` matrices that places
an element in the first diagonal entry. -/
def cornerHom : P →ₙₐ[k] Matrix (Fin 2) (Fin 2) P where
  toFun x := Matrix.diagonal ![x, 0]
  map_smul' c x := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  map_zero' := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  map_add' x y := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  map_mul' x y := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp

end Corner

section Juxt

variable {i j : I} (hij : i ≠ j)
  (hQ : Q j i = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q i j))

/-- The first entry of the sequence `i j`. -/
theorem pairSeq_append_fst (s : Seq ({i} : Multiset I)) (s' : Seq ({j} : Multiset I)) :
    (s.append s') (pairFst i j) = i := by
  have h : pairFst i j = posLeft {i} {j} ⟨0, by simp⟩ := Fin.ext rfl
  rw [h, Seq.append_posLeft]
  exact Multiset.mem_singleton.1 (s.mem _)

/-- The second entry of the sequence `i j`. -/
theorem pairSeq_append_snd (s : Seq ({i} : Multiset I)) (s' : Seq ({j} : Multiset I)) :
    (s.append s') (pairSnd i j) = j := by
  have h : pairSnd i j = posRight {i} {j} ⟨0, by simp⟩ := Fin.ext (by simp [pairSnd])
  rw [h, Seq.append_posRight]
  exact Multiset.mem_singleton.1 (s'.mem _)

/-- In the representation `pairRep`, a diagram of `R(i)` with a vertical strand of colour `j`
to its right acts on the basis vector of the sequence `i j` through `R(i) = k[x]`. -/
theorem pairRep_juxtFirst (r : KLRAlgebra Q ({i} : Multiset I)) :
    pairRep Q hij hQ (juxtFirst Q {i} {j} r) =
      Matrix.diagonal ![toPolynomial Q i r ⊗ₜ[k] (1 : Polynomial k), 0] := by
  have key : ((pairRep Q hij hQ : KLRAlgebra Q (({i} : Multiset I) + {j}) →ₙₐ[k] _).comp
      (juxtFirst Q {i} {j})) =
      (cornerHom (k := k)).comp (((Algebra.TensorProduct.includeLeft :
        Polynomial k →ₐ[k] Polynomial k ⊗[k] Polynomial k) :
          Polynomial k →ₙₐ[k] Polynomial k ⊗[k] Polynomial k).comp
        (toPolynomial Q i : KLRAlgebra Q ({i} : Multiset I) →ₙₐ[k] Polynomial k)) := by
    have hsub : Subsingleton (Seq ({j} : Multiset I)) :=
      Seq.subsingleton_of_forall_eq (forall_eq_singleton j)
    obtain ⟨s'⟩ := Seq.nonempty ({j} : Multiset I)
    refine nonUnitalAlgHom_ext Q (fun s => ?_) (fun a s => ?_)
      (fun a => (not_fin_singleton i a).elim)
    · change pairRep Q hij hQ (juxtFirst Q {i} {j} (idem Q s)) =
        Matrix.diagonal ![toPolynomial Q i (idem Q s) ⊗ₜ[k] (1 : Polynomial k), 0]
      rw [juxtFirst_idem, Fintype.sum_subsingleton _ s', pairRep_idem,
        pairE_of_fst (pairSeq_append_fst s s')]
      simp [toPolynomial, Algebra.TensorProduct.one_def]
    · change pairRep Q hij hQ (juxtFirst Q {i} {j} (dot Q a s)) =
        Matrix.diagonal ![toPolynomial Q i (dot Q a s) ⊗ₜ[k] (1 : Polynomial k), 0]
      have ha : posLeft {i} {j} a = pairFst i j := Fin.ext (by
        have := a.2
        simp only [Multiset.card_singleton] at this
        simp only [posLeft_val, pairFst]
        omega)
      rw [juxtFirst_dot, Fintype.sum_subsingleton _ s', pairRep_dot, ha, pairX_fst,
        pairE_of_fst (pairSeq_append_fst s s'), Matrix.diagonal_mul_diagonal]
      refine congrArg Matrix.diagonal (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
      · simp [toPolynomial]
      · simp
  exact DFunLike.congr_fun key r

/-- In the representation `pairRep`, a diagram of `R(j)` with a vertical strand of colour `i`
to its left acts on the basis vector of the sequence `i j` through `R(j) = k[y]`. -/
theorem pairRep_juxtSecond (r : KLRAlgebra Q ({j} : Multiset I)) :
    pairRep Q hij hQ (juxtSecond Q {i} {j} r) =
      Matrix.diagonal ![(1 : Polynomial k) ⊗ₜ[k] toPolynomial Q j r, 0] := by
  have key : ((pairRep Q hij hQ : KLRAlgebra Q (({i} : Multiset I) + {j}) →ₙₐ[k] _).comp
      (juxtSecond Q {i} {j})) =
      (cornerHom (k := k)).comp (((Algebra.TensorProduct.includeRight :
        Polynomial k →ₐ[k] Polynomial k ⊗[k] Polynomial k) :
          Polynomial k →ₙₐ[k] Polynomial k ⊗[k] Polynomial k).comp
        (toPolynomial Q j : KLRAlgebra Q ({j} : Multiset I) →ₙₐ[k] Polynomial k)) := by
    have hsub : Subsingleton (Seq ({i} : Multiset I)) :=
      Seq.subsingleton_of_forall_eq (forall_eq_singleton i)
    obtain ⟨s⟩ := Seq.nonempty ({i} : Multiset I)
    refine nonUnitalAlgHom_ext Q (fun s' => ?_) (fun b s' => ?_)
      (fun a => (not_fin_singleton j a).elim)
    · change pairRep Q hij hQ (juxtSecond Q {i} {j} (idem Q s')) =
        Matrix.diagonal ![(1 : Polynomial k) ⊗ₜ[k] toPolynomial Q j (idem Q s'), 0]
      rw [juxtSecond_idem, Fintype.sum_subsingleton _ s, pairRep_idem,
        pairE_of_fst (pairSeq_append_fst s s')]
      simp [toPolynomial, Algebra.TensorProduct.one_def]
    · change pairRep Q hij hQ (juxtSecond Q {i} {j} (dot Q b s')) =
        Matrix.diagonal ![(1 : Polynomial k) ⊗ₜ[k] toPolynomial Q j (dot Q b s'), 0]
      have hb : posRight {i} {j} b = pairSnd i j := Fin.ext (by
        have := b.2
        simp only [Multiset.card_singleton] at this
        simp only [posRight_val, pairSnd, Multiset.card_singleton]
        omega)
      rw [juxtSecond_dot, Fintype.sum_subsingleton _ s, pairRep_dot, hb, pairX_snd,
        pairE_of_fst (pairSeq_append_fst s s'), Matrix.diagonal_mul_diagonal]
      refine congrArg Matrix.diagonal (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
      · simp [toPolynomial]
      · simp
  exact DFunLike.congr_fun key r

/-- In the representation `pairRep`, two diagrams of `R(i)` and `R(j)` placed side by side act
on the basis vector of the sequence `i j` through `R(i) ⊗ R(j) = k[x] ⊗ k[y]`. -/
theorem pairRep_juxt (z : KLRAlgebra Q ({i} : Multiset I) ⊗[k] KLRAlgebra Q ({j} : Multiset I)) :
    pairRep Q hij hQ (juxt Q {i} {j} z) =
      Matrix.diagonal ![TensorProduct.congr (polyEquiv Q i) (polyEquiv Q j) z, 0] := by
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero, map_zero]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  | tmul r r' =>
    rw [juxt_tmul, map_mul, pairRep_juxtFirst, pairRep_juxtSecond, Matrix.diagonal_mul_diagonal,
      TensorProduct.congr_tmul, polyEquiv_apply, polyEquiv_apply]
    refine congrArg Matrix.diagonal (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    · simp
    · simp
  | add z z' hz hz' =>
    rw [map_add, map_add, hz, hz', map_add]
    ext a b
    fin_cases a <;> fin_cases b <;> simp

include hij hQ in
/-- Placing diagrams of `R(i)` and `R(j)` side by side is injective on `R(i) ⊗ R(j)`, for
vertices `i ≠ j` with `Q j i (u, v) = Q i j (v, u)`. -/
theorem juxt_pair_injective
    (z : KLRAlgebra Q ({i} : Multiset I) ⊗[k] KLRAlgebra Q ({j} : Multiset I))
    (h : juxt Q {i} {j} z = 0) : z = 0 := by
  have h1 := congrArg (pairRep Q hij hQ) h
  rw [pairRep_juxt, map_zero] at h1
  have h2 := congrFun (congrFun h1 0) 0
  simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.zero_apply] at h2
  exact (TensorProduct.congr (polyEquiv Q i) (polyEquiv Q j)).injective (h2.trans (map_zero _).symm)

include hij hQ in
/-- Placing diagrams of `R(i)` and `R(j)` side by side above the crossing that takes the
sequence `j i` to `i j` is injective on `R(i) ⊗ R(j)`, for vertices `i ≠ j` with
`Q j i (u, v) = Q i j (v, u)`. -/
theorem juxt_pair_mul_cross_injective (s : Seq ({i} : Multiset I)) (s' : Seq ({j} : Multiset I))
    (a : Fin (Multiset.card (({i} : Multiset I) + {j}) - 1))
    (z : KLRAlgebra Q ({i} : Multiset I) ⊗[k] KLRAlgebra Q ({j} : Multiset I))
    (h : juxt Q {i} {j} z * cross Q a ((s.append s').swap a) = 0) : z = 0 := by
  have h1 := congrArg (pairRep Q hij hQ) h
  rw [map_mul, pairRep_juxt, pairRep_cross, map_zero,
    pairE_of_snd hij (by rw [pairSeq_swap_fst, pairSeq_append_snd])] at h1
  have h3 : pairT Q i j * Matrix.diagonal ![0, 1] = !![0, 1; 0, 0] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pairT, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h3] at h1
  have h2 := congrFun (congrFun h1 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq,
    Matrix.cons_val_zero, Matrix.of_apply, Matrix.cons_val_one, mul_one, Matrix.zero_apply,
    Matrix.diagonal_apply_ne _ (show (0 : Fin 2) ≠ 1 by decide), zero_mul, add_zero] at h2
  exact (TensorProduct.congr (polyEquiv Q i) (polyEquiv Q j)).injective (h2.trans (map_zero _).symm)

end Juxt

section Span

variable {i j : I}

/-- For single vertices the idempotent `1_{i,j}` is the idempotent of the sequence `i j`. -/
theorem splitIdem_pair (s : Seq ({i} : Multiset I)) (s' : Seq ({j} : Multiset I)) :
    splitIdem Q {i} {j} = idem Q (s.append s') := by
  have h1 : Subsingleton (Seq ({i} : Multiset I)) :=
    Seq.subsingleton_of_forall_eq (forall_eq_singleton i)
  have h2 : Subsingleton (Seq ({j} : Multiset I)) :=
    Seq.subsingleton_of_forall_eq (forall_eq_singleton j)
  unfold splitIdem
  rw [Fintype.sum_subsingleton _ s, Fintype.sum_subsingleton _ s']

/-- Two diagrams of `R(i)` and `R(j)` placed side by side lie in `1_{ij} R(i + j)`. -/
theorem juxt_pair_eq_idem_mul (s : Seq ({i} : Multiset I)) (s' : Seq ({j} : Multiset I))
    (z : KLRAlgebra Q ({i} : Multiset I) ⊗[k] KLRAlgebra Q ({j} : Multiset I)) :
    juxt Q {i} {j} z = idem Q (s.append s') * juxt Q {i} {j} z := by
  conv_lhs => rw [← one_mul z, map_mul, juxt_one, splitIdem_pair Q s s']

/-- The product of a dot and two diagrams of `R(i)` and `R(j)` placed side by side is again of
this form. -/
theorem exists_juxt_eq_dotSum_mul (b : Fin (Multiset.card (({i} : Multiset I) + {j})))
    (z : KLRAlgebra Q ({i} : Multiset I) ⊗[k] KLRAlgebra Q ({j} : Multiset I)) :
    ∃ z', juxt Q {i} {j} z' = dotSum Q b * juxt Q {i} {j} z := by
  obtain ⟨s⟩ := Seq.nonempty ({i} : Multiset I)
  obtain ⟨s'⟩ := Seq.nonempty ({j} : Multiset I)
  rw [juxt_pair_eq_idem_mul Q s s' z, ← mul_assoc, dotSum_mul_idem]
  rcases pair_pos_cases b with rfl | rfl
  · refine ⟨(dot Q ⟨0, by simp⟩ s ⊗ₜ[k] idem Q s') * z, ?_⟩
    rw [map_mul, juxt_dot_tmul_idem]
    rfl
  · refine ⟨(idem Q s ⊗ₜ[k] dot Q ⟨0, by simp⟩ s') * z, ?_⟩
    rw [map_mul, juxt_idem_tmul_dot]
    exact congrArg (fun c => dot Q c (s.append s') * _) (Fin.ext (by simp [pairSnd]))

/-- A product of dots on the sequence `i j` is two diagrams of `R(i)` and `R(j)` placed side by
side. -/
theorem exists_juxt_eq_dotWord (s : Seq ({i} : Multiset I)) (s' : Seq ({j} : Multiset I))
    (l : List (Fin (Multiset.card (({i} : Multiset I) + {j})))) :
    ∃ z, juxt Q {i} {j} z = (l.map (dotSum Q)).prod * idem Q (s.append s') := by
  induction l with
  | nil =>
    exact ⟨1, by rw [juxt_one, splitIdem_pair Q s s', List.map_nil, List.prod_nil, one_mul]⟩
  | cons b l ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨z', hz'⟩ := exists_juxt_eq_dotSum_mul Q b z
    exact ⟨z', by rw [hz', hz, List.map_cons, List.prod_cons, mul_assoc]⟩

/-- For two strands the finite set of products of crossings of the spanning set consists of
`1` and the crossing. -/
theorem mem_crossWords_pair (a : Fin (Multiset.card (({i} : Multiset I) + {j}) - 1))
    {w : KLRAlgebra Q (({i} : Multiset I) + {j})}
    (hw : w ∈ crossWords Q (({i} : Multiset I) + {j})
      (Multiset.card (({i} : Multiset I) + {j}))) :
    w = 1 ∨ w = crossSum Q a := by
  have key : ∀ n, n = 2 → w ∈ crossWords Q (({i} : Multiset I) + {j}) n →
      w = 1 ∨ w = crossSum Q a := by
    intro n hn hw
    subst hn
    obtain ⟨⟨r, w'⟩, ⟨hr, hw'⟩, rfl⟩ := hw
    obtain ⟨⟨r', w''⟩, ⟨hr', hw''⟩, rfl⟩ := hw'
    have hr0 : r' = 0 := Nat.le_zero.1 (Set.mem_Iic.1 hr')
    have hw1 : w'' = 1 := hw''
    subst hr0 hw1
    have hr1 : r ≤ 1 := Set.mem_Iic.1 hr
    rcases Nat.lt_or_ge r 1 with h | h
    · have : r = 0 := by omega
      subst this
      refine Or.inl ?_
      change chain Q _ (1 - 0) 0 * (chain Q _ (0 - 0) 0 * 1) = 1
      rw [chain_zero, chain_zero, one_mul, one_mul]
    · have : r = 1 := by omega
      subst this
      refine Or.inr ?_
      change chain Q _ (1 - 1) 1 * (chain Q _ (0 - 0) 0 * 1) = _
      rw [chain_zero, one_mul, mul_one, chain_succ, chain_zero, mul_one,
        tau_of_lt Q (by have := a.2; omega)]
      exact congrArg (crossSum Q) (Fin.ext (by
        have := a.2
        have := card_pairSum i j
        simp only
        omega))
  exact key _ (card_pairSum i j) hw

variable (hij : i ≠ j)

include hij in
/-- For `i ≠ j` the sequences `i j` and `j i` are different. -/
theorem pairSeq_swap_ne (a : Fin (Multiset.card (({i} : Multiset I) + {j}) - 1))
    (u : Seq (({i} : Multiset I) + {j})) : u.swap a ≠ u := fun h => by
  have h1 := congrArg (fun t : Seq (({i} : Multiset I) + {j}) => t (lo a)) h
  simp only [Seq.swap_apply_lo] at h1
  exact lo_ne_hi a (Seq.injective_of_nodup (pairSum_nodup hij) u h1.symm)

include hij in
/-- An element of `1_{ij} R(i + j) 1_{ij}` is two diagrams of `R(i)` and `R(j)` placed side by
side. -/
theorem exists_juxt_eq_of_idem_mul (s : Seq ({i} : Multiset I)) (s' : Seq ({j} : Multiset I))
    (y : KLRAlgebra Q (({i} : Multiset I) + {j})) (h1 : y * idem Q (s.append s') = y)
    (h2 : idem Q (s.append s') * y = y) : ∃ z, juxt Q {i} {j} z = y := by
  obtain ⟨a⟩ : Nonempty (Fin (Multiset.card (({i} : Multiset I) + {j}) - 1)) :=
    ⟨⟨0, by have := card_pairSum i j; omega⟩⟩
  set t := s.append s' with ht
  let L : KLRAlgebra Q (({i} : Multiset I) + {j}) →ₗ[k]
      KLRAlgebra Q (({i} : Multiset I) + {j}) :=
    (LinearMap.mulLeft k (idem Q t)).comp (LinearMap.mulRight k (idem Q t))
  have hL : ∀ x, L x = idem Q t * (x * idem Q t) := fun x => rfl
  have hy : L y = y := by rw [hL, h1, h2]
  have hmem : ∀ x, L x ∈ LinearMap.range
      (juxt Q {i} {j} :
        KLRAlgebra Q ({i} : Multiset I) ⊗[k] KLRAlgebra Q ({j} : Multiset I) →ₗ[k]
          KLRAlgebra Q (({i} : Multiset I) + {j})) := by
    intro x
    have hx : x ∈ (⊤ : Submodule k (KLRAlgebra Q (({i} : Multiset I) + {j}))) :=
      Submodule.mem_top
    rw [← span_crossWords_mul_dotWord Q] at hx
    refine Submodule.span_induction (p := fun x _ => L x ∈ LinearMap.range
      (juxt Q {i} {j} :
        KLRAlgebra Q ({i} : Multiset I) ⊗[k] KLRAlgebra Q ({j} : Multiset I) →ₗ[k]
          KLRAlgebra Q (({i} : Multiset I) + {j}))) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨w, hw, l, u, rfl⟩
      rw [hL]
      rcases mem_crossWords_pair Q a hw with rfl | rfl
      · rw [one_mul, mul_assoc]
        by_cases hu : u = t
        · subst hu
          rw [idem_mul_idem, ← mul_assoc, idem_mul_dotWord_comm, mul_assoc, idem_mul_idem]
          exact exists_juxt_eq_dotWord Q s s' l
        · rw [idem_mul_idem_of_ne Q hu, mul_zero, mul_zero]
          exact zero_mem _
      · have h0 : idem Q (t.swap a) * ((l.map (dotSum Q)).prod * idem Q u * idem Q t) = 0 := by
          rw [mul_assoc, ← mul_assoc, idem_mul_dotWord_comm, mul_assoc]
          by_cases hu : u = t
          · subst hu
            rw [idem_mul_idem, idem_mul_idem_of_ne Q (pairSeq_swap_ne hij a t), mul_zero]
          · rw [idem_mul_idem_of_ne Q hu, mul_zero, mul_zero]
        rw [mul_assoc, ← mul_assoc, idem_mul_crossSum_comm, mul_assoc, h0, mul_zero]
        exact zero_mem _
    · rw [map_zero]
      exact zero_mem _
    · intro x x' _ _ hx hx'
      rw [map_add]
      exact add_mem hx hx'
    · intro c x _ hx
      rw [map_smul]
      exact Submodule.smul_mem _ c hx
  obtain ⟨z, hz⟩ := hmem y
  exact ⟨z, hz.trans hy⟩

include hij in
/-- For strands of different colours a dot slides through the crossing to the other strand. -/
theorem exists_dotSum_mul_cross_pair (a : Fin (Multiset.card (({i} : Multiset I) + {j}) - 1))
    (u : Seq (({i} : Multiset I) + {j})) (b : Fin (Multiset.card (({i} : Multiset I) + {j}))) :
    ∃ b', cross Q a u * dotSum Q b = dotSum Q b' * cross Q a u := by
  have hne : u (lo a) ≠ u (hi a) := fun h' =>
    lo_ne_hi a (Seq.injective_of_nodup (pairSum_nodup hij) u h')
  have h0 : cross Q a u * dotSum Q b = crossSum Q a * dotSum Q b * idem Q u := by
    rw [← crossSum_mul_idem, mul_assoc, ← dotSum_mul_idem_comm, mul_assoc]
  rcases pair_pos_cases b with rfl | rfl
  · refine ⟨hi a, ?_⟩
    rw [h0, ← lo_pair a, crossSum_mul_dotSum_lo_of_ne Q hne, mul_assoc, crossSum_mul_idem]
  · refine ⟨lo a, ?_⟩
    rw [h0, ← hi_pair a, crossSum_mul_dotSum_hi_of_ne Q hne, mul_assoc, crossSum_mul_idem]

include hij in
/-- The product of the crossing that takes the sequence `j i` to `i j` and dots is two diagrams
of `R(i)` and `R(j)` placed side by side above this crossing. -/
theorem exists_juxt_mul_cross_eq_dotWord (s : Seq ({i} : Multiset I))
    (s' : Seq ({j} : Multiset I)) (a : Fin (Multiset.card (({i} : Multiset I) + {j}) - 1))
    (l : List (Fin (Multiset.card (({i} : Multiset I) + {j})))) :
    ∃ z, juxt Q {i} {j} z * cross Q a ((s.append s').swap a) =
      cross Q a ((s.append s').swap a) * (l.map (dotSum Q)).prod := by
  induction l with
  | nil =>
    refine ⟨1, ?_⟩
    rw [juxt_one, splitIdem_pair Q s s', List.map_nil, List.prod_nil, mul_one]
    have h := idem_mul_cross Q a ((s.append s').swap a)
    rwa [Seq.swap_swap] at h
  | cons b l ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨b', hb'⟩ := exists_dotSum_mul_cross_pair Q hij a ((s.append s').swap a) b
    obtain ⟨z', hz'⟩ := exists_juxt_eq_dotSum_mul Q b' z
    exact ⟨z', by rw [hz', mul_assoc, hz, ← mul_assoc, ← hb', mul_assoc, List.map_cons,
      List.prod_cons]⟩

include hij in
/-- An element of `1_{ij} R(i + j) 1_{ji}` is two diagrams of `R(i)` and `R(j)` placed side by
side above the crossing that takes the sequence `j i` to `i j`. -/
theorem exists_juxt_mul_cross_eq_of_idem_mul (s : Seq ({i} : Multiset I))
    (s' : Seq ({j} : Multiset I)) (a : Fin (Multiset.card (({i} : Multiset I) + {j}) - 1))
    (y : KLRAlgebra Q (({i} : Multiset I) + {j}))
    (h1 : y * idem Q ((s.append s').swap a) = y) (h2 : idem Q (s.append s') * y = y) :
    ∃ z, juxt Q {i} {j} z * cross Q a ((s.append s').swap a) = y := by
  set t := s.append s' with ht
  let L : KLRAlgebra Q (({i} : Multiset I) + {j}) →ₗ[k]
      KLRAlgebra Q (({i} : Multiset I) + {j}) :=
    (LinearMap.mulLeft k (idem Q t)).comp (LinearMap.mulRight k (idem Q (t.swap a)))
  have hL : ∀ x, L x = idem Q t * (x * idem Q (t.swap a)) := fun x => rfl
  have hy : L y = y := by rw [hL, h1, h2]
  let F : KLRAlgebra Q ({i} : Multiset I) ⊗[k] KLRAlgebra Q ({j} : Multiset I) →ₗ[k]
      KLRAlgebra Q (({i} : Multiset I) + {j}) :=
    (LinearMap.mulRight k (cross Q a (t.swap a))).comp
      (juxt Q {i} {j} :
        KLRAlgebra Q ({i} : Multiset I) ⊗[k] KLRAlgebra Q ({j} : Multiset I) →ₗ[k]
          KLRAlgebra Q (({i} : Multiset I) + {j}))
  have hF : ∀ z, F z = juxt Q {i} {j} z * cross Q a (t.swap a) := fun z => rfl
  have hmem : ∀ x, L x ∈ LinearMap.range F := by
    intro x
    have hx : x ∈ (⊤ : Submodule k (KLRAlgebra Q (({i} : Multiset I) + {j}))) :=
      Submodule.mem_top
    rw [← span_crossWords_mul_dotWord Q] at hx
    refine Submodule.span_induction (p := fun x _ => L x ∈ LinearMap.range F) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨w, hw, l, u, rfl⟩
      rw [hL]
      rcases mem_crossWords_pair Q a hw with rfl | rfl
      · have h0 : idem Q t * ((l.map (dotSum Q)).prod * idem Q u * idem Q (t.swap a)) = 0 := by
          rw [mul_assoc, ← mul_assoc, idem_mul_dotWord_comm, mul_assoc]
          by_cases hu : u = t.swap a
          · subst hu
            rw [idem_mul_idem, idem_mul_idem_of_ne Q (pairSeq_swap_ne hij a t).symm, mul_zero]
          · rw [idem_mul_idem_of_ne Q hu, mul_zero, mul_zero]
        rw [one_mul, h0]
        exact zero_mem _
      · by_cases hu : u = t.swap a
        · subst hu
          obtain ⟨z, hz⟩ := exists_juxt_mul_cross_eq_dotWord Q hij s s' a l
          refine ⟨z, ?_⟩
          rw [hF, hz, mul_assoc, mul_assoc, idem_mul_idem, ← mul_assoc, ← mul_assoc,
            idem_mul_crossSum_comm, mul_assoc, ← idem_mul_dotWord_comm, ← mul_assoc,
            crossSum_mul_idem, cross_mul_idem]
        · rw [mul_assoc, mul_assoc, idem_mul_idem_of_ne Q hu, mul_zero, mul_zero, mul_zero]
          exact zero_mem _
    · rw [map_zero]
      exact zero_mem _
    · intro x x' _ _ hx hx'
      rw [map_add]
      exact add_mem hx hx'
    · intro c x _ hx
      rw [map_smul]
      exact Submodule.smul_mem _ c hx
  obtain ⟨z, hz⟩ := hmem y
  exact ⟨z, hz.trans hy⟩

variable (hQ : Q j i = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q i j))

include hij hQ in
/-- The map `z ↦ ι_{i,j}(z) 1_{ij}` is injective on `R(i) ⊗ R(j)`. -/
theorem juxt_pair_mul_idem_injective (s : Seq ({i} : Multiset I)) (s' : Seq ({j} : Multiset I))
    (z : KLRAlgebra Q ({i} : Multiset I) ⊗[k] KLRAlgebra Q ({j} : Multiset I))
    (h : juxt Q {i} {j} z * idem Q (s.append s') = 0) : z = 0 := by
  refine juxt_pair_injective Q hij hQ z ?_
  rw [← h, ← splitIdem_pair Q s s', ← juxt_one, ← map_mul, mul_one]

include hij in
/-- The image of `z ↦ ι_{i,j}(z) 1_{ij}` is `1_{i,j} R(i + j) 1_{ij}`. -/
theorem exists_juxt_mul_idem_eq (s : Seq ({i} : Multiset I)) (s' : Seq ({j} : Multiset I))
    (y : KLRAlgebra Q (({i} : Multiset I) + {j})) (h1 : y * idem Q (s.append s') = y)
    (h2 : splitIdem Q {i} {j} * y = y) : ∃ z, juxt Q {i} {j} z * idem Q (s.append s') = y := by
  rw [splitIdem_pair Q s s'] at h2
  obtain ⟨z, hz⟩ := exists_juxt_eq_of_idem_mul Q hij s s' y h1 h2
  exact ⟨z, by rw [hz, h1]⟩

include hij in
/-- The image of `z ↦ ι_{i,j}(z) τ`, for the crossing `τ` that takes the sequence `j i` to
`i j`, is `1_{i,j} R(i + j) 1_{ji}`. -/
theorem exists_juxt_mul_cross_eq (s : Seq ({i} : Multiset I)) (s' : Seq ({j} : Multiset I))
    (a : Fin (Multiset.card (({i} : Multiset I) + {j}) - 1))
    (y : KLRAlgebra Q (({i} : Multiset I) + {j}))
    (h1 : y * idem Q ((s.append s').swap a) = y) (h2 : splitIdem Q {i} {j} * y = y) :
    ∃ z, juxt Q {i} {j} z * cross Q a ((s.append s').swap a) = y := by
  rw [splitIdem_pair Q s s'] at h2
  exact exists_juxt_mul_cross_eq_of_idem_mul Q hij s s' a y h1 h2

/-- The crossing that takes the sequence `j i` to `i j` has degree `-(j · i)`. -/
theorem cross_pair_swap_mem_grading (c : I → I → ℤ) (s : Seq ({i} : Multiset I))
    (s' : Seq ({j} : Multiset I)) (a : Fin (Multiset.card (({i} : Multiset I) + {j}) - 1)) :
    cross Q a ((s.append s').swap a) ∈ grading c Q (({i} : Multiset I) + {j}) (-c j i) := by
  have h := cross_mem_grading c Q _ a ((s.append s').swap a)
  rwa [Seq.swap_apply_lo, Seq.swap_apply_hi, hi_pair, lo_pair, pairSeq_append_fst,
    pairSeq_append_snd] at h

/-- The sequence `i j`, regarded as a sequence of content `j + i`, is the sequence `j i` with
its two entries exchanged. -/
theorem pairSeq_cast_append (s : Seq ({i} : Multiset I)) (s' : Seq ({j} : Multiset I))
    (a : Fin (Multiset.card (({j} : Multiset I) + {i}) - 1)) :
    (s.append s').cast (add_comm {i} {j}) = (s'.append s).swap a := by
  refine pairSeq_ext ?_ ?_
  · rw [pairSeq_swap_fst, pairSeq_append_snd, Seq.cast_apply]
    exact pairSeq_append_fst s s'
  · rw [pairSeq_swap_snd, pairSeq_append_fst, Seq.cast_apply]
    exact pairSeq_append_snd s s'

end Span

section Decomposition

open scoped DirectSum

open GradedModuleCatB IdemModule

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

attribute [local instance] moduleBase isScalarTower_base

/-- The free graded module of rank one `R(ν){m}`: the row vectors of length one, the vector
with entry `1` in degree `m`. -/
noncomputable abbrev unitModule (ν : Multiset I) (m : ℤ) : GradedModuleCatB (grading c Q ν) :=
  gradedModule (grading c Q ν) (fun _ : Unit => m)
    (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ν)) (IsHomog.single (one_mem_grading c Q ν) m)

/-- The graded module `R(ν) e {m}` cut out by an idempotent `e` of degree `0`. -/
noncomputable abbrev cutModule {ν : Multiset I} (e : KLRAlgebra Q ν)
    (hdeg : e ∈ grading c Q ν 0) (m : ℤ) : GradedModuleCatB (grading c Q ν) :=
  gradedModule (grading c Q ν) (fun _ : Unit => m) (Matrix.of fun _ _ : Unit => e)
    (IsHomog.single hdeg m)

/-- The free graded module of rank one `R(ν){m}` is `R(ν)` as a vector space: the entry of a
row vector of length one. -/
noncomputable def unitEntry (ν : Multiset I) (m : ℤ) :
    unitModule c Q ν m ≃ₗ[k] KLRAlgebra Q ν where
  toFun v := v.1 ()
  map_add' _ _ := rfl
  map_smul' ρ v := (Algebra.smul_def ρ _).symm
  invFun y := ⟨fun _ => y, by
    rw [mem_carrier]
    funext _
    simp [Matrix.vecMul, dotProduct]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The restriction of the module `R(ν + ν') e {m}` cut out by an idempotent `e` is the outer
tensor product of free modules of rank one `R(ν){m₁}` and `R(ν'){m₂}`, through the map
`(r, s) ↦ ι_{ν,ν'}(r ⊗ s) g`, when `g = g e` is homogeneous of degree `m₁ + m₂ - m`, the
map `z ↦ ι_{ν,ν'}(z) g` is injective on `R(ν) ⊗ R(ν')` and its image is
`1_{ν,ν'} R(ν + ν') e`. -/
theorem exists_restriction_decomposition_of_generator {ν ν' : Multiset I}
    {e g : KLRAlgebra Q (ν + ν')} (hdeg : e ∈ grading c Q (ν + ν') 0) (m m₁ m₂ a : ℤ)
    (hm : m₁ + m₂ = m + a) (hge : g * e = g) (hg : g ∈ grading c Q (ν + ν') a)
    (hinj : ∀ z : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν', juxt Q ν ν' z * g = 0 → z = 0)
    (hsurj : ∀ y : KLRAlgebra Q (ν + ν'), y * e = y → splitIdem Q ν ν' * y = y →
      ∃ z, juxt Q ν ν' z * g = y) :
    ∃ φ : ∀ _ : Fin 1,
        unitModule c Q ν m₁ →ₗ[k] unitModule c Q ν' m₂ →ₗ[k] cutModule c Q e hdeg m,
      (∀ (b : Fin 1) (r : KLRAlgebra Q ν) (s : KLRAlgebra Q ν') (v : unitModule c Q ν m₁)
        (w : unitModule c Q ν' m₂),
        φ b (r • v) (s • w) = juxt Q ν ν' (r ⊗ₜ[k] s) • φ b v w) ∧
      (∀ (b : Fin 1) (d d' : ℤ) (v : unitModule c Q ν m₁) (w : unitModule c Q ν' m₂),
        v ∈ (unitModule c Q ν m₁).deg d → w ∈ (unitModule c Q ν' m₂).deg d' →
          φ b v w ∈ (cutModule c Q e hdeg m).deg (d + d')) ∧
      Function.Injective (DirectSum.toModule k (Fin 1) (cutModule c Q e hdeg m)
        fun b => TensorProduct.lift (φ b)) ∧
      ∀ x : cutModule c Q e hdeg m, (∃ t, DirectSum.toModule k (Fin 1) (cutModule c Q e hdeg m)
        (fun b => TensorProduct.lift (φ b)) t = x) ↔ splitIdem Q ν ν' • x = x := by
  let β : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν' →ₗ[k] cutModule c Q e hdeg m :=
    { toFun := fun z => ⟨fun _ => juxt Q ν ν' z * g, by
        rw [mem_carrier]
        funext _
        simp [Matrix.vecMul, dotProduct, mul_assoc, hge]⟩
      map_add' := fun z z' => Subtype.ext (funext fun _ => by
        change juxt Q ν ν' (z + z') * g = juxt Q ν ν' z * g + juxt Q ν ν' z' * g
        rw [map_add, add_mul])
      map_smul' := fun ρ z => Subtype.ext (funext fun _ => by
        change juxt Q ν ν' (ρ • z) * g =
          algebraMap k (KLRAlgebra Q (ν + ν')) ρ * (juxt Q ν ν' z * g)
        rw [map_smul, smul_mul_assoc, Algebra.smul_def]) }
  have hβ : ∀ z, (β z).1 () = juxt Q ν ν' z * g := fun z => rfl
  let E := TensorProduct.congr (unitEntry c Q ν m₁) (unitEntry c Q ν' m₂)
  let φ₀ : unitModule c Q ν m₁ →ₗ[k] unitModule c Q ν' m₂ →ₗ[k]
      cutModule c Q e hdeg m :=
    ((TensorProduct.mk k (KLRAlgebra Q ν) (KLRAlgebra Q ν')).compr₂ β).compl₁₂
      (unitEntry c Q ν m₁).toLinearMap (unitEntry c Q ν' m₂).toLinearMap
  have hlift : ∀ t, TensorProduct.lift φ₀ t = β (E t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul v w => rfl
    | add t t' ht ht' => rw [map_add, ht, ht', map_add, map_add]
  have hrep : ∀ t : ⨁ _ : Fin 1, unitModule c Q ν m₁ ⊗[k] unitModule c Q ν' m₂,
      ∃ w, t = DirectSum.lof k (Fin 1)
        (fun _ => unitModule c Q ν m₁ ⊗[k] unitModule c Q ν' m₂) 0 w := by
    intro t
    induction t using DirectSum.induction_on with
    | zero => exact ⟨0, (map_zero _).symm⟩
    | of b y =>
      obtain rfl : b = 0 := Subsingleton.elim _ _
      exact ⟨y, rfl⟩
    | add t t' ht ht' =>
      obtain ⟨w, rfl⟩ := ht
      obtain ⟨w', rfl⟩ := ht'
      exact ⟨w + w', (map_add _ _ _).symm⟩
  have hΦ : ∀ w, DirectSum.toModule k (Fin 1) (cutModule c Q e hdeg m)
      (fun _ => TensorProduct.lift φ₀) (DirectSum.lof k (Fin 1)
        (fun _ => unitModule c Q ν m₁ ⊗[k] unitModule c Q ν' m₂) 0 w) = β (E w) :=
    fun w => by rw [DirectSum.toModule_lof, hlift]
  refine ⟨fun _ => φ₀, fun _ r s v w => ?_, fun _ d d' v w hv hw i => ?_, fun t t' h => ?_,
    fun x => ⟨?_, fun hx => ?_⟩⟩
  · refine Subtype.ext (funext fun _ => ?_)
    change juxt Q ν ν' ((r * v.1 ()) ⊗ₜ[k] (s * w.1 ())) * g =
      juxt Q ν ν' (r ⊗ₜ[k] s) * (juxt Q ν ν' (v.1 () ⊗ₜ[k] w.1 ()) * g)
    rw [← mul_assoc, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul]
  · have h1 := juxt_mem_grading Q c (hv ()) (hw ())
    have h2 := mul_mem_grading c Q (ν + ν') h1 hg
    have h3 : d - m₁ + (d' - m₂) + a = d + d' - m := by linarith
    rw [h3] at h2
    exact h2
  · obtain ⟨w, rfl⟩ := hrep t
    obtain ⟨w', rfl⟩ := hrep t'
    rw [hΦ, hΦ] at h
    have h1 : juxt Q ν ν' (E w) * g = juxt Q ν ν' (E w') * g := by
      rw [← hβ, ← hβ, h]
    have h2 : E (w - w') = 0 := hinj _ (by rw [map_sub, map_sub, sub_mul, h1, sub_self])
    have h3 : w - w' = 0 := E.injective (h2.trans (map_zero _).symm)
    rw [sub_eq_zero.1 h3]
  · rintro ⟨t, rfl⟩
    obtain ⟨w, rfl⟩ := hrep t
    rw [hΦ]
    refine Subtype.ext (funext fun _ => ?_)
    change splitIdem Q ν ν' * (juxt Q ν ν' (E w) * g) = juxt Q ν ν' (E w) * g
    rw [← mul_assoc, ← juxt_one, ← map_mul, one_mul]
  · have h1 : x.1 () * e = x.1 () := by
      have h := x.2
      rw [mem_carrier] at h
      have h' := congrFun h ()
      simpa [Matrix.vecMul, dotProduct] using h'
    have h2 : splitIdem Q ν ν' * x.1 () = x.1 () := congrFun (congrArg Subtype.val hx) ()
    obtain ⟨z, hz⟩ := hsurj _ h1 h2
    refine ⟨DirectSum.lof k (Fin 1)
      (fun _ => unitModule c Q ν m₁ ⊗[k] unitModule c Q ν' m₂) 0 (E.symm z), ?_⟩
    rw [hΦ, LinearEquiv.apply_symm_apply]
    exact Subtype.ext (funext fun _ => hz)

end Decomposition

end KLRAlgebra
