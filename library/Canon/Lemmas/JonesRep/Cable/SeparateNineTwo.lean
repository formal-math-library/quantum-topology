import Canon.Lemmas.JonesRep.Cable.FaceSector
import Canon.Lemmas.JonesRep.Cable.Coarse
import Canon.Lemmas.JonesRep.EntryMultiplier

/-!
# Separating two sectors that differ by blocks of dimension one

In the tower of a face model the sectors at `n + 1` steps are separated from each other by the
traceless matrices of a block (a sector at `n` steps) that occurs in one of them and not in the
other. This fails when the blocks in which two sectors differ have dimension one. For the
cables of two strands at `r = 9` this happens once: at four steps the sectors `3` and `5` both
have dimension six, with the blocks `1, 3, 5` and `3, 5, 7`, and the blocks `1` and `7` have
dimension one.

This file separates these two sectors by an entrywise multiplier
(`Canon/Lemmas/JonesRep/EntryMultiplier.lean`): the first generator is diagonal in the walks,
with an entry that depends on the vertex after two steps, so its ratio filter keeps the entries
between walks through `3` and through `1` after two steps; two diagonal matrices of the blocks
`3` and `5` then remove all of these entries except the one between the walk of the block `1`
and a walk of the block `3`, which only the sector `3` has.

* `JonesRep.Face.succ_single_diagonal`: the image one level up of a diagonal matrix of one
  sector is diagonal.
* `JonesRep.Face.exists_ne_zero_eq_zero_nine_two`: the separation of the sectors `3` and `5`, for
  a space of families with the properties used.
* `JonesRep.Face.exists_mem_su_nine_two`: the separation in the Lie algebra of a face model on
  this graph, in the form that `JonesRep.Face.dense_of_sectorImage` takes, from the claim of the
  induction for three steps; the condition on the ratios is reduced to five inequalities between
  the three entries of the first generator (`JonesRep.Face.ratio_isolated_of_sq_ne`).
-/

namespace JonesRep.Face

open Matrix

section Diagonal

variable {r : ℕ} {adm : ℕ → ℕ → Prop} [DecidableRel adm] {n : ℕ}

omit [DecidableRel adm] in
/-- The image one level up of a diagonal matrix on the sector `a` is diagonal: its entry at a
walk through `a` before the last step is the entry at the walk without its last step. -/
theorem succ_single_diagonal (a : Fin r) (d : Walk r adm n a → ℂ) (ℓ : Fin r) :
    succ (Pi.single a (diagonal d) : Alg r adm n) ℓ =
      diagonal fun P : Walk r adm (n + 1) ℓ =>
        if h : P.vertex n = a then d (P.init a h) else 0 := by
  ext P Q
  rw [succ_single_apply]
  by_cases hPQ : P = Q
  · subst hPQ
    rw [diagonal_apply_eq]
    by_cases h : P.vertex n = a
    · rw [dif_pos ⟨h, h⟩, dif_pos h, diagonal_apply_eq]
    · rw [dif_neg (fun h' => h h'.1), dif_neg h]
  · rw [diagonal_apply_ne _ hPQ]
    by_cases h : P.vertex n = a ∧ Q.vertex n = a
    · rw [dif_pos h, diagonal_apply_ne]
      intro e
      apply hPQ
      have ha : adm a ℓ := h.1 ▸ P.adm_last
      calc P = (P.init a h.1).snoc ℓ.2 ha := (P.snoc_init a h.1 ℓ.2 ha).symm
        _ = (Q.init a h.2).snoc ℓ.2 ha := by rw [e]
        _ = Q := Q.snoc_init a h.2 ℓ.2 ha
    · rw [dif_neg h]

end Diagonal

section NineTwo

open Cable

variable {n ℓ : ℕ}

/-- The edges of the graph of the cables of two strands at `r = 9`. -/
theorem adm_nine_two {a d : ℕ} (h : Adm 9 2 a d) :
    0 < a ∧ 0 < d ∧ (a + d) % 2 = 0 ∧ a ≤ d + 2 ∧ d ≤ a + 2 ∧ 4 ≤ a + d ∧ a + d ≤ 14 := by
  unfold Adm at h
  omega

/-- A walk on the graph of the cables of two strands at `r = 9` visits `3` after one step. -/
theorem vertex_one_nine_two (w : Walk 9 (Adm 9 2) (n + 1) ℓ) : w.vertex 1 = 3 := by
  have h : Adm 9 2 (w.vertex 0) (w.vertex 1) := w.adm_vertex (j := 0) (by omega)
  rw [w.vertex_zero] at h
  have h' := adm_nine_two h
  omega

/-- Two walks of three steps to the same vertex on the graph of the cables of two strands at
`r = 9` are equal if they visit the same vertex after two steps. -/
theorem eq_of_vertex_two_nine_two {v v' : Walk 9 (Adm 9 2) 3 ℓ}
    (h : v.vertex 2 = v'.vertex 2) : v = v' := by
  refine Walk.ext_vertex fun j hj => ?_
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj' with rfl | rfl | rfl | rfl
  · rw [v.vertex_zero, v'.vertex_zero]
  · rw [vertex_one_nine_two, vertex_one_nine_two]
  · exact h
  · rw [v.vertex_last, v'.vertex_last]

/-- The diagonal entries of the image at four steps of the diagonal root vector of two walks of
three steps, determined by their vertices after two steps. -/
theorem succ_single_suD_nine_two (c : Fin 9) {x y : ℕ} (p p' : Walk 9 (Adm 9 2) 3 c)
    (hp : p.vertex 2 = x) (hp' : p'.vertex 2 = y) (ℓ : Fin 9) :
    succ (Pi.single c (suD p p') : Alg 9 (Adm 9 2) 3) ℓ =
      diagonal fun P : Walk 9 (Adm 9 2) 4 ℓ =>
        if P.vertex 3 = c then
          (if P.vertex 2 = x then Complex.I else 0) - (if P.vertex 2 = y then Complex.I else 0)
        else 0 := by
  rw [suD_eq_diagonal, succ_single_diagonal]
  congr 1
  funext P
  by_cases h : P.vertex 3 = c
  · rw [dif_pos h, if_pos h]
    have e1 : P.init c h = p ↔ P.vertex 2 = x := by
      constructor
      · intro e
        rw [← hp, ← e, P.vertex_init c h (by omega)]
      · intro e
        apply eq_of_vertex_two_nine_two
        rw [P.vertex_init c h (by omega), e, hp]
    have e2 : P.init c h = p' ↔ P.vertex 2 = y := by
      constructor
      · intro e
        rw [← hp', ← e, P.vertex_init c h (by omega)]
      · intro e
        apply eq_of_vertex_two_nine_two
        rw [P.vertex_init c h (by omega), e, hp']
    simp only [e1, e2]
  · rw [dif_neg h, if_neg h]

/-- **Separation of the sectors `3` and `5` at four steps** for the cables of two strands at
`r = 9`. Let `𝔥` be a space of families of skew-Hermitian matrices on the walks of four steps,
closed under commutators, stable under the conjugation by the diagonal family with the entries
`s (w.vertex 2)` (the first generator), where the ratio `s 3 / s 1` is different from the
other ratios of `s 1`, `s 3`, `s 5`, and containing the images of the diagonal root vectors of
the blocks `3` and `5`. If some element of `𝔥` has a nonzero entry, in the sector `3`, between
the walk through `3, 1` and the walk through `1, 3` after two and three steps, then some element
of `𝔥` vanishes on the sector `5` and not on the sector `3`. -/
theorem exists_ne_zero_eq_zero_nine_two {𝔥 : Submodule ℝ (Alg 9 (Adm 9 2) 4)}
    (hLie : ∀ X ∈ 𝔥, ∀ Y ∈ 𝔥, X * Y - Y * X ∈ 𝔥) (hskew : ∀ X ∈ 𝔥, ∀ ℓ, (X ℓ)ᴴ = -X ℓ)
    {s : ℕ → ℂ}
    (hS : ∀ X ∈ 𝔥, (fun ℓ : Fin 9 =>
      diagonal (fun w : Walk 9 (Adm 9 2) 4 ℓ => s (w.vertex 2)) * X ℓ *
        diagonal fun w : Walk 9 (Adm 9 2) 4 ℓ => star (s (w.vertex 2))) ∈ 𝔥)
    (hρ : ∀ x y : ℕ, (x = 1 ∨ x = 3 ∨ x = 5) → (y = 1 ∨ y = 3 ∨ y = 5) →
      (s x * star (s y) = s 3 * star (s 1) ∨ s x * star (s y) = star (s 3 * star (s 1))) →
        (x = 3 ∧ y = 1) ∨ (x = 1 ∧ y = 3))
    (p₃ p₅ : Walk 9 (Adm 9 2) 3 (3 : Fin 9)) (hp₃ : p₃.vertex 2 = 3) (hp₅ : p₅.vertex 2 = 5)
    (u₃ u₅ : Walk 9 (Adm 9 2) 3 (5 : Fin 9)) (hu₃ : u₃.vertex 2 = 3) (hu₅ : u₅.vertex 2 = 5)
    (hH₁ : succ (Pi.single (3 : Fin 9) (suD p₃ p₅) : Alg 9 (Adm 9 2) 3) ∈ 𝔥)
    (hH₂ : succ (Pi.single (5 : Fin 9) (suD u₃ u₅) : Alg 9 (Adm 9 2) 3) ∈ 𝔥)
    {X : Alg 9 (Adm 9 2) 4} (hX : X ∈ 𝔥) {q p : Walk 9 (Adm 9 2) 4 (3 : Fin 9)}
    (hq2 : q.vertex 2 = 3) (hq3 : q.vertex 3 = 1) (hp2 : p.vertex 2 = 1)
    (hXqp : X 3 q p ≠ 0) : ∃ Y ∈ 𝔥, Y 3 ≠ 0 ∧ Y 5 = 0 := by
  -- the two diagonal elements and their entries
  let η₁ : ∀ ℓ : Fin 9, Walk 9 (Adm 9 2) 4 ℓ → ℂ := fun ℓ P =>
    if P.vertex 3 = 3 then
      (if P.vertex 2 = 3 then Complex.I else 0) - (if P.vertex 2 = 5 then Complex.I else 0)
    else 0
  let η₂ : ∀ ℓ : Fin 9, Walk 9 (Adm 9 2) 4 ℓ → ℂ := fun ℓ P =>
    if P.vertex 3 = 5 then
      (if P.vertex 2 = 3 then Complex.I else 0) - (if P.vertex 2 = 5 then Complex.I else 0)
    else 0
  have h₁ : (fun ℓ : Fin 9 => diagonal (η₁ ℓ)) ∈ 𝔥 := by
    have e : succ (Pi.single (3 : Fin 9) (suD p₃ p₅) : Alg 9 (Adm 9 2) 3) =
        fun ℓ : Fin 9 => diagonal (η₁ ℓ) := by
      funext ℓ
      exact succ_single_suD_nine_two 3 p₃ p₅ hp₃ hp₅ ℓ
    rw [← e]; exact hH₁
  have h₂ : (fun ℓ : Fin 9 => diagonal (η₂ ℓ)) ∈ 𝔥 := by
    have e : succ (Pi.single (5 : Fin 9) (suD u₃ u₅) : Alg 9 (Adm 9 2) 3) =
        fun ℓ : Fin 9 => diagonal (η₂ ℓ) := by
      funext ℓ
      exact succ_single_suD_nine_two 5 u₃ u₅ hu₃ hu₅ ℓ
    rw [← e]; exact hH₂
  -- the multiplier
  have m₀ := isMultiplier_ratio (s := fun (ℓ : Fin 9) (w : Walk 9 (Adm 9 2) 4 ℓ) => s (w.vertex 2))
    hskew hS (s 3 * star (s 1))
  have m₁ := isMultiplier_of_diagonal hLie h₁
  have m₂ := isMultiplier_of_diagonal hLie h₂
  have hμ := (m₀.mul (isMultiplier_one.add (m₁.mul m₁))).mul (isMultiplier_one.add (m₂.mul m₂))
  refine exists_ne_zero_eq_zero_of_isMultiplier hμ (i := 3) (j := 5) ?_ (p := q) (q := p) ?_
    hX hXqp
  · -- the multiplier vanishes on the sector `5`
    intro a b
    have ha2' : Adm 9 2 (a.vertex 1) (a.vertex 2) := a.adm_vertex (j := 1) (by omega)
    have hb2' : Adm 9 2 (b.vertex 1) (b.vertex 2) := b.adm_vertex (j := 1) (by omega)
    have ha3' : Adm 9 2 (a.vertex 2) (a.vertex 3) := a.adm_vertex (j := 2) (by omega)
    have hb3' : Adm 9 2 (b.vertex 2) (b.vertex 3) := b.adm_vertex (j := 2) (by omega)
    have ha4' : Adm 9 2 (a.vertex 3) (a.vertex 4) := a.adm_vertex (j := 3) (by omega)
    have hb4' : Adm 9 2 (b.vertex 3) (b.vertex 4) := b.adm_vertex (j := 3) (by omega)
    have ha1 := vertex_one_nine_two a
    have hb1 := vertex_one_nine_two b
    have ha2 := adm_nine_two ha2'
    have hb2 := adm_nine_two hb2'
    have ha3 := adm_nine_two ha3'
    have hb3 := adm_nine_two hb3'
    have ha4 := adm_nine_two ha4'
    have hb4 := adm_nine_two hb4'
    have ha5 : a.vertex 4 = 5 := a.vertex_last
    have hb5 : b.vertex 4 = 5 := b.vertex_last
    have hax : a.vertex 2 = 1 ∨ a.vertex 2 = 3 ∨ a.vertex 2 = 5 := by omega
    have hbx : b.vertex 2 = 1 ∨ b.vertex 2 = 3 ∨ b.vertex 2 = 5 := by omega
    by_cases hc : s (a.vertex 2) * star (s (b.vertex 2)) = s 3 * star (s 1) ∨
        s (a.vertex 2) * star (s (b.vertex 2)) = star (s 3 * star (s 1))
    · rcases hρ _ _ hax hbx hc with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · have hb3'' : b.vertex 3 = 3 := by omega
        have ha3'' : a.vertex 3 = 3 ∨ a.vertex 3 = 5 := by omega
        rcases ha3'' with h3 | h3
        · simp [η₁, η₂, hA, hB, hb3'', h3]
        · simp [η₁, η₂, hA, hB, hb3'', h3]
      · have ha3'' : a.vertex 3 = 3 := by omega
        have hb3'' : b.vertex 3 = 3 ∨ b.vertex 3 = 5 := by omega
        rcases hb3'' with h3 | h3
        · simp [η₁, η₂, hA, hB, ha3'', h3]
        · simp [η₁, η₂, hA, hB, ha3'', h3]
    · show (if _ then (1 : ℂ) else 0) * _ * _ = 0
      rw [if_neg hc, zero_mul, zero_mul]
  · -- and not at the entry `(q, p)` of the sector `3`
    have hp1 := vertex_one_nine_two p
    have hp3'' : Adm 9 2 (p.vertex 2) (p.vertex 3) := p.adm_vertex (j := 2) (by omega)
    have hp3 := adm_nine_two hp3''
    have hp3' : p.vertex 3 = 3 := by omega
    simp [η₁, η₂, hq2, hq3, hp2, hp3']

/-- The first generator of a face model on the graph of the cables of two strands at `r = 9` is
diagonal: a walk visits `3` after one step, and the entry depends on its vertex after two
steps. -/
theorem gen_zero_nine_two (B : ℕ → ℕ → ℕ → ℕ → ℂ) (n ℓ : ℕ) :
    gen 9 (Adm 9 2) B (n + 1) ℓ 0 =
      diagonal fun w : Walk 9 (Adm 9 2) (n + 1) ℓ => B 1 (w.vertex 2) 3 3 := by
  ext p q
  rw [gen_apply]
  by_cases hpq : p = q
  · subst hpq
    rw [if_pos (fun _ _ => rfl), diagonal_apply_eq, p.vertex_zero, vertex_one_nine_two]
  · rw [diagonal_apply_ne _ hpq, if_neg]
    intro h
    apply hpq
    refine Walk.ext_vertex fun j hj => ?_
    by_cases hj1 : j = 1
    · subst hj1
      rw [vertex_one_nine_two, vertex_one_nine_two]
    · exact (Walk.forall_ne_iff p q 0).1 h j (by omega) hj1

/-- A walk on the graph of the cables of two strands at `r = 9` with prescribed vertices. -/
theorem exists_walk_nine_two {n ℓ : ℕ} (f : ℕ → ℕ) (h0 : f 0 = 1) (hn : f n = ℓ)
    (hlt : ∀ j, j ≤ n → f j < 9) (hadm : ∀ j, j < n → Adm 9 2 (f j) (f (j + 1))) :
    ∃ w : Walk 9 (Adm 9 2) n ℓ, ∀ j, j ≤ n → w.vertex j = f j :=
  ⟨Walk.ofFun f h0 hn hlt hadm, fun _ hj => Walk.vertex_ofFun h0 hn hlt hadm hj⟩

/-- Three numbers of modulus one, pairwise different and with `s₁² ≠ s₃ s₅`, `s₃² ≠ s₁ s₅`: the
ratio `s₃ / s₁` and its inverse are not among the other ratios. -/
theorem ratio_isolated_of_sq_ne {s : ℕ → ℂ}
    (hs : ∀ x, x = 1 ∨ x = 3 ∨ x = 5 → s x * star (s x) = 1)
    (h13 : s 1 ≠ s 3) (h35 : s 3 ≠ s 5) (h15 : s 1 ≠ s 5) (h1 : s 1 ^ 2 ≠ s 3 * s 5)
    (h3 : s 3 ^ 2 ≠ s 1 * s 5) (x y : ℕ) (hx : x = 1 ∨ x = 3 ∨ x = 5)
    (hy : y = 1 ∨ y = 3 ∨ y = 5)
    (h : s x * star (s y) = s 3 * star (s 1) ∨ s x * star (s y) = star (s 3 * star (s 1))) :
    (x = 3 ∧ y = 1) ∨ (x = 1 ∧ y = 3) := by
  have u1 := hs 1 (Or.inl rfl)
  have u3 := hs 3 (Or.inr (Or.inl rfl))
  have u5 := hs 5 (Or.inr (Or.inr rfl))
  have n1 : s 1 ≠ 0 := fun e => by rw [e, zero_mul] at u1; exact zero_ne_one u1
  have n3 : s 3 ≠ 0 := fun e => by rw [e, zero_mul] at u3; exact zero_ne_one u3
  have n5 : s 5 ≠ 0 := fun e => by rw [e, zero_mul] at u5; exact zero_ne_one u5
  have key : s x * s 1 = s 3 * s y ∨ s x * s 3 = s 1 * s y := by
    have uy := hs y hy
    rcases h with h | h
    · left
      linear_combination (s y * s 1) * h - (s x * s 1) * uy + (s 3 * s y) * u1
    · right
      rw [star_mul', star_star] at h
      linear_combination (s y * s 3) * h - (s x * s 3) * uy + (s 1 * s y) * u3
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exfalso
    rcases key with k | k
    · exact h13 (mul_right_cancel₀ n1 k)
    · exact h13 (mul_left_cancel₀ n1 k).symm
  · exact Or.inr ⟨rfl, rfl⟩
  · exfalso
    rcases key with k | k
    · exact h1 (by rw [pow_two]; exact k)
    · exact h35 (mul_left_cancel₀ n1 k)
  · exact Or.inl ⟨rfl, rfl⟩
  · exfalso
    rcases key with k | k
    · exact h13 (mul_left_cancel₀ n3 k)
    · exact h13 (mul_right_cancel₀ n3 k).symm
  · exfalso
    rcases key with k | k
    · exact h15 (mul_left_cancel₀ n3 k)
    · exact h3 (by rw [pow_two]; exact k)
  · exfalso
    rcases key with k | k
    · exact h35 (mul_right_cancel₀ n1 k).symm
    · exact h1 (by rw [pow_two]; linear_combination -k)
  · exfalso
    rcases key with k | k
    · exact h3 (by rw [pow_two]; linear_combination -k)
    · exact h15 (mul_right_cancel₀ n3 k).symm
  · exfalso
    rcases key with k | k
    · exact h13 (mul_left_cancel₀ n5 (by linear_combination k))
    · exact h13 (mul_left_cancel₀ n5 (by linear_combination k)).symm

/-- **Separation of the sectors `3` and `5` at four steps in the Lie algebra** of a face model on
the graph of the cables of two strands at `r = 9`. Suppose the claim of the induction holds for
three steps, the first generator is unitary, its three entries `B 1 d 3 3`, `d = 1, 3, 5`, are
pairwise different with `s₁² ≠ s₃ s₅` and `s₃² ≠ s₁ s₅`, and every traceless skew-Hermitian
matrix on the sector `3` is the component of a family of `su`. Then some family of `su`
vanishes on the sector `5` and not on the sector `3`. -/
theorem exists_mem_su_nine_two {B : ℕ → ℕ → ℕ → ℕ → ℂ} (hd : Dense 9 (Adm 9 2) B 3)
    (hB : ∀ ℓ : Fin 9, gen 9 (Adm 9 2) B 4 ℓ 0 ∈ Matrix.unitaryGroup (Walk 9 (Adm 9 2) 4 ℓ) ℂ)
    (h13 : B 1 1 3 3 ≠ B 1 3 3 3) (h35 : B 1 3 3 3 ≠ B 1 5 3 3) (h15 : B 1 1 3 3 ≠ B 1 5 3 3)
    (h1 : B 1 1 3 3 ^ 2 ≠ B 1 3 3 3 * B 1 5 3 3) (h3 : B 1 3 3 3 ^ 2 ≠ B 1 1 3 3 * B 1 5 3 3)
    (hproj : ∀ Z : Matrix (Walk 9 (Adm 9 2) 4 (3 : Fin 9)) (Walk 9 (Adm 9 2) 4 (3 : Fin 9)) ℂ,
      Zᴴ = -Z → Z.trace = 0 → Z ∈ sectorImage 9 (Adm 9 2) B 4 3) :
    ∃ X ∈ su 9 (Adm 9 2) B 4, X 3 ≠ 0 ∧ X 5 = 0 := by
  -- the walks
  obtain ⟨p₃, hp₃⟩ : ∃ w : Walk 9 (Adm 9 2) 3 (3 : Fin 9),
      ∀ j, j ≤ 3 → w.vertex j = [1, 3, 3, 3].getD j 0 :=
    exists_walk_nine_two _ rfl rfl (by decide) (by decide)
  obtain ⟨p₅, hp₅⟩ : ∃ w : Walk 9 (Adm 9 2) 3 (3 : Fin 9),
      ∀ j, j ≤ 3 → w.vertex j = [1, 3, 5, 3].getD j 0 :=
    exists_walk_nine_two _ rfl rfl (by decide) (by decide)
  obtain ⟨u₃, hu₃⟩ : ∃ w : Walk 9 (Adm 9 2) 3 (5 : Fin 9),
      ∀ j, j ≤ 3 → w.vertex j = [1, 3, 3, 5].getD j 0 :=
    exists_walk_nine_two _ rfl rfl (by decide) (by decide)
  obtain ⟨u₅, hu₅⟩ : ∃ w : Walk 9 (Adm 9 2) 3 (5 : Fin 9),
      ∀ j, j ≤ 3 → w.vertex j = [1, 3, 5, 5].getD j 0 :=
    exists_walk_nine_two _ rfl rfl (by decide) (by decide)
  obtain ⟨q, hq⟩ : ∃ w : Walk 9 (Adm 9 2) 4 (3 : Fin 9),
      ∀ j, j ≤ 4 → w.vertex j = [1, 3, 3, 1, 3].getD j 0 :=
    exists_walk_nine_two _ rfl rfl (by decide) (by decide)
  obtain ⟨p, hp⟩ : ∃ w : Walk 9 (Adm 9 2) 4 (3 : Fin 9),
      ∀ j, j ≤ 4 → w.vertex j = [1, 3, 1, 3, 3].getD j 0 :=
    exists_walk_nine_two _ rfl rfl (by decide) (by decide)
  obtain ⟨t, ht⟩ : ∃ w : Walk 9 (Adm 9 2) 4 (3 : Fin 9),
      ∀ j, j ≤ 4 → w.vertex j = [1, 3, 5, 3, 3].getD j 0 :=
    exists_walk_nine_two _ rfl rfl (by decide) (by decide)
  have hqp : q ≠ p := by
    intro e
    have h1 := hq 2 (by norm_num)
    rw [e, hp 2 (by norm_num)] at h1
    exact absurd h1 (by decide)
  -- the entries of the first generator have modulus one
  have hunit : ∀ {ℓ : Fin 9} (w : Walk 9 (Adm 9 2) 4 ℓ),
      B 1 (w.vertex 2) 3 3 * star (B 1 (w.vertex 2) 3 3) = 1 := by
    intro ℓ w
    have h := Matrix.mem_unitaryGroup_iff.1 (hB ℓ)
    rw [gen_zero_nine_two, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
      at h
    have h' := congrFun (congrFun h w) w
    rwa [diagonal_apply_eq, one_apply_eq] at h'
  have hs : ∀ x, x = 1 ∨ x = 3 ∨ x = 5 → B 1 x 3 3 * star (B 1 x 3 3) = 1 := by
    rintro x (rfl | rfl | rfl)
    · have h := hunit p
      rwa [hp 2 (by norm_num)] at h
    · have h := hunit q
      rwa [hq 2 (by norm_num)] at h
    · have h := hunit t
      rwa [ht 2 (by norm_num)] at h
  -- a family of `su` with a nonzero entry between the blocks `1` and `3` of the sector `3`
  obtain ⟨X, hX, hX3⟩ := mem_sectorImage.1 (hproj (suA q p) (suA_conjTranspose q p)
    (suA_trace hqp))
  refine exists_ne_zero_eq_zero_nine_two (𝔥 := su 9 (Adm 9 2) B 4)
    (fun X hX Y hY => su_bracket hX hY) (fun X hX ℓ => (hX.2 ℓ).1) (s := fun d => B 1 d 3 3)
    (fun X hX => ?_) (ratio_isolated_of_sq_ne hs h13 h35 h15 h1 h3) p₃ p₅ (hp₃ 2 (by norm_num))
    (hp₅ 2 (by norm_num)) u₃ u₅ (hu₃ 2 (by norm_num)) (hu₅ 2 (by norm_num))
    (hd.succ_single_mem_su 3 (suD_conjTranspose _ _) (suD_trace _ _))
    (hd.succ_single_mem_su 5 (suD_conjTranspose _ _) (suD_trace _ _)) hX (q := q) (p := p)
    (hq 2 (by norm_num)) (hq 3 (by norm_num)) (hp 2 (by norm_num)) ?_
  · have h := su_conj_braid (k := 0) (by norm_num) hB hX
    have e : braid 9 (Adm 9 2) B 4 0 * X * star (braid 9 (Adm 9 2) B 4 0) =
        fun ℓ : Fin 9 => diagonal (fun w : Walk 9 (Adm 9 2) 4 ℓ => B 1 (w.vertex 2) 3 3) * X ℓ *
          diagonal fun w : Walk 9 (Adm 9 2) 4 ℓ => star (B 1 (w.vertex 2) 3 3) := by
      funext ℓ
      show gen 9 (Adm 9 2) B 4 ℓ 0 * X ℓ * star (gen 9 (Adm 9 2) B 4 ℓ 0) = _
      rw [gen_zero_nine_two, star_eq_conjTranspose, diagonal_conjTranspose]
      rfl
    rw [e] at h
    exact h
  · rw [hX3]
    simp [suA, hqp, hqp.symm]

end NineTwo

end JonesRep.Face
