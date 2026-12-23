/-
Two differentials of a Rickard complex compose to zero.
-/
import Canon.Lemmas.FoamCategories.Rickard.BlockNilHecke
import Canon.Lemmas.FoamCategories.Rickard.Diagrams
import Canon.Lemmas.FoamCategories.Rickard.NestedCups

/-!
# Two differentials of a Rickard complex compose to zero

Take three terms, the blocks of `(p, q)`, `(p + 1, q + 1)` and `(p + 2, q + 2)` strands, in a
2-category presented with the generators of Khovanov and Lauda whose relations contain theirs,
for a matrix `Q` with `Q i i = 0`. The idempotent in the middle moves through the next cup and
is absorbed by the last one, and the two cups then vanish against it: a crossing of their left
legs is one of their right legs, the idempotent contains the crossing on the left and kills the
one on the right (`FoamCat.cup_idem_cup_eq_zero`). The caps are the same with the crossings of
all the strands (`FoamCat.cap_idem_cap_eq_zero`).
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody
open KLRAlgebra (nilLong nilStair nilLong_congr nilStair_congr)

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

section Parts

variable {a b : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
  (Gen.cod leftCod) R} (f : a ⟶ b)

/-- A 2-endomorphism of `f` that lives on the left part `p` of the word `p ++ q`. -/
def IsLeftPart (p q : List (Letter I)) (x : End f) : Prop :=
  ∃ M ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
    (wordAct (act α) q a.as) p p, toEnd f (whisk k [] q M) = x

/-- A 2-endomorphism of `f` that lives on the right part `q` of the word `p ++ q`. -/
def IsRightPart (p q : List (Letter I)) (x : End f) : Prop :=
  ∃ N ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as q q,
    toEnd f (whisk k p [] N) = x

variable {f}

/-- 2-endomorphisms of the two parts of a word commute. -/
theorem IsLeftPart.commute {p q : List (Letter I)} {x y : End f} (hf : f.1 = p ++ q)
    (hx : IsLeftPart f p q x) (hy : IsRightPart f p q y) : Commute x y := by
  obtain ⟨M, hM, rfl⟩ := hx
  obtain ⟨N, hN, rfl⟩ := hy
  have hM' : whisk k [] q M ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) a.as f.1 f.1 := by
    rw [hf]; exact whisk_right_mem_cells q rfl hM
  have hN' : whisk k p [] N ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) a.as f.1 f.1 := by
    rw [hf]; exact whisk_left_mem_cells p hN
  refine toEnd_comm hM' hN' ?_
  rw [hf]
  exact comm_mem_ideal hN hM

variable (f) (ε : ℤˣ) (i : I) (m : ℕ) (w : List (Letter I))

/-- A diagram of a family of blocks on the first block is on the left part. -/
theorem isLeftPart_block {A : X → ℤˣ → I → ℕ → List (Letter I) → List (Letter I) →
      PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hA : IsBlockFamily α leftReg leftDom leftCod A) :
    IsLeftPart f (List.replicate m (ε, i)) w (toEnd f (A a.as ε i m [] w)) :=
  ⟨A (wordAct (act α) w a.as) ε i m [] [], by simpa using hA.mem_cells _ ε i m [] [],
    by rw [hA.whisk_eq ε i m [] w [] [] rfl, List.append_nil, List.nil_append]⟩

/-- A diagram of a family of blocks on the last block is on the right part. -/
theorem isRightPart_block {A : X → ℤˣ → I → ℕ → List (Letter I) → List (Letter I) →
      PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hA : IsBlockFamily α leftReg leftDom leftCod A) :
    IsRightPart f w (List.replicate m (ε, i)) (toEnd f (A a.as ε i m w [])) :=
  ⟨A a.as ε i m [] [], by simpa using hA.mem_cells _ ε i m [] [],
    by rw [hA.whisk_eq (lam := a.as) (mu := a.as) ε i m w [] [] [] rfl, List.append_nil,
      List.append_nil]⟩

/-- A dot on the first block is on the left part. -/
theorem isLeftPart_blockDot {r : ℕ} (hr : r < m) :
    IsLeftPart f (List.replicate m (ε, i)) w (blockDot f ε i [] w m r) := by
  refine ⟨strandDot k α (wordAct (act α) w a.as) ε i (List.replicate r (ε, i))
    (List.replicate (m - 1 - r) (ε, i)), ?_, ?_⟩
  · have h := strandDot_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) (wordAct (act α) w a.as) ε i ([] ++ List.replicate r (ε, i))
      (List.replicate (m - 1 - r) (ε, i) ++ [])
    rw [replicate_append_cons_append _ _ _ hr] at h
    simpa using h
  · rw [whisk_strandDot_of_eq ε i [] w _ _ rfl, blockDot]

/-- A crossing on the first block is on the left part. -/
theorem isLeftPart_blockCross {r : ℕ} (hr : r + 1 < m) :
    IsLeftPart f (List.replicate m (ε, i)) w (blockCross f ε i [] w m r) := by
  refine ⟨strandCross k α (wordAct (act α) w a.as) ε i (List.replicate r (ε, i))
    (List.replicate (m - 2 - r) (ε, i)), ?_, ?_⟩
  · have h := strandCross_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) (wordAct (act α) w a.as) ε i ([] ++ List.replicate r (ε, i))
      (List.replicate (m - 2 - r) (ε, i) ++ [])
    rw [replicate_append_cons_cons_append _ _ _ hr] at h
    simpa using h
  · rw [whisk_strandCross_of_eq ε i [] w _ _ rfl, blockCross]

/-- A crossing on the last block is on the right part. -/
theorem isRightPart_blockCross {r : ℕ} (hr : r + 1 < m) :
    IsRightPart f w (List.replicate m (ε, i)) (blockCross f ε i w [] m r) := by
  refine ⟨strandCross k α a.as ε i (List.replicate r (ε, i))
    (List.replicate (m - 2 - r) (ε, i)), ?_, ?_⟩
  · have h := strandCross_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) a.as ε i ([] ++ List.replicate r (ε, i))
      (List.replicate (m - 2 - r) (ε, i) ++ [])
    rw [replicate_append_cons_cons_append _ _ _ hr] at h
    simpa using h
  · rw [whisk_strandCross_of_eq (lam := a.as) (mu := a.as) ε i w [] _ _ rfl, blockCross]

end Parts

/-- The signed crossings of all the strands form a family of diagrams on blocks. -/
theorem isBlockFamily_signedLong :
    IsBlockFamily α leftReg leftDom leftCod (signedLong (I := I) k α) where
  mem_cells lam ε i m u v := signedLong_mem_cells lam ε i u v m
  whisk_eq ε i m u' v' u v hv := by
    rw [signedLong, signedLong, map_smul, whisk_longCross ε i m u' v' u v hv]

/-- The staircases of dots form a family of diagrams on blocks. -/
theorem isBlockFamily_stairDots :
    IsBlockFamily α leftReg leftDom leftCod (stairDots (I := I) k α) where
  mem_cells lam ε i m u v := stairDots_mem_cells lam ε i m u v
  whisk_eq ε i m u' v' u v hv := whisk_stairDots ε i m u' v' u v hv

section Exchange

variable {a b : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
  (Gen.cod leftCod) R} {A B : X → ℤˣ → I → ℕ → List (Letter I) → List (Letter I) →
    PreCell k (Letter I) (Gen I X (LeftGen I X))}

/-- Diagrams on two blocks move through a generator that stands between the blocks. -/
theorem toEnd_blocks_comp_gen (hA : IsBlockFamily α leftReg leftDom leftCod A)
    (hB : IsBlockFamily α leftReg leftDom leftCod B) {g : X → Gen I X (LeftGen I X)}
    {d c : List (Letter I)} (hg : ∀ lam u v, gen k α lam u g v ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam (u ++ d ++ v) (u ++ c ++ v))
    (hdc : ∀ μ, wordAct (act α) d μ = wordAct (act α) c μ) (ε ε' : ℤˣ) (i : I) (p q : ℕ)
    {f f' : a ⟶ b}
    (hf : f.1 = List.replicate p (ε, i) ++ d ++ List.replicate q (ε', i))
    (hf' : f'.1 = List.replicate p (ε, i) ++ c ++ List.replicate q (ε', i))
    (hm : gen k α a.as (List.replicate p (ε, i)) g (List.replicate q (ε', i)) ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as f.1 f'.1) :
    (toEnd f (A a.as ε i p [] (d ++ List.replicate q (ε', i)) *
        B a.as ε' i q (List.replicate p (ε, i) ++ d) []) : f ⟶ f) ≫
        cell f f' (gen k α a.as (List.replicate p (ε, i)) g (List.replicate q (ε', i))) hm =
      cell f f' (gen k α a.as (List.replicate p (ε, i)) g (List.replicate q (ε', i))) hm ≫
        toEnd f' (A a.as ε i p [] (c ++ List.replicate q (ε', i)) *
          B a.as ε' i q (List.replicate p (ε, i) ++ c) []) := by
  set P := List.replicate p (ε, i)
  set V := List.replicate q (ε', i)
  set G := gen k α a.as P g V
  have hA' : ∀ e, A a.as ε i p [] (e ++ V) ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) a.as (P ++ e ++ V) (P ++ e ++ V) := fun e => by
    simpa [P, List.append_assoc] using hA.mem_cells a.as ε i p [] (e ++ V)
  have hB' : ∀ e, B a.as ε' i q (P ++ e) [] ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) a.as (P ++ e ++ V) (P ++ e ++ V) := fun e => by
    simpa [V, List.append_assoc] using hB.mem_cells a.as ε' i q (P ++ e) []
  have hG : G ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) a.as (P ++ d ++ V) (P ++ c ++ V) := hg a.as P V
  -- the left block
  have hN : gen k α a.as [] g V ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) a.as (d ++ V) (c ++ V) := by simpa using hg a.as [] V
  have hAμ : A (wordAct (act α) (d ++ V) a.as) ε i p [] [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) (wordAct (act α) (d ++ V) a.as) P P := by
    simpa using hA.mem_cells (wordAct (act α) (d ++ V) a.as) ε i p [] []
  have hL := exchange_mem_ideal (R := R) hN hAμ
  rw [hA.whisk_eq ε i p [] (d ++ V) [] [] rfl,
    hA.whisk_eq ε i p [] (c ++ V) [] []
      (by rw [wordAct_append, wordAct_append, hdc]),
    whisk_gen_of_eq P [] [] V g (show wordAct (act α) [] a.as = a.as from rfl)] at hL
  simp only [List.nil_append, List.append_nil, ← List.append_assoc] at hL
  -- the right block
  have hVμ : gen k α (wordAct (act α) V a.as) [] g [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) (wordAct (act α) V a.as) d c := by
    simpa using hg (wordAct (act α) V a.as) [] []
  have hB0 : B a.as ε' i q [] [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) a.as V V := by
    simpa using hB.mem_cells a.as ε' i q [] []
  have hR := whisk_mem_ideal P [] (exchange_mem_ideal (R := R) hB0 hVμ)
  simp only [map_sub, map_mul, whisk_whisk, List.append_nil] at hR
  rw [whisk_gen_of_eq P V [] [] g (show wordAct (act α) V a.as = _ from rfl),
    hB.whisk_eq (lam := a.as) (mu := a.as) ε' i q (P ++ c) [] [] [] rfl,
    hB.whisk_eq (lam := a.as) (mu := a.as) ε' i q (P ++ d) [] [] [] rfl] at hR
  simp only [List.append_nil, List.nil_append, ← List.append_assoc] at hR
  have key := sub_mem
    (mul_mem_ideal_of_mem_cells hL (hB' c))
    (mul_mem_ideal_of_mem_cells' (hA' d) hR)
  rw [toEnd_of_mem f (show _ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) a.as f.1 f.1 by rw [hf]; exact mul_mem_cells (hA' d) (hB' d)),
    toEnd_of_mem f' (show _ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) a.as f'.1 f'.1 by rw [hf']; exact mul_mem_cells (hA' c) (hB' c)),
    cell_comp_cell, cell_comp_cell, cell_eq_cell_iff, hf, hf']
  convert key using 1
  noncomm_ring

end Exchange

section Block

variable {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [hcore : HasCoreRel α Q R]
  {a b : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
  (Gen.cod leftCod) R} (f : a ⟶ b) (ε : ℤˣ) (i : I)
  (u v : List (Letter I))

omit hcore in
/-- The dots of a run of strands inside a block are dots of the block. -/
theorem blockDot_sub {s m t r : ℕ} (hr : r < m) :
    blockDot f ε i (u ++ List.replicate s (ε, i)) (List.replicate t (ε, i) ++ v) m r =
      blockDot f ε i u v (s + m + t) (r + s) := by
  rw [blockDot, blockDot, List.append_assoc u, List.replicate_append_replicate,
    ← List.append_assoc (List.replicate (m - 1 - r) _), List.replicate_append_replicate,
    show s + r = r + s by omega, show m - 1 - r + t = s + m + t - 1 - (r + s) by omega]

omit hcore in
/-- The crossings of a run of strands inside a block are crossings of the block. -/
theorem blockNilCross_sub {s m t r : ℕ} (hr : r + 1 < m) :
    blockNilCross f ε i (u ++ List.replicate s (ε, i)) (List.replicate t (ε, i) ++ v) m r =
      blockNilCross f ε i u v (s + m + t) (r + s) := by
  simp only [blockNilCross, blockCross]
  rw [List.append_assoc u, List.replicate_append_replicate,
    ← List.append_assoc (List.replicate (m - 2 - r) _), List.replicate_append_replicate,
    show s + r = r + s by omega, show m - 2 - r + t = s + m + t - 2 - (r + s) by omega]

omit hcore in
/-- The signed crossing is a multiple of the crossing. -/
theorem blockNilCross_eq_smul (m r : ℕ) :
    blockNilCross f ε i u v m r =
      (if ε = 1 then (1 : k) else -1) • blockCross f ε i u v m r := by
  unfold blockNilCross
  split_ifs <;> simp

omit hcore in
/-- The signed crossing of all the strands of a block is the longest signed crossing. -/
theorem toEnd_signedLong {m : ℕ} (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) :
    toEnd f (signedLong k α a.as ε i m u v) = nilLong (blockNilCross f ε i u v m) m := by
  rw [signedLong, toEnd_smul f _ (show _ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
    (Gen.cod leftCod) a.as f.1 f.1 by rw [hf]; exact longCross_mem_cells _ _ _ _ _ _),
    toEnd_longCross f ε i u v m hf, sign_smul_nilLong]

variable {ε i u v} (hQ0 : Q i i = 0)

include hQ0

/-- The idempotent of a block absorbs that of a run of strands inside it. -/
theorem blockIdem_absorb {s m t : ℕ}
    (hf : f.1 = u ++ List.replicate (s + m + t) (ε, i) ++ v) :
    toEnd f (blockIdem k α a.as ε i (s + m + t) u v) *
        toEnd f (blockIdem k α a.as ε i m (u ++ List.replicate s (ε, i))
          (List.replicate t (ε, i) ++ v)) =
      toEnd f (blockIdem k α a.as ε i (s + m + t) u v) := by
  have hf' : f.1 = u ++ List.replicate s (ε, i) ++ List.replicate m (ε, i) ++
      (List.replicate t (ε, i) ++ v) := by
    rw [hf, List.replicate_add, List.replicate_add]; simp only [List.append_assoc]
  rw [toEnd_blockIdem_eq_nil f ε i u v _ hf, toEnd_blockIdem_eq_nil f ε i _ _ _ hf',
    nilStair_congr fun r hr => blockDot_sub f ε i u v (by omega),
    nilLong_congr fun r hr => blockNilCross_sub f ε i u v hr]
  exact stair_long_mul_shift (isNilHecke_block Q hcore.sub f ε i u v _ hQ0 hf) (by omega)

/-- The crossing of all the strands of a block absorbs, from the other side, the crossing and
the staircase of a run of strands inside it. -/
theorem long_absorb {s m t : ℕ}
    (hf : f.1 = u ++ List.replicate (s + m + t) (ε, i) ++ v) :
    toEnd f (signedLong k α a.as ε i m (u ++ List.replicate s (ε, i))
          (List.replicate t (ε, i) ++ v)) *
        toEnd f (stairDots k α a.as ε i m (u ++ List.replicate s (ε, i))
          (List.replicate t (ε, i) ++ v)) *
        toEnd f (signedLong k α a.as ε i (s + m + t) u v) =
      toEnd f (signedLong k α a.as ε i (s + m + t) u v) := by
  have hf' : f.1 = u ++ List.replicate s (ε, i) ++ List.replicate m (ε, i) ++
      (List.replicate t (ε, i) ++ v) := by
    rw [hf, List.replicate_add, List.replicate_add]; simp only [List.append_assoc]
  rw [toEnd_signedLong f ε i u v hf, toEnd_signedLong f ε i _ _ hf',
    toEnd_stairDots f ε i _ _ _ hf',
    nilStair_congr fun r hr => blockDot_sub f ε i u v (by omega),
    nilLong_congr fun r hr => blockNilCross_sub f ε i u v hr]
  exact long_stair_shift_mul (isNilHecke_block Q hcore.sub f ε i u v _ hQ0 hf) (by omega)

variable {m : ℕ} (hf : f.1 = u ++ List.replicate m (ε, i) ++ v)

include hf

/-- The idempotent between the crossing and the staircase of a block can be left out. -/
theorem long_idem_stair :
    toEnd f (signedLong k α a.as ε i m u v) * toEnd f (blockIdem k α a.as ε i m u v) *
        toEnd f (stairDots k α a.as ε i m u v) =
      toEnd f (signedLong k α a.as ε i m u v) * toEnd f (stairDots k α a.as ε i m u v) := by
  have hN := isNilHecke_block Q hcore.sub f ε i u v m hQ0 hf
  rw [toEnd_signedLong f ε i u v hf, toEnd_blockIdem_eq_nil f ε i u v m hf,
    toEnd_stairDots f ε i u v m hf, ← mul_assoc (nilLong _ m),
    hN.nilLong_mul_nilStair_mul _ fun r hr => hN.cross_mul_nilLong hr le_rfl]

/-- The idempotent of a block kills the crossings of the block. -/
theorem blockIdem_mul_cross {r : ℕ} (hr : r + 1 < m) :
    toEnd f (blockIdem k α a.as ε i m u v) * blockCross f ε i u v m r = 0 := by
  have hN := isNilHecke_block Q hcore.sub f ε i u v m hQ0 hf
  have h1 : toEnd f (blockIdem k α a.as ε i m u v) * blockNilCross f ε i u v m r = 0 := by
    rw [toEnd_blockIdem_eq_nil f ε i u v m hf, mul_assoc, hN.nilLong_mul_cross hr le_rfl,
      mul_zero]
  unfold blockNilCross at h1
  split_ifs at h1 with hε
  · exact h1
  · simpa using h1

/-- The idempotent of a block is a multiple of itself followed by a dot and a crossing. -/
theorem blockIdem_eq_mul_dot_cross {r : ℕ} (hr : r + 1 < m) :
    toEnd f (blockIdem k α a.as ε i m u v) = (if ε = 1 then (1 : k) else -1) •
      (toEnd f (blockIdem k α a.as ε i m u v) *
        (blockDot f ε i u v m r * blockCross f ε i u v m r)) := by
  have hN := isNilHecke_block Q hcore.sub f ε i u v m hQ0 hf
  rw [← mul_smul_comm, ← mul_smul_comm, ← blockNilCross_eq_smul,
    toEnd_blockIdem_eq_nil f ε i u v m hf, hN.dot_cross_lo r hr, mul_add, mul_one, ← mul_assoc,
    mul_assoc (nilStair _ m), hN.nilLong_mul_cross hr le_rfl, mul_zero, zero_mul, zero_add]

/-- The crossings of a block kill the crossing of all its strands. -/
theorem cross_mul_long {r : ℕ} (hr : r + 1 < m) :
    blockCross f ε i u v m r * toEnd f (signedLong k α a.as ε i m u v) = 0 := by
  have hN := isNilHecke_block Q hcore.sub f ε i u v m hQ0 hf
  have h1 : blockNilCross f ε i u v m r * toEnd f (signedLong k α a.as ε i m u v) = 0 := by
    rw [toEnd_signedLong f ε i u v hf, hN.cross_mul_nilLong hr le_rfl]
  unfold blockNilCross at h1
  split_ifs at h1 with hε
  · exact h1
  · simpa using h1

/-- The crossing of all the strands of a block is a multiple of a crossing following a dot and
itself. -/
theorem long_eq_cross_mul {r : ℕ} (hr : r + 1 < m) :
    toEnd f (signedLong k α a.as ε i m u v) = (if ε = 1 then (1 : k) else -1) •
      (blockCross f ε i u v m r *
        (blockDot f ε i u v m r * toEnd f (signedLong k α a.as ε i m u v))) := by
  have hN := isNilHecke_block Q hcore.sub f ε i u v m hQ0 hf
  rw [← smul_mul_assoc, ← blockNilCross_eq_smul, toEnd_signedLong f ε i u v hf, ← mul_assoc,
    hN.cross_dot_lo r hr, add_mul, one_mul, mul_assoc, hN.cross_mul_nilLong hr le_rfl, mul_zero,
    zero_add]

end Block

section Nested

variable {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- The operator of a one-layer diagram. -/
theorem rep_gen (lam : X) (u v : List (Letter I)) (g : X → Gen I X (LeftGen I X)) :
    rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
        (gen k α lam u g v) = Zgen lam u.reverse (fun μ => some (g μ)) v := by
  simpa using rep_whisk_gen (R := R) k α lam lam [] [] u v g rfl

variable [hcore : HasCoreRel α Q R] [hleft : HasLeftRel α h Q c R] (lam : X) (ε : ℤˣ) (i : I)
  (p q : ℕ)

include hcore hleft

/-- On two nested cups between two blocks, crossing the left legs is crossing the right legs. -/
theorem rep_cup_cup_cross :
    rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
        (cupDiagram k α lam ε i p q * cupDiagram k α lam ε i (p + 1) (q + 1) *
          strandCross k α lam ε i (List.replicate p (ε, i)) (List.replicate (q + 2) (-ε, i))) =
      rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
        (cupDiagram k α lam ε i p q * cupDiagram k α lam ε i (p + 1) (q + 1) *
          strandCross k α lam (-ε) i (List.replicate (p + 2) (ε, i))
            (List.replicate q (-ε, i))) := by
  refine LinearMap.ext fun f => ?_
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [cupDiagram, cupGen, strandCross, if_true, show ¬((-1 : ℤˣ) = 1) by decide,
      if_false, map_mul, rep_gen, Module.End.mul_apply, Zgen_lunit, Zgen_unit, Zgen_counit,
      Zgen_cross, List.reverse_append, List.reverse_replicate, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append]
    simp only [List.replicate_succ]
    simpa only [ZcrossF_apply, Zsigma_apply] using
      NestedCups.lunit_lunit_cross lam (List.replicate p (1, i)) i
      (List.replicate q (-1, i)) f
  · simp only [cupDiagram, cupGen, strandCross, if_true, show ¬((-1 : ℤˣ) = 1) by decide,
      if_false, neg_neg, map_mul, rep_gen, Module.End.mul_apply, Zgen_unit,
      Zgen_counit, Zgen_cross, List.reverse_append, List.reverse_replicate, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append]
    simp only [List.replicate_succ]
    simpa only [ZcrossF_apply, Zsigma_apply] using
      NestedCups.unit_unit_crossF lam (List.replicate p (-1, i)) i
      (List.replicate q (1, i)) f

/-- On two nested caps between two blocks, crossing the left legs is crossing the right legs. -/
theorem rep_cross_cap_cap :
    rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
        (strandCross k α lam ε i (List.replicate p (ε, i)) (List.replicate (q + 2) (-ε, i)) *
          gen k α lam (List.replicate (p + 1) (ε, i)) (capGen ε i)
            (List.replicate (q + 1) (-ε, i)) *
          gen k α lam (List.replicate p (ε, i)) (capGen ε i) (List.replicate q (-ε, i))) =
      rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
        (strandCross k α lam (-ε) i (List.replicate (p + 2) (ε, i)) (List.replicate q (-ε, i)) *
          gen k α lam (List.replicate (p + 1) (ε, i)) (capGen ε i)
            (List.replicate (q + 1) (-ε, i)) *
          gen k α lam (List.replicate p (ε, i)) (capGen ε i) (List.replicate q (-ε, i))) := by
  refine LinearMap.ext fun f => ?_
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [capGen, strandCross, if_true, show ¬((-1 : ℤˣ) = 1) by decide,
      if_false, map_mul, rep_gen, Module.End.mul_apply, Zgen_unit, Zgen_counit,
      Zgen_cross, List.reverse_append, List.reverse_replicate, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append]
    simp only [List.replicate_succ]
    simpa only [ZcrossF_apply, Zsigma_apply] using
      NestedCups.cross_counit_counit lam (List.replicate p (1, i)) i
      (List.replicate q (-1, i)) f
  · simp only [capGen, strandCross, if_true, show ¬((-1 : ℤˣ) = 1) by decide,
      if_false, neg_neg, map_mul, rep_gen, Module.End.mul_apply, Zgen_lcounit, Zgen_unit,
      Zgen_counit, Zgen_cross, List.reverse_append, List.reverse_replicate, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append]
    simp only [List.replicate_succ]
    simpa only [ZcrossF_apply, Zsigma_apply] using
      NestedCups.crossF_lcounit_lcounit lam (List.replicate p (-1, i)) i
      (List.replicate q (1, i)) f

omit hcore hleft in
/-- Spans of diagrams with the same operator give the same 2-morphism. -/
theorem cell_eq_of_rep_eq {a b : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
  (Gen.cod leftCod) R} {f g : a ⟶ b}
    {m n : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as f.1 g.1)
    (hn : n ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as f.1 g.1)
    (h : rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a.as m =
      rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a.as n) :
    cell f g m hm = cell f g n hn := by
  refine cell_eq_cell_iff.2 ((mem_ideal_iff_wordProj_rep (sub_mem hm hn)).2 fun F => ?_)
  rw [map_sub, h, sub_self, LinearMap.zero_apply, map_zero]

end Nested

section Square

variable {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [hcore : HasCoreRel α Q R] [hleft : HasLeftRel α h Q c R] {ε : ℤˣ} {i : I} (hQ0 : Q i i = 0)
  {a b : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
  (Gen.cod leftCod) R} {p q : ℕ} {f₀ f₁ f₂ : a ⟶ b}
  (hf₀ : f₀.1 = List.replicate p (ε, i) ++ List.replicate q (-ε, i))
  (hf₁ : f₁.1 = List.replicate (p + 1) (ε, i) ++ List.replicate (q + 1) (-ε, i))
  (hf₂ : f₂.1 = List.replicate (p + 2) (ε, i) ++ List.replicate (q + 2) (-ε, i))

include hcore hleft hQ0

omit hleft in
/-- A cup between the blocks followed by the idempotent of the larger blocks absorbs the idempotent
of the smaller blocks before it. -/
theorem idem_cup_absorb {f f' : a ⟶ b} {r s : ℕ}
    (hf : f.1 = List.replicate r (ε, i) ++ List.replicate s (-ε, i))
    (hf' : f'.1 = List.replicate (r + 1) (ε, i) ++ List.replicate (s + 1) (-ε, i))
    (hc : cupDiagram k α a.as ε i r s ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) a.as f.1 f'.1) :
    (toEnd f (seqIdem k α a.as (twoBlock ε i r s) []) : f ⟶ f) ≫ cell f f' _ hc ≫
        (toEnd f' (seqIdem k α a.as (twoBlock ε i (r + 1) (s + 1)) []) : f' ⟶ f') =
      cell f f' _ hc ≫
        (toEnd f' (seqIdem k α a.as (twoBlock ε i (r + 1) (s + 1)) []) : f' ⟶ f') := by
  set eL := toEnd f' (blockIdem k α a.as ε i (r + 1) [] (List.replicate (s + 1) (-ε, i))) with heL
  set eR := toEnd f' (blockIdem k α a.as (-ε) i (s + 1) (List.replicate (r + 1) (ε, i)) [])
    with heR
  have hl : f'.1 = [] ++ List.replicate (r + 1) (ε, i) ++ List.replicate (s + 1) (-ε, i) := hf'
  have hr : f'.1 = List.replicate (r + 1) (ε, i) ++ List.replicate (s + 1) (-ε, i) ++ [] := by
    rw [hf', List.append_nil]
  have hE₂ : toEnd f' (seqIdem k α a.as (twoBlock ε i (r + 1) (s + 1)) []) = eR * eL := by
    rw [seqIdem_twoBlock]
    exact toEnd_mul f' (blockIdem_mem_of_eq f' ε i [] _ _ hl)
      (blockIdem_mem_of_eq f' (-ε) i _ [] _ hr)
  -- the idempotent before the cup moves through it
  have hu : List.replicate r (ε, i) ++ [(ε, i), (-ε, i)] =
      List.replicate (r + 1) (ε, i) ++ List.replicate 1 (-ε, i) := by
    simp [List.replicate_succ' (n := r)]
  have hf₂' : f'.1 = List.replicate r (ε, i) ++ [(ε, i), (-ε, i)] ++
      List.replicate s (-ε, i) := by rw [hf', replicate_pair]
  have hmove := toEnd_blocks_comp_gen (R := R) isBlockFamily_blockIdem isBlockFamily_blockIdem
    (g := cupGen ε i) (fun lam u v => gen_cupGen_mem_cells lam ε i u v)
    (fun μ => (wordAct_pair (α := α) ε i μ).symm) ε (-ε) i r s
    (f := f) (f' := f') (by rw [hf, List.append_nil]) hf₂' hc
  simp only [List.nil_append, List.append_nil] at hmove
  rw [← seqIdem_twoBlock] at hmove
  -- it is absorbed by the idempotent at the end
  set eL' := toEnd f' (blockIdem k α a.as ε i r []
    ([(ε, i), (-ε, i)] ++ List.replicate s (-ε, i))) with heL'
  set eR' := toEnd f' (blockIdem k α a.as (-ε) i s
    (List.replicate r (ε, i) ++ [(ε, i), (-ε, i)]) []) with heR'
  have hE₁ : toEnd f' (blockIdem k α a.as ε i r []
      ([(ε, i), (-ε, i)] ++ List.replicate s (-ε, i)) *
      blockIdem k α a.as (-ε) i s
        (List.replicate r (ε, i) ++ [(ε, i), (-ε, i)]) []) = eR' * eL' :=
    toEnd_mul f' (blockIdem_mem_of_eq f' ε i [] _ _ (by rw [hf₂']; simp))
      (blockIdem_mem_of_eq f' (-ε) i _ [] _ (by rw [hf₂', List.append_nil]))
  have hLabs : eL * eL' = eL := by
    have h1 := blockIdem_absorb (R := R) f' (ε := ε) (i := i) hQ0 (u := [])
      (v := List.replicate (s + 1) (-ε, i)) (s := 0) (m := r) (t := 1)
      (by rw [hl, Nat.zero_add])
    rw [Nat.zero_add] at h1
    exact h1
  have hRabs : eR * eR' = eR := by
    have h1 := blockIdem_absorb (R := R) f' (ε := -ε) (i := i) hQ0
      (u := List.replicate (r + 1) (ε, i)) (v := []) (s := 1) (m := s) (t := 0)
      (by rw [hr, show 1 + s + 0 = s + 1 by omega])
    rw [show 1 + s + 0 = s + 1 by omega, ← hu] at h1
    exact h1
  have hcomm : Commute eL eR' := by
    refine (isLeftPart_block f' ε i (r + 1) _ isBlockFamily_blockIdem).commute hf' ?_
    refine ⟨blockIdem k α a.as (-ε) i s [(-ε, i)] [], ?_, ?_⟩
    · simpa [List.replicate_succ] using blockIdem_mem_cells (k := k) (α := α) (regEx := leftReg)
        (domEx := leftDom) (codEx := leftCod) a.as (-ε) i s [(-ε, i)] []
    · rw [whisk_blockIdem (lam := a.as) (mu := a.as) (-ε) i s _ [] _ [] rfl, heR', hu]
      rfl
  have habs : eR * eL * (eR' * eL') = eR * eL := by
    rw [hcomm.mul_mul_mul_comm, hRabs, hLabs]
  erw [← Category.assoc (toEnd f _ : f ⟶ f), hmove]
  rw [Category.assoc, hE₁, hE₂, ← End.mul_def, habs]
  rfl

include hf₁ hf₂

/-- A cup between the blocks, the idempotent of the blocks, the next cup and the next idempotent
compose to zero. -/
theorem cup_idem_cup_eq_zero
    (hc₀ : cupDiagram k α a.as ε i p q ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) a.as f₀.1 f₁.1)
    (hc₁ : cupDiagram k α a.as ε i (p + 1) (q + 1) ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) a.as f₁.1 f₂.1) :
    cell f₀ f₁ _ hc₀ ≫ (toEnd f₁ (seqIdem k α a.as (twoBlock ε i (p + 1) (q + 1)) []) : f₁ ⟶ f₁) ≫
        cell f₁ f₂ _ hc₁ ≫
        (toEnd f₂ (seqIdem k α a.as (twoBlock ε i (p + 2) (q + 2)) []) : f₂ ⟶ f₂) = 0 := by
  -- the blocks of the last word
  set eL := toEnd f₂ (blockIdem k α a.as ε i (p + 2) [] (List.replicate (q + 2) (-ε, i))) with heL
  set eR := toEnd f₂ (blockIdem k α a.as (-ε) i (q + 2) (List.replicate (p + 2) (ε, i)) []) with heR
  have hl : f₂.1 = [] ++ List.replicate (p + 2) (ε, i) ++ List.replicate (q + 2) (-ε, i) := hf₂
  have hr : f₂.1 = List.replicate (p + 2) (ε, i) ++ List.replicate (q + 2) (-ε, i) ++ [] := by
    rw [hf₂, List.append_nil]
  have hE₂ : toEnd f₂ (seqIdem k α a.as (twoBlock ε i (p + 2) (q + 2)) []) = eR * eL := by
    rw [seqIdem_twoBlock]
    exact toEnd_mul f₂ (blockIdem_mem_of_eq f₂ ε i [] _ _ hl)
      (blockIdem_mem_of_eq f₂ (-ε) i _ [] _ hr)
  -- the two cups vanish against the last idempotent
  set T := blockCross f₂ ε i [] (List.replicate (q + 2) (-ε, i)) (p + 2) p with hT
  set T' := blockCross f₂ (-ε) i (List.replicate (p + 2) (ε, i)) [] (q + 2) 0 with hT'
  have hnest : cell f₀ f₁ _ hc₀ ≫ cell f₁ f₂ _ hc₁ ≫ (T : f₂ ⟶ f₂) =
      cell f₀ f₁ _ hc₀ ≫ cell f₁ f₂ _ hc₁ ≫ (T' : f₂ ⟶ f₂) := by
    have e1 : blockCross f₂ ε i [] (List.replicate (q + 2) (-ε, i)) (p + 2) p =
        toEnd f₂ (strandCross k α a.as ε i (List.replicate p (ε, i))
          (List.replicate (q + 2) (-ε, i))) := by
      rw [blockCross, show p + 2 - 2 - p = 0 by omega]
      rfl
    have e2 : blockCross f₂ (-ε) i (List.replicate (p + 2) (ε, i)) [] (q + 2) 0 =
        toEnd f₂ (strandCross k α a.as (-ε) i (List.replicate (p + 2) (ε, i))
          (List.replicate q (-ε, i))) := by
      simp [blockCross]
    have m1 := strandCross_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) a.as ε i (List.replicate p (ε, i)) (List.replicate (q + 2) (-ε, i))
    have m2 := strandCross_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) a.as (-ε) i (List.replicate (p + 2) (ε, i)) (List.replicate q (-ε, i))
    rw [show List.replicate p (ε, i) ++ (ε, i) :: (ε, i) :: List.replicate (q + 2) (-ε, i) = f₂.1
      by rw [hf₂]; simp [List.replicate_succ' (n := p), List.replicate_succ' (n := p + 1)]] at m1
    rw [show List.replicate (p + 2) (ε, i) ++ (-ε, i) :: (-ε, i) :: List.replicate q (-ε, i) = f₂.1
      by rw [hf₂]; rfl] at m2
    rw [hT, hT', e1, e2, toEnd_of_mem f₂ m1, toEnd_of_mem f₂ m2, cell_comp_cell, cell_comp_cell,
      cell_comp_cell, cell_comp_cell]
    refine cell_eq_of_rep_eq _ _ ?_
    rw [← mul_assoc, ← mul_assoc]
    exact rep_cup_cup_cross a.as ε i p q
  have hX : Commute (blockDot f₂ ε i [] (List.replicate (q + 2) (-ε, i)) (p + 2) p) T' :=
    (isLeftPart_blockDot f₂ ε i (p + 2) _ (by omega)).commute hf₂
      (isRightPart_blockCross f₂ (-ε) i (q + 2) _ (by omega))
  have hL : Commute eL T' :=
    (isLeftPart_block f₂ ε i (p + 2) _ isBlockFamily_blockIdem).commute hf₂
      (isRightPart_blockCross f₂ (-ε) i (q + 2) _ (by omega))
  have hkill : eR * (eL * (blockDot f₂ ε i [] (List.replicate (q + 2) (-ε, i)) (p + 2) p * T')) =
      0 := by
    rw [hX.eq, ← mul_assoc eL, hL.eq, mul_assoc, ← mul_assoc eR, heR, hT',
      blockIdem_mul_cross f₂ hQ0 hr (by omega), zero_mul]
  have hzero : cell f₀ f₁ _ hc₀ ≫ cell f₁ f₂ _ hc₁ ≫ (eR * eL : End f₂) = 0 := by
    set Z : End f₂ := eR * (eL * blockDot f₂ ε i [] (List.replicate (q + 2) (-ε, i)) (p + 2) p)
    have hsplit : eR * eL = (if ε = 1 then (1 : k) else -1) • (Z * T) := by
      conv_lhs => rw [heL, blockIdem_eq_mul_dot_cross f₂ hQ0 hl (r := p) (by omega), ← heL, ← hT]
      rw [mul_smul_comm]
      simp only [Z, mul_assoc]
    have hZ : Z * T' = 0 := by simpa only [Z, mul_assoc] using hkill
    rw [hsplit, Linear.comp_smul, Linear.comp_smul, End.mul_def, ← Category.assoc _ T,
      ← Category.assoc _ (_ ≫ (T : f₂ ⟶ f₂)), hnest, Category.assoc, Category.assoc,
      ← End.mul_def, hZ, Limits.comp_zero, Limits.comp_zero, smul_zero]
  rw [idem_cup_absorb (R := R) (r := p + 1) (s := q + 1) hQ0 hf₁ hf₂ hc₁, hE₂]
  exact hzero

end Square

section Blocks

variable {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  {ε : ℤˣ} {i : I} {a b : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
  (Gen.cod leftCod) R} {p q : ℕ}

/-- The product of diagrams of two families, one on each block, in the 2-endomorphisms. -/
theorem toEnd_two_blocks {A B : X → ℤˣ → I → ℕ → List (Letter I) → List (Letter I) →
      PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hA : IsBlockFamily α leftReg leftDom leftCod A)
    (hB : IsBlockFamily α leftReg leftDom leftCod B) (f : a ⟶ b)
    (hf : f.1 = List.replicate p (ε, i) ++ List.replicate q (-ε, i)) :
    toEnd f (A a.as ε i p [] (List.replicate q (-ε, i)) *
        B a.as (-ε) i q (List.replicate p (ε, i)) []) =
      toEnd f (B a.as (-ε) i q (List.replicate p (ε, i)) []) *
        toEnd f (A a.as ε i p [] (List.replicate q (-ε, i))) :=
  toEnd_mul f (hA.mem_of_eq f ε i _ [] _ hf)
    (hB.mem_of_eq f (-ε) i _ _ [] (by rw [hf, List.append_nil]))

/-- The middle part of a differential with a cap is the crossings, the cap and the staircases. -/
theorem cell_capDiagram {f f' : a ⟶ b}
    (hf : f.1 = List.replicate (p + 1) (ε, i) ++ List.replicate (q + 1) (-ε, i))
    (hf' : f'.1 = List.replicate p (ε, i) ++ List.replicate q (-ε, i))
    (hc : capDiagram k α a.as ε i p q ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) a.as f.1 f'.1)
    (hg : gen k α a.as (List.replicate p (ε, i)) (capGen ε i) (List.replicate q (-ε, i)) ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as f.1 f'.1) :
    cell f f' _ hc =
      (toEnd f (signedLong k α a.as ε i (p + 1) [] (List.replicate (q + 1) (-ε, i)) *
        signedLong k α a.as (-ε) i (q + 1) (List.replicate (p + 1) (ε, i)) []) : f ⟶ f) ≫
      cell f f' _ hg ≫
      (toEnd f' (stairDots k α a.as ε i p [] (List.replicate q (-ε, i)) *
        stairDots k α a.as (-ε) i q (List.replicate p (ε, i)) []) : f' ⟶ f') := by
  have hL := isBlockFamily_signedLong (I := I) (k := k) (α := α)
  have hS := isBlockFamily_stairDots (I := I) (k := k) (α := α)
  rw [toEnd_of_mem f (mul_mem_cells (hL.mem_of_eq f ε i _ [] _ hf)
      (hL.mem_of_eq f (-ε) i _ _ [] (by rw [hf, List.append_nil]))),
    toEnd_of_mem f' (mul_mem_cells (hS.mem_of_eq f' ε i _ [] _ hf')
      (hS.mem_of_eq f' (-ε) i _ _ [] (by rw [hf', List.append_nil]))),
    cell_comp_cell, cell_comp_cell]
  exact cell_congr (by simp only [capDiagram, mul_assoc])

variable [hcore : HasCoreRel α Q R] (hQ0 : Q i i = 0)

include hQ0

/-- On two blocks, the idempotents between the crossings and the staircases can be left out. -/
theorem long_idem_stair_blocks (f : a ⟶ b)
    (hf : f.1 = List.replicate p (ε, i) ++ List.replicate q (-ε, i)) :
    toEnd f (signedLong k α a.as ε i p [] (List.replicate q (-ε, i)) *
          signedLong k α a.as (-ε) i q (List.replicate p (ε, i)) []) *
        (toEnd f (seqIdem k α a.as (twoBlock ε i p q) []) *
          toEnd f (stairDots k α a.as ε i p [] (List.replicate q (-ε, i)) *
            stairDots k α a.as (-ε) i q (List.replicate p (ε, i)) [])) =
      toEnd f (stairDots k α a.as ε i p [] (List.replicate q (-ε, i)) *
          signedLong k α a.as ε i p [] (List.replicate q (-ε, i)) *
        (stairDots k α a.as (-ε) i q (List.replicate p (ε, i)) [] *
          signedLong k α a.as (-ε) i q (List.replicate p (ε, i)) [])) := by
  have hL := isBlockFamily_signedLong (I := I) (k := k) (α := α)
  have hS := isBlockFamily_stairDots (I := I) (k := k) (α := α)
  have hl : f.1 = [] ++ List.replicate p (ε, i) ++ List.replicate q (-ε, i) := hf
  have hr : f.1 = List.replicate p (ε, i) ++ List.replicate q (-ε, i) ++ [] := by
    rw [hf, List.append_nil]
  rw [seqIdem_twoBlock, toEnd_two_blocks hL hL f hf,
    toEnd_two_blocks isBlockFamily_blockIdem isBlockFamily_blockIdem f hf,
    toEnd_two_blocks hS hS f hf, toEnd_two_blocks (hS.mul hL) (hS.mul hL) f hf,
    toEnd_mul f (hS.mem_of_eq f ε i _ [] _ hl) (hL.mem_of_eq f ε i _ [] _ hl),
    toEnd_mul f (hS.mem_of_eq f (-ε) i _ _ [] hr) (hL.mem_of_eq f (-ε) i _ _ [] hr)]
  have hl' := isLeftPart_block f ε i p (List.replicate q (-ε, i)) hL
  have hs' := isRightPart_block f (-ε) i q (List.replicate p (ε, i)) hS
  rw [← mul_assoc, (hl'.commute hf (isRightPart_block f (-ε) i q _
      isBlockFamily_blockIdem)).mul_mul_mul_comm,
    ((hl'.commute hf hs').mul_left ((isLeftPart_block f ε i p _
      isBlockFamily_blockIdem).commute hf hs')).mul_mul_mul_comm,
    long_idem_stair f hQ0 hl, long_idem_stair f hQ0 hr]

/-- On two blocks, the crossings of all the strands absorb those and the staircases of all but
the two strands next to each other. -/
theorem long_absorb_blocks (f : a ⟶ b)
    (hf : f.1 = List.replicate p (ε, i) ++ [(ε, i), (-ε, i)] ++
      List.replicate q (-ε, i)) :
    toEnd f (stairDots k α a.as ε i p []
          ([(ε, i), (-ε, i)] ++ List.replicate q (-ε, i)) *
          signedLong k α a.as ε i p []
            ([(ε, i), (-ε, i)] ++ List.replicate q (-ε, i)) *
        (stairDots k α a.as (-ε) i q
            (List.replicate p (ε, i) ++ [(ε, i), (-ε, i)]) [] *
          signedLong k α a.as (-ε) i q
            (List.replicate p (ε, i) ++ [(ε, i), (-ε, i)]) [])) *
        toEnd f (signedLong k α a.as ε i (p + 1) [] (List.replicate (q + 1) (-ε, i)) *
          signedLong k α a.as (-ε) i (q + 1) (List.replicate (p + 1) (ε, i)) []) =
      toEnd f (signedLong k α a.as ε i (p + 1) [] (List.replicate (q + 1) (-ε, i)) *
          signedLong k α a.as (-ε) i (q + 1) (List.replicate (p + 1) (ε, i)) []) := by
  have hL := isBlockFamily_signedLong (I := I) (k := k) (α := α)
  have hS := isBlockFamily_stairDots (I := I) (k := k) (α := α)
  have hf₂ : f.1 = List.replicate (p + 1) (ε, i) ++ List.replicate (q + 1) (-ε, i) := by
    rw [hf, replicate_pair]
  have hr₂ : f.1 = List.replicate (p + 1) (ε, i) ++ List.replicate (q + 1) (-ε, i) ++ [] := by
    rw [hf₂, List.append_nil]
  have hu : List.replicate p (ε, i) ++ [(ε, i), (-ε, i)] =
      List.replicate (p + 1) (ε, i) ++ List.replicate 1 (-ε, i) := by
    simp [List.replicate_succ' (n := p)]
  have hl : f.1 = [] ++ List.replicate p (ε, i) ++
      ([(ε, i), (-ε, i)] ++ List.replicate q (-ε, i)) := by rw [hf]; simp
  have hr : f.1 = List.replicate p (ε, i) ++ [(ε, i), (-ε, i)] ++
      List.replicate q (-ε, i) ++ [] := by rw [hf, List.append_nil]
  rw [toEnd_mul f (mul_mem_cells (hS.mem_of_eq f ε i _ [] _ hl) (hL.mem_of_eq f ε i _ [] _ hl))
      (mul_mem_cells (hS.mem_of_eq f (-ε) i _ _ [] hr) (hL.mem_of_eq f (-ε) i _ _ [] hr)),
    toEnd_two_blocks hL hL f hf₂]
  have hc : IsLeftPart f (List.replicate (p + 1) (ε, i)) (List.replicate (q + 1) (-ε, i))
      (toEnd f (stairDots k α a.as ε i p []
          ([(ε, i), (-ε, i)] ++ List.replicate q (-ε, i)) *
          signedLong k α a.as ε i p []
            ([(ε, i), (-ε, i)] ++ List.replicate q (-ε, i)))) := by
    refine ⟨stairDots k α (wordAct (act α) (List.replicate (q + 1) (-ε, i)) a.as) ε i p []
        [(ε, i)] * signedLong k α (wordAct (act α) (List.replicate (q + 1) (-ε, i)) a.as) ε i
          p [] [(ε, i)], ?_, ?_⟩
    · simpa [List.replicate_succ' (n := p)] using (hS.mul hL).mem_cells
        (wordAct (act α) (List.replicate (q + 1) (-ε, i)) a.as) ε i p [] [(ε, i)]
    · rw [map_mul, hS.whisk_eq ε i p [] _ [] [(ε, i)] rfl,
        hL.whisk_eq ε i p [] _ [] [(ε, i)] rfl]
      rfl
  rw [(hc.commute hf₂ (isRightPart_block f (-ε) i (q + 1) _ hL)).mul_mul_mul_comm,
    toEnd_mul f (hS.mem_of_eq f ε i _ [] _ hl) (hL.mem_of_eq f ε i _ [] _ hl),
    toEnd_mul f (hS.mem_of_eq f (-ε) i _ _ [] hr) (hL.mem_of_eq f (-ε) i _ _ [] hr)]
  have h1 := long_absorb f (ε := ε) (i := i) hQ0 (u := [])
    (v := List.replicate (q + 1) (-ε, i)) (s := 0) (m := p) (t := 1)
    (by rw [hf₂, Nat.zero_add]; rfl)
  rw [Nat.zero_add] at h1
  have h2 := long_absorb f (ε := -ε) (i := i) hQ0
    (u := List.replicate (p + 1) (ε, i)) (v := []) (s := 1) (m := q) (t := 0)
    (by rw [hr₂, show 1 + q + 0 = q + 1 by omega])
  rw [show 1 + q + 0 = q + 1 by omega, ← hu] at h2
  exact congrArg₂ (· * ·) h2 h1

variable [hleft : HasLeftRel α h Q c R]

include hleft

/-- Two caps next to each other vanish against the crossings of all the strands. -/
theorem long_cap_cap_eq_zero {f₀ f₁ f₂ : a ⟶ b}
    (hf₂ : f₂.1 = List.replicate (p + 2) (ε, i) ++ List.replicate (q + 2) (-ε, i))
    (hg₁ : gen k α a.as (List.replicate (p + 1) (ε, i)) (capGen ε i)
      (List.replicate (q + 1) (-ε, i)) ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
        (Gen.cod leftCod) a.as f₂.1 f₁.1)
    (hg₀ : gen k α a.as (List.replicate p (ε, i)) (capGen ε i) (List.replicate q (-ε, i)) ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as f₁.1 f₀.1) :
    (toEnd f₂ (signedLong k α a.as ε i (p + 2) [] (List.replicate (q + 2) (-ε, i)) *
        signedLong k α a.as (-ε) i (q + 2) (List.replicate (p + 2) (ε, i)) []) : f₂ ⟶ f₂) ≫
      cell f₂ f₁ _ hg₁ ≫ cell f₁ f₀ _ hg₀ = 0 := by
  have hL := isBlockFamily_signedLong (I := I) (k := k) (α := α)
  have hl : f₂.1 = [] ++ List.replicate (p + 2) (ε, i) ++ List.replicate (q + 2) (-ε, i) := hf₂
  have hr : f₂.1 = List.replicate (p + 2) (ε, i) ++ List.replicate (q + 2) (-ε, i) ++ [] := by
    rw [hf₂, List.append_nil]
  have hD := isLeftPart_blockDot f₂ ε i (p + 2) (List.replicate (q + 2) (-ε, i)) (r := p)
    (by omega)
  have hlL := isLeftPart_block f₂ ε i (p + 2) (List.replicate (q + 2) (-ε, i)) hL
  have hT := isRightPart_blockCross f₂ (-ε) i (q + 2) (List.replicate (p + 2) (ε, i)) (r := 0)
    (by omega)
  have hnest : (blockCross f₂ ε i [] (List.replicate (q + 2) (-ε, i)) (p + 2) p : f₂ ⟶ f₂) ≫
        cell f₂ f₁ _ hg₁ ≫ cell f₁ f₀ _ hg₀ =
      (blockCross f₂ (-ε) i (List.replicate (p + 2) (ε, i)) [] (q + 2) 0 : f₂ ⟶ f₂) ≫
        cell f₂ f₁ _ hg₁ ≫ cell f₁ f₀ _ hg₀ := by
    have e1 : blockCross f₂ ε i [] (List.replicate (q + 2) (-ε, i)) (p + 2) p =
        toEnd f₂ (strandCross k α a.as ε i (List.replicate p (ε, i))
          (List.replicate (q + 2) (-ε, i))) := by
      rw [blockCross, show p + 2 - 2 - p = 0 by omega]
      rfl
    have e2 : blockCross f₂ (-ε) i (List.replicate (p + 2) (ε, i)) [] (q + 2) 0 =
        toEnd f₂ (strandCross k α a.as (-ε) i (List.replicate (p + 2) (ε, i))
          (List.replicate q (-ε, i))) := by
      simp [blockCross]
    have m1 := strandCross_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) a.as ε i (List.replicate p (ε, i)) (List.replicate (q + 2) (-ε, i))
    have m2 := strandCross_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) a.as (-ε) i (List.replicate (p + 2) (ε, i)) (List.replicate q (-ε, i))
    rw [show List.replicate p (ε, i) ++ (ε, i) :: (ε, i) :: List.replicate (q + 2) (-ε, i) = f₂.1
      by rw [hf₂]; simp [List.replicate_succ' (n := p), List.replicate_succ' (n := p + 1)]] at m1
    rw [show List.replicate (p + 2) (ε, i) ++ (-ε, i) :: (-ε, i) :: List.replicate q (-ε, i) = f₂.1
      by rw [hf₂]; rfl] at m2
    rw [e1, e2, toEnd_of_mem f₂ m1, toEnd_of_mem f₂ m2, cell_comp_cell, cell_comp_cell,
      cell_comp_cell]
    refine cell_eq_of_rep_eq _ _ ?_
    rw [← mul_assoc, ← mul_assoc]
    exact rep_cross_cap_cap a.as ε i p q
  have hkill : blockCross f₂ (-ε) i (List.replicate (p + 2) (ε, i)) [] (q + 2) 0 *
      (blockDot f₂ ε i [] (List.replicate (q + 2) (-ε, i)) (p + 2) p *
        toEnd f₂ (signedLong k α a.as ε i (p + 2) [] (List.replicate (q + 2) (-ε, i))) *
        toEnd f₂ (signedLong k α a.as (-ε) i (q + 2) (List.replicate (p + 2) (ε, i)) [])) = 0 := by
    rw [← mul_assoc, ← ((hD.commute hf₂ hT).mul_left (hlL.commute hf₂ hT)).eq, mul_assoc,
      cross_mul_long f₂ hQ0 hr (by omega), mul_zero]
  rw [toEnd_two_blocks hL hL f₂ hf₂, ← (hlL.commute hf₂ (isRightPart_block f₂ (-ε) i (q + 2) _
      hL)).eq, long_eq_cross_mul f₂ hQ0 hl (r := p) (by omega), smul_mul_assoc, mul_assoc,
    Linear.smul_comp, End.mul_def, Category.assoc, hnest, ← Category.assoc, ← End.mul_def, hkill,
    Limits.zero_comp, smul_zero]

/-- A split and cap, the idempotent of the blocks and the next split and cap compose to zero. -/
theorem cap_idem_cap_eq_zero {f₀ f₁ f₂ : a ⟶ b}
    (hf₀ : f₀.1 = List.replicate p (ε, i) ++ List.replicate q (-ε, i))
    (hf₁ : f₁.1 = List.replicate (p + 1) (ε, i) ++ List.replicate (q + 1) (-ε, i))
    (hf₂ : f₂.1 = List.replicate (p + 2) (ε, i) ++ List.replicate (q + 2) (-ε, i))
    (hc₁ : capDiagram k α a.as ε i (p + 1) (q + 1) ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) a.as f₂.1 f₁.1)
    (hc₀ : capDiagram k α a.as ε i p q ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) a.as f₁.1 f₀.1) :
    cell f₂ f₁ _ hc₁ ≫ (toEnd f₁ (seqIdem k α a.as (twoBlock ε i (p + 1) (q + 1)) []) : f₁ ⟶ f₁) ≫
        cell f₁ f₀ _ hc₀ = 0 := by
  have hg : ∀ lam u v, gen k α lam u (capGen ε i) v ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam (u ++ [(ε, i), (-ε, i)] ++ v) (u ++ [] ++ v) :=
    fun lam u v => gen_capGen_mem_cells lam ε i u v
  have hg₁ : gen k α a.as (List.replicate (p + 1) (ε, i)) (capGen ε i)
      (List.replicate (q + 1) (-ε, i)) ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) a.as f₂.1 f₁.1 := by
    have h := hg a.as (List.replicate (p + 1) (ε, i)) (List.replicate (q + 1) (-ε, i))
    rw [replicate_pair, List.append_nil] at h
    rwa [hf₂, hf₁]
  have hg₀ : gen k α a.as (List.replicate p (ε, i)) (capGen ε i)
      (List.replicate q (-ε, i)) ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) a.as f₁.1 f₀.1 := by
    have h := hg a.as (List.replicate p (ε, i)) (List.replicate q (-ε, i))
    rw [replicate_pair, List.append_nil] at h
    rwa [hf₁, hf₀]
  have hf₂' : f₂.1 = List.replicate (p + 1) (ε, i) ++ [(ε, i), (-ε, i)] ++
      List.replicate (q + 1) (-ε, i) := by rw [hf₂, replicate_pair]
  have hfam := (isBlockFamily_stairDots (I := I) (k := k) (α := α)).mul
    (isBlockFamily_signedLong (I := I) (k := k) (α := α))
  have hmove := toEnd_blocks_comp_gen (R := R) hfam hfam (g := capGen ε i) hg
    (fun μ => wordAct_pair (α := α) ε i μ) ε (-ε) i (p + 1) (q + 1)
    (f := f₂) (f' := f₁) hf₂' (by rw [hf₁, List.append_nil]) hg₁
  simp only [List.nil_append, List.append_nil] at hmove
  rw [← long_idem_stair_blocks hQ0 f₁ hf₁] at hmove
  rw [cell_capDiagram hf₂ hf₁ hc₁ hg₁, cell_capDiagram hf₁ hf₀ hc₀ hg₀]
  simp only [End.mul_def, Category.assoc] at hmove ⊢
  rw [← reassoc_of% hmove, ← Category.assoc, ← End.mul_def, long_absorb_blocks hQ0 f₂ hf₂',
    reassoc_of% (long_cap_cap_eq_zero (f₀ := f₀) hQ0 hf₂ hg₁ hg₀), Limits.zero_comp]

end Blocks

end FoamCat
