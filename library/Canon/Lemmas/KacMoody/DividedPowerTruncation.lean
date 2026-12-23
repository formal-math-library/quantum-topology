/-
The idempotent of a divided-power 1-morphism as the crossing of all strands followed by the
staircase of dots, and the morphisms between divided-power 1-morphisms in low degrees.
-/
import Canon.KacMoody.DividedPower
import Canon.Lemmas.Bicategory.GradedTruncation
import Canon.Lemmas.KacMoody.DividedPowerObject
import Canon.Lemmas.KacMoody.DividedPowerOrder
import Canon.Lemmas.KLR.NilHeckeFactorial

/-!
# The idempotent `e_w` as crossings followed by staircases, and morphisms in low degrees

Let `w` be a signed sequence with divided powers. The idempotent `e_w` on the 1-morphism
`E_ŵ 1_λ` of its plain sequence is, block by block, the crossing of all the strands followed by
the staircase of dots. Blocks stand side by side, so `e_w = D ≫ y`, where `D` is the product
of the (signed) crossings of the blocks (`KacMoody.seqLong`) and `y` the product of their
staircases (`KacMoody.seqStair`). In any 2-category presented with the generators
`KacMoody.Gen` whose relations contain the common ones for a matrix `Q` with zero diagonal:

* `KacMoody.toEnd_seqIdem_eq_mul`: `e_w = D ≫ y`;
* `KacMoody.toEnd_seqLong_mul_seqStair_mul_seqLong`: `D ≫ y ≫ D = D`, from the relations of
  the nilHecke ring on each block;
* `KacMoody.smul_one_eq_zero_of_smul_toEnd_seqLong`: a scalar that annihilates `D`
  annihilates the identity, because on each block the identity is a sum of products
  `U j * L * V j` with `L` the crossing of all the strands and `U j`, `V j` polynomials in the
  dots (`KLRAlgebra.IsNilHecke.exists_dual_bases`);
* `KacMoody.exists_toEnd_seqIdem_eq_comp`: the three facts together with the degrees of `D`
  and `y`, twice the grading shift of `w` and its opposite.

For the 2-category `U` of Khovanov and Lauda this bounds the morphisms between the
divided-power 1-morphisms `E_w 1_λ {s}` (`KacMoody.U.divPowObj`) by the lowest degrees of the
2-morphisms between the 1-morphisms of the plain sequences:

* `KacMoody.U.hom_divObj_eq_zero`: no nonzero morphism `E_w 1_λ {s} ⟶ E_{w'} 1_λ {s'}` when
  the 2-morphisms `E_ŵ 1_λ ⟶ E_ŵ' 1_λ` vanish in the degrees up to
  `s - s' + divShift w + divShift w'`;
* `KacMoody.U.exists_end_divObj_eq_smul`: the endomorphisms of `E_w 1_λ {s}` are the scalar
  multiples of `e_w` when `2 * divShift w` is the lowest degree of the 2-endomorphisms of
  `E_ŵ 1_λ` and no nonzero scalar annihilates the identity of `E_ŵ 1_λ`.
-/

namespace KacMoody

open CategoryTheory Bicategory PresentedBicategory KLRAlgebra

universe u v w w'

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

section Diagrams

variable (k α)

/-- The crossing of all the strands of a block of `m` parallel strands of sign `ε` and colour
`i` standing between the words `u` and `v`, multiplied on downward strands by the sign
`(-1) ^ (m (m - 1) / 2)` of the idempotent `e_{ε i, m}`. -/
def blockLong (lam : X) (ε : ℤˣ) (i : I) (m : ℕ) (u v : List (Letter I)) :
    PreCell k (Letter I) (Gen I X Ex) :=
  (if ε = 1 then (1 : k) else (-1) ^ m.choose 2) • longCross k α lam ε i m u v

/-- The crossings of all the strands of the blocks of a signed sequence with divided powers
`w`, standing after the word `u`: the product of the signed crossings `blockLong` of the
letters of `w`. -/
def seqLong (lam : X) : List (ℤˣ × I × ℕ) → List (Letter I) → PreCell k (Letter I) (Gen I X Ex)
  | [], _ => 1
  | s :: w, u => blockLong k α lam s.1 s.2.1 s.2.2 u (plainWord w) *
      seqLong lam w (u ++ List.replicate s.2.2 (s.1, s.2.1))

/-- The staircases of dots of the blocks of a signed sequence with divided powers `w`, standing
after the word `u`: the product of the staircases `stairDots` of the letters of `w`. -/
def seqStair (lam : X) : List (ℤˣ × I × ℕ) → List (Letter I) → PreCell k (Letter I) (Gen I X Ex)
  | [], _ => 1
  | s :: w, u => stairDots k α lam s.1 s.2.1 s.2.2 u (plainWord w) *
      seqStair lam w (u ++ List.replicate s.2.2 (s.1, s.2.1))

end Diagrams

section Membership

/-- The signed crossing of all the strands of a block is a span of diagrams. -/
theorem blockLong_mem_cells (lam : X) (ε : ℤˣ) (i : I) (m : ℕ) (u v : List (Letter I)) :
    blockLong k α lam ε i m u v ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (u ++ List.replicate m (ε, i) ++ v) (u ++ List.replicate m (ε, i) ++ v) :=
  Submodule.smul_mem _ _ (longCross_mem_cells lam ε i m u v)

omit [AddCommGroup X] in
/-- The plain signed sequence of a sequence with a first letter. -/
theorem plainWord_cons (s : ℤˣ × I × ℕ) (w : List (ℤˣ × I × ℕ)) :
    plainWord (s :: w) = List.replicate s.2.2 (s.1, s.2.1) ++ plainWord w := by
  simp [plainWord]

/-- The crossings of all the strands of the blocks of a signed sequence with divided powers are
a span of diagrams from its plain signed sequence to itself. -/
theorem seqLong_mem_cells (lam : X) (w : List (ℤˣ × I × ℕ)) (u : List (Letter I)) :
    seqLong k α lam w u ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (u ++ plainWord w) (u ++ plainWord w) := by
  induction w generalizing u with
  | nil => exact one_mem_cells _ _
  | cons s w ih =>
    have h3 := blockLong_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
      (codEx := codEx) lam s.1 s.2.1 s.2.2 u (plainWord w)
    have h4 := ih (u ++ List.replicate s.2.2 (s.1, s.2.1))
    rw [plainWord_cons, ← List.append_assoc]
    exact mul_mem_cells h3 h4

/-- The staircases of dots of the blocks of a signed sequence with divided powers are a span of
diagrams from its plain signed sequence to itself. -/
theorem seqStair_mem_cells (lam : X) (w : List (ℤˣ × I × ℕ)) (u : List (Letter I)) :
    seqStair k α lam w u ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (u ++ plainWord w) (u ++ plainWord w) := by
  induction w generalizing u with
  | nil => exact one_mem_cells _ _
  | cons s w ih =>
    have h3 := stairDots_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
      (codEx := codEx) lam s.1 s.2.1 s.2.2 u (plainWord w)
    have h4 := ih (u ++ List.replicate s.2.2 (s.1, s.2.1))
    rw [plainWord_cons, ← List.append_assoc]
    exact mul_mem_cells h3 h4

end Membership

section Whisk

/-- Whiskering the signed crossing of all the strands of a block writes the words next to
it. -/
theorem whisk_blockLong {lam mu : X} (ε : ℤˣ) (i : I) (m : ℕ) (u' v' u v : List (Letter I))
    (hv : wordAct (act α) v' lam = mu) :
    whisk k u' v' (blockLong k α mu ε i m u v : PreCell k (Letter I) (Gen I X Ex)) =
      blockLong k α lam ε i m (u' ++ u) (v ++ v') := by
  unfold blockLong
  rw [map_smul, whisk_longCross ε i m u' v' u v hv]

/-- Writing a word before the crossings of the blocks of a signed sequence with divided
powers. -/
theorem whisk_seqLong (lam : X) (w : List (ℤˣ × I × ℕ)) (u' u : List (Letter I)) :
    whisk k u' [] (seqLong k α lam w u : PreCell k (Letter I) (Gen I X Ex)) =
      seqLong k α lam w (u' ++ u) := by
  induction w generalizing u with
  | nil => simp [seqLong]
  | cons s w ih =>
    rw [seqLong, seqLong, map_mul, ih,
      whisk_blockLong (lam := lam) (mu := lam) s.1 s.2.1 s.2.2 u' [] u _ rfl,
      List.append_nil, List.append_assoc]

/-- Writing a word before the staircases of the blocks of a signed sequence with divided
powers. -/
theorem whisk_seqStair (lam : X) (w : List (ℤˣ × I × ℕ)) (u' u : List (Letter I)) :
    whisk k u' [] (seqStair k α lam w u : PreCell k (Letter I) (Gen I X Ex)) =
      seqStair k α lam w (u' ++ u) := by
  induction w generalizing u with
  | nil => simp [seqStair]
  | cons s w ih =>
    rw [seqStair, seqStair, map_mul, ih,
      whisk_stairDots (lam := lam) (mu := lam) s.1 s.2.1 s.2.2 u' [] u _ rfl,
      List.append_nil, List.append_assoc]

end Whisk

section Degree

variable (C : QuantumGroup.CartanDatum I) {h : I → X →+ ℤ} (exDeg : Ex → ℤ)
  (hα : ∀ i j, h i (α j) = C.cartan i j)

include hα

/-- The signed crossing of all the strands of a block of `m` strands of colour `i` has degree
`-(m (m - 1) / 2 * 2 d_i)`. -/
theorem blockLong_mem_homogeneousPart (lam : X) (ε : ℤˣ) (i : I) (m : ℕ)
    (u v : List (Letter I)) :
    blockLong k α lam ε i m u v ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg)
      ((m.choose 2 : ℤ) * (-(2 * (C.d i : ℤ)))) :=
  Submodule.smul_mem _ _ (longCross_mem_homogeneousPart C exDeg hα lam ε i m u v)

/-- The crossings of the blocks of a signed sequence with divided powers have degree twice its
grading shift. -/
theorem seqLong_mem_homogeneousPart (lam : X) (w : List (ℤˣ × I × ℕ)) (u : List (Letter I)) :
    seqLong k α lam w u ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) (2 * divShift C w) := by
  induction w generalizing u with
  | nil =>
    exact mem_homogeneousPart_of_eq (one_mem_homogeneousPart (k := k)
      (gdeg := Gen.deg C h exDeg)) (by simp [divShift])
  | cons s w ih =>
    refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (blockLong_mem_homogeneousPart C exDeg hα lam s.1 s.2.1 s.2.2 u (plainWord w)) (ih _)) ?_
    simp only [divShift, List.map_cons, List.sum_cons]
    ring

/-- The staircases of the blocks of a signed sequence with divided powers have degree the
opposite of twice its grading shift. -/
theorem seqStair_mem_homogeneousPart (lam : X) (w : List (ℤˣ × I × ℕ)) (u : List (Letter I)) :
    seqStair k α lam w u ∈
      PreCell.homogeneousPart k (Gen.deg C h exDeg) (-(2 * divShift C w)) := by
  induction w generalizing u with
  | nil =>
    exact mem_homogeneousPart_of_eq (one_mem_homogeneousPart (k := k)
      (gdeg := Gen.deg C h exDeg)) (by simp [divShift])
  | cons s w ih =>
    refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (stairDots_mem_homogeneousPart C exDeg hα lam s.1 s.2.1 s.2.2 u (plainWord w)) (ih _)) ?_
    simp only [divShift, List.map_cons, List.sum_cons]
    ring

end Degree

section Commute

variable {a b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}

/-- The 2-endomorphism given by a finite sum of spans of diagrams is the sum. -/
theorem toEnd_sum (f : a ⟶ b) {ι : Type*} (s : Finset ι)
    (p : ι → PreCell k (Letter I) (Gen I X Ex))
    (hp : ∀ j ∈ s, p j ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1) :
    toEnd f (∑ j ∈ s, p j) = ∑ j ∈ s, toEnd f (p j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact toEnd_eq_zero_of_mem f (Submodule.zero_mem _)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      toEnd_add f (hp j (Finset.mem_insert_self j s))
        (Submodule.sum_mem _ fun i hi => hp i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hp i (Finset.mem_insert_of_mem hi)]

/-- In a word `u ++ p ++ x`, a span of diagrams on the middle word `p` and a span of diagrams
on the last word `x` give commuting 2-endomorphisms. -/
theorem toEnd_whisk_comm (f : a ⟶ b) {u p x : List (Letter I)} (hf : f.1 = u ++ p ++ x)
    {M N : PreCell k (Letter I) (Gen I X Ex)}
    (hM : M ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx)
      (wordAct (act α) x a.as) p p)
    (hN : N ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as x x) :
    toEnd f (whisk k u x M) * toEnd f (whisk k (u ++ p) [] N) =
      toEnd f (whisk k (u ++ p) [] N) * toEnd f (whisk k u x M) := by
  have hM' : whisk k u x M ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 :=
    Hom₂.whisk_mem_cells_of_eq u x rfl hf.symm hf.symm hM
  have hN' : whisk k (u ++ p) [] N ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 :=
    Hom₂.whisk_mem_cells_of_eq (u ++ p) [] rfl (by rw [hf, List.append_nil])
      (by rw [hf, List.append_nil]) hN
  refine toEnd_comm hM' hN' ?_
  have h0 := comm_mem_ideal (R := R) hN hM
  have h1 := whisk_mem_ideal (a := a.as) u [] h0
  rw [map_sub, map_mul, map_mul, whisk_whisk, whisk_whisk] at h1
  simp only [List.append_nil] at h1
  rw [← List.append_assoc, ← hf] at h1
  exact h1

end Commute

section Block

section ToEnd

variable {a b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}
  (f : a ⟶ b) (i : I) (u v : List (Letter I)) (m : ℕ)

/-- The crossing of all the strands of a block of upward strands is the longest word in the
crossings of its strands. -/
theorem toEnd_blockLong_up (hf : f.1 = u ++ List.replicate m (1, i) ++ v) :
    toEnd f (blockLong k α a.as 1 i m u v) = nilLong (blockCross f 1 i u v m) m := by
  have hL : longCross k α a.as 1 i m u v ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
    rw [hf]; exact longCross_mem_cells _ _ _ _ _ _
  rw [blockLong, if_pos rfl, toEnd_smul f _ hL, one_smul, toEnd_longCross f 1 i u v m hf]

/-- The signed crossing of all the strands of a block of downward strands is the longest word
in the opposites of the crossings of its strands. -/
theorem toEnd_blockLong_down (hf : f.1 = u ++ List.replicate m (-1, i) ++ v) :
    toEnd f (blockLong k α a.as (-1) i m u v) =
      nilLong (fun r => -blockCross f (-1) i u v m r) m := by
  have hL : longCross k α a.as (-1) i m u v ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
    rw [hf]; exact longCross_mem_cells _ _ _ _ _ _
  rw [blockLong, if_neg (by decide), toEnd_smul f _ hL, toEnd_longCross f (-1) i u v m hf,
    neg_one_pow_smul, nilLong_neg]

end ToEnd

variable (Q : I → I → MvPolynomial (Fin 2) k)
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)

include hR

/-- A block of `m` parallel strands of one sign and colour, from any weight `mu`, is the word
of a 1-morphism on which the staircase of dots and the signed crossing of all strands are the
staircase and the longest word of a family with the relations of the nilHecke ring. -/
theorem exists_isNilHecke_block (mu : X) (ε : ℤˣ) (i : I) (hQ0 : Q i i = 0) (m : ℕ) :
    ∃ (b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R)
      (F : PresentedBicategory.mk mu ⟶ b) (Xd T' : ℕ → End F),
      F.1 = [] ++ List.replicate m (ε, i) ++ [] ∧ IsNilHecke Xd T' m ∧
      toEnd F (blockLong k α mu ε i m [] []) = nilLong T' m ∧
      toEnd F (stairDots k α mu ε i m [] []) = nilStair Xd m := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have hE := Eb_val' (α := α) (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R)
      i mu m
    exact ⟨_, Eb α regEx domEx codEx R i mu m,
      blockDot (Eb α regEx domEx codEx R i mu m) 1 i [] [] m,
      blockCross (Eb α regEx domEx codEx R i mu m) 1 i [] [] m, hE,
      isNilHecke_blockUp (Eb α regEx domEx codEx R i mu m) i [] [] m Q hR hQ0 hE,
      toEnd_blockLong_up (Eb α regEx domEx codEx R i mu m) i [] [] m hE,
      toEnd_stairDots (Eb α regEx domEx codEx R i mu m) 1 i [] [] m hE⟩
  · obtain ⟨lam, rfl⟩ : ∃ lam, wtUp α i lam m = mu := ⟨mu - m • α i, by rw [wtUp_eq]; abel⟩
    have hF := Fb_val' (α := α) (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R)
      i lam m
    exact ⟨_, Fb α regEx domEx codEx R i lam m,
      blockDot (Fb α regEx domEx codEx R i lam m) (-1) i [] [] m,
      fun r => -blockCross (Fb α regEx domEx codEx R i lam m) (-1) i [] [] m r, hF,
      isNilHecke_Fb Q hR i lam m hQ0,
      toEnd_blockLong_down (Fb α regEx domEx codEx R i lam m) i [] [] m hF,
      toEnd_stairDots (Fb α regEx domEx codEx R i lam m) (-1) i [] [] m hF⟩

/-- At the left end of a word, the signed crossing of all the strands of a block absorbs the
staircase of dots followed by itself, up to the relations. -/
theorem blockLong_mul_stairDots_mul_blockLong_sub_mem_ideal (mu : X) (ε : ℤˣ) (i : I)
    (hQ0 : Q i i = 0) (m : ℕ) :
    blockLong k α mu ε i m [] [] * (stairDots k α mu ε i m [] [] * blockLong k α mu ε i m [] []) -
        blockLong k α mu ε i m [] [] ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R mu
        (List.replicate m (ε, i)) (List.replicate m (ε, i)) := by
  obtain ⟨b, F, Xd, T', hF, hN, hL, hS⟩ := exists_isNilHecke_block (regEx := regEx)
    (domEx := domEx) (codEx := codEx) Q hR mu ε i hQ0 m
  have hBL : blockLong k α mu ε i m [] [] ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) mu F.1 F.1 := by
    rw [hF]; exact blockLong_mem_cells _ _ _ _ _ _
  have hSt : stairDots k α mu ε i m [] [] ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) mu F.1 F.1 := by
    rw [hF]; exact stairDots_mem_cells _ _ _ _ _ _
  have h1 := hN.mul_nilStair_mul_nilLong le_rfl (nilLong T' m)
    fun a ha => hN.nilLong_mul_cross ha le_rfl
  rw [← hL, ← hS, ← toEnd_mul F hSt hBL, ← toEnd_mul F hBL (mul_mem_cells hSt hBL),
    toEnd_of_mem F (mul_mem_cells hBL (mul_mem_cells hSt hBL)), toEnd_of_mem F hBL] at h1
  have h2 := cell_eq_cell_iff.1 h1
  rw [hF] at h2
  simpa using h2

/-- At the left end of a word, the unit is a finite sum of products `V j * L * U j` with `L`
the signed crossing of all the strands of a block, up to the relations. -/
theorem exists_sum_mul_blockLong_mul_sub_one_mem_ideal (mu : X) (ε : ℤˣ) (i : I)
    (hQ0 : Q i i = 0) (m : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (U V : ι → PreCell k (Letter I) (Gen I X Ex)),
      (∀ j, U j ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) mu
        (List.replicate m (ε, i)) (List.replicate m (ε, i))) ∧
      (∀ j, V j ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) mu
        (List.replicate m (ε, i)) (List.replicate m (ε, i))) ∧
      ∑ j, V j * blockLong k α mu ε i m [] [] * U j - 1 ∈
        ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R mu
          (List.replicate m (ε, i)) (List.replicate m (ε, i)) := by
  obtain ⟨b, F, Xd, T', hF, hN, hL, hS⟩ := exists_isNilHecke_block (regEx := regEx)
    (domEx := domEx) (codEx := codEx) Q hR mu ε i hQ0 m
  obtain ⟨ι, _, _, u, v, e, -, hs, -, -, -⟩ := hN.exists_dual_bases (fun _ => ⊤) 0 trivial
    (fun _ _ _ _ _ _ => trivial) (fun _ _ => trivial) (le_refl m)
  choose U hU hUe using fun j => exists_cell (u j : F ⟶ F)
  choose V hV hVe using fun j => exists_cell (v j : F ⟶ F)
  have hF' : F.1 = List.replicate m (ε, i) := by simpa using hF
  have hBL : blockLong k α mu ε i m [] [] ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) mu F.1 F.1 := by
    rw [hF]; exact blockLong_mem_cells _ _ _ _ _ _
  have hterm : ∀ j, V j * blockLong k α mu ε i m [] [] * U j ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) mu F.1 F.1 :=
    fun j => mul_mem_cells (mul_mem_cells (hV j) hBL) (hU j)
  have hsum : ∑ j, V j * blockLong k α mu ε i m [] [] * U j ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) mu F.1 F.1 :=
    Submodule.sum_mem _ fun j _ => hterm j
  have key : toEnd F (∑ j, V j * blockLong k α mu ε i m [] [] * U j) = toEnd F 1 := by
    rw [toEnd_sum F _ _ fun j _ => hterm j, toEnd_one, ← hs]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [toEnd_mul F (mul_mem_cells (hV j) hBL) (hU j), toEnd_mul F (hV j) hBL, hL,
      toEnd_of_mem F (hU j), toEnd_of_mem F (hV j), ← hUe j, ← hVe j, mul_assoc]
  rw [toEnd_of_mem F hsum, toEnd_of_mem F (one_mem_cells _ _)] at key
  have h2 := cell_eq_cell_iff.1 key
  rw [hF'] at h2
  exact ⟨ι, inferInstance, U, V, fun j => hF' ▸ hU j, fun j => hF' ▸ hV j, h2⟩

end Block

section Seq

/-- The signed crossing of a block between the words `u` and `x` is the one at the left end of
a word, whiskered. -/
theorem blockLong_eq_whisk (lam : X) (ε : ℤˣ) (i : I) (m : ℕ) (u x : List (Letter I)) :
    (blockLong k α lam ε i m u x : PreCell k (Letter I) (Gen I X Ex)) =
      whisk k u x (blockLong k α (wordAct (act α) x lam) ε i m [] []) := by
  rw [whisk_blockLong ε i m u x [] [] rfl, List.append_nil, List.nil_append]

/-- The staircase of dots of a block between the words `u` and `x` is the one at the left end
of a word, whiskered. -/
theorem stairDots_eq_whisk (lam : X) (ε : ℤˣ) (i : I) (m : ℕ) (u x : List (Letter I)) :
    (stairDots k α lam ε i m u x : PreCell k (Letter I) (Gen I X Ex)) =
      whisk k u x (stairDots k α (wordAct (act α) x lam) ε i m [] []) := by
  rw [whisk_stairDots ε i m u x [] [] rfl, List.append_nil, List.nil_append]

/-- The crossings of the blocks of a sequence standing after the word `u` are those of the
sequence alone, whiskered. -/
theorem seqLong_eq_whisk (lam : X) (w : List (ℤˣ × I × ℕ)) (u : List (Letter I)) :
    (seqLong k α lam w u : PreCell k (Letter I) (Gen I X Ex)) =
      whisk k u [] (seqLong k α lam w []) := by
  rw [whisk_seqLong, List.append_nil]

/-- The staircases of the blocks of a sequence standing after the word `u` are those of the
sequence alone, whiskered. -/
theorem seqStair_eq_whisk (lam : X) (w : List (ℤˣ × I × ℕ)) (u : List (Letter I)) :
    (seqStair k α lam w u : PreCell k (Letter I) (Gen I X Ex)) =
      whisk k u [] (seqStair k α lam w []) := by
  rw [whisk_seqStair, List.append_nil]

/-- The signed crossing of a block at the left end of a word, as a span of diagrams. -/
theorem blockLong_nil_mem_cells (mu : X) (ε : ℤˣ) (i : I) (m : ℕ) :
    blockLong k α mu ε i m [] [] ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) mu
        (List.replicate m (ε, i)) (List.replicate m (ε, i)) := by
  simpa using blockLong_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) mu ε i m [] []

/-- The staircase of dots of a block at the left end of a word, as a span of diagrams. -/
theorem stairDots_nil_mem_cells (mu : X) (ε : ℤˣ) (i : I) (m : ℕ) :
    stairDots k α mu ε i m [] [] ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) mu
        (List.replicate m (ε, i)) (List.replicate m (ε, i)) := by
  simpa using stairDots_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) mu ε i m [] []

/-- The crossings of the blocks of a sequence alone, as a span of diagrams. -/
theorem seqLong_nil_mem_cells (lam : X) (w : List (ℤˣ × I × ℕ)) :
    seqLong k α lam w [] ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (plainWord w) (plainWord w) := by
  simpa using seqLong_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam w []

/-- The staircases of the blocks of a sequence alone, as a span of diagrams. -/
theorem seqStair_nil_mem_cells (lam : X) (w : List (ℤˣ × I × ℕ)) :
    seqStair k α lam w [] ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (plainWord w) (plainWord w) := by
  simpa using seqStair_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam w []

variable (Q : I → I → MvPolynomial (Fin 2) k)
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)
  {a b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}

include hR

/-- On a block of parallel strands of one sign and colour anywhere in a word, the signed
crossing of all the strands absorbs the staircase of dots followed by itself. -/
theorem toEnd_blockLong_mul_stairDots_mul_blockLong (f : a ⟶ b) (ε : ℤˣ) (i : I)
    (hQ0 : Q i i = 0) (u x : List (Letter I)) (m : ℕ)
    (hf : f.1 = u ++ List.replicate m (ε, i) ++ x) :
    toEnd f (blockLong k α a.as ε i m u x) * toEnd f (stairDots k α a.as ε i m u x) *
        toEnd f (blockLong k α a.as ε i m u x) =
      toEnd f (blockLong k α a.as ε i m u x) := by
  have hBL : blockLong k α a.as ε i m u x ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
    rw [hf]; exact blockLong_mem_cells _ _ _ _ _ _
  have hSt : stairDots k α a.as ε i m u x ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
    rw [hf]; exact stairDots_mem_cells _ _ _ _ _ _
  have h0 := blockLong_mul_stairDots_mul_blockLong_sub_mem_ideal (regEx := regEx)
    (domEx := domEx) (codEx := codEx) Q hR (wordAct (act α) x a.as) ε i hQ0 m
  have h1 := whisk_mem_ideal u x h0
  rw [map_sub, map_mul, map_mul, ← blockLong_eq_whisk, ← stairDots_eq_whisk, ← hf] at h1
  rw [← toEnd_mul f hSt hBL, ← toEnd_mul f hBL (mul_mem_cells hSt hBL)]
  exact toEnd_eq_of_sub_mem f (mul_mem_cells hBL (mul_mem_cells hSt hBL)) h1

/-- On a block of parallel strands of one sign and colour anywhere in a word, the identity is
a finite sum of products `U j * L * V j`, with `L` the signed crossing of all the strands and
`U j`, `V j` given by spans of diagrams on the block. -/
theorem exists_sum_toEnd_mul_blockLong_mul_eq_one (f : a ⟶ b) (ε : ℤˣ) (i : I)
    (hQ0 : Q i i = 0) (u x : List (Letter I)) (m : ℕ)
    (hf : f.1 = u ++ List.replicate m (ε, i) ++ x) :
    ∃ (ι : Type) (_ : Fintype ι) (U V : ι → PreCell k (Letter I) (Gen I X Ex)),
      (∀ j, U j ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx)
        (wordAct (act α) x a.as) (List.replicate m (ε, i)) (List.replicate m (ε, i))) ∧
      (∀ j, V j ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx)
        (wordAct (act α) x a.as) (List.replicate m (ε, i)) (List.replicate m (ε, i))) ∧
      ∑ j, toEnd f (whisk k u x (U j)) * toEnd f (blockLong k α a.as ε i m u x) *
        toEnd f (whisk k u x (V j)) = 1 := by
  obtain ⟨ι, _, U, V, hU, hV, h0⟩ := exists_sum_mul_blockLong_mul_sub_one_mem_ideal
    (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR (wordAct (act α) x a.as) ε i hQ0 m
  refine ⟨ι, inferInstance, U, V, hU, hV, ?_⟩
  have hBL : blockLong k α a.as ε i m u x ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
    rw [hf]; exact blockLong_mem_cells _ _ _ _ _ _
  have hU' : ∀ j, whisk k u x (U j) ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 :=
    fun j => Hom₂.whisk_mem_cells_of_eq u x rfl hf.symm hf.symm (hU j)
  have hV' : ∀ j, whisk k u x (V j) ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 :=
    fun j => Hom₂.whisk_mem_cells_of_eq u x rfl hf.symm hf.symm (hV j)
  have hterm : ∀ j, whisk k u x (V j) * blockLong k α a.as ε i m u x * whisk k u x (U j) ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 :=
    fun j => mul_mem_cells (mul_mem_cells (hV' j) hBL) (hU' j)
  have h1 := whisk_mem_ideal u x h0
  rw [map_sub, map_sum, map_one, ← hf] at h1
  simp only [map_mul, ← blockLong_eq_whisk] at h1
  have h2 := toEnd_eq_of_sub_mem f (Submodule.sum_mem _ fun j _ => hterm j) h1
  rw [toEnd_sum f _ _ fun j _ => hterm j, toEnd_one] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toEnd_mul f (mul_mem_cells (hV' j) hBL) (hU' j), toEnd_mul f (hV' j) hBL, mul_assoc]

end Seq

section SeqEnd

variable (Q : I → I → MvPolynomial (Fin 2) k)
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (hQ0 : ∀ i, Q i i = 0)
  {a : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}

/-- The idempotent of a block is the signed crossing of all its strands followed by the
staircase of dots. -/
theorem blockIdem_eq_mul (lam : X) (ε : ℤˣ) (i : I) (m : ℕ) (u v : List (Letter I)) :
    (blockIdem k α lam ε i m u v : PreCell k (Letter I) (Gen I X Ex)) =
      blockLong k α lam ε i m u v * stairDots k α lam ε i m u v := by
  rw [blockIdem, blockLong, smul_mul_assoc]

/-- The 2-endomorphism given by the diagram of the idempotent of a signed sequence with divided
powers is the product of the one given by the staircases of its blocks and the one given by the
crossings of its blocks: the crossings come first. -/
theorem toEnd_seqIdem_eq_mul (w : List (ℤˣ × I × ℕ)) :
    ∀ {b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}
      (f : a ⟶ b) (u : List (Letter I)), f.1 = u ++ plainWord w →
      toEnd f (seqIdem k α a.as w u) =
        toEnd f (seqStair k α a.as w u) * toEnd f (seqLong k α a.as w u) := by
  induction w with
  | nil =>
    intro b f u _
    rw [seqIdem, seqStair, seqLong, toEnd_one, one_mul]
  | cons s w ih =>
    intro b f u hf
    have hf1 : f.1 = u ++ List.replicate s.2.2 (s.1, s.2.1) ++ plainWord w := by
      rw [hf, plainWord_cons, List.append_assoc]
    have hBL : blockLong k α a.as s.1 s.2.1 s.2.2 u (plainWord w) ∈
        cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
      rw [hf1]; exact blockLong_mem_cells _ _ _ _ _ _
    have hSt : stairDots k α a.as s.1 s.2.1 s.2.2 u (plainWord w) ∈
        cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
      rw [hf1]; exact stairDots_mem_cells _ _ _ _ _ _
    have hSI : seqIdem k α a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1)) ∈
        cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
      rw [hf1]; exact seqIdem_mem_cells _ _ _
    have hSL : seqLong k α a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1)) ∈
        cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
      rw [hf1]; exact seqLong_mem_cells _ _ _
    have hSS : seqStair k α a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1)) ∈
        cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
      rw [hf1]; exact seqStair_mem_cells _ _ _
    have hc : Commute (toEnd f (seqLong k α a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1))))
        (toEnd f (stairDots k α a.as s.1 s.2.1 s.2.2 u (plainWord w))) := by
      rw [stairDots_eq_whisk, seqLong_eq_whisk]
      exact (toEnd_whisk_comm f hf1 (stairDots_nil_mem_cells _ _ _ _)
        (seqLong_nil_mem_cells _ _)).symm
    rw [seqIdem, seqStair, seqLong, blockIdem_eq_mul, toEnd_mul f (mul_mem_cells hBL hSt) hSI,
      toEnd_mul f hSt hSS, toEnd_mul f hBL hSL, ih f _ hf1, toEnd_mul f hBL hSt]
    exact hc.mul_mul_mul_comm _ _

include hR hQ0

/-- The 2-endomorphism given by the crossings of the blocks of a signed sequence with divided
powers absorbs the one given by the staircases followed by itself. -/
theorem toEnd_seqLong_mul_seqStair_mul_seqLong (w : List (ℤˣ × I × ℕ)) :
    ∀ {b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}
      (f : a ⟶ b) (u : List (Letter I)), f.1 = u ++ plainWord w →
      toEnd f (seqLong k α a.as w u) * toEnd f (seqStair k α a.as w u) *
          toEnd f (seqLong k α a.as w u) =
        toEnd f (seqLong k α a.as w u) := by
  induction w with
  | nil =>
    intro b f u _
    rw [seqStair, seqLong, toEnd_one, one_mul, one_mul]
  | cons s w ih =>
    intro b f u hf
    have hf1 : f.1 = u ++ List.replicate s.2.2 (s.1, s.2.1) ++ plainWord w := by
      rw [hf, plainWord_cons, List.append_assoc]
    have hBL : blockLong k α a.as s.1 s.2.1 s.2.2 u (plainWord w) ∈
        cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
      rw [hf1]; exact blockLong_mem_cells _ _ _ _ _ _
    have hSt : stairDots k α a.as s.1 s.2.1 s.2.2 u (plainWord w) ∈
        cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
      rw [hf1]; exact stairDots_mem_cells _ _ _ _ _ _
    have hSL : seqLong k α a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1)) ∈
        cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
      rw [hf1]; exact seqLong_mem_cells _ _ _
    have hSS : seqStair k α a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1)) ∈
        cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
      rw [hf1]; exact seqStair_mem_cells _ _ _
    have c1 : Commute (toEnd f (blockLong k α a.as s.1 s.2.1 s.2.2 u (plainWord w)))
        (toEnd f (seqStair k α a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1)))) := by
      rw [blockLong_eq_whisk, seqStair_eq_whisk]
      exact toEnd_whisk_comm f hf1 (blockLong_nil_mem_cells _ _ _ _) (seqStair_nil_mem_cells _ _)
    have c2 : Commute (toEnd f (blockLong k α a.as s.1 s.2.1 s.2.2 u (plainWord w)))
        (toEnd f (seqLong k α a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1)))) := by
      rw [blockLong_eq_whisk, seqLong_eq_whisk]
      exact toEnd_whisk_comm f hf1 (blockLong_nil_mem_cells _ _ _ _) (seqLong_nil_mem_cells _ _)
    have c3 : Commute (toEnd f (stairDots k α a.as s.1 s.2.1 s.2.2 u (plainWord w)))
        (toEnd f (seqLong k α a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1)))) := by
      rw [stairDots_eq_whisk, seqLong_eq_whisk]
      exact toEnd_whisk_comm f hf1 (stairDots_nil_mem_cells _ _ _ _) (seqLong_nil_mem_cells _ _)
    rw [seqStair, seqLong, toEnd_mul f hSt hSS, toEnd_mul f hBL hSL, c1.mul_mul_mul_comm,
      (c2.mul_left c3).mul_mul_mul_comm, ih f _ hf1,
      toEnd_blockLong_mul_stairDots_mul_blockLong Q hR f s.1 s.2.1 (hQ0 _) u (plainWord w) s.2.2
        hf1]

/-- A scalar that annihilates the 2-endomorphism given by the crossings of the blocks of a signed
sequence with divided powers annihilates the identity. -/
theorem smul_one_eq_zero_of_smul_toEnd_seqLong (w : List (ℤˣ × I × ℕ)) :
    ∀ {b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}
      (f : a ⟶ b) (u : List (Letter I)), f.1 = u ++ plainWord w → ∀ r : k,
      r • toEnd f (seqLong k α a.as w u) = 0 → r • (1 : End f) = 0 := by
  induction w with
  | nil =>
    intro b f u _ r hr
    rwa [seqLong, toEnd_one] at hr
  | cons s w ih =>
    intro b f u hf r hr
    have hf1 : f.1 = u ++ List.replicate s.2.2 (s.1, s.2.1) ++ plainWord w := by
      rw [hf, plainWord_cons, List.append_assoc]
    have hBL : blockLong k α a.as s.1 s.2.1 s.2.2 u (plainWord w) ∈
        cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
      rw [hf1]; exact blockLong_mem_cells _ _ _ _ _ _
    have hSL : seqLong k α a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1)) ∈
        cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
      rw [hf1]; exact seqLong_mem_cells _ _ _
    rw [seqLong, toEnd_mul f hBL hSL] at hr
    obtain ⟨ι, _, U, V, hU, hV, hsum⟩ := exists_sum_toEnd_mul_blockLong_mul_eq_one Q hR f s.1
      s.2.1 (hQ0 _) u (plainWord w) s.2.2 hf1
    have hcU : ∀ j, toEnd f (whisk k u (plainWord w) (U j)) *
        toEnd f (seqLong k α a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1))) =
        toEnd f (seqLong k α a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1))) *
          toEnd f (whisk k u (plainWord w) (U j)) := by
      intro j
      rw [seqLong_eq_whisk]
      exact toEnd_whisk_comm f hf1 (hU j) (seqLong_nil_mem_cells _ _)
    refine ih f _ hf1 r ?_
    calc r • toEnd f (seqLong k α a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1)))
        = r • (toEnd f (seqLong k α a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1))) * 1) := by
          rw [mul_one]
      _ = ∑ j, toEnd f (whisk k u (plainWord w) (U j)) *
            (r • (toEnd f (seqLong k α a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1))) *
              toEnd f (blockLong k α a.as s.1 s.2.1 s.2.2 u (plainWord w)))) *
            toEnd f (whisk k u (plainWord w) (V j)) := by
          rw [← hsum, Finset.mul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_smul_comm, smul_mul_assoc]
          congr 1
          simp only [← mul_assoc]
          rw [hcU j]
      _ = 0 := by
          rw [hr]
          simp

/-- A scalar that annihilates the 2-endomorphism given by the diagram of the idempotent of a
signed sequence with divided powers annihilates the identity. -/
theorem smul_one_eq_zero_of_smul_toEnd_seqIdem (w : List (ℤˣ × I × ℕ))
    {b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}
    (f : a ⟶ b) (u : List (Letter I)) (hf : f.1 = u ++ plainWord w) (r : k)
    (hr : r • (toEnd f (seqIdem k α a.as w u) : f ⟶ f) = 0) : r • 𝟙 f = 0 := by
  have hr' : r • toEnd f (seqIdem k α a.as w u) = 0 := hr
  refine smul_one_eq_zero_of_smul_toEnd_seqLong Q hR hQ0 w f u hf r ?_
  rw [← toEnd_seqLong_mul_seqStair_mul_seqLong Q hR hQ0 w f u hf, mul_assoc,
    ← toEnd_seqIdem_eq_mul w f u hf, ← mul_smul_comm, hr', mul_zero]

end SeqEnd

section Final

variable (Q : I → I → MvPolynomial (Fin 2) k)
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (hQ0 : ∀ i, Q i i = 0)

include hR hQ0 in
/-- On a 1-morphism `f` whose word ends with the plain sequence of a signed sequence with divided
powers `w`, the 2-endomorphism given by the diagram of the idempotent of `w` is a composite
`D ≫ y`, where `D`, the crossings of all the strands of the blocks of `w`, is homogeneous of
degree twice the grading shift of `w`, the staircase of dots `y` is homogeneous of the opposite
degree, and `D ≫ y ≫ D = D`. This holds in any 2-category presented with the generators
`KacMoody.Gen` whose relations contain the common ones for a matrix `Q` with zero diagonal, for
the grading by the degrees of the generators. -/
theorem exists_toEnd_seqIdem_eq_comp (C : QuantumGroup.CartanDatum I) {h : I → X →+ ℤ}
    (exDeg : Ex → ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hRh : ∀ a x y ρ, ρ ∈ R a x y →
      ρ ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) n)
    (w : List (ℤˣ × I × ℕ))
    {a b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}
    (f : a ⟶ b) (u : List (Letter I)) (hf : f.1 = u ++ plainWord w) :
    ∃ D y : f ⟶ f, (toEnd f (seqIdem k α a.as w u) : f ⟶ f) = D ≫ y ∧ D ≫ y ≫ D = D ∧
      D ∈ (PresentedBicategory.grading (Gen.deg C h exDeg) hRh).deg f f (2 * divShift C w) ∧
      y ∈ (PresentedBicategory.grading (Gen.deg C h exDeg) hRh).deg f f
        (-(2 * divShift C w)) := by
  have hL : seqLong k α a.as w u ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
    rw [hf]; exact seqLong_mem_cells _ _ _
  have hS : seqStair k α a.as w u ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
    rw [hf]; exact seqStair_mem_cells _ _ _
  refine ⟨(toEnd f (seqLong k α a.as w u) : f ⟶ f), (toEnd f (seqStair k α a.as w u) : f ⟶ f),
    toEnd_seqIdem_eq_mul w f u hf,
    toEnd_seqLong_mul_seqStair_mul_seqLong Q hR hQ0 w f u hf, ?_, ?_⟩
  · rw [toEnd_of_mem f hL]
    exact mk_mem_grading_deg _ _ hL (seqLong_mem_homogeneousPart C exDeg hα a.as w u)
  · rw [toEnd_of_mem f hS]
    exact mk_mem_grading_deg _ _ hS (seqStair_mem_homogeneousPart C exDeg hα a.as w u)

include hR hQ0 in
/-- A scalar that annihilates the 2-endomorphism `e_w` attached to a signed sequence with
divided powers annihilates the identity of the 1-morphism of its plain sequence, in any
2-category whose relations contain the common ones for a matrix `Q` with zero diagonal. -/
theorem smul_id_divHom_eq_zero_of_smul_divIdem (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) {r : k}
    (hr : r • (divIdem w lam mu hw : (divHom w lam mu hw : (PresentedBicategory.mk lam :
        PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
          PresentedBicategory.mk mu) ⟶ divHom w lam mu hw) = 0) :
    r • 𝟙 (divHom w lam mu hw : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu) = 0 := by
  have hm : seqIdem k α lam w [] ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) lam (plainWord w) (plainWord w) := seqIdem_mem_cells lam w []
  refine smul_one_eq_zero_of_smul_toEnd_seqIdem Q hR hQ0 w (divHom w lam mu hw :
    (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu) [] (List.nil_append _).symm r ?_
  rw [toEnd_of_mem (divHom w lam mu hw) hm]
  exact hr

end Final

namespace U

open Bicategory

variable (k) (α) (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

/-- In `U` with its grading, the idempotent `e_w` of a signed sequence with divided powers `w`
is a composite `D ≫ y`, where `D`, the crossings of all the strands of the blocks of `w`, is
homogeneous of degree twice the grading shift of `w`, the staircase of dots `y` is homogeneous
of the opposite degree, and `D ≫ y ≫ D = D`. -/
theorem exists_divIdem_eq_comp (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    ∃ D y : word k α h Q c w lam mu hw ⟶ word k α h Q c w lam mu hw,
      divIdem k α h Q c w lam mu hw = D ≫ y ∧ D ≫ y ≫ D = D ∧
      D ∈ (grading k α h Q c C hα hQ0 hQ).deg (word k α h Q c w lam mu hw)
        (word k α h Q c w lam mu hw) (2 * divShift C w) ∧
      y ∈ (grading k α h Q c C hα hQ0 hQ).deg (word k α h Q c w lam mu hw)
        (word k α h Q c w lam mu hw) (-(2 * divShift C w)) := by
  obtain ⟨D, y, h1, h2, h3, h4⟩ := exists_toEnd_seqIdem_eq_comp Q
    (fun _ _ _ => Set.subset_union_left) hQ0 C (leftDeg C h) hα _ w
    (word k α h Q c w lam mu hw) [] (List.nil_append _).symm
  exact ⟨D, y, (toEnd_of_mem (word k α h Q c w lam mu hw)
    (seqIdem_mem_cells lam w [])).symm.trans h1, h2, h3, h4⟩

/-- There is no nonzero morphism from the divided-power 1-morphism `E_w 1_λ {s}` to
`E_{w'} 1_λ {s'}` of `U` when the 2-morphisms between the 1-morphisms of the plain sequences of
`w` and `w'` vanish in the degrees up to `s - s'` plus the grading shifts of `w` and `w'`. -/
theorem hom_divObj_eq_zero (w w' : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu)
    (s s' : ℤ)
    (hv : letI := grading k α h Q c C hα hQ0 hQ
      Grading.VanishBelow (word k α h Q c w lam mu hw) (word k α h Q c w' lam mu hw')
        (s - s' + divShift C w + divShift C w' + 1))
    (φ : divPowObj k α h Q c C hα hQ0 hQ w lam mu hw s ⟶
      divPowObj k α h Q c C hα hQ0 hQ w' lam mu hw' s') : φ = 0 := by
  let _ := grading k α h Q c C hα hQ0 hQ
  obtain ⟨D, y, hDy, -, hD, -⟩ := exists_divIdem_eq_comp k α h Q c C hα hQ0 hQ w' lam mu hw'
  exact Shifted.karOfIdem_hom_eq_zero_of_vanishBelow (divShift C w + s) (divShift C w' + s')
    (divIdem_comp_self k α h Q c hQ0 w lam mu hw)
    (divIdem_mem_deg k α h Q c C hα hQ0 hQ w lam mu hw)
    (divIdem_comp_self k α h Q c hQ0 w' lam mu hw')
    (divIdem_mem_deg k α h Q c C hα hQ0 hQ w' lam mu hw')
    (N' := -(2 * divShift C w')) (Grading.mem_of_eq (neg_neg _).symm hD) hDy
    (hv.mono (by omega)) φ

include hQ0 in
/-- A scalar that annihilates the idempotent `e_w` of `U` annihilates the identity of the
1-morphism `E_ŵ 1_λ`. -/
theorem smul_id_word_eq_zero_of_smul_divIdem (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) {r : k}
    (hr : r • divIdem k α h Q c w lam mu hw = 0) : r • 𝟙 (word k α h Q c w lam mu hw) = 0 :=
  smul_id_divHom_eq_zero_of_smul_divIdem Q (fun _ _ _ => Set.subset_union_left) hQ0 w lam mu hw
    hr

/-- The endomorphisms of the divided-power 1-morphism `E_w 1_λ {s}` of `U` are the scalar
multiples of the idempotent `e_w`, when twice the grading shift of `w` is the lowest degree of
the 2-endomorphisms of the 1-morphism `E_ŵ 1_λ` of the plain sequence and no nonzero scalar
annihilates the identity of `E_ŵ 1_λ`. -/
theorem exists_end_divObj_eq_smul (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) (s : ℤ)
    (hL : letI := grading k α h Q c C hα hQ0 hQ
      Grading.IsLowest k (word k α h Q c w lam mu hw) (word k α h Q c w lam mu hw)
        (2 * divShift C w))
    (htors : ∀ r : k, r • 𝟙 (word k α h Q c w lam mu hw) = 0 → r = 0)
    (φ : divPowObj k α h Q c C hα hQ0 hQ w lam mu hw s ⟶
      divPowObj k α h Q c C hα hQ0 hQ w lam mu hw s) :
    ∃ r : k, (φ.f PUnit.unit PUnit.unit).1 = r • divIdem k α h Q c w lam mu hw := by
  let _ := grading k α h Q c C hα hQ0 hQ
  obtain ⟨D, y, hDy, hDyD, hD, hy⟩ := exists_divIdem_eq_comp k α h Q c C hα hQ0 hQ w lam mu hw
  exact Shifted.exists_karOfIdem_end_eq_smul_of_isLowest (divShift C w + s)
    (divIdem_comp_self k α h Q c hQ0 w lam mu hw)
    (divIdem_mem_deg k α h Q c C hα hQ0 hQ w lam mu hw)
    (N := -(2 * divShift C w)) (Grading.mem_of_eq (neg_neg _).symm hD) hy hDyD hDy
    (by rw [neg_neg]; exact hL)
    (fun r hr => htors r
      (smul_id_word_eq_zero_of_smul_divIdem k α h Q c hQ0 w lam mu hw hr)) φ

end U

end KacMoody
