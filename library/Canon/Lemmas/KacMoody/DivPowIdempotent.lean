/-
The idempotents of Rouquier's divided powers and those of Khovanov and Lauda.
-/
import Canon.Bicategory.GradedDecategorification
import Canon.Lemmas.KacMoody.DividedPowerOrder
import Canon.Lemmas.KLR.NilHeckeFlip

/-!
# The idempotents of Rouquier's divided powers

Let `w` be a signed sequence with divided powers. On the 1-morphism of its plain sequence there
are two 2-endomorphisms that are products of one diagram for each letter: the idempotent `e_w`
of Khovanov and Lauda (`KacMoody.divIdem`: on a block, the crossing of all the strands followed
by the staircase of dots) and the 2-endomorphism `KacMoody.divPowIdem` of Rouquier's divided
powers (on a block of upward strands the staircase followed by the crossing, on a block of
downward strands the mate of the crossing followed by the staircase). This file proves, in any
2-category presented with the generators `KacMoody.Gen` whose relations contain the common ones
for a matrix `Q` with zero diagonal, that

* `KacMoody.divPowIdem_comp_self`: the second one is an idempotent too;
* `KacMoody.divPowIdem_mem_grading_deg`: it has degree zero;
* `KacMoody.divPowIn_comp_divPowOut`, `KacMoody.divPowOut_comp_divPowIn`: two 2-morphisms
  `KacMoody.divPowIn` and `KacMoody.divPowOut`, homogeneous of opposite degrees, compose to
  the two idempotents, so that the images of the two are isomorphic up to a grading shift;
* `KacMoody.classOfIdem_divPowIdem`, `KacMoody.classOfShiftedIdem_divPowIdem`: hence the two
  images have the same class, without the grading and, with grading shifts that differ by the
  sum of the `d_i a (a - 1)` over the letters `(ε, i, a)`, with it.

The products over the letters are handled once for all families of diagrams on blocks
(`KacMoody.seqOf`, `KacMoody.IsBlockFamily`). On a block of downward strands the identities
come from the relations of the nilHecke ring read from the other end of the strands
(`KLRAlgebra.IsNilHecke.flip`), on the 1-morphism `F_i ^ m`, and are carried to a block
standing between two words by whiskering (`KacMoody.IsBlockFamily.toEnd_eq_of_toEnd_Fb_eq`).
-/

namespace KacMoody

open CategoryTheory Bicategory PresentedBicategory KLRAlgebra

universe u v w w'

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

section SeqOf

/-- The product of the diagrams `blk` of the letters of a signed sequence with divided powers
`w` standing after the word `u`, each on its own block of parallel strands. -/
def seqOf (blk : X → ℤˣ → I → ℕ → List (Letter I) → List (Letter I) →
    PreCell k (Letter I) (Gen I X Ex)) (lam : X) :
    List (ℤˣ × I × ℕ) → List (Letter I) → PreCell k (Letter I) (Gen I X Ex)
  | [], _ => 1
  | s :: w, u => blk lam s.1 s.2.1 s.2.2 u (plainWord w) *
      seqOf blk lam w (u ++ List.replicate s.2.2 (s.1, s.2.1))

variable (k α) in
/-- The diagram of the idempotent of Khovanov and Lauda is the product of its blocks. -/
theorem seqIdem_eq_seqOf (lam : X) (w : List (ℤˣ × I × ℕ)) (u : List (Letter I)) :
    (seqIdem k α lam w u : PreCell k (Letter I) (Gen I X Ex)) = seqOf (blockIdem k α) lam w u := by
  induction w generalizing u with
  | nil => rfl
  | cons s w ih => rw [seqIdem, seqOf, ih]

variable (k α) in
/-- The diagram of the idempotent of a product of divided powers is the product of its
blocks. -/
theorem divPowSeq_eq_seqOf (lam : X) (w : List (ℤˣ × I × ℕ)) (u : List (Letter I)) :
    (divPowSeq k α lam w u : PreCell k (Letter I) (Gen I X Ex)) =
      seqOf (divPowBlock k α) lam w u := by
  induction w generalizing u with
  | nil => rfl
  | cons s w ih => rw [divPowSeq, seqOf, ih]

variable (α regEx domEx codEx) in
/-- A family of diagrams on the blocks of parallel strands of one colour: each is a span of
diagrams from the word of its block to itself, and whiskering writes the words next to it. -/
structure IsBlockFamily (blk : X → ℤˣ → I → ℕ → List (Letter I) → List (Letter I) →
    PreCell k (Letter I) (Gen I X Ex)) : Prop where
  /-- The diagram of a block is a span of diagrams from the word of the block to itself. -/
  mem_cells : ∀ (lam : X) (ε : ℤˣ) (i : I) (m : ℕ) (u v : List (Letter I)),
    blk lam ε i m u v ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
      (u ++ List.replicate m (ε, i) ++ v) (u ++ List.replicate m (ε, i) ++ v)
  /-- Whiskering the diagram of a block writes the words next to it. -/
  whisk_eq : ∀ {lam mu : X} (ε : ℤˣ) (i : I) (m : ℕ) (u' v' u v : List (Letter I)),
    wordAct (act α) v' lam = mu →
      whisk k u' v' (blk mu ε i m u v) = blk lam ε i m (u' ++ u) (v ++ v')

variable {A B : X → ℤˣ → I → ℕ → List (Letter I) → List (Letter I) →
  PreCell k (Letter I) (Gen I X Ex)}

/-- The blocks of the idempotent of Khovanov and Lauda form a family of diagrams on blocks. -/
theorem isBlockFamily_blockIdem : IsBlockFamily α regEx domEx codEx (blockIdem k α) where
  mem_cells lam ε i m u v := blockIdem_mem_cells lam ε i m u v
  whisk_eq ε i m u' v' u v hv := whisk_blockIdem ε i m u' v' u v hv

/-- The products of the diagrams of two families, block by block, form a family. -/
theorem IsBlockFamily.mul (hA : IsBlockFamily α regEx domEx codEx A)
    (hB : IsBlockFamily α regEx domEx codEx B) :
    IsBlockFamily α regEx domEx codEx fun lam ε i m u v => A lam ε i m u v * B lam ε i m u v where
  mem_cells lam ε i m u v := mul_mem_cells (hA.mem_cells lam ε i m u v) (hB.mem_cells lam ε i m u v)
  whisk_eq ε i m u' v' u v hv := by
    rw [map_mul, hA.whisk_eq ε i m u' v' u v hv, hB.whisk_eq ε i m u' v' u v hv]

/-- The diagram of a block is a span of diagrams from the word of `f` to itself. -/
theorem IsBlockFamily.mem_of_eq (hA : IsBlockFamily α regEx domEx codEx A)
    {a b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}
    (f : a ⟶ b) (ε : ℤˣ) (i : I) (m : ℕ) (u v : List (Letter I))
    (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) :
    A a.as ε i m u v ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
  rw [hf]
  exact hA.mem_cells _ _ _ _ _ _

/-- The product of the diagrams of the blocks of a signed sequence with divided powers is a
span of diagrams from its plain signed sequence to itself. -/
theorem IsBlockFamily.seqOf_mem_cells (hA : IsBlockFamily α regEx domEx codEx A) (lam : X)
    (w : List (ℤˣ × I × ℕ)) (u : List (Letter I)) :
    seqOf A lam w u ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
      (u ++ plainWord w) (u ++ plainWord w) := by
  induction w generalizing u with
  | nil => exact one_mem_cells _ _
  | cons s w ih =>
    have h2 : plainWord (s :: w) = List.replicate s.2.2 (s.1, s.2.1) ++ plainWord w := by
      simp [plainWord]
    rw [h2, ← List.append_assoc]
    exact mul_mem_cells (hA.mem_cells lam s.1 s.2.1 s.2.2 u (plainWord w))
      (ih (u ++ List.replicate s.2.2 (s.1, s.2.1)))

/-- Writing a word before the product of the diagrams of the blocks of a signed sequence. -/
theorem IsBlockFamily.whisk_seqOf (hA : IsBlockFamily α regEx domEx codEx A) (lam : X)
    (w : List (ℤˣ × I × ℕ)) (u' u : List (Letter I)) :
    whisk k u' [] (seqOf A lam w u) = seqOf A lam w (u' ++ u) := by
  induction w generalizing u with
  | nil => simp [seqOf]
  | cons s w ih =>
    rw [seqOf, seqOf, map_mul, ih, hA.whisk_eq (lam := lam) (mu := lam) s.1 s.2.1 s.2.2 u' [] u _
      rfl, List.append_nil, List.append_assoc]

section ToEnd

variable {a b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}

/-- The 2-endomorphisms given by the products of the diagrams of two families of blocks
multiply block by block. -/
theorem IsBlockFamily.toEnd_seqOf_mul (hA : IsBlockFamily α regEx domEx codEx A)
    (hB : IsBlockFamily α regEx domEx codEx B) (f : a ⟶ b) (w : List (ℤˣ × I × ℕ)) :
    ∀ u : List (Letter I), f.1 = u ++ plainWord w →
      toEnd f (seqOf A a.as w u) * toEnd f (seqOf B a.as w u) =
        toEnd f (seqOf (fun lam ε i m u v => B lam ε i m u v * A lam ε i m u v) a.as w u) := by
  induction w with
  | nil =>
    intro u _
    rw [seqOf, seqOf, seqOf, toEnd_one, one_mul]
  | cons s w ih =>
    intro u hf
    have hpw : plainWord (s :: w) = List.replicate s.2.2 (s.1, s.2.1) ++ plainWord w := by
      simp [plainWord]
    have hf1 : f.1 = u ++ List.replicate s.2.2 (s.1, s.2.1) ++ plainWord w := by
      rw [hf, hpw, List.append_assoc]
    have hAs := hA.mem_of_eq f s.1 s.2.1 s.2.2 u (plainWord w) hf1
    have hBs := hB.mem_of_eq f s.1 s.2.1 s.2.2 u (plainWord w) hf1
    have hSA : seqOf A a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1)) ∈
        cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
      rw [hf1]; exact hA.seqOf_mem_cells _ _ _
    have hSB : seqOf B a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1)) ∈
        cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
      rw [hf1]; exact hB.seqOf_mem_cells _ _ _
    have hSBA : seqOf (fun lam ε i m u v => B lam ε i m u v * A lam ε i m u v) a.as w
        (u ++ List.replicate s.2.2 (s.1, s.2.1)) ∈
        cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
      rw [hf1]; exact (hB.mul hA).seqOf_mem_cells _ _ _
    have e2 := ih (u ++ List.replicate s.2.2 (s.1, s.2.1)) hf1
    have hc : toEnd f (A a.as s.1 s.2.1 s.2.2 u (plainWord w)) *
        toEnd f (seqOf B a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1))) =
        toEnd f (seqOf B a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1))) *
          toEnd f (A a.as s.1 s.2.1 s.2.2 u (plainWord w)) := by
      refine toEnd_comm hAs hSB ?_
      have hS0 : seqOf B a.as w [] ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx)
          (Gen.cod codEx) a.as (plainWord w) (plainWord w) := by
        simpa using hB.seqOf_mem_cells a.as w []
      have hB0 : A (wordAct (act α) (plainWord w) a.as) s.1 s.2.1 s.2.2 [] [] ∈
          cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx)
            (wordAct (act α) (plainWord w) a.as) (List.replicate s.2.2 (s.1, s.2.1))
            (List.replicate s.2.2 (s.1, s.2.1)) := by
        simpa using hA.mem_cells (wordAct (act α) (plainWord w) a.as) s.1 s.2.1 s.2.2 [] []
      have h0 := comm_mem_ideal (R := R) hS0 hB0
      have h1 := whisk_mem_ideal (a := a.as) u [] h0
      rw [map_sub, map_mul, map_mul, whisk_whisk, whisk_whisk] at h1
      simp only [List.append_nil] at h1
      rw [hA.whisk_eq s.1 s.2.1 s.2.2 u (plainWord w) [] [] rfl, hB.whisk_seqOf] at h1
      simp only [List.append_nil] at h1
      rw [← List.append_assoc, ← hf1] at h1
      exact h1
    rw [seqOf, seqOf, seqOf, toEnd_mul f hAs hSA, toEnd_mul f hBs hSB,
      toEnd_mul f (mul_mem_cells hBs hAs) hSBA, toEnd_mul f hBs hAs, ← e2]
    calc toEnd f (seqOf A a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1))) *
          toEnd f (A a.as s.1 s.2.1 s.2.2 u (plainWord w)) *
          (toEnd f (seqOf B a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1))) *
            toEnd f (B a.as s.1 s.2.1 s.2.2 u (plainWord w)))
        = toEnd f (seqOf A a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1))) *
          (toEnd f (A a.as s.1 s.2.1 s.2.2 u (plainWord w)) *
            toEnd f (seqOf B a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1)))) *
            toEnd f (B a.as s.1 s.2.1 s.2.2 u (plainWord w)) := by
          simp only [mul_assoc]
      _ = _ := by rw [hc]; simp only [mul_assoc]

/-- Two families of blocks whose diagrams give the same 2-endomorphisms give the same
2-endomorphism on a signed sequence with divided powers. -/
theorem IsBlockFamily.toEnd_seqOf_congr (hA : IsBlockFamily α regEx domEx codEx A)
    (hB : IsBlockFamily α regEx domEx codEx B) (f : a ⟶ b)
    (hAB : ∀ (ε : ℤˣ) (i : I) (m : ℕ) (u v : List (Letter I)),
      f.1 = u ++ List.replicate m (ε, i) ++ v →
        toEnd f (A a.as ε i m u v) = toEnd f (B a.as ε i m u v))
    (w : List (ℤˣ × I × ℕ)) :
    ∀ u : List (Letter I), f.1 = u ++ plainWord w →
      toEnd f (seqOf A a.as w u) = toEnd f (seqOf B a.as w u) := by
  induction w with
  | nil =>
    intro u _
    rw [seqOf, seqOf]
  | cons s w ih =>
    intro u hf
    have hpw : plainWord (s :: w) = List.replicate s.2.2 (s.1, s.2.1) ++ plainWord w := by
      simp [plainWord]
    have hf1 : f.1 = u ++ List.replicate s.2.2 (s.1, s.2.1) ++ plainWord w := by
      rw [hf, hpw, List.append_assoc]
    have hSA : seqOf A a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1)) ∈
        cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
      rw [hf1]; exact hA.seqOf_mem_cells _ _ _
    have hSB : seqOf B a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1)) ∈
        cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
      rw [hf1]; exact hB.seqOf_mem_cells _ _ _
    rw [seqOf, seqOf, toEnd_mul f (hA.mem_of_eq f s.1 s.2.1 s.2.2 u (plainWord w) hf1) hSA,
      toEnd_mul f (hB.mem_of_eq f s.1 s.2.1 s.2.2 u (plainWord w) hf1) hSB,
      hAB s.1 s.2.1 s.2.2 u (plainWord w) hf1, ih _ hf1]

/-- Two families of blocks whose diagrams, standing alone, differ by relations give the same
2-endomorphisms on every block. -/
theorem IsBlockFamily.toEnd_eq_of_sub_mem_ideal (hA : IsBlockFamily α regEx domEx codEx A)
    (hB : IsBlockFamily α regEx domEx codEx B) {ε : ℤˣ} {i : I} {m : ℕ}
    (h0 : ∀ mu : X, A mu ε i m [] [] - B mu ε i m [] [] ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R mu
        (List.replicate m (ε, i)) (List.replicate m (ε, i)))
    (f : a ⟶ b) (u v : List (Letter I)) (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) :
    toEnd f (A a.as ε i m u v) = toEnd f (B a.as ε i m u v) := by
  have h1 := whisk_mem_ideal u v (h0 (wordAct (act α) v a.as))
  rw [map_sub, hA.whisk_eq ε i m u v [] [] rfl, hB.whisk_eq ε i m u v [] [] rfl, List.append_nil,
    List.nil_append, ← hf] at h1
  exact toEnd_eq_of_sub_mem f (hA.mem_of_eq f ε i m u v hf) h1

end ToEnd

omit [AddCommGroup X] in
/-- The product of the diagrams of the blocks of a signed sequence with divided powers is
homogeneous of the sum of the degrees of the blocks. -/
theorem seqOf_mem_homogeneousPart {gdeg : Gen I X Ex → ℤ} {d : ℤˣ → I → ℕ → ℤ}
    (hA : ∀ (lam : X) (ε : ℤˣ) (i : I) (m : ℕ) (u v : List (Letter I)),
      A lam ε i m u v ∈ PreCell.homogeneousPart k gdeg (d ε i m))
    (lam : X) (w : List (ℤˣ × I × ℕ)) (u : List (Letter I)) :
    seqOf A lam w u ∈
      PreCell.homogeneousPart k gdeg (w.map fun s => d s.1 s.2.1 s.2.2).sum := by
  induction w generalizing u with
  | nil => exact one_mem_homogeneousPart
  | cons s w ih =>
    rw [List.map_cons, List.sum_cons]
    exact mul_mem_homogeneousPart (hA lam s.1 s.2.1 s.2.2 u (plainWord w)) (ih _)

end SeqOf

section Blocks

/-- Whiskering the staircase of dots of a block of downward strands, read from the other end,
writes the words next to it. -/
theorem whisk_mateStairDots {lam mu : X} (i : I) (m : ℕ) (u' v' u v : List (Letter I))
    (hv : wordAct (act α) v' lam = mu) :
    whisk k u' v' (mateStairDots k α mu i m u v : PreCell k (Letter I) (Gen I X Ex)) =
      mateStairDots k α lam i m (u' ++ u) (v ++ v') := by
  unfold mateStairDots
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp, map_pow, whisk_strandDot_of_eq (-1) i u' v' _ _ hv, List.append_assoc]

/-- Whiskering the crossing of all the strands of a block of downward strands, read from the
other end, writes the words next to it. -/
theorem whisk_mateLongCross {lam mu : X} (i : I) (m : ℕ) (u' v' u v : List (Letter I))
    (hv : wordAct (act α) v' lam = mu) :
    whisk k u' v' (mateLongCross k α mu i m u v : PreCell k (Letter I) (Gen I X Ex)) =
      mateLongCross k α lam i m (u' ++ u) (v ++ v') := by
  unfold mateLongCross
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp]
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp, whisk_strandCross_of_eq (-1) i u' v' _ _ hv, List.append_assoc]

/-- Whiskering the diagram of the idempotent of a divided power on a block writes the words
next to it. -/
theorem whisk_divPowBlock {lam mu : X} (ε : ℤˣ) (i : I) (m : ℕ) (u' v' u v : List (Letter I))
    (hv : wordAct (act α) v' lam = mu) :
    whisk k u' v' (divPowBlock k α mu ε i m u v : PreCell k (Letter I) (Gen I X Ex)) =
      divPowBlock k α lam ε i m (u' ++ u) (v ++ v') := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · unfold divPowBlock
    rw [if_pos rfl, if_pos rfl, map_mul, whisk_stairDots 1 i m u' v' u v hv,
      whisk_longCross 1 i m u' v' u v hv]
  · unfold divPowBlock
    rw [if_neg (by decide), if_neg (by decide), map_mul, whisk_mateStairDots i m u' v' u v hv,
      whisk_mateLongCross i m u' v' u v hv]

/-- Writing a word before the diagram of the idempotent of a product of divided powers. -/
theorem whisk_divPowSeq (lam : X) (w : List (ℤˣ × I × ℕ)) (u' u : List (Letter I)) :
    whisk k u' [] (divPowSeq k α lam w u : PreCell k (Letter I) (Gen I X Ex)) =
      divPowSeq k α lam w (u' ++ u) := by
  induction w generalizing u with
  | nil => simp [divPowSeq]
  | cons s w ih =>
    rw [divPowSeq, divPowSeq, map_mul, ih,
      whisk_divPowBlock (lam := lam) (mu := lam) s.1 s.2.1 s.2.2 u' [] u _ rfl,
      List.append_nil, List.append_assoc]

/-- The blocks of the idempotent of a product of divided powers form a family of diagrams on
blocks. -/
theorem isBlockFamily_divPowBlock : IsBlockFamily α regEx domEx codEx (divPowBlock k α) where
  mem_cells lam ε i m u v := divPowBlock_mem_cells lam ε i m u v
  whisk_eq ε i m u' v' u v hv := whisk_divPowBlock ε i m u' v' u v hv

variable (k α) in
/-- The diagram on a block of `m` parallel strands that takes the image of the idempotent of
Khovanov and Lauda onto the image of the idempotent of the divided power: on upward strands
the crossing of all the strands, on downward strands the idempotent of Khovanov and Lauda
followed by the crossing of all the strands read from the other end. -/
def divPowInBlock (lam : X) (ε : ℤˣ) (i : I) (m : ℕ) (u v : List (Letter I)) :
    PreCell k (Letter I) (Gen I X Ex) :=
  if ε = 1 then longCross k α lam 1 i m u v
  else blockIdem k α lam (-1) i m u v * mateLongCross k α lam i m u v

variable (k α) in
/-- The diagram on a block of `m` parallel strands that takes the image of the idempotent of
the divided power onto the image of the idempotent of Khovanov and Lauda: on upward strands
the staircase of dots, on downward strands the staircase of dots read from the other end
followed by the idempotent of Khovanov and Lauda. -/
def divPowOutBlock (lam : X) (ε : ℤˣ) (i : I) (m : ℕ) (u v : List (Letter I)) :
    PreCell k (Letter I) (Gen I X Ex) :=
  if ε = 1 then stairDots k α lam 1 i m u v
  else mateStairDots k α lam i m u v * blockIdem k α lam (-1) i m u v

/-- The diagrams `divPowInBlock` form a family of diagrams on blocks. -/
theorem isBlockFamily_divPowInBlock :
    IsBlockFamily α regEx domEx codEx (divPowInBlock k α) where
  mem_cells lam ε i m u v := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [divPowInBlock, if_pos rfl]
      exact longCross_mem_cells lam 1 i m u v
    · rw [divPowInBlock, if_neg (by decide)]
      exact mul_mem_cells (blockIdem_mem_cells lam (-1) i m u v)
        (mateLongCross_mem_cells lam i m u v)
  whisk_eq ε i m u' v' u v hv := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · unfold divPowInBlock
      rw [if_pos rfl, if_pos rfl, whisk_longCross 1 i m u' v' u v hv]
    · unfold divPowInBlock
      rw [if_neg (by decide), if_neg (by decide), map_mul,
        whisk_blockIdem (-1) i m u' v' u v hv, whisk_mateLongCross i m u' v' u v hv]

/-- The diagrams `divPowOutBlock` form a family of diagrams on blocks. -/
theorem isBlockFamily_divPowOutBlock :
    IsBlockFamily α regEx domEx codEx (divPowOutBlock k α) where
  mem_cells lam ε i m u v := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [divPowOutBlock, if_pos rfl]
      exact stairDots_mem_cells lam 1 i m u v
    · rw [divPowOutBlock, if_neg (by decide)]
      exact mul_mem_cells (mateStairDots_mem_cells lam i m u v)
        (blockIdem_mem_cells lam (-1) i m u v)
  whisk_eq ε i m u' v' u v hv := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · unfold divPowOutBlock
      rw [if_pos rfl, if_pos rfl, whisk_stairDots 1 i m u' v' u v hv]
    · unfold divPowOutBlock
      rw [if_neg (by decide), if_neg (by decide), map_mul,
        whisk_mateStairDots i m u' v' u v hv, whisk_blockIdem (-1) i m u' v' u v hv]

section BlockEnd

variable {a b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}
  (f : a ⟶ b) (i : I) (u v : List (Letter I)) (m : ℕ)

/-- The staircase of dots of a block of downward strands, read from the other end, as a
product of the dots of its strands. -/
theorem toEnd_mateStairDots (hf : f.1 = u ++ List.replicate m (-1, i) ++ v) :
    toEnd f (mateStairDots k α a.as i m u v) =
      nilStair (fun r => blockDot f (-1) i u v m (m - 1 - r)) m := by
  have hX : ∀ r r', r < m → r' < m →
      blockDot f (-1) i u v m (m - 1 - r) * blockDot f (-1) i u v m (m - 1 - r') =
        blockDot f (-1) i u v m (m - 1 - r') * blockDot f (-1) i u v m (m - 1 - r) := by
    intro r r' hr hr'
    rcases lt_trichotomy (m - 1 - r) (m - 1 - r') with h | h | h
    · exact blockDot_comm_of_lt f (-1) i u v m hf h (by omega)
    · rw [h]
    · exact (blockDot_comm_of_lt f (-1) i u v m hf h (by omega)).symm
  have hmem : ∀ r, r < m → strandDot k α a.as (-1) i (u ++ List.replicate (m - 1 - r) (-1, i))
      (List.replicate r (-1, i) ++ v) ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
    intro r hr
    have h2 := strandDot_mem_of_eq f (-1) i u v m hf (r := m - 1 - r) (by omega)
    rwa [show m - 1 - (m - 1 - r) = r by omega] at h2
  rw [nilStair_eq_prod _ m hX m le_rfl, mateStairDots, toEnd_list_prod]
  · rw [List.map_map]
    have h1 : (List.range m).map (toEnd f ∘ fun r =>
        strandDot k α a.as (-1) i (u ++ List.replicate (m - 1 - r) (-1, i))
          (List.replicate r (-1, i) ++ v) ^ (m - 1 - r)) =
        (List.range m).map fun r => blockDot f (-1) i u v m (m - 1 - r) ^ (m - 1 - r) := by
      refine List.map_congr_left fun r hr => ?_
      have hr' := List.mem_range.1 hr
      show toEnd f (_ ^ _) = _
      rw [toEnd_pow f (hmem r hr')]
      unfold blockDot
      rw [show m - 1 - (m - 1 - r) = r by omega]
    rw [h1]
    refine prod_reverse_of_commute _ fun x hx y hy => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hy
    exact ((show Commute _ _ from hX r r' (List.mem_range.1 hr) (List.mem_range.1 hr')).pow_left
      _).pow_right _
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact pow_mem_cells (hmem r (List.mem_range.1 hr)) _

/-- The crossing of all the strands of a block of downward strands, read from the other end,
as the product of the crossings of neighbouring strands. -/
theorem toEnd_mateLongCross (hf : f.1 = u ++ List.replicate m (-1, i) ++ v) :
    toEnd f (mateLongCross k α a.as i m u v) =
      nilLong (fun r => blockCross f (-1) i u v m (m - 2 - r)) m := by
  have hmem : ∀ r, r + 1 < m →
      strandCross k α a.as (-1) i (u ++ List.replicate (m - 2 - r) (-1, i))
        (List.replicate r (-1, i) ++ v) ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
    intro r hr
    have h2 := strandCross_mem_of_eq f (-1) i u v m hf (r := m - 2 - r) (by omega)
    rwa [show m - 2 - (m - 2 - r) = r by omega] at h2
  have hin : ∀ j, j < m → toEnd f (((List.range j).map fun r =>
      strandCross k α a.as (-1) i (u ++ List.replicate (m - 2 - r) (-1, i))
        (List.replicate r (-1, i) ++ v)).prod) =
      nilCyc (fun r => blockCross f (-1) i u v m (m - 2 - r)) j := by
    intro j hj
    rw [nilCyc_eq_reverse_prod, toEnd_list_prod, List.map_map]
    · congr 2
      refine List.map_congr_left fun r hr => ?_
      have hr' := List.mem_range.1 hr
      show toEnd f _ = blockCross f (-1) i u v m (m - 2 - r)
      unfold blockCross
      rw [show m - 2 - (m - 2 - r) = r by omega]
    · intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      exact hmem r (by have := List.mem_range.1 hr; omega)
  rw [nilLong_eq_prod, mateLongCross, toEnd_list_prod]
  · rw [List.map_map, List.map_reverse, List.reverse_reverse]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    exact hin j (List.mem_range.1 hj)
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    refine list_prod_mem_cells _ fun y hy => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
    exact hmem r (by
      have := List.mem_range.1 hr
      have := List.mem_range.1 (List.mem_reverse.1 hj)
      omega)

end BlockEnd

end Blocks

section GradedSplit

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- In a graded bicategory, if idempotents of degree zero `e` of `f` and `e'` of `g` factor as
`e = η ≫ θ` and `e' = θ ≫ η`, with `η` of degree `t - t'` and `θ` of degree `t' - t`, then the
image of `e` shifted by `t` and the image of `e'` shifted by `t'` have the same class. -/
theorem classOfShiftedIdem_eq_of_comp_eq {a b : B} {f g : a ⟶ b} (t t' : ℤ) {e : f ⟶ f}
    {e' : g ⟶ g} (he : e ≫ e = e) (hdeg : e ∈ Grading.deg f f 0) (he' : e' ≫ e' = e')
    (hdeg' : e' ∈ Grading.deg g g 0) (η : f ⟶ g) (θ : g ⟶ f)
    (hη : η ∈ Grading.deg f g (t - t')) (hθ : θ ∈ Grading.deg g f (t' - t)) (h₁ : η ≫ θ = e)
    (h₂ : θ ≫ η = e') :
    SplitGrothendieck.classOfShiftedIdem f t e he hdeg =
      SplitGrothendieck.classOfShiftedIdem g t' e' he' hdeg' :=
  SplitGrothendieck.classOfIdem_eq_of_factor (B := Shifted B) (a := Shifted.mk a)
    (b := Shifted.mk b)
    (f := (Shifted.Hom.mk f t : Shifted.Hom (Shifted.mk a) (Shifted.mk b)))
    (g := (Shifted.Hom.mk g t' : Shifted.Hom (Shifted.mk a) (Shifted.mk b)))
    (Subtype.ext he) (Subtype.ext he') ⟨η, hη⟩ ⟨θ, hθ⟩ (Subtype.ext h₁) (Subtype.ext h₂)

end GradedSplit

section Mates

variable {a b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}

/-- Two spans of diagrams that give the same 2-endomorphism differ by a relation. -/
theorem sub_mem_ideal_of_toEnd_eq (f : a ⟶ b) {m n : PreCell k (Letter I) (Gen I X Ex)}
    (hm : m ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1)
    (hn : n ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1)
    (h : toEnd f m = toEnd f n) :
    m - n ∈ ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a.as f.1 f.1 := by
  rw [toEnd_of_mem f hm, toEnd_of_mem f hn] at h
  exact cell_eq_cell_iff.1 h

variable {A B : X → ℤˣ → I → ℕ → List (Letter I) → List (Letter I) →
  PreCell k (Letter I) (Gen I X Ex)}

/-- Two families of blocks whose diagrams give the same 2-endomorphisms of the 1-morphisms
`F_i ^ m` give the same 2-endomorphisms on every block of downward strands. -/
theorem IsBlockFamily.toEnd_eq_of_toEnd_Fb_eq (hA : IsBlockFamily α regEx domEx codEx A)
    (hB : IsBlockFamily α regEx domEx codEx B) {i : I} {m : ℕ}
    (h : ∀ lam : X, toEnd (Fb α regEx domEx codEx R i lam m) (A (wtUp α i lam m) (-1) i m [] []) =
      toEnd (Fb α regEx domEx codEx R i lam m) (B (wtUp α i lam m) (-1) i m [] []))
    (f : a ⟶ b) (u v : List (Letter I)) (hf : f.1 = u ++ List.replicate m (-1, i) ++ v) :
    toEnd f (A a.as (-1) i m u v) = toEnd f (B a.as (-1) i m u v) := by
  refine hA.toEnd_eq_of_sub_mem_ideal hB (fun mu => ?_) f u v hf
  obtain ⟨lam, rfl⟩ : ∃ lam, wtUp α i lam m = mu := ⟨mu - m • α i, by rw [wtUp_eq]; abel⟩
  have h1 := sub_mem_ideal_of_toEnd_eq (Fb α regEx domEx codEx R i lam m)
    (hA.mem_of_eq (Fb α regEx domEx codEx R i lam m) (-1) i m [] [] (Fb_val' ..))
    (hB.mem_of_eq (Fb α regEx domEx codEx R i lam m) (-1) i m [] [] (Fb_val' ..)) (h lam)
  rwa [Fb_val] at h1

/-- The idempotent of the block `F_s ^ n` of downward strands is the staircase of dots times
the crossing of all the strands, for the dots and the opposites of the crossings of the
block. -/
theorem toEnd_Fb_blockIdem (s : I) (lam : X) (n : ℕ) :
    toEnd (Fb α regEx domEx codEx R s lam n) (blockIdem k α (wtUp α s lam n) (-1) s n [] []) =
      nilStair (blockDot (Fb α regEx domEx codEx R s lam n) (-1) s [] [] n) n *
        nilLong (fun r => -blockCross (Fb α regEx domEx codEx R s lam n) (-1) s [] [] n r) n := by
  rw [toEnd_blockIdem _ (-1) s [] [] n (Fb_val' ..), if_neg (by decide), neg_one_pow_smul,
    nilLong_neg, ← mul_assoc, ← mul_assoc,
    ((Commute.neg_one_left (nilStair _ n)).pow_left _).eq]

variable (Q : I → I → MvPolynomial (Fin 2) k)
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)

include hR

/-- On `F_i ^ m`, the idempotent of Khovanov and Lauda absorbs, on its right, the staircase of
dots followed by the crossing of all the strands, both read from the other end. -/
theorem toEnd_Fb_blockIdem_mul_mateStair_mul_mateLong (i : I) (lam : X) (m : ℕ)
    (hQ0 : Q i i = 0) :
    toEnd (Fb α regEx domEx codEx R i lam m) (blockIdem k α (wtUp α i lam m) (-1) i m [] []) *
        (toEnd (Fb α regEx domEx codEx R i lam m) (mateStairDots k α (wtUp α i lam m) i m [] []) *
          toEnd (Fb α regEx domEx codEx R i lam m)
            (mateLongCross k α (wtUp α i lam m) i m [] [])) =
      toEnd (Fb α regEx domEx codEx R i lam m) (blockIdem k α (wtUp α i lam m) (-1) i m [] []) := by
  have hN := isNilHecke_Fb (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR i lam m hQ0
  have h := hN.stair_mul_long_mul_flip
  simp only [neg_neg] at h
  rw [toEnd_Fb_blockIdem, toEnd_mateStairDots _ i [] [] m (Fb_val' ..),
    toEnd_mateLongCross _ i [] [] m (Fb_val' ..)]
  exact h

/-- On `F_i ^ m`, the staircase of dots followed by the crossing of all the strands, both read
from the other end, absorb the idempotent of Khovanov and Lauda on their right. -/
theorem toEnd_Fb_mateStair_mul_mateLong_mul_blockIdem (i : I) (lam : X) (m : ℕ)
    (hQ0 : Q i i = 0) :
    toEnd (Fb α regEx domEx codEx R i lam m) (mateStairDots k α (wtUp α i lam m) i m [] []) *
          toEnd (Fb α regEx domEx codEx R i lam m)
            (mateLongCross k α (wtUp α i lam m) i m [] []) *
        toEnd (Fb α regEx domEx codEx R i lam m) (blockIdem k α (wtUp α i lam m) (-1) i m [] []) =
      toEnd (Fb α regEx domEx codEx R i lam m) (mateStairDots k α (wtUp α i lam m) i m [] []) *
        toEnd (Fb α regEx domEx codEx R i lam m)
          (mateLongCross k α (wtUp α i lam m) i m [] []) := by
  have hN := isNilHecke_Fb (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR i lam m hQ0
  have h := hN.flip_mul_stair_mul_long
  simp only [neg_neg] at h
  rw [toEnd_Fb_blockIdem, toEnd_mateStairDots _ i [] [] m (Fb_val' ..),
    toEnd_mateLongCross _ i [] [] m (Fb_val' ..)]
  exact h

/-- On `F_i ^ m`, the crossing of all the strands, the staircase of dots and the crossing
again, all read from the other end, compose to the crossing. -/
theorem toEnd_Fb_mateLong_mul_mateStair_mul_mateLong (i : I) (lam : X) (m : ℕ)
    (hQ0 : Q i i = 0) :
    toEnd (Fb α regEx domEx codEx R i lam m) (mateLongCross k α (wtUp α i lam m) i m [] []) *
          toEnd (Fb α regEx domEx codEx R i lam m)
            (mateStairDots k α (wtUp α i lam m) i m [] []) *
        toEnd (Fb α regEx domEx codEx R i lam m) (mateLongCross k α (wtUp α i lam m) i m [] []) =
      toEnd (Fb α regEx domEx codEx R i lam m) (mateLongCross k α (wtUp α i lam m) i m [] []) := by
  have hN := isNilHecke_Fb (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR i lam m hQ0
  have hF : IsNilHecke
      (fun r => blockDot (Fb α regEx domEx codEx R i lam m) (-1) i [] [] m (m - 1 - r))
      (fun r => blockCross (Fb α regEx domEx codEx R i lam m) (-1) i [] [] m (m - 2 - r)) m :=
    isNilHecke_congr hN.flip (fun _ _ => rfl) fun _ _ => neg_neg _
  rw [toEnd_mateStairDots _ i [] [] m (Fb_val' ..), toEnd_mateLongCross _ i [] [] m (Fb_val' ..)]
  exact hF.mul_nilStair_mul_nilLong le_rfl _ fun a ha => hF.nilLong_mul_cross ha le_rfl

/-- The idempotent of the divided power on the block `F_i ^ m` of downward strands is the mate,
under the duality between `E_i ^ m` and `F_i ^ m`, of the idempotent of Khovanov and Lauda on
the block `E_i ^ m` of upward strands, the crossing of all the strands followed by the
staircase of dots. -/
theorem conjugateEquiv_toEnd_blockIdem (i : I) (lam : X) (m : ℕ) (hQ0 : Q i i = 0) :
    conjugateEquiv (adjB Q hR i lam m) (adjB Q hR i lam m)
        (toEnd (Eb α regEx domEx codEx R i lam m) (blockIdem k α lam 1 i m [] [])) =
      toEnd (Fb α regEx domEx codEx R i lam m)
        (divPowBlock k α (wtUp α i lam m) (-1) i m [] []) := by
  have hN := isNilHecke_blockUp (Eb α regEx domEx codEx R i lam m) i [] [] m Q hR hQ0
    (Eb_val' ..)
  have hS : mateStairDots k α (wtUp α i lam m) i m [] [] ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) (wtUp α i lam m)
        (Fb α regEx domEx codEx R i lam m).1 (Fb α regEx domEx codEx R i lam m).1 := by
    rw [Fb_val']
    exact mateStairDots_mem_cells _ _ _ _ _
  have hL : mateLongCross k α (wtUp α i lam m) i m [] [] ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) (wtUp α i lam m)
        (Fb α regEx domEx codEx R i lam m).1 (Fb α regEx domEx codEx R i lam m).1 := by
    rw [Fb_val']
    exact mateLongCross_mem_cells _ _ _ _ _
  let M : End (Eb α regEx domEx codEx R i lam m) → End (Fb α regEx domEx codEx R i lam m) :=
    fun x => conjugateEquiv (adjB Q hR i lam m) (adjB Q hR i lam m) x
  have hM : ∀ x y, M (x * y) = M y * M x := fun x y =>
    (Bicategory.conjugateEquiv_comp (adjB Q hR i lam m) (adjB Q hR i lam m)
      (adjB Q hR i lam m) x y).symm
  have hM1 : M 1 = 1 := Bicategory.conjugateEquiv_id _
  have e1 : toEnd (Eb α regEx domEx codEx R i lam m) (blockIdem k α lam 1 i m [] []) =
      nilStair (blockDot (Eb α regEx domEx codEx R i lam m) 1 i [] [] m) m *
        nilLong (blockCross (Eb α regEx domEx codEx R i lam m) 1 i [] [] m) m := by
    have := toEnd_blockIdem (Eb α regEx domEx codEx R i lam m) 1 i [] [] m (Eb_val' ..)
    rw [if_pos rfl, one_smul] at this
    exact this
  have e2 : toEnd (Fb α regEx domEx codEx R i lam m)
        (divPowBlock k α (wtUp α i lam m) (-1) i m [] []) =
      nilLong (fun r =>
          blockCross (Fb α regEx domEx codEx R i lam m) (-1) i [] [] m (m - 2 - r)) m *
        nilStair (fun r =>
          blockDot (Fb α regEx domEx codEx R i lam m) (-1) i [] [] m (m - 1 - r)) m := by
    rw [divPowBlock, if_neg (by decide),
      toEnd_mul (Fb α regEx domEx codEx R i lam m) hS hL,
      toEnd_mateStairDots (Fb α regEx domEx codEx R i lam m) i [] [] m (Fb_val' ..),
      toEnd_mateLongCross (Fb α regEx domEx codEx R i lam m) i [] [] m (Fb_val' ..)]
  rw [e1, e2]
  refine (hM _ _).trans ?_
  have h1 :
      nilLong (fun a => M (blockCross (Eb α regEx domEx codEx R i lam m) 1 i [] [] m a)) m =
        nilLong (fun r => (blockCross (Fb α regEx domEx codEx R i lam m) (-1) i [] [] m
          (m - 2 - r) : End (Fb α regEx domEx codEx R i lam m))) m :=
    nilLong_congr fun a ha => conjugateEquiv_blockCross Q hR i lam m a ha
  have h2 :
      nilStair (fun a => M (blockDot (Eb α regEx domEx codEx R i lam m) 1 i [] [] m a)) m =
        nilStair (fun r => (blockDot (Fb α regEx domEx codEx R i lam m) (-1) i [] [] m
          (m - 1 - r) : End (Fb α regEx domEx codEx R i lam m))) m :=
    nilStair_congr fun a ha => conjugateEquiv_blockDot Q hR i lam m a (by omega)
  rw [map_nilStair_of_antiHom M hM hM1 hN.dot_comm, hN.map_nilLong_of_antiHom M hM hM1, h1, h2]

omit hR in
/-- The 1-morphism `F_i ^ m` built one letter at a time is the 1-morphism of the letter
`(-, i, m)`. -/
theorem Fb_eq_divHom (i : I) (lam : X) (m : ℕ)
    (hw : wtUp α i lam m + QuantumGroup.Udot.wtDiv α [(-1, i, m)] = lam) :
    Fb α regEx domEx codEx R i lam m = divHom [(-1, i, m)] (wtUp α i lam m) lam hw :=
  Subtype.ext (by rw [Fb_val]; simp [divHom, plainWord])

/-- For the letter `(-, i, m)`, the 2-endomorphism of Rouquier's divided power is the mate,
under the duality between `E_i ^ m` and `F_i ^ m`, of the crossing of all the strands of
`E_i ^ m` followed by the staircase of dots. -/
theorem conjugateEquiv_toEnd_longCross_mul_stairDots (i : I) (lam : X) (m : ℕ) (hQ0 : Q i i = 0)
    (hw : wtUp α i lam m + QuantumGroup.Udot.wtDiv α [(-1, i, m)] = lam) :
    conjugateEquiv (adjB Q hR i lam m) (adjB Q hR i lam m)
        (toEnd (Eb α regEx domEx codEx R i lam m)
          (longCross k α lam 1 i m [] [] * stairDots k α lam 1 i m [] [])) =
      eqToHom (Fb_eq_divHom i lam m hw) ≫ divPowIdem [(-1, i, m)] (wtUp α i lam m) lam hw ≫
        eqToHom (Fb_eq_divHom i lam m hw).symm := by
  have hb : longCross k α lam 1 i m [] [] * stairDots k α lam 1 i m [] [] =
      blockIdem (Ex := Ex) k α lam 1 i m [] [] := by
    rw [blockIdem, if_pos rfl, one_smul]
  have hd : divPowBlock (Ex := Ex) k α (wtUp α i lam m) (-1) i m [] [] =
      divPowSeq k α (wtUp α i lam m) [(-1, i, m)] [] := by
    simp [divPowSeq, plainWord]
  have key : ∀ {f g : (PresentedBicategory.mk (wtUp α i lam m) : PresentedBicategory k (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk lam}
      (e : f = g) (x : PreCell k (Letter I) (Gen I X Ex)),
      toEnd f x = eqToHom e ≫ toEnd g x ≫ eqToHom e.symm := by
    intro f g e x
    subst e
    simp
  rw [hb, conjugateEquiv_toEnd_blockIdem Q hR i lam m hQ0, hd, key (Fb_eq_divHom i lam m hw)]
  congr 2
  exact toEnd_of_mem _ _

end Mates

section BlockIdentities

variable (Q : I → I → MvPolynomial (Fin 2) k)
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (hQ0 : ∀ i, Q i i = 0)
  {a b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}
  (f : a ⟶ b) (ε : ℤˣ) (i : I) (u v : List (Letter I)) (m : ℕ)

/-- The three diagrams of a block of downward strands are spans of diagrams from the word of
`F_i ^ m` to itself. -/
theorem mem_cells_Fb (lam : X) :
    (blockIdem k α (wtUp α i lam m) (-1) i m [] [] ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) (wtUp α i lam m)
        (Fb α regEx domEx codEx R i lam m).1 (Fb α regEx domEx codEx R i lam m).1) ∧
    (mateStairDots k α (wtUp α i lam m) i m [] [] ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) (wtUp α i lam m)
        (Fb α regEx domEx codEx R i lam m).1 (Fb α regEx domEx codEx R i lam m).1) ∧
    (mateLongCross k α (wtUp α i lam m) i m [] [] ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) (wtUp α i lam m)
        (Fb α regEx domEx codEx R i lam m).1 (Fb α regEx domEx codEx R i lam m).1) := by
  rw [Fb_val']
  exact ⟨blockIdem_mem_cells _ _ _ _ _ _, mateStairDots_mem_cells _ _ _ _ _,
    mateLongCross_mem_cells _ _ _ _ _⟩

include hR hQ0

/-- The diagram of the idempotent of a divided power on a block gives an idempotent, in any
2-category whose relations contain the common ones. -/
theorem toEnd_divPowBlock_mul_self (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) :
    toEnd f (divPowBlock k α a.as ε i m u v) * toEnd f (divPowBlock k α a.as ε i m u v) =
      toEnd f (divPowBlock k α a.as ε i m u v) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have hS : stairDots k α a.as 1 i m u v ∈
        cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
      rw [hf]; exact stairDots_mem_cells _ _ _ _ _ _
    have hL : longCross k α a.as 1 i m u v ∈
        cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
      rw [hf]; exact longCross_mem_cells _ _ _ _ _ _
    have hN := isNilHecke_blockUp f i u v m Q hR (hQ0 i) hf
    rw [divPowBlock, if_pos rfl, toEnd_mul f hS hL, toEnd_stairDots f 1 i u v m hf,
      toEnd_longCross f 1 i u v m hf, ← mul_assoc,
      hN.mul_nilStair_mul_nilLong le_rfl _ fun a ha => hN.nilLong_mul_cross ha le_rfl]
  · have hD := isBlockFamily_divPowBlock (k := k) (α := α) (regEx := regEx) (domEx := domEx)
      (codEx := codEx)
    have hB := hD.mem_of_eq f (-1) i m u v hf
    have h : ∀ lam : X, toEnd (Fb α regEx domEx codEx R i lam m)
          (divPowBlock k α (wtUp α i lam m) (-1) i m [] [] *
            divPowBlock k α (wtUp α i lam m) (-1) i m [] []) =
        toEnd (Fb α regEx domEx codEx R i lam m)
          (divPowBlock k α (wtUp α i lam m) (-1) i m [] []) := by
      intro lam
      obtain ⟨-, hS, hL⟩ := mem_cells_Fb (k := k) (regEx := regEx) (domEx := domEx)
        (codEx := codEx) (R := R) i m lam
      rw [divPowBlock, if_neg (by decide),
        toEnd_mul (Fb α regEx domEx codEx R i lam m) (mul_mem_cells hS hL) (mul_mem_cells hS hL),
        toEnd_mul (Fb α regEx domEx codEx R i lam m) hS hL, ← mul_assoc,
        toEnd_Fb_mateLong_mul_mateStair_mul_mateLong Q hR i lam m (hQ0 i)]
    rw [← toEnd_mul f hB hB]
    exact (hD.mul hD).toEnd_eq_of_toEnd_Fb_eq hD h f u v hf

/-- On a block, the diagram `divPowInBlock` followed by the diagram `divPowOutBlock` gives the
idempotent of Khovanov and Lauda. -/
theorem toEnd_divPowInBlock_mul_divPowOutBlock (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) :
    toEnd f (divPowInBlock k α a.as ε i m u v * divPowOutBlock k α a.as ε i m u v) =
      toEnd f (blockIdem k α a.as ε i m u v) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [divPowInBlock, divPowOutBlock, if_pos rfl, if_pos rfl, blockIdem, if_pos rfl, one_smul]
  · have hI := isBlockFamily_divPowInBlock (k := k) (α := α) (regEx := regEx) (domEx := domEx)
      (codEx := codEx)
    have hO := isBlockFamily_divPowOutBlock (k := k) (α := α) (regEx := regEx) (domEx := domEx)
      (codEx := codEx)
    have h : ∀ lam : X, toEnd (Fb α regEx domEx codEx R i lam m)
          (divPowInBlock k α (wtUp α i lam m) (-1) i m [] [] *
            divPowOutBlock k α (wtUp α i lam m) (-1) i m [] []) =
        toEnd (Fb α regEx domEx codEx R i lam m)
          (blockIdem k α (wtUp α i lam m) (-1) i m [] []) := by
      intro lam
      obtain ⟨hP, hS, hL⟩ := mem_cells_Fb (k := k) (regEx := regEx) (domEx := domEx)
        (codEx := codEx) (R := R) i m lam
      have hPP : toEnd (Fb α regEx domEx codEx R i lam m)
            (blockIdem k α (wtUp α i lam m) (-1) i m [] []) *
          toEnd (Fb α regEx domEx codEx R i lam m)
            (blockIdem k α (wtUp α i lam m) (-1) i m [] []) =
          toEnd (Fb α regEx domEx codEx R i lam m)
            (blockIdem k α (wtUp α i lam m) (-1) i m [] []) := by
        rw [toEnd_Fb_blockIdem]
        exact (isNilHecke_Fb Q hR i lam m (hQ0 i)).stair_mul_long_mul_self le_rfl
      have h1 := toEnd_Fb_blockIdem_mul_mateStair_mul_mateLong (regEx := regEx) (domEx := domEx)
        (codEx := codEx) Q hR i lam m (hQ0 i)
      rw [divPowInBlock, divPowOutBlock, if_neg (by decide), if_neg (by decide),
        toEnd_mul (Fb α regEx domEx codEx R i lam m) (mul_mem_cells hP hL) (mul_mem_cells hS hP),
        toEnd_mul (Fb α regEx domEx codEx R i lam m) hP hL,
        toEnd_mul (Fb α regEx domEx codEx R i lam m) hS hP]
      generalize toEnd (Fb α regEx domEx codEx R i lam m)
        (blockIdem k α (wtUp α i lam m) (-1) i m [] []) = P at hPP h1 ⊢
      generalize toEnd (Fb α regEx domEx codEx R i lam m)
        (mateStairDots k α (wtUp α i lam m) i m [] []) = S at h1 ⊢
      generalize toEnd (Fb α regEx domEx codEx R i lam m)
        (mateLongCross k α (wtUp α i lam m) i m [] []) = L at h1 ⊢
      calc P * S * (L * P) = P * (S * L) * P := by simp only [mul_assoc]
        _ = P := by rw [h1, hPP]
    exact (hI.mul hO).toEnd_eq_of_toEnd_Fb_eq isBlockFamily_blockIdem h f u v hf

/-- On a block, the diagram `divPowOutBlock` followed by the diagram `divPowInBlock` gives the
idempotent of the divided power. -/
theorem toEnd_divPowOutBlock_mul_divPowInBlock (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) :
    toEnd f (divPowOutBlock k α a.as ε i m u v * divPowInBlock k α a.as ε i m u v) =
      toEnd f (divPowBlock k α a.as ε i m u v) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [divPowInBlock, divPowOutBlock, if_pos rfl, if_pos rfl, divPowBlock, if_pos rfl]
  · have hI := isBlockFamily_divPowInBlock (k := k) (α := α) (regEx := regEx) (domEx := domEx)
      (codEx := codEx)
    have hO := isBlockFamily_divPowOutBlock (k := k) (α := α) (regEx := regEx) (domEx := domEx)
      (codEx := codEx)
    have h : ∀ lam : X, toEnd (Fb α regEx domEx codEx R i lam m)
          (divPowOutBlock k α (wtUp α i lam m) (-1) i m [] [] *
            divPowInBlock k α (wtUp α i lam m) (-1) i m [] []) =
        toEnd (Fb α regEx domEx codEx R i lam m)
          (divPowBlock k α (wtUp α i lam m) (-1) i m [] []) := by
      intro lam
      obtain ⟨hP, hS, hL⟩ := mem_cells_Fb (k := k) (regEx := regEx) (domEx := domEx)
        (codEx := codEx) (R := R) i m lam
      have hPP : toEnd (Fb α regEx domEx codEx R i lam m)
            (blockIdem k α (wtUp α i lam m) (-1) i m [] []) *
          toEnd (Fb α regEx domEx codEx R i lam m)
            (blockIdem k α (wtUp α i lam m) (-1) i m [] []) =
          toEnd (Fb α regEx domEx codEx R i lam m)
            (blockIdem k α (wtUp α i lam m) (-1) i m [] []) := by
        rw [toEnd_Fb_blockIdem]
        exact (isNilHecke_Fb Q hR i lam m (hQ0 i)).stair_mul_long_mul_self le_rfl
      have h2 := toEnd_Fb_mateStair_mul_mateLong_mul_blockIdem (regEx := regEx) (domEx := domEx)
        (codEx := codEx) Q hR i lam m (hQ0 i)
      have h3 := toEnd_Fb_mateLong_mul_mateStair_mul_mateLong (regEx := regEx) (domEx := domEx)
        (codEx := codEx) Q hR i lam m (hQ0 i)
      rw [divPowInBlock, divPowOutBlock, divPowBlock, if_neg (by decide), if_neg (by decide),
        if_neg (by decide),
        toEnd_mul (Fb α regEx domEx codEx R i lam m) (mul_mem_cells hS hP) (mul_mem_cells hP hL),
        toEnd_mul (Fb α regEx domEx codEx R i lam m) hP hL,
        toEnd_mul (Fb α regEx domEx codEx R i lam m) hS hP,
        toEnd_mul (Fb α regEx domEx codEx R i lam m) hS hL]
      generalize toEnd (Fb α regEx domEx codEx R i lam m)
        (blockIdem k α (wtUp α i lam m) (-1) i m [] []) = P at hPP h2 h3 ⊢
      generalize toEnd (Fb α regEx domEx codEx R i lam m)
        (mateStairDots k α (wtUp α i lam m) i m [] []) = S at h2 h3 ⊢
      generalize toEnd (Fb α regEx domEx codEx R i lam m)
        (mateLongCross k α (wtUp α i lam m) i m [] []) = L at h2 h3 ⊢
      calc L * P * (P * S) = L * (P * P) * S := by simp only [mul_assoc]
        _ = L * S * L * P * S := by rw [hPP, h3]
        _ = L * (S * L * P) * S := by simp only [mul_assoc]
        _ = L * S * L * S := by rw [h2]; simp only [mul_assoc]
        _ = L * S := by rw [h3]
    exact (hO.mul hI).toEnd_eq_of_toEnd_Fb_eq isBlockFamily_divPowBlock h f u v hf

end BlockIdentities

section Degree

variable (C : QuantumGroup.CartanDatum I) {h : I → X →+ ℤ} (exDeg : Ex → ℤ)
  (hα : ∀ i j, h i (α j) = C.cartan i j)

include hα

/-- The staircase of dots on `m` downward strands of colour `i`, read from the other end, has
degree `m (m - 1) d_i`. -/
theorem mateStairDots_mem_homogeneousPart (lam : X) (i : I) (m : ℕ) (u v : List (Letter I)) :
    mateStairDots k α lam i m u v ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg)
      ((m.choose 2 : ℤ) * (2 * (C.d i : ℤ))) := by
  rw [← sum_range_stair]
  exact list_prod_mem_homogeneousPart _ _ _ fun r _ =>
    pow_mem_homogeneousPart (strandDot_mem_homogeneousPart C exDeg hα lam (-1) i _ _) _

/-- The crossing of all the strands of a block of `m` downward strands of colour `i`, read from
the other end, has degree `-m (m - 1) d_i`. -/
theorem mateLongCross_mem_homogeneousPart (lam : X) (i : I) (m : ℕ) (u v : List (Letter I)) :
    mateLongCross k α lam i m u v ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg)
      ((m.choose 2 : ℤ) * (-(2 * (C.d i : ℤ)))) := by
  rw [← sum_range_long]
  exact list_prod_mem_homogeneousPart _ _ _ fun j _ =>
    list_prod_mem_homogeneousPart _ _ _ fun r _ =>
      strandCross_mem_homogeneousPart C exDeg hα lam (-1) i _ _

/-- The diagram of the idempotent of a divided power on a block has degree zero. -/
theorem divPowBlock_mem_homogeneousPart (lam : X) (ε : ℤˣ) (i : I) (m : ℕ)
    (u v : List (Letter I)) :
    divPowBlock k α lam ε i m u v ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) 0 := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [divPowBlock, if_pos rfl]
    exact mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (stairDots_mem_homogeneousPart C exDeg hα lam 1 i m u v)
      (longCross_mem_homogeneousPart C exDeg hα lam 1 i m u v)) (by ring)
  · rw [divPowBlock, if_neg (by decide)]
    exact mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (mateStairDots_mem_homogeneousPart C exDeg hα lam i m u v)
      (mateLongCross_mem_homogeneousPart C exDeg hα lam i m u v)) (by ring)

/-- The diagram `divPowInBlock` on `m` strands of colour `i` has degree `-m (m - 1) d_i`. -/
theorem divPowInBlock_mem_homogeneousPart (lam : X) (ε : ℤˣ) (i : I) (m : ℕ)
    (u v : List (Letter I)) :
    divPowInBlock k α lam ε i m u v ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg)
      ((m.choose 2 : ℤ) * (-(2 * (C.d i : ℤ)))) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [divPowInBlock, if_pos rfl]
    exact longCross_mem_homogeneousPart C exDeg hα lam 1 i m u v
  · rw [divPowInBlock, if_neg (by decide)]
    exact mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (blockIdem_mem_homogeneousPart C exDeg hα lam (-1) i m u v)
      (mateLongCross_mem_homogeneousPart C exDeg hα lam i m u v)) (zero_add _)

/-- The diagram `divPowOutBlock` on `m` strands of colour `i` has degree `m (m - 1) d_i`. -/
theorem divPowOutBlock_mem_homogeneousPart (lam : X) (ε : ℤˣ) (i : I) (m : ℕ)
    (u v : List (Letter I)) :
    divPowOutBlock k α lam ε i m u v ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg)
      ((m.choose 2 : ℤ) * (2 * (C.d i : ℤ))) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [divPowOutBlock, if_pos rfl]
    exact stairDots_mem_homogeneousPart C exDeg hα lam 1 i m u v
  · rw [divPowOutBlock, if_neg (by decide)]
    exact mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (mateStairDots_mem_homogeneousPart C exDeg hα lam i m u v)
      (blockIdem_mem_homogeneousPart C exDeg hα lam (-1) i m u v)) (add_zero _)

end Degree

section Final

variable (Q : I → I → MvPolynomial (Fin 2) k)
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (hQ0 : ∀ i, Q i i = 0)

/-- The 2-endomorphism of the 1-morphism `E_ŵ 1_λ` that takes the image of the idempotent `e_w`
of Khovanov and Lauda onto the image of the idempotent of the product of divided powers: the
horizontal product of the diagrams `divPowInBlock` of the letters of `w`. -/
def divPowIn (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    (divHom w lam mu hw : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu) ⟶
      divHom w lam mu hw :=
  cell _ _ (seqOf (divPowInBlock k α) lam w [])
    (id (isBlockFamily_divPowInBlock.seqOf_mem_cells lam w []))

/-- The 2-endomorphism of the 1-morphism `E_ŵ 1_λ` that takes the image of the idempotent of
the product of divided powers onto the image of the idempotent `e_w` of Khovanov and Lauda:
the horizontal product of the diagrams `divPowOutBlock` of the letters of `w`. -/
def divPowOut (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    (divHom w lam mu hw : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu) ⟶
      divHom w lam mu hw :=
  cell _ _ (seqOf (divPowOutBlock k α) lam w [])
    (id (isBlockFamily_divPowOutBlock.seqOf_mem_cells lam w []))

include hR hQ0

/-- The 2-endomorphism given by the diagram of the idempotent of a product of divided powers is
an idempotent, in any 2-category whose relations contain the common ones. -/
theorem toEnd_divPowSeq_mul_self
    {a b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}
    (f : a ⟶ b) (w : List (ℤˣ × I × ℕ)) (u : List (Letter I)) (hf : f.1 = u ++ plainWord w) :
    toEnd f (divPowSeq k α a.as w u) * toEnd f (divPowSeq k α a.as w u) =
      toEnd f (divPowSeq k α a.as w u) := by
  have hD := isBlockFamily_divPowBlock (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx)
  rw [divPowSeq_eq_seqOf, hD.toEnd_seqOf_mul hD f w u hf]
  refine (hD.mul hD).toEnd_seqOf_congr hD f (fun ε i m u v hf' => ?_) w u hf
  have hB := hD.mem_of_eq f ε i m u v hf'
  exact (toEnd_mul f hB hB).trans (toEnd_divPowBlock_mul_self Q hR hQ0 f ε i u v m hf')

/-- The 2-endomorphism of a product of divided powers attached to a signed sequence with
divided powers is an idempotent, in any 2-category whose relations contain the common ones for
a matrix `Q` with zero diagonal. -/
theorem divPowIdem_comp_self (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    (divPowIdem w lam mu hw : (divHom w lam mu hw : (PresentedBicategory.mk lam :
        PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
          PresentedBicategory.mk mu) ⟶ _) ≫ divPowIdem w lam mu hw =
      divPowIdem w lam mu hw := by
  have hm : divPowSeq k α lam w [] ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) lam (plainWord w) (plainWord w) := divPowSeq_mem_cells lam w []
  have h := toEnd_divPowSeq_mul_self Q hR hQ0 (divHom w lam mu hw : (PresentedBicategory.mk lam :
    PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
        PresentedBicategory.mk mu) w [] (List.nil_append _).symm
  rw [toEnd_of_mem (divHom w lam mu hw) hm] at h
  exact h

/-- The 2-morphism `divPowIn` followed by `divPowOut` is the idempotent `e_w` of Khovanov and
Lauda. -/
theorem divPowIn_comp_divPowOut (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    (divPowIn w lam mu hw : (divHom w lam mu hw : (PresentedBicategory.mk lam :
        PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
          PresentedBicategory.mk mu) ⟶ _) ≫ divPowOut w lam mu hw =
      divIdem w lam mu hw := by
  have hI := isBlockFamily_divPowInBlock (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx)
  have hO := isBlockFamily_divPowOutBlock (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx)
  set f : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx)
    (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu := divHom w lam mu hw
  have hf : f.1 = [] ++ plainWord w := (List.nil_append _).symm
  have hmI : seqOf (divPowInBlock k α) lam w [] ∈ cells k (act α) (Gen.reg regEx)
      (Gen.dom domEx) (Gen.cod codEx) lam (plainWord w) (plainWord w) :=
    hI.seqOf_mem_cells lam w []
  have hmO : seqOf (divPowOutBlock k α) lam w [] ∈ cells k (act α) (Gen.reg regEx)
      (Gen.dom domEx) (Gen.cod codEx) lam (plainWord w) (plainWord w) :=
    hO.seqOf_mem_cells lam w []
  have hmE : seqIdem k α lam w [] ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) lam (plainWord w) (plainWord w) := seqIdem_mem_cells lam w []
  have h1 := hO.toEnd_seqOf_mul hI f w [] hf
  have h2 := (hI.mul hO).toEnd_seqOf_congr isBlockFamily_blockIdem f
    (fun ε i m u v hf' => toEnd_divPowInBlock_mul_divPowOutBlock Q hR hQ0 f ε i u v m hf') w [] hf
  rw [h2, ← seqIdem_eq_seqOf, toEnd_of_mem f hmI, toEnd_of_mem f hmO, toEnd_of_mem f hmE] at h1
  exact h1

/-- The 2-morphism `divPowOut` followed by `divPowIn` is the idempotent of the product of
divided powers. -/
theorem divPowOut_comp_divPowIn (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    (divPowOut w lam mu hw : (divHom w lam mu hw : (PresentedBicategory.mk lam :
        PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
          PresentedBicategory.mk mu) ⟶ _) ≫ divPowIn w lam mu hw =
      divPowIdem w lam mu hw := by
  have hI := isBlockFamily_divPowInBlock (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx)
  have hO := isBlockFamily_divPowOutBlock (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx)
  set f : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx)
    (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu := divHom w lam mu hw
  have hf : f.1 = [] ++ plainWord w := (List.nil_append _).symm
  have hmI : seqOf (divPowInBlock k α) lam w [] ∈ cells k (act α) (Gen.reg regEx)
      (Gen.dom domEx) (Gen.cod codEx) lam (plainWord w) (plainWord w) :=
    hI.seqOf_mem_cells lam w []
  have hmO : seqOf (divPowOutBlock k α) lam w [] ∈ cells k (act α) (Gen.reg regEx)
      (Gen.dom domEx) (Gen.cod codEx) lam (plainWord w) (plainWord w) :=
    hO.seqOf_mem_cells lam w []
  have hmD : divPowSeq k α lam w [] ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) lam (plainWord w) (plainWord w) := divPowSeq_mem_cells lam w []
  have h1 := hI.toEnd_seqOf_mul hO f w [] hf
  have h2 := (hO.mul hI).toEnd_seqOf_congr isBlockFamily_divPowBlock f
    (fun ε i m u v hf' => toEnd_divPowOutBlock_mul_divPowInBlock Q hR hQ0 f ε i u v m hf') w [] hf
  rw [h2, ← divPowSeq_eq_seqOf, toEnd_of_mem f hmI, toEnd_of_mem f hmO, toEnd_of_mem f hmD] at h1
  exact h1

omit hR hQ0 in
/-- The 2-endomorphism of a product of divided powers has degree zero for the grading by the
degrees of the generators. -/
theorem divPowIdem_mem_grading_deg (C : QuantumGroup.CartanDatum I) {h : I → X →+ ℤ}
    (exDeg : Ex → ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hRh : ∀ a x y ρ, ρ ∈ R a x y →
      ρ ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) n)
    (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    (divPowIdem w lam mu hw : (divHom w lam mu hw : (PresentedBicategory.mk lam :
        PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
          PresentedBicategory.mk mu) ⟶ _) ∈
      (PresentedBicategory.grading (Gen.deg C h exDeg) hRh).deg _ _ 0 := by
  have h1 := seqOf_mem_homogeneousPart (d := fun _ _ _ => (0 : ℤ))
    (divPowBlock_mem_homogeneousPart (k := k) C exDeg hα) lam w []
  rw [← divPowSeq_eq_seqOf, show (w.map fun _ => (0 : ℤ)).sum = 0 by simp] at h1
  exact mk_mem_grading_deg _ _ _ h1

omit hR hQ0 in
/-- The 2-morphism `divPowIn` is homogeneous: its degree is the sum of the `-a (a - 1) d_i`
over the letters `(ε, i, a)` of the sequence. -/
theorem divPowIn_mem_grading_deg (C : QuantumGroup.CartanDatum I) {h : I → X →+ ℤ}
    (exDeg : Ex → ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hRh : ∀ a x y ρ, ρ ∈ R a x y →
      ρ ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) n)
    (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    (divPowIn w lam mu hw : (divHom w lam mu hw : (PresentedBicategory.mk lam :
        PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
          PresentedBicategory.mk mu) ⟶ _) ∈
      (PresentedBicategory.grading (Gen.deg C h exDeg) hRh).deg _ _
        (w.map fun s => (s.2.2.choose 2 : ℤ) * (-(2 * (C.d s.2.1 : ℤ)))).sum :=
  mk_mem_grading_deg _ _ _ (seqOf_mem_homogeneousPart
    (d := fun _ i m => (m.choose 2 : ℤ) * (-(2 * (C.d i : ℤ))))
    (divPowInBlock_mem_homogeneousPart (k := k) C exDeg hα) lam w [])

omit hR hQ0 in
/-- The 2-morphism `divPowOut` is homogeneous: its degree is the sum of the `a (a - 1) d_i`
over the letters `(ε, i, a)` of the sequence. -/
theorem divPowOut_mem_grading_deg (C : QuantumGroup.CartanDatum I) {h : I → X →+ ℤ}
    (exDeg : Ex → ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hRh : ∀ a x y ρ, ρ ∈ R a x y →
      ρ ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) n)
    (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    (divPowOut w lam mu hw : (divHom w lam mu hw : (PresentedBicategory.mk lam :
        PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
          PresentedBicategory.mk mu) ⟶ _) ∈
      (PresentedBicategory.grading (Gen.deg C h exDeg) hRh).deg _ _
        (w.map fun s => (s.2.2.choose 2 : ℤ) * (2 * (C.d s.2.1 : ℤ))).sum :=
  mk_mem_grading_deg _ _ _ (seqOf_mem_homogeneousPart
    (d := fun _ i m => (m.choose 2 : ℤ) * (2 * (C.d i : ℤ)))
    (divPowOutBlock_mem_homogeneousPart (k := k) C exDeg hα) lam w [])

/-- The image of the idempotent of a product of divided powers and the image of the idempotent
`e_w` of Khovanov and Lauda have the same class in the split Grothendieck category. -/
theorem classOfIdem_divPowIdem (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu)
    (he : (divPowIdem w lam mu hw : (divHom w lam mu hw : (PresentedBicategory.mk lam :
        PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
          PresentedBicategory.mk mu) ⟶ _) ≫ divPowIdem w lam mu hw = divPowIdem w lam mu hw) :
    SplitGrothendieck.classOfIdem (divHom w lam mu hw) (divPowIdem w lam mu hw) he =
      SplitGrothendieck.classOfIdem (divHom w lam mu hw : (PresentedBicategory.mk lam :
        PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
          PresentedBicategory.mk mu) (divIdem w lam mu hw)
        (divIdem_comp_self Q hR hQ0 w lam mu hw) :=
  (SplitGrothendieck.classOfIdem_eq_of_factor (divIdem_comp_self Q hR hQ0 w lam mu hw) he
    (divPowIn w lam mu hw) (divPowOut w lam mu hw) (divPowIn_comp_divPowOut Q hR hQ0 w lam mu hw)
    (divPowOut_comp_divPowIn Q hR hQ0 w lam mu hw)).symm

/-- With the grading, the image of the idempotent of a product of divided powers with the
grading shift `t'` and the image of the idempotent `e_w` of Khovanov and Lauda with the grading
shift `t` have the same class as soon as `t' - t` is the sum of the `a (a - 1) d_i` over the
letters `(ε, i, a)` of the sequence. -/
theorem classOfShiftedIdem_divPowIdem (C : QuantumGroup.CartanDatum I) {h : I → X →+ ℤ}
    (exDeg : Ex → ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hRh : ∀ a x y ρ, ρ ∈ R a x y →
      ρ ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) n)
    (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu)
    (t t' : ℤ) (ht : t' - t = (w.map fun s => (s.2.2.choose 2 : ℤ) * (2 * (C.d s.2.1 : ℤ))).sum) :
    letI := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
    ∀ (he : (divPowIdem w lam mu hw : (divHom w lam mu hw : (PresentedBicategory.mk lam :
          PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
            PresentedBicategory.mk mu) ⟶ _) ≫ divPowIdem w lam mu hw = divPowIdem w lam mu hw)
      (hdeg : (divPowIdem w lam mu hw : (divHom w lam mu hw : (PresentedBicategory.mk lam :
          PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
            PresentedBicategory.mk mu) ⟶ _) ∈ Grading.deg _ _ 0),
      SplitGrothendieck.classOfShiftedIdem (divHom w lam mu hw) t' (divPowIdem w lam mu hw) he
          hdeg =
        SplitGrothendieck.classOfShiftedIdem (divHom w lam mu hw) t (divIdem w lam mu hw)
          (divIdem_comp_self Q hR hQ0 w lam mu hw)
          (divIdem_mem_grading_deg C exDeg hα hRh w lam mu hw) := by
  let _ := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
  intro he hdeg
  have e0 : ∀ l : List (ℤˣ × I × ℕ),
      (l.map fun s => (s.2.2.choose 2 : ℤ) * (-(2 * (C.d s.2.1 : ℤ)))).sum =
        -(l.map fun s => (s.2.2.choose 2 : ℤ) * (2 * (C.d s.2.1 : ℤ))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  have e1 : (w.map fun s => (s.2.2.choose 2 : ℤ) * (-(2 * (C.d s.2.1 : ℤ)))).sum = t - t' := by
    rw [e0, ← ht, neg_sub]
  exact (classOfShiftedIdem_eq_of_comp_eq t t' (divIdem_comp_self Q hR hQ0 w lam mu hw)
    (divIdem_mem_grading_deg C exDeg hα hRh w lam mu hw) he hdeg (divPowIn w lam mu hw)
    (divPowOut w lam mu hw)
    (Grading.mem_of_eq e1 (divPowIn_mem_grading_deg C exDeg hα hRh w lam mu hw))
    (Grading.mem_of_eq ht.symm (divPowOut_mem_grading_deg C exDeg hα hRh w lam mu hw))
    (divPowIn_comp_divPowOut Q hR hQ0 w lam mu hw)
    (divPowOut_comp_divPowIn Q hR hQ0 w lam mu hw)).symm

end Final

section Two

/-- The idempotent of the second divided power of `E_i` on `E_i E_i 1_λ` is a dot on the left
strand followed by the crossing. -/
theorem divPowIdem_two_eq (i : I) (lam : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), i, 2)] = lam + α i + α i) :
    (divPowIdem [(1, i, 2)] lam (lam + α i + α i) hw :
      (divHom [(1, i, 2)] lam (lam + α i + α i) hw : (PresentedBicategory.mk lam :
        PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
        PresentedBicategory.mk (lam + α i + α i)) ⟶ _) =
      (Presented.E i lam ◁ Presented.dot i (lam + α i) :
        (Presented.E i lam ≫ Presented.E i (lam + α i) : (PresentedBicategory.mk lam :
          PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
        PresentedBicategory.mk (lam + α i + α i)) ⟶
          Presented.E i lam ≫ Presented.E i (lam + α i)) ≫ Presented.cross i i lam := by
  rw [Presented.dot_eq_cell, whiskerLeft_cell]
  erw [Presented.cross_eq_cell, cell_comp_cell]
  unfold divPowIdem
  refine cell_congr ?_
  have h1 : wordAct (act α) (Presented.E i lam : (PresentedBicategory.mk lam :
      PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
        PresentedBicategory.mk (lam + α i)).1 lam = lam + α i := by
    simp [Presented.E, wordAct, act]
  rw [whisk_gen_of_eq _ _ _ _ _ h1]
  simp [divPowSeq, divPowBlock, longCross, stairDots, strandDot, strandCross, List.range_succ,
    plainWord, Presented.E]

end Two

end KacMoody
