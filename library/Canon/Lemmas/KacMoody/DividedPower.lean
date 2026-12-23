/-
Lemmas on the idempotents of the divided-power 1-morphisms of Kac–Moody 2-categories: blocks.
-/
import Canon.KacMoody.DividedPower.Idempotent
import Canon.Lemmas.KLR.NilIdempotent

/-!
# Lemmas on divided-power 1-morphisms: blocks of parallel strands

Let `e_{ε i, m}` be the idempotent of a block of `m` parallel strands of sign `ε` and colour `i`
(`KacMoody.blockIdem`). This file proves, in any 2-category presented with the generators
`KacMoody.Gen` whose relations contain the common ones (`KacMoody.coreRel`) for a matrix `Q`
with `Q i i = 0`:

* the dots and crossings of a block of upward strands, as 2-endomorphisms of a 1-morphism
  containing the block, satisfy the relations of the nilHecke ring
  (`KacMoody.isNilHecke_blockUp`);
* the 2-endomorphism given by `e_{+i, m}` is an idempotent
  (`KacMoody.toEnd_blockIdem_up_mul_self`).

It also contains the whiskering of one-layer diagrams, the 2-endomorphism given by a span of
diagrams (`PresentedBicategory.toEnd`), and the transport of the relations of the nilHecke ring
along a map that reverses products (`KacMoody.isNilHecke_antiHom`), used for downward strands
in `Canon.Lemmas.KacMoody.DividedPowerIdempotent`.
-/

namespace PresentedBicategory

open CategoryTheory

universe u₁ u₂ u₃ u₄

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k]
  {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)}

section ToEnd

variable {a b : PresentedBicategory k act reg dom cod R}

open Classical in
/-- The 2-endomorphism of the 1-morphism `f` given by a span of diagrams from the word of `f`
to itself; zero for other elements of the free algebra. -/
noncomputable def toEnd (f : a ⟶ b) (m : PreCell k L G) : End f :=
  if hm : m ∈ cells k act reg dom cod a.as f.1 f.1 then cell f f m hm else 0

theorem toEnd_of_mem (f : a ⟶ b) {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a.as f.1 f.1) : toEnd f m = cell f f m hm :=
  dif_pos hm

theorem toEnd_one (f : a ⟶ b) : toEnd f (1 : PreCell k L G) = 1 :=
  toEnd_of_mem f (one_mem_cells a.as f.1)

theorem toEnd_mul (f : a ⟶ b) {m n : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a.as f.1 f.1)
    (hn : n ∈ cells k act reg dom cod a.as f.1 f.1) :
    toEnd f (m * n) = toEnd f n * toEnd f m := by
  rw [toEnd_of_mem f hm, toEnd_of_mem f hn, toEnd_of_mem f (mul_mem_cells hm hn)]
  rfl

theorem toEnd_add (f : a ⟶ b) {m n : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a.as f.1 f.1)
    (hn : n ∈ cells k act reg dom cod a.as f.1 f.1) :
    toEnd f (m + n) = toEnd f m + toEnd f n := by
  rw [toEnd_of_mem f hm, toEnd_of_mem f hn, toEnd_of_mem f (add_mem hm hn)]
  rfl

theorem toEnd_smul (f : a ⟶ b) (c : k) {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a.as f.1 f.1) :
    toEnd f (c • m) = c • toEnd f m := by
  rw [toEnd_of_mem f hm, toEnd_of_mem f (Submodule.smul_mem _ c hm)]
  rfl

theorem toEnd_pow (f : a ⟶ b) {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a.as f.1 f.1) (n : ℕ) :
    toEnd f (m ^ n) = toEnd f m ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, toEnd_one]
  | succ n ih => rw [pow_succ', toEnd_mul f hm (pow_mem_cells hm n), ih, pow_succ]

/-- Two spans of diagrams that differ by a relation give the same 2-endomorphism. -/
theorem toEnd_eq_of_sub_mem (f : a ⟶ b) {m n : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a.as f.1 f.1)
    (h : m - n ∈ ideal k act reg dom cod R a.as f.1 f.1) : toEnd f m = toEnd f n := by
  have hn : n ∈ cells k act reg dom cod a.as f.1 f.1 := by
    have := sub_mem hm (ideal_le_cells a.as f.1 f.1 h)
    rwa [sub_sub_cancel] at this
  rw [toEnd_of_mem f hm, toEnd_of_mem f hn]
  exact cell_eq_cell_iff.2 h

/-- A relation gives the zero 2-endomorphism. -/
theorem toEnd_eq_zero_of_mem (f : a ⟶ b) {m : PreCell k L G}
    (h : m ∈ ideal k act reg dom cod R a.as f.1 f.1) : toEnd f m = 0 := by
  rw [toEnd_of_mem f (ideal_le_cells a.as f.1 f.1 h)]
  exact cell_eq_zero_iff.2 h

/-- The 2-endomorphism of a product of spans of diagrams is the product in the opposite
order. -/
theorem toEnd_list_prod (f : a ⟶ b) (l : List (PreCell k L G))
    (hl : ∀ m ∈ l, m ∈ cells k act reg dom cod a.as f.1 f.1) :
    toEnd f l.prod = (l.map (toEnd f)).reverse.prod := by
  induction l with
  | nil => simpa using toEnd_one f
  | cons m l ih =>
    have h1 : l.prod ∈ cells k act reg dom cod a.as f.1 f.1 :=
      KacMoody.list_prod_mem_cells l fun n hn => hl n (by simp [hn])
    rw [List.prod_cons, toEnd_mul f (hl m (by simp)) h1, ih fun n hn => hl n (by simp [hn]),
      List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]

end ToEnd

end PresentedBicategory

namespace KacMoody

open CategoryTheory Bicategory PresentedBicategory KLRAlgebra

universe u v w w'

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

/-- Whiskering a one-layer diagram writes the words next to it. -/
theorem whisk_gen (lam : X) (u v u' v' : List (Letter I)) (g : X → Gen I X Ex) :
    whisk k u v (gen k α (wordAct (act α) v lam) u' g v') = gen k α lam (u ++ u') g (v' ++ v) := by
  simp only [gen, whisk_ι, wordAct_append]

/-- Whiskering a one-layer diagram over the weight `mu = v · lam` writes the words next to
it. -/
theorem whisk_gen_of_eq {lam mu : X} (u v u' v' : List (Letter I)) (g : X → Gen I X Ex)
    (hv : wordAct (act α) v lam = mu) :
    whisk k u v (gen k α mu u' g v') = gen k α lam (u ++ u') g (v' ++ v) := by
  subst hv
  exact whisk_gen lam u v u' v' g

variable (k) (α) (Ex) in
/-- The idempotent of a block of two upward strands is the crossing followed by a dot on the
left strand. -/
theorem blockIdem_one_two (lam : X) (i : I) (u v : List (Letter I)) :
    (blockIdem k α lam 1 i 2 u v : PreCell k (Letter I) (Gen I X Ex)) =
      gen k α lam u (Gen.cross i i) v * gen k α lam u (Gen.dot i) ((1, i) :: v) := by
  simp [blockIdem, longCross, stairDots, strandDot, strandCross, List.range_succ]

/-- The 2-morphism `e_{+i, 2}` on `E_i E_i 1_λ` is the crossing followed by a dot on the left
strand. -/
theorem divIdem_two_eq (i : I) (lam : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), i, 2)] = lam + α i + α i) :
    (divIdem [(1, i, 2)] lam (lam + α i + α i) hw : (divHom [(1, i, 2)] lam (lam + α i + α i) hw :
      (PresentedBicategory.mk lam :
        PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
        PresentedBicategory.mk (lam + α i + α i)) ⟶ _) =
      (Presented.cross i i lam : (Presented.E i lam ≫ Presented.E i (lam + α i) :
        (PresentedBicategory.mk lam :
          PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
        PresentedBicategory.mk (lam + α i + α i)) ⟶
          Presented.E i lam ≫ Presented.E i (lam + α i)) ≫
        (Presented.E i lam ◁ Presented.dot i (lam + α i)) := by
  rw [Presented.dot_eq_cell, whiskerLeft_cell]
  erw [Presented.cross_eq_cell, cell_comp_cell]
  unfold divIdem
  refine cell_congr ?_
  have h1 : wordAct (act α) (Presented.E i lam : (PresentedBicategory.mk lam : PresentedBicategory k
      (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk (lam + α i)).1 lam
          = lam + α i := by
    simp [Presented.E, wordAct, act]
  rw [whisk_gen_of_eq _ _ _ _ _ h1]
  simp [seqIdem, blockIdem_one_two k α Ex, plainWord, Presented.E]

section Relations

variable (Q : I → I → MvPolynomial (Fin 2) k)
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)

include hR

/-- A common relation between the words `u` and `v` is a relation of the 2-category. -/
theorem whisk_coreRel_mem_ideal {lam : X} (u v : List (Letter I)) {x y : List (Letter I)}
    {ρ : PreCell k (Letter I) (Gen I X Ex)}
    (hρ : ρ ∈ coreRel k α Q (wordAct (act α) v lam) x y) :
    whisk k u v ρ ∈ ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
      (u ++ x ++ v) (u ++ y ++ v) :=
  whisk_mem_ideal u v (mem_ideal_of_mem (hR _ _ _ hρ) (coreRel_subset_cells Q _ _ _ hρ))

/-- The square of the crossing of two strands of the same colour is a relation. -/
theorem cross_mul_cross_mem_ideal {i : I} (hQ0 : Q i i = 0) (lam : X) (u v : List (Letter I)) :
    gen k α lam u (Gen.cross i i) v * gen k α lam u (Gen.cross i i) v ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
        (u ++ [(1, i), (1, i)] ++ v) (u ++ [(1, i), (1, i)] ++ v) := by
  have h := whisk_coreRel_mem_ideal (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR
    (lam := lam) u v (Or.inl ⟨i, i, rfl, rfl, rfl⟩)
  rw [hQ0] at h
  simpa [KLRAlgebra.evalTwo, whisk_gen] using h

/-- The dot on the left strand slides through the crossing of two strands of the same colour
up to the identity: `x₁ ; τ - τ ; x₂ = 1`. -/
theorem dot_mul_cross_mem_ideal (i : I) (lam : X) (u v : List (Letter I)) :
    gen k α lam u (Gen.dot i) ((1, i) :: v) * gen k α lam u (Gen.cross i i) v -
        gen k α lam u (Gen.cross i i) v * gen k α lam (u ++ [(1, i)]) (Gen.dot i) v - 1 ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
        (u ++ [(1, i), (1, i)] ++ v) (u ++ [(1, i), (1, i)] ++ v) := by
  have h := whisk_coreRel_mem_ideal (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR
    (lam := lam) u v (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))
  simpa [whisk_gen] using h

/-- The dot on the right strand slides through the crossing of two strands of the same colour
up to minus the identity: `x₂ ; τ - τ ; x₁ = -1`. -/
theorem dot_mul_cross_mem_ideal' (i : I) (lam : X) (u v : List (Letter I)) :
    gen k α lam (u ++ [(1, i)]) (Gen.dot i) v * gen k α lam u (Gen.cross i i) v -
        gen k α lam u (Gen.cross i i) v * gen k α lam u (Gen.dot i) ((1, i) :: v) + 1 ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
        (u ++ [(1, i), (1, i)] ++ v) (u ++ [(1, i), (1, i)] ++ v) := by
  have h := whisk_coreRel_mem_ideal (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR
    (lam := lam) u v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))))
  simpa [whisk_gen] using h

/-- The braid relation for three strands of the same colour. -/
theorem braid_mem_ideal {i : I} (hQ0 : Q i i = 0) (lam : X) (u v : List (Letter I)) :
    gen k α lam u (Gen.cross i i) ((1, i) :: v) * gen k α lam (u ++ [(1, i)]) (Gen.cross i i) v *
          gen k α lam u (Gen.cross i i) ((1, i) :: v) -
        gen k α lam (u ++ [(1, i)]) (Gen.cross i i) v *
          gen k α lam u (Gen.cross i i) ((1, i) :: v) *
          gen k α lam (u ++ [(1, i)]) (Gen.cross i i) v ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
        (u ++ [(1, i), (1, i), (1, i)] ++ v) (u ++ [(1, i), (1, i), (1, i)] ++ v) := by
  have h := whisk_coreRel_mem_ideal (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR
    (lam := lam) u v
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, i, rfl, rfl, rfl⟩)))))))
  rw [hQ0] at h
  simpa [KLRAlgebra.divDiff, whisk_gen] using h

/-- The first zigzag relation between the words `u` and `v`. -/
theorem zigzag_mem_ideal (i : I) (lam : X) (u v : List (Letter I)) :
    gen k α lam (u ++ [(1, i)]) (Gen.unit i) v * gen k α lam u (Gen.counit i) ((1, i) :: v) - 1 ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
        (u ++ [(1, i)] ++ v) (u ++ [(1, i)] ++ v) := by
  have h := whisk_coreRel_mem_ideal (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR
    (lam := lam) u v
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))))))
  simpa [whisk_gen] using h

/-- The second zigzag relation between the words `u` and `v`. -/
theorem zigzag_mem_ideal' (i : I) (lam : X) (u v : List (Letter I)) :
    gen k α lam u (Gen.unit i) ((-1, i) :: v) * gen k α lam (u ++ [(-1, i)]) (Gen.counit i) v - 1 ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
        (u ++ [(-1, i)] ++ v) (u ++ [(-1, i)] ++ v) := by
  have h := whisk_coreRel_mem_ideal (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR
    (lam := lam) u v
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl, rfl, rfl⟩))))))))
  simpa [whisk_gen] using h

end Relations

/-- Whiskering the dot on a strand writes the words next to it. -/
theorem whisk_strandDot (lam : X) (ε : ℤˣ) (i : I) (u' v' u v : List (Letter I)) :
    whisk k u' v' (strandDot k α (wordAct (act α) v' lam) ε i u v :
      PreCell k (Letter I) (Gen I X Ex)) = strandDot k α lam ε i (u' ++ u) (v ++ v') := by
  unfold strandDot
  split_ifs
  · exact whisk_gen ..
  · simp only [map_mul, whisk_gen, List.append_assoc, List.cons_append]

/-- Whiskering the crossing of two strands writes the words next to it. -/
theorem whisk_strandCross (lam : X) (ε : ℤˣ) (i : I) (u' v' u v : List (Letter I)) :
    whisk k u' v' (strandCross k α (wordAct (act α) v' lam) ε i u v :
      PreCell k (Letter I) (Gen I X Ex)) = strandCross k α lam ε i (u' ++ u) (v ++ v') := by
  unfold strandCross
  split_ifs
  · exact whisk_gen ..
  · simp only [map_mul, whisk_gen, List.append_assoc, List.cons_append]

/-- Two spans of diagrams standing side by side commute up to the relations. -/
theorem comm_mem_ideal {lam : X} {p x : List (Letter I)}
    {m n : PreCell k (Letter I) (Gen I X Ex)}
    (hm : m ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam x x)
    (hn : n ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx)
      (wordAct (act α) x lam) p p) :
    whisk k [] x n * whisk k p [] m - whisk k p [] m * whisk k [] x n ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam (p ++ x) (p ++ x) :=
  exchange_mem_ideal hm hn

/-- Whiskering the dot on a strand over the weight `mu = v' · lam`. -/
theorem whisk_strandDot_of_eq {lam mu : X} (ε : ℤˣ) (i : I) (u' v' u v : List (Letter I))
    (hv : wordAct (act α) v' lam = mu) :
    whisk k u' v' (strandDot k α mu ε i u v : PreCell k (Letter I) (Gen I X Ex)) =
      strandDot k α lam ε i (u' ++ u) (v ++ v') := by
  subst hv
  exact whisk_strandDot lam ε i u' v' u v

/-- Whiskering the crossing of two strands over the weight `mu = v' · lam`. -/
theorem whisk_strandCross_of_eq {lam mu : X} (ε : ℤˣ) (i : I) (u' v' u v : List (Letter I))
    (hv : wordAct (act α) v' lam = mu) :
    whisk k u' v' (strandCross k α mu ε i u v : PreCell k (Letter I) (Gen I X Ex)) =
      strandCross k α lam ε i (u' ++ u) (v ++ v') := by
  subst hv
  exact whisk_strandCross lam ε i u' v' u v

section Block

variable (lam : X) (ε : ℤˣ) (i : I) (u v : List (Letter I))

/-- The dot on the strand number `r` of a block of `r + 1 + s` strands is a span of diagrams. -/
theorem strandDot_block_mem (r s : ℕ) :
    strandDot k α lam ε i (u ++ List.replicate r (ε, i)) (List.replicate s (ε, i) ++ v) ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (u ++ List.replicate (r + 1 + s) (ε, i) ++ v)
        (u ++ List.replicate (r + 1 + s) (ε, i) ++ v) := by
  have h := strandDot_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam ε i (u ++ List.replicate r (ε, i)) (List.replicate s (ε, i) ++ v)
  simpa [List.replicate_add, List.append_assoc] using h

/-- The crossing of the strands number `r` and `r + 1` of a block of `r + 2 + s` strands is a
span of diagrams. -/
theorem strandCross_block_mem (r s : ℕ) :
    strandCross k α lam ε i (u ++ List.replicate r (ε, i)) (List.replicate s (ε, i) ++ v) ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (u ++ List.replicate (r + 2 + s) (ε, i) ++ v)
        (u ++ List.replicate (r + 2 + s) (ε, i) ++ v) := by
  have h := strandCross_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam ε i (u ++ List.replicate r (ε, i)) (List.replicate s (ε, i) ++ v)
  simpa [List.replicate_add, List.append_assoc] using h

/-- Dots on two different strands of a block commute up to the relations. -/
theorem strandDot_comm_strandDot (r s t : ℕ) :
    strandDot k α lam ε i (u ++ List.replicate r (ε, i))
          (List.replicate (s + 1 + t) (ε, i) ++ v) *
        strandDot k α lam ε i (u ++ List.replicate (r + 1 + s) (ε, i))
          (List.replicate t (ε, i) ++ v) -
      strandDot k α lam ε i (u ++ List.replicate (r + 1 + s) (ε, i))
          (List.replicate t (ε, i) ++ v) *
        strandDot k α lam ε i (u ++ List.replicate r (ε, i))
          (List.replicate (s + 1 + t) (ε, i) ++ v) ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
        (u ++ List.replicate (r + 1 + s + 1 + t) (ε, i) ++ v)
        (u ++ List.replicate (r + 1 + s + 1 + t) (ε, i) ++ v) := by
  have hm := strandDot_block_mem (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam ε i [] v s t
  have hn := strandDot_block_mem (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) (wordAct (act α) ([] ++ List.replicate (s + 1 + t) (ε, i) ++ v) lam) ε i u []
    r 0
  have h := comm_mem_ideal (R := R) hm hn
  rw [whisk_strandDot, whisk_strandDot_of_eq (lam := lam) (mu := lam) ε i _ [] _ _ rfl] at h
  simpa [List.replicate_add, List.append_assoc] using h

/-- Crossings of two disjoint pairs of strands of a block commute up to the relations. -/
theorem strandCross_comm_strandCross (r s t : ℕ) :
    strandCross k α lam ε i (u ++ List.replicate r (ε, i))
          (List.replicate (s + 2 + t) (ε, i) ++ v) *
        strandCross k α lam ε i (u ++ List.replicate (r + 2 + s) (ε, i))
          (List.replicate t (ε, i) ++ v) -
      strandCross k α lam ε i (u ++ List.replicate (r + 2 + s) (ε, i))
          (List.replicate t (ε, i) ++ v) *
        strandCross k α lam ε i (u ++ List.replicate r (ε, i))
          (List.replicate (s + 2 + t) (ε, i) ++ v) ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
        (u ++ List.replicate (r + 2 + s + 2 + t) (ε, i) ++ v)
        (u ++ List.replicate (r + 2 + s + 2 + t) (ε, i) ++ v) := by
  have hm := strandCross_block_mem (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam ε i [] v s t
  have hn := strandCross_block_mem (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) (wordAct (act α) ([] ++ List.replicate (s + 2 + t) (ε, i) ++ v) lam) ε i u []
    r 0
  have h := comm_mem_ideal (R := R) hm hn
  rw [whisk_strandCross, whisk_strandCross_of_eq (lam := lam) (mu := lam) ε i _ [] _ _ rfl] at h
  simpa [List.replicate_add, List.append_assoc] using h

/-- A dot on a strand of a block commutes, up to the relations, with the crossing of two
strands to its right. -/
theorem strandDot_comm_strandCross (r s t : ℕ) :
    strandDot k α lam ε i (u ++ List.replicate r (ε, i))
          (List.replicate (s + 2 + t) (ε, i) ++ v) *
        strandCross k α lam ε i (u ++ List.replicate (r + 1 + s) (ε, i))
          (List.replicate t (ε, i) ++ v) -
      strandCross k α lam ε i (u ++ List.replicate (r + 1 + s) (ε, i))
          (List.replicate t (ε, i) ++ v) *
        strandDot k α lam ε i (u ++ List.replicate r (ε, i))
          (List.replicate (s + 2 + t) (ε, i) ++ v) ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
        (u ++ List.replicate (r + 1 + s + 2 + t) (ε, i) ++ v)
        (u ++ List.replicate (r + 1 + s + 2 + t) (ε, i) ++ v) := by
  have hm := strandCross_block_mem (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam ε i [] v s t
  have hn := strandDot_block_mem (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) (wordAct (act α) ([] ++ List.replicate (s + 2 + t) (ε, i) ++ v) lam) ε i u []
    r 0
  have h := comm_mem_ideal (R := R) hm hn
  rw [whisk_strandDot, whisk_strandCross_of_eq (lam := lam) (mu := lam) ε i _ [] _ _ rfl] at h
  simpa [List.replicate_add, List.append_assoc] using h

/-- The crossing of two strands of a block commutes, up to the relations, with a dot on a
strand to its right. -/
theorem strandCross_comm_strandDot (r s t : ℕ) :
    strandCross k α lam ε i (u ++ List.replicate r (ε, i))
          (List.replicate (s + 1 + t) (ε, i) ++ v) *
        strandDot k α lam ε i (u ++ List.replicate (r + 2 + s) (ε, i))
          (List.replicate t (ε, i) ++ v) -
      strandDot k α lam ε i (u ++ List.replicate (r + 2 + s) (ε, i))
          (List.replicate t (ε, i) ++ v) *
        strandCross k α lam ε i (u ++ List.replicate r (ε, i))
          (List.replicate (s + 1 + t) (ε, i) ++ v) ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
        (u ++ List.replicate (r + 2 + s + 1 + t) (ε, i) ++ v)
        (u ++ List.replicate (r + 2 + s + 1 + t) (ε, i) ++ v) := by
  have hm := strandDot_block_mem (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam ε i [] v s t
  have hn := strandCross_block_mem (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) (wordAct (act α) ([] ++ List.replicate (s + 1 + t) (ε, i) ++ v) lam) ε i u []
    r 0
  have h := comm_mem_ideal (R := R) hm hn
  rw [whisk_strandCross, whisk_strandDot_of_eq (lam := lam) (mu := lam) ε i _ [] _ _ rfl] at h
  simpa [List.replicate_add, List.append_assoc] using h

end Block

section Upward

variable (Q : I → I → MvPolynomial (Fin 2) k)
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (lam : X) (i : I) (u v : List (Letter I))

include hR

/-- The square of the crossing of two neighbouring upward strands of a block is a relation. -/
theorem strandCross_sq_mem_ideal (hQ0 : Q i i = 0) (r s : ℕ) :
    strandCross k α lam 1 i (u ++ List.replicate r (1, i)) (List.replicate s (1, i) ++ v) *
        strandCross k α lam 1 i (u ++ List.replicate r (1, i)) (List.replicate s (1, i) ++ v) ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
        (u ++ List.replicate (r + 2 + s) (1, i) ++ v)
        (u ++ List.replicate (r + 2 + s) (1, i) ++ v) := by
  have h := cross_mul_cross_mem_ideal (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR
    hQ0 lam (u ++ List.replicate r (1, i)) (List.replicate s (1, i) ++ v)
  simpa [strandCross, List.replicate_add, List.append_assoc] using h

/-- In a block of upward strands, `x_r ; τ_r - τ_r ; x_{r+1} = 1` up to the relations. -/
theorem strandDot_mul_strandCross_mem_ideal (r s : ℕ) :
    strandDot k α lam 1 i (u ++ List.replicate r (1, i)) (List.replicate (1 + s) (1, i) ++ v) *
          strandCross k α lam 1 i (u ++ List.replicate r (1, i)) (List.replicate s (1, i) ++ v) -
        (strandCross k α lam 1 i (u ++ List.replicate r (1, i)) (List.replicate s (1, i) ++ v) *
          strandDot k α lam 1 i (u ++ List.replicate (r + 1) (1, i))
            (List.replicate s (1, i) ++ v) + 1) ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
        (u ++ List.replicate (r + 2 + s) (1, i) ++ v)
        (u ++ List.replicate (r + 2 + s) (1, i) ++ v) := by
  have h := dot_mul_cross_mem_ideal (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR
    i lam (u ++ List.replicate r (1, i)) (List.replicate s (1, i) ++ v)
  rw [sub_sub] at h
  simpa [strandCross, strandDot, List.replicate_add, List.append_assoc] using h

/-- In a block of upward strands, `τ_r ; x_r - x_{r+1} ; τ_r = 1` up to the relations. -/
theorem strandCross_mul_strandDot_mem_ideal (r s : ℕ) :
    strandCross k α lam 1 i (u ++ List.replicate r (1, i)) (List.replicate s (1, i) ++ v) *
          strandDot k α lam 1 i (u ++ List.replicate r (1, i))
            (List.replicate (1 + s) (1, i) ++ v) -
        (strandDot k α lam 1 i (u ++ List.replicate (r + 1) (1, i))
            (List.replicate s (1, i) ++ v) *
          strandCross k α lam 1 i (u ++ List.replicate r (1, i))
            (List.replicate s (1, i) ++ v) + 1) ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
        (u ++ List.replicate (r + 2 + s) (1, i) ++ v)
        (u ++ List.replicate (r + 2 + s) (1, i) ++ v) := by
  have h := dot_mul_cross_mem_ideal' (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR
    i lam (u ++ List.replicate r (1, i)) (List.replicate s (1, i) ++ v)
  rw [← Submodule.neg_mem_iff, neg_sub, add_sub_right_comm]
  simpa [strandCross, strandDot, List.replicate_add, List.append_assoc] using h

/-- The braid relation for three neighbouring upward strands of a block, up to the
relations. -/
theorem strandCross_braid_mem_ideal (hQ0 : Q i i = 0) (r s : ℕ) :
    strandCross k α lam 1 i (u ++ List.replicate r (1, i)) (List.replicate (1 + s) (1, i) ++ v) *
          strandCross k α lam 1 i (u ++ List.replicate (r + 1) (1, i))
            (List.replicate s (1, i) ++ v) *
          strandCross k α lam 1 i (u ++ List.replicate r (1, i))
            (List.replicate (1 + s) (1, i) ++ v) -
        strandCross k α lam 1 i (u ++ List.replicate (r + 1) (1, i))
            (List.replicate s (1, i) ++ v) *
          strandCross k α lam 1 i (u ++ List.replicate r (1, i))
            (List.replicate (1 + s) (1, i) ++ v) *
          strandCross k α lam 1 i (u ++ List.replicate (r + 1) (1, i))
            (List.replicate s (1, i) ++ v) ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
        (u ++ List.replicate (r + 3 + s) (1, i) ++ v)
        (u ++ List.replicate (r + 3 + s) (1, i) ++ v) := by
  have h := braid_mem_ideal (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR
    hQ0 lam (u ++ List.replicate r (1, i)) (List.replicate s (1, i) ++ v)
  simpa [strandCross, List.replicate_add, List.append_assoc] using h

end Upward

section Algebra

variable {A B : Type*}

/-- The product of a list of pairwise commuting elements does not depend on the order. -/
theorem prod_reverse_of_commute [Monoid A] (l : List A)
    (h : ∀ x ∈ l, ∀ y ∈ l, Commute x y) : l.reverse.prod = l.prod := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, List.prod_cons,
      ih fun y hy z hz => h y (by simp [hy]) z (by simp [hz])]
    exact (Commute.list_prod_left _ _ fun y hy => h y (by simp [hy]) x (by simp)).eq

/-- The product `T (j - 1) ⋯ T 0` as the reversed product over the range. -/
theorem nilCyc_eq_reverse_prod [Semiring A] (T : ℕ → A) (j : ℕ) :
    nilCyc T j = ((List.range j).map T).reverse.prod := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.range_succ, List.map_append, List.reverse_append, List.map_singleton,
      List.reverse_singleton, List.singleton_append, List.prod_cons, nilCyc_succ, ih]

/-- Changing the signs of the `T a` changes `nilCyc T j` by the sign `(-1) ^ j`. -/
theorem nilCyc_neg [Ring A] (T : ℕ → A) (j : ℕ) :
    nilCyc (fun a => -T a) j = (-1) ^ j * nilCyc T j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [nilCyc_succ, nilCyc_succ, ih, pow_succ]
    have h : Commute ((-1 : A) ^ j) (T j) := (Commute.neg_one_left (T j)).pow_left j
    rw [neg_mul, ← mul_assoc, ← h.eq]
    simp [mul_assoc]

/-- Changing the signs of the `T a` changes `nilLong T m` by the sign `(-1) ^ (m (m - 1) / 2)`. -/
theorem nilLong_neg [Ring A] (T : ℕ → A) (m : ℕ) :
    nilLong (fun a => -T a) m = (-1) ^ m.choose 2 * nilLong T m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [nilLong_succ, nilLong_succ, ih, nilCyc_neg, Nat.choose_succ_succ, Nat.choose_one_right,
      pow_add]
    have h : Commute ((-1 : A) ^ m) (nilLong T m) := (Commute.neg_one_left _).pow_left m
    calc (-1) ^ m.choose 2 * nilLong T m * ((-1) ^ m * nilCyc T m)
        = (-1) ^ m.choose 2 * (nilLong T m * (-1) ^ m) * nilCyc T m := by simp only [mul_assoc]
      _ = (-1) ^ m.choose 2 * ((-1) ^ m * nilLong T m) * nilCyc T m := by rw [h.eq]
      _ = (-1) ^ m * (-1) ^ m.choose 2 * (nilLong T m * nilCyc T m) := by
        rw [((Commute.neg_one_left ((-1 : A) ^ m.choose 2)).pow_left m).eq]
        simp only [mul_assoc]

/-- The relations of the nilHecke ring only involve the first `n` dots and the first `n - 1`
crossings. -/
theorem isNilHecke_congr [Semiring A] {X T X' T' : ℕ → A} {n : ℕ} (h : IsNilHecke X T n)
    (hX : ∀ a, a < n → X a = X' a) (hT : ∀ a, a + 1 < n → T a = T' a) : IsNilHecke X' T' n where
  dot_comm a b ha hb := by rw [← hX a ha, ← hX b hb]; exact h.dot_comm a b ha hb
  cross_sq a ha := by rw [← hT a ha]; exact h.cross_sq a ha
  cross_comm a b hab hb := by
    rw [← hT a (by omega), ← hT b hb]; exact h.cross_comm a b hab hb
  cross_dot a b ha hb h1 h2 := by rw [← hT a ha, ← hX b hb]; exact h.cross_dot a b ha hb h1 h2
  cross_dot_lo a ha := by
    rw [← hT a ha, ← hX a (by omega), ← hX (a + 1) ha]; exact h.cross_dot_lo a ha
  dot_cross_lo a ha := by
    rw [← hT a ha, ← hX a (by omega), ← hX (a + 1) ha]; exact h.dot_cross_lo a ha
  braid a ha := by rw [← hT a (by omega), ← hT (a + 1) (by omega)]; exact h.braid a ha

/-- An additive unital map that reverses products takes elements satisfying the relations of
the nilHecke ring to such elements, after the strands are numbered from the other side and
the signs of the crossings are changed. -/
theorem isNilHecke_antiHom [Ring A] [Ring B] {X T : ℕ → A} {n : ℕ} (h : IsNilHecke X T n)
    (M : A → B) (hadd : ∀ x y, M (x + y) = M x + M y) (hone : M 1 = 1)
    (hmul : ∀ x y, M (x * y) = M y * M x) :
    IsNilHecke (fun r => M (X (n - 1 - r))) (fun r => -M (T (n - 2 - r))) n where
  dot_comm a b ha hb := by
    show M _ * M _ = M _ * M _
    rw [← hmul, ← hmul, h.dot_comm _ _ (by omega) (by omega)]
  cross_sq a ha := by
    have h0 : M 0 = 0 := by simpa using hadd 0 0
    show -M _ * -M _ = 0
    rw [neg_mul_neg, ← hmul, h.cross_sq _ (by omega), h0]
  cross_comm a b hab hb := by
    show -M _ * -M _ = -M _ * -M _
    rw [neg_mul_neg, neg_mul_neg, ← hmul, ← hmul,
      h.cross_comm (n - 2 - b) (n - 2 - a) (by omega) (by omega)]
  cross_dot a b ha hb h1 h2 := by
    show -M _ * M _ = M _ * -M _
    rw [neg_mul, mul_neg, ← hmul, ← hmul,
      h.cross_dot (n - 2 - a) (n - 1 - b) (by omega) (by omega) (by omega) (by omega)]
  cross_dot_lo a ha := by
    show -M (T (n - 2 - a)) * M (X (n - 1 - a)) = M (X (n - 1 - (a + 1))) * -M (T (n - 2 - a)) + 1
    have e1 : n - 1 - a = n - 2 - a + 1 := by omega
    have e2 : n - 1 - (a + 1) = n - 2 - a := by omega
    have h1 := congrArg M (h.cross_dot_lo (n - 2 - a) (by omega))
    rw [hmul, hadd, hmul, hone] at h1
    rw [e1, e2, neg_mul, mul_neg, h1]
    abel
  dot_cross_lo a ha := by
    show M (X (n - 1 - a)) * -M (T (n - 2 - a)) = -M (T (n - 2 - a)) * M (X (n - 1 - (a + 1))) + 1
    have e1 : n - 1 - a = n - 2 - a + 1 := by omega
    have e2 : n - 1 - (a + 1) = n - 2 - a := by omega
    have h1 := congrArg M (h.dot_cross_lo (n - 2 - a) (by omega))
    rw [hmul, hadd, hmul, hone] at h1
    rw [e1, e2, neg_mul, mul_neg, h1]
    abel
  braid a ha := by
    show -M (T (n - 2 - a)) * -M (T (n - 2 - (a + 1))) * -M (T (n - 2 - a)) =
      -M (T (n - 2 - (a + 1))) * -M (T (n - 2 - a)) * -M (T (n - 2 - (a + 1)))
    have e1 : n - 2 - a = n - 2 - (a + 1) + 1 := by omega
    have h1 := congrArg M (h.braid (n - 2 - (a + 1)) (by omega))
    rw [hmul, hmul, hmul, hmul, ← e1] at h1
    rw [neg_mul_neg, neg_mul_neg, mul_neg, mul_neg, mul_assoc, mul_assoc, h1]

/-- Multiplying by a power of the scalar `-1` is multiplying by the power of `-1`. -/
theorem neg_one_pow_smul [Ring A] [Module k A] (n : ℕ) (y : A) :
    ((-1 : k) ^ n) • y = (-1 : A) ^ n * y := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, ih, neg_one_smul, pow_succ', mul_assoc, neg_one_mul]

/-- For dots `X` and crossings `T` such that `X` and `-T` satisfy the relations of the nilHecke
ring, the staircase of dots times the crossing of all strands, with the sign
`(-1) ^ (m (m - 1) / 2)`, is an idempotent. -/
theorem signed_stair_mul_long_mul_self [Ring A] [Module k A] {X T : ℕ → A} {m : ℕ}
    (h : IsNilHecke X (fun a => -T a) m) :
    ((-1 : k) ^ m.choose 2) • (nilStair X m * nilLong T m) *
        ((-1 : k) ^ m.choose 2) • (nilStair X m * nilLong T m) =
      ((-1 : k) ^ m.choose 2) • (nilStair X m * nilLong T m) := by
  have h1 : ((-1 : k) ^ m.choose 2) • (nilStair X m * nilLong T m) =
      nilStair X m * nilLong (fun a => -T a) m := by
    rw [neg_one_pow_smul, nilLong_neg, ← mul_assoc, ← mul_assoc,
      ((Commute.neg_one_left (nilStair X m)).pow_left _).eq]
  rw [h1]
  exact h.stair_mul_long_mul_self le_rfl

end Algebra

section BlockEnd

variable {a b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}

/-- Two spans of diagrams that commute up to the relations give commuting 2-endomorphisms. -/
theorem toEnd_comm {f : a ⟶ b} {M N : PreCell k (Letter I) (Gen I X Ex)}
    (hM : M ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1)
    (hN : N ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1)
    (h : M * N - N * M ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a.as f.1 f.1) :
    toEnd f M * toEnd f N = toEnd f N * toEnd f M := by
  rw [← toEnd_mul f hM hN, ← toEnd_mul f hN hM]
  exact (toEnd_eq_of_sub_mem f (mul_mem_cells hM hN) h).symm

/-- The 2-endomorphism of `f` given by the dot on the strand number `r` of a block of `m`
parallel strands of sign `ε` and colour `i` standing between the words `u` and `v`. -/
noncomputable def blockDot (f : a ⟶ b) (ε : ℤˣ) (i : I) (u v : List (Letter I)) (m r : ℕ) :
    End f :=
  toEnd f (strandDot k α a.as ε i (u ++ List.replicate r (ε, i))
    (List.replicate (m - 1 - r) (ε, i) ++ v))

/-- The 2-endomorphism of `f` given by the crossing of the strands number `r` and `r + 1` of a
block of `m` parallel strands of sign `ε` and colour `i` standing between the words `u` and
`v`. -/
noncomputable def blockCross (f : a ⟶ b) (ε : ℤˣ) (i : I) (u v : List (Letter I)) (m r : ℕ) :
    End f :=
  toEnd f (strandCross k α a.as ε i (u ++ List.replicate r (ε, i))
    (List.replicate (m - 2 - r) (ε, i) ++ v))

variable (f : a ⟶ b) (ε : ℤˣ) (i : I) (u v : List (Letter I)) (m : ℕ)

/-- The dot on a strand of the block is a span of diagrams from the word of `f` to itself. -/
theorem strandDot_mem_of_eq (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) {r : ℕ} (hr : r < m) :
    strandDot k α a.as ε i (u ++ List.replicate r (ε, i))
        (List.replicate (m - 1 - r) (ε, i) ++ v) ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
  have h := strandDot_block_mem (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) a.as ε i u v r (m - 1 - r)
  rw [show r + 1 + (m - 1 - r) = m by omega, ← hf] at h
  exact h

/-- The crossing of two neighbouring strands of the block is a span of diagrams from the word
of `f` to itself. -/
theorem strandCross_mem_of_eq (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) {r : ℕ}
    (hr : r + 1 < m) :
    strandCross k α a.as ε i (u ++ List.replicate r (ε, i))
        (List.replicate (m - 2 - r) (ε, i) ++ v) ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
  have h := strandCross_block_mem (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) a.as ε i u v r (m - 2 - r)
  rw [show r + 2 + (m - 2 - r) = m by omega, ← hf] at h
  exact h

/-- Dots on two strands of a block commute. -/
theorem blockDot_comm_of_lt (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) {r r' : ℕ}
    (hrr : r < r') (hr' : r' < m) :
    blockDot f ε i u v m r * blockDot f ε i u v m r' =
      blockDot f ε i u v m r' * blockDot f ε i u v m r := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hrr
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hr'
  have h := strandDot_comm_strandDot (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) (R := R) a.as ε i u v r s t
  rw [show r + 1 + s + 1 + t = r + s + 1 + t + 1 by omega, ← hf] at h
  have h1 := strandDot_mem_of_eq f ε i u v (r + s + 1 + t + 1) hf (r := r) (by omega)
  have h2 := strandDot_mem_of_eq f ε i u v (r + s + 1 + t + 1) hf (r := r + s + 1) (by omega)
  have e1 : r + s + 1 + t + 1 - 1 - r = s + 1 + t := by omega
  have e2 : r + s + 1 + t + 1 - 1 - (r + s + 1) = t := by omega
  have e3 : r + s + 1 = r + 1 + s := by omega
  unfold blockDot
  rw [e1] at h1 ⊢
  rw [e2, e3] at h2 ⊢
  exact toEnd_comm h1 h2 h

/-- Crossings of two disjoint pairs of neighbouring strands of a block commute. -/
theorem blockCross_comm_of_lt (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) {r r' : ℕ}
    (hrr : r + 1 < r') (hr' : r' + 1 < m) :
    blockCross f ε i u v m r * blockCross f ε i u v m r' =
      blockCross f ε i u v m r' * blockCross f ε i u v m r := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hrr
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hr'
  have h := strandCross_comm_strandCross (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) (R := R) a.as ε i u v r s t
  rw [show r + 2 + s + 2 + t = r + 1 + s + 1 + 1 + t + 1 by omega, ← hf] at h
  have h1 := strandCross_mem_of_eq f ε i u v (r + 1 + s + 1 + 1 + t + 1) hf (r := r) (by omega)
  have h2 := strandCross_mem_of_eq f ε i u v (r + 1 + s + 1 + 1 + t + 1) hf (r := r + 1 + s + 1)
    (by omega)
  have e1 : r + 1 + s + 1 + 1 + t + 1 - 2 - r = s + 2 + t := by omega
  have e2 : r + 1 + s + 1 + 1 + t + 1 - 2 - (r + 1 + s + 1) = t := by omega
  have e3 : r + 1 + s + 1 = r + 2 + s := by omega
  unfold blockCross
  rw [e1] at h1 ⊢
  rw [e2, e3] at h2 ⊢
  exact toEnd_comm h1 h2 h

/-- A dot on a strand of a block commutes with the crossing of two strands to its right. -/
theorem blockDot_comm_blockCross_of_lt (hf : f.1 = u ++ List.replicate m (ε, i) ++ v)
    {r r' : ℕ} (hrr : r < r') (hr' : r' + 1 < m) :
    blockDot f ε i u v m r * blockCross f ε i u v m r' =
      blockCross f ε i u v m r' * blockDot f ε i u v m r := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hrr
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hr'
  have h := strandDot_comm_strandCross (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) (R := R) a.as ε i u v r s t
  rw [show r + 1 + s + 2 + t = r + s + 1 + 1 + t + 1 by omega, ← hf] at h
  have h1 := strandDot_mem_of_eq f ε i u v (r + s + 1 + 1 + t + 1) hf (r := r) (by omega)
  have h2 := strandCross_mem_of_eq f ε i u v (r + s + 1 + 1 + t + 1) hf (r := r + s + 1)
    (by omega)
  have e1 : r + s + 1 + 1 + t + 1 - 1 - r = s + 2 + t := by omega
  have e2 : r + s + 1 + 1 + t + 1 - 2 - (r + s + 1) = t := by omega
  have e3 : r + s + 1 = r + 1 + s := by omega
  unfold blockDot blockCross
  rw [e1] at h1 ⊢
  rw [e2, e3] at h2 ⊢
  exact toEnd_comm h1 h2 h

/-- The crossing of two strands of a block commutes with a dot on a strand to its right. -/
theorem blockCross_comm_blockDot_of_lt (hf : f.1 = u ++ List.replicate m (ε, i) ++ v)
    {r r' : ℕ} (hrr : r + 1 < r') (hr' : r' < m) :
    blockCross f ε i u v m r * blockDot f ε i u v m r' =
      blockDot f ε i u v m r' * blockCross f ε i u v m r := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hrr
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hr'
  have h := strandCross_comm_strandDot (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) (R := R) a.as ε i u v r s t
  rw [show r + 2 + s + 1 + t = r + 1 + s + 1 + t + 1 by omega, ← hf] at h
  have h1 := strandCross_mem_of_eq f ε i u v (r + 1 + s + 1 + t + 1) hf (r := r) (by omega)
  have h2 := strandDot_mem_of_eq f ε i u v (r + 1 + s + 1 + t + 1) hf (r := r + 1 + s + 1)
    (by omega)
  have e1 : r + 1 + s + 1 + t + 1 - 2 - r = s + 1 + t := by omega
  have e2 : r + 1 + s + 1 + t + 1 - 1 - (r + 1 + s + 1) = t := by omega
  have e3 : r + 1 + s + 1 = r + 2 + s := by omega
  unfold blockDot blockCross
  rw [e1] at h1 ⊢
  rw [e2, e3] at h2 ⊢
  exact toEnd_comm h1 h2 h

/-- The dots and crossings of a block of upward strands of one colour satisfy the relations of
the nilHecke ring, in any 2-category whose relations contain the common ones. -/
theorem isNilHecke_blockUp (Q : I → I → MvPolynomial (Fin 2) k)
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (hQ0 : Q i i = 0)
    (hf : f.1 = u ++ List.replicate m (1, i) ++ v) :
    IsNilHecke (blockDot f 1 i u v m) (blockCross f 1 i u v m) m where
  dot_comm r r' hr hr' := by
    rcases lt_trichotomy r r' with h | rfl | h
    · exact blockDot_comm_of_lt f 1 i u v m hf h hr'
    · rfl
    · exact (blockDot_comm_of_lt f 1 i u v m hf h hr).symm
  cross_sq r hr := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hr
    have h := strandCross_sq_mem_ideal (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR
      a.as i u v hQ0 r t
    rw [show r + 2 + t = r + 1 + t + 1 by omega, ← hf] at h
    have h1 := strandCross_mem_of_eq f 1 i u v (r + 1 + t + 1) hf (r := r) (by omega)
    have e1 : r + 1 + t + 1 - 2 - r = t := by omega
    unfold blockCross
    rw [e1] at h1 ⊢
    rw [← toEnd_mul f h1 h1]
    exact toEnd_eq_zero_of_mem f h
  cross_comm r r' hrr hr' := blockCross_comm_of_lt f 1 i u v m hf hrr hr'
  cross_dot r r' hr hr' hne hne' := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact (blockDot_comm_blockCross_of_lt f 1 i u v m hf h hr).symm
    · exact blockCross_comm_blockDot_of_lt f 1 i u v m hf
        (lt_of_le_of_ne h (Ne.symm hne')) hr'
  cross_dot_lo r hr := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hr
    have h := strandDot_mul_strandCross_mem_ideal (regEx := regEx) (domEx := domEx)
      (codEx := codEx) Q hR a.as i u v r t
    rw [show r + 2 + t = r + 1 + t + 1 by omega, ← hf] at h
    have h1 := strandCross_mem_of_eq f 1 i u v (r + 1 + t + 1) hf (r := r) (by omega)
    have h2 := strandDot_mem_of_eq f 1 i u v (r + 1 + t + 1) hf (r := r) (by omega)
    have h3 := strandDot_mem_of_eq f 1 i u v (r + 1 + t + 1) hf (r := r + 1) (by omega)
    have e1 : r + 1 + t + 1 - 2 - r = t := by omega
    have e2 : r + 1 + t + 1 - 1 - r = 1 + t := by omega
    have e3 : r + 1 + t + 1 - 1 - (r + 1) = t := by omega
    unfold blockDot blockCross
    rw [e1] at h1 ⊢
    rw [e2] at h2 ⊢
    rw [e3] at h3 ⊢
    rw [← toEnd_mul f h2 h1, ← toEnd_mul f h1 h3, ← toEnd_one f,
      ← toEnd_add f (mul_mem_cells h1 h3) (one_mem_cells _ _)]
    exact toEnd_eq_of_sub_mem f (mul_mem_cells h2 h1) h
  dot_cross_lo r hr := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hr
    have h := strandCross_mul_strandDot_mem_ideal (regEx := regEx) (domEx := domEx)
      (codEx := codEx) Q hR a.as i u v r t
    rw [show r + 2 + t = r + 1 + t + 1 by omega, ← hf] at h
    have h1 := strandCross_mem_of_eq f 1 i u v (r + 1 + t + 1) hf (r := r) (by omega)
    have h2 := strandDot_mem_of_eq f 1 i u v (r + 1 + t + 1) hf (r := r) (by omega)
    have h3 := strandDot_mem_of_eq f 1 i u v (r + 1 + t + 1) hf (r := r + 1) (by omega)
    have e1 : r + 1 + t + 1 - 2 - r = t := by omega
    have e2 : r + 1 + t + 1 - 1 - r = 1 + t := by omega
    have e3 : r + 1 + t + 1 - 1 - (r + 1) = t := by omega
    unfold blockDot blockCross
    rw [e1] at h1 ⊢
    rw [e2] at h2 ⊢
    rw [e3] at h3 ⊢
    rw [← toEnd_mul f h1 h2, ← toEnd_mul f h3 h1, ← toEnd_one f,
      ← toEnd_add f (mul_mem_cells h3 h1) (one_mem_cells _ _)]
    exact toEnd_eq_of_sub_mem f (mul_mem_cells h1 h2) h
  braid r hr := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hr
    have h := strandCross_braid_mem_ideal (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR
      a.as i u v hQ0 r t
    rw [show r + 3 + t = r + 2 + t + 1 by omega, ← hf] at h
    have h1 := strandCross_mem_of_eq f 1 i u v (r + 2 + t + 1) hf (r := r) (by omega)
    have h2 := strandCross_mem_of_eq f 1 i u v (r + 2 + t + 1) hf (r := r + 1) (by omega)
    have e1 : r + 2 + t + 1 - 2 - r = 1 + t := by omega
    have e2 : r + 2 + t + 1 - 2 - (r + 1) = t := by omega
    unfold blockCross
    rw [e1] at h1 ⊢
    rw [e2] at h2 ⊢
    have hL := toEnd_mul f (mul_mem_cells h1 h2) h1
    have hR' := toEnd_mul f (mul_mem_cells h2 h1) h2
    rw [toEnd_mul f h1 h2, ← mul_assoc] at hL
    rw [toEnd_mul f h2 h1, ← mul_assoc] at hR'
    rw [← hL, ← hR']
    exact toEnd_eq_of_sub_mem f (mul_mem_cells (mul_mem_cells h1 h2) h1) h

/-- The staircase of dots of a block as a product of the dots of its strands. -/
theorem toEnd_stairDots (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) :
    toEnd f (stairDots k α a.as ε i m u v) = nilStair (blockDot f ε i u v m) m := by
  have hX : ∀ r r', r < m → r' < m →
      blockDot f ε i u v m r * blockDot f ε i u v m r' =
        blockDot f ε i u v m r' * blockDot f ε i u v m r := by
    intro r r' hr hr'
    rcases lt_trichotomy r r' with h | rfl | h
    · exact blockDot_comm_of_lt f ε i u v m hf h hr'
    · rfl
    · exact (blockDot_comm_of_lt f ε i u v m hf h hr).symm
  rw [nilStair_eq_prod _ m hX m le_rfl, stairDots, toEnd_list_prod]
  · rw [List.map_map]
    have h1 : (List.range m).map (toEnd f ∘ fun r =>
        strandDot k α a.as ε i (u ++ List.replicate r (ε, i))
          (List.replicate (m - 1 - r) (ε, i) ++ v) ^ (m - 1 - r)) =
        (List.range m).map fun r => blockDot f ε i u v m r ^ (m - 1 - r) := by
      refine List.map_congr_left fun r hr => ?_
      exact toEnd_pow f (strandDot_mem_of_eq f ε i u v m hf (List.mem_range.1 hr)) _
    rw [h1]
    refine prod_reverse_of_commute _ fun x hx y hy => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hy
    exact ((show Commute _ _ from hX r r' (List.mem_range.1 hr) (List.mem_range.1 hr')).pow_left
      _).pow_right _
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact pow_mem_cells (strandDot_mem_of_eq f ε i u v m hf (List.mem_range.1 hr)) _

/-- The crossing of all the strands of a block as the product of the crossings of neighbouring
strands along the reduced word of the longest permutation. -/
theorem toEnd_longCross (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) :
    toEnd f (longCross k α a.as ε i m u v) = nilLong (blockCross f ε i u v m) m := by
  have hin : ∀ j, j < m → toEnd f (((List.range j).map fun r =>
      strandCross k α a.as ε i (u ++ List.replicate r (ε, i))
        (List.replicate (m - 2 - r) (ε, i) ++ v)).prod) = nilCyc (blockCross f ε i u v m) j := by
    intro j hj
    rw [nilCyc_eq_reverse_prod, toEnd_list_prod, List.map_map]
    · rfl
    · intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      exact strandCross_mem_of_eq f ε i u v m hf (by have := List.mem_range.1 hr; omega)
  rw [nilLong_eq_prod, longCross, toEnd_list_prod]
  · rw [List.map_map, List.map_reverse, List.reverse_reverse]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    exact hin j (List.mem_range.1 hj)
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    refine list_prod_mem_cells _ fun y hy => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
    exact strandCross_mem_of_eq f ε i u v m hf (by
      have := List.mem_range.1 hr
      have := List.mem_range.1 (List.mem_reverse.1 hj)
      omega)

end BlockEnd

section BlockIdem

variable {a b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}
  (f : a ⟶ b) (ε : ℤˣ) (i : I) (u v : List (Letter I)) (m : ℕ)

/-- The 2-endomorphism given by the diagram of the idempotent of a block, in terms of the dots
and crossings of its strands. -/
theorem toEnd_blockIdem (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) :
    toEnd f (blockIdem k α a.as ε i m u v) =
      (if ε = 1 then (1 : k) else (-1) ^ m.choose 2) •
        (nilStair (blockDot f ε i u v m) m * nilLong (blockCross f ε i u v m) m) := by
  have hL : longCross k α a.as ε i m u v ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
    rw [hf]; exact longCross_mem_cells _ _ _ _ _ _
  have hS : stairDots k α a.as ε i m u v ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
    rw [hf]; exact stairDots_mem_cells _ _ _ _ _ _
  rw [blockIdem, toEnd_smul f _ (mul_mem_cells hL hS), toEnd_mul f hL hS,
    toEnd_stairDots f ε i u v m hf, toEnd_longCross f ε i u v m hf]

/-- The diagram of the idempotent of a block is a span of diagrams from the word of `f` to
itself. -/
theorem blockIdem_mem_of_eq (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) :
    blockIdem k α a.as ε i m u v ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
  rw [hf]; exact blockIdem_mem_cells _ _ _ _ _ _

/-- The diagram of the idempotent of a block is an idempotent up to the relations as soon as
the 2-endomorphism it gives is an idempotent. -/
theorem blockIdem_sq_sub_mem_ideal (hf : f.1 = u ++ List.replicate m (ε, i) ++ v)
    (h : toEnd f (blockIdem k α a.as ε i m u v) * toEnd f (blockIdem k α a.as ε i m u v) =
      toEnd f (blockIdem k α a.as ε i m u v)) :
    blockIdem k α a.as ε i m u v * blockIdem k α a.as ε i m u v - blockIdem k α a.as ε i m u v ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a.as f.1 f.1 := by
  have hB := blockIdem_mem_of_eq f ε i u v m hf
  rw [← toEnd_mul f hB hB, toEnd_of_mem f hB, toEnd_of_mem f (mul_mem_cells hB hB)] at h
  exact cell_eq_cell_iff.1 h

/-- The idempotent of a block of upward strands is an idempotent, in any 2-category whose
relations contain the common ones. -/
theorem toEnd_blockIdem_up_mul_self (Q : I → I → MvPolynomial (Fin 2) k)
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (hQ0 : Q i i = 0)
    (hf : f.1 = u ++ List.replicate m (1, i) ++ v) :
    toEnd f (blockIdem k α a.as 1 i m u v) * toEnd f (blockIdem k α a.as 1 i m u v) =
      toEnd f (blockIdem k α a.as 1 i m u v) := by
  rw [toEnd_blockIdem f 1 i u v m hf, if_pos rfl, one_smul]
  exact (isNilHecke_blockUp f i u v m Q hR hQ0 hf).stair_mul_long_mul_self le_rfl

end BlockIdem

end KacMoody
