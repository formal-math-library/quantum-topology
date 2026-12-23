/-
Rouquier's category `B` and the quiver Hecke algebras: the idempotent `b_n` on a block of
strands of one colour inside a word.
-/
import Canon.Lemmas.KacMoody.HalfKLRCorner
import Canon.Lemmas.KLR.NilIdempotent

/-!
# Blocks of strands of one colour inside a word of `B`

The comparison `KacMoody.preKLR` of the diagrams of Rouquier's category `B` with the opposite
of the quiver Hecke algebra `R(ν)` sends a product of diagrams to the product in the same
order. For a word `w = u s^q v` with the letters of `ν`, the staircase of dots and the longest
crossing of the `q` strands of colour `s`, drawn between `u` and `v`, go to the staircase
`KLRAlgebra.nilStair` and the longest word `KLRAlgebra.nilLong` in the dots and the crossings
of `R(ν)` at the places `u.length, …, u.length + q - 1`, cut by the idempotent of `w`
(`KacMoody.preKLR_whisk_halfStair_mul`, `KacMoody.preKLR_whisk_halfLong_mul`).

The last section restates the bijection between the arrows of `B` and the corners of `R(ν)`
for the opposite algebra: `KacMoody.exists_op_halfKLR_eq`, `KacMoody.op_halfKLR_injective`.
-/

universe u w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody

open KLRAlgebra MulOpposite

section Cut

variable {I : Type u} {k : Type w} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
  {ν : Multiset I} {e : (KLRAlgebra Q ν)ᵐᵒᵖ}

/-- If the elements of two spans of diagrams, followed by `e`, are `e` followed by `g` and by
`g'`, then the element of their product followed by `e` is `e` followed by `g * g'`. -/
theorem preKLR_mul_mul {m m' : PreCell k I (HalfGen I)} {g g' : (KLRAlgebra Q ν)ᵐᵒᵖ}
    (h : preKLR Q ν m * e = e * g) (h' : preKLR Q ν m' * e = e * g') :
    preKLR Q ν (m * m') * e = e * (g * g') := by
  rw [map_mul, mul_assoc, h', ← mul_assoc, h, mul_assoc]

/-- If the element of a span of diagrams followed by `e` is `e` followed by `g`, then the
element of its `n`-th power followed by `e` is `e` followed by `g ^ n`. -/
theorem preKLR_pow_mul {m : PreCell k I (HalfGen I)} {g : (KLRAlgebra Q ν)ᵐᵒᵖ}
    (h : preKLR Q ν m * e = e * g) (n : ℕ) : preKLR Q ν (m ^ n) * e = e * g ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact preKLR_mul_mul ih h

/-- If the elements of the spans of diagrams `M i`, followed by `e`, are `e` followed by `G i`,
then the element of the product of the `M i` followed by `e` is `e` followed by the product of
the `G i`. -/
theorem preKLR_list_prod_mul {ι : Type*} (l : List ι) (M : ι → PreCell k I (HalfGen I))
    (G : ι → (KLRAlgebra Q ν)ᵐᵒᵖ) (h : ∀ i ∈ l, preKLR Q ν (M i) * e = e * G i) :
    preKLR Q ν (l.map M).prod * e = e * (l.map G).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    exact preKLR_mul_mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

end Cut

section Block

variable {I : Type u} {k : Type w} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
  {ν : Multiset I} {w : List I} (h : (w : Multiset I) = ν)

include h

/-- The element of a dot on the strand after the word `u` of a word `w`, followed by the
idempotent of `w`, is this idempotent followed by the dot `x_{u.length}`. -/
theorem preKLR_halfDot_mul {u v : List I} {s : I} (hw : u ++ s :: v = w) :
    preKLR Q ν (halfDot k u s v) * op (wordIdem Q ν w) =
      op (wordIdem Q ν w) * op (dotAt Q ν u.length) := by
  have hb : u.length < Multiset.card ν := by
    rw [card_of_word h, ← hw]
    simp
  rw [halfDot, preKLR_ι, layerKLR_dot h hw ⟨u.length, hb⟩ rfl, wordIdem_of_eq h,
    dotAt_of_lt Q hb, ← op_mul, ← op_mul, idem_mul_dot, dotSum_mul_idem]

/-- The element of a crossing of two strands of one colour after the word `u` of a word `w`,
followed by the idempotent of `w`, is this idempotent followed by the crossing
`τ_{u.length}`. -/
theorem preKLR_halfCross_mul {u v : List I} {s : I} (hw : u ++ s :: s :: v = w) :
    preKLR Q ν (halfCross k u s s v) * op (wordIdem Q ν w) =
      op (wordIdem Q ν w) * op (crossAt Q ν u.length) := by
  subst hw
  have ha : u.length < Multiset.card ν - 1 := length_lt_card_sub_one h
  have hs : (Seq.ofWord _ h).swap ⟨u.length, ha⟩ = Seq.ofWord _ h :=
    Seq.swap_eq_self (by rw [Seq.ofWord_lo h _ rfl, Seq.ofWord_hi h _ rfl])
  have h1 := idem_mul_cross Q ⟨u.length, ha⟩ (Seq.ofWord _ h)
  rw [hs] at h1
  rw [halfCross, preKLR_ι, layerKLR_cross h rfl ⟨u.length, ha⟩ rfl, wordIdem_of_eq h,
    crossAt_of_lt Q ha, ← op_mul, ← op_mul, crossSum_mul_idem, h1]

/-- For a word `w = u s^q v`, the element of the staircase of dots on the `q` strands of colour
`s`, followed by the idempotent of `w`, is this idempotent followed by the staircase of the
dots `x_{u.length}, x_{u.length + 1}, …`. -/
theorem preKLR_whisk_halfStair_mul {u v : List I} {s : I} {q : ℕ}
    (hw : u ++ List.replicate q s ++ v = w) :
    preKLR Q ν (whisk k u v (halfStair k s q)) * op (wordIdem Q ν w) =
      op (wordIdem Q ν w) * nilStair (fun a => op (dotAt Q ν (u.length + a))) q := by
  have hc : Multiset.card ν = u.length + q + v.length := by
    rw [card_of_word h, ← hw]
    simp [add_assoc]
  have hcomm : ∀ a b, a < q → b < q →
      op (dotAt Q ν (u.length + a)) * op (dotAt Q ν (u.length + b)) =
        op (dotAt Q ν (u.length + b)) * op (dotAt Q ν (u.length + a)) := by
    intro a b ha hb
    rw [dotAt_of_lt Q (show u.length + a < Multiset.card ν by omega),
      dotAt_of_lt Q (show u.length + b < Multiset.card ν by omega), ← op_mul, ← op_mul,
      dotSum_comm]
  rw [nilStair_eq_prod _ q hcomm q le_rfl, halfStair, map_list_prod, List.map_map]
  refine preKLR_list_prod_mul _ _ _ fun r hr => ?_
  have hr' := List.mem_range.1 hr
  rw [Function.comp_apply, map_pow]
  refine preKLR_pow_mul ?_ _
  have hw' : (u ++ List.replicate r s) ++ s :: (List.replicate (q - 1 - r) s ++ v) = w := by
    rw [← hw]
    have e : List.replicate q s = List.replicate r s ++ s :: List.replicate (q - 1 - r) s := by
      rw [← List.replicate_succ, ← List.replicate_add]
      congr 1
      omega
    rw [e]
    simp
  have h2 := preKLR_halfDot_mul (Q := Q) h hw'
  rw [List.length_append, List.length_replicate] at h2
  rw [halfDot, whisk_ι]
  exact h2

/-- For a word `w = u s^q v`, the element of the crossing of all the `q` strands of colour `s`,
followed by the idempotent of `w`, is this idempotent followed by the longest word in the
crossings `τ_{u.length}, τ_{u.length + 1}, …`. -/
theorem preKLR_whisk_halfLong_mul {u v : List I} {s : I} {q : ℕ}
    (hw : u ++ List.replicate q s ++ v = w) :
    preKLR Q ν (whisk k u v (halfLong k s q)) * op (wordIdem Q ν w) =
      op (wordIdem Q ν w) * nilLong (fun a => op (crossAt Q ν (u.length + a))) q := by
  rw [nilLong_eq_prod, halfLong, map_list_prod, List.map_map]
  refine preKLR_list_prod_mul _ _ _ fun j hj => ?_
  have hj' := List.mem_range.1 hj
  rw [Function.comp_apply, nilCyc_eq_prod, map_list_prod, List.map_map]
  refine preKLR_list_prod_mul _ _ _ fun r hr => ?_
  have hr' := List.mem_range.1 hr
  have hw' : (u ++ List.replicate (j - 1 - r) s) ++
      s :: s :: (List.replicate (q - 1 - (j - r)) s ++ v) = w := by
    rw [← hw]
    have e : List.replicate q s =
        List.replicate (j - 1 - r) s ++ s :: s :: List.replicate (q - 1 - (j - r)) s := by
      rw [← List.replicate_succ, ← List.replicate_succ, ← List.replicate_add]
      congr 1
      omega
    rw [e]
    simp
  have h2 := preKLR_halfCross_mul (Q := Q) h hw'
  rw [List.length_append, List.length_replicate] at h2
  rw [Function.comp_apply, halfCross, whisk_ι]
  exact h2

end Block

section Corner

variable {I : Type u} {k : Type w} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
  {ν : Multiset I}
  {f g h : (PresentedBicategory.mk () : PresentedBicategory k
    (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
    fun _ x y => halfRel k Q x y) ⟶ PresentedBicategory.mk ()}

/-- The comparison of the arrows of `B` between two words with the letters of `ν` with the
opposite of `R(ν)` is injective. -/
theorem op_halfKLR_injective (hf : (f.1 : Multiset I) = ν) (hg : (g.1 : Multiset I) = ν) :
    Function.Injective fun η : f ⟶ g => op (halfKLR Q ν f g η) :=
  op_injective.comp (homKLR_injective hf hg)

/-- Every element of the opposite of `R(ν)` that begins with the idempotent of a word `f` and
ends in the idempotent of a word `g`, both with the letters of `ν`, is the element of an arrow
of `B` from `f` to `g`. -/
theorem exists_op_halfKLR_eq (hf : (f.1 : Multiset I) = ν) (hg : (g.1 : Multiset I) = ν)
    (x : (KLRAlgebra Q ν)ᵐᵒᵖ) (h1 : op (wordIdem Q ν f.1) * x = x)
    (h2 : x * op (wordIdem Q ν g.1) = x) : ∃ η : f ⟶ g, op (halfKLR Q ν f g η) = x := by
  obtain ⟨η, hη⟩ := exists_homKLR_eq hf hg (unop x)
  refine ⟨η, ?_⟩
  change op (homKLR Q ν f.1 g.1 η) = x
  rw [hη, op_mul, op_mul, op_unop, h2, h1]

/-- The comparison with the opposite of `R(ν)` sends a composite of arrows of `B` to the
product in the same order. -/
theorem op_halfKLR_comp (η : f ⟶ g) (θ : g ⟶ h) :
    op (halfKLR Q ν f h (η ≫ θ)) = op (halfKLR Q ν f g η) * op (halfKLR Q ν g h θ) := by
  rw [halfKLR_comp, op_mul]

/-- The comparison with the opposite of `R(ν)` sends a sum of arrows of `B` to the sum. -/
theorem op_halfKLR_add (η θ : f ⟶ g) :
    op (halfKLR Q ν f g (η + θ)) = op (halfKLR Q ν f g η) + op (halfKLR Q ν f g θ) := by
  rw [map_add, op_add]

variable (Q ν f g) in
/-- The comparison with the opposite of `R(ν)` sends the zero arrow of `B` to zero. -/
theorem op_halfKLR_zero : op (halfKLR Q ν f g 0) = 0 := by
  rw [map_zero, op_zero]

/-- The comparison with the opposite of `R(ν)` sends the class of a span of diagrams to its
element followed by the idempotent of the target word. -/
theorem op_halfKLR_cell {m : PreCell k I (HalfGen I)}
    (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () f.1 g.1) :
    op (halfKLR Q ν f g (cell f g m hm)) = preKLR Q ν m * op (wordIdem Q ν g.1) := by
  rw [halfKLR_cell, op_mul]
  rfl

end Corner

end KacMoody
