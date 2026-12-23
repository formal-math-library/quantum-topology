/-
Comparison of Rouquier's monoidal category of quiver Hecke algebras with the quiver Hecke
algebras.
-/
import Canon.Lemmas.KacMoody.HalfCartan
import Canon.Lemmas.KLR.BraidCorrection

/-!
# The category `B` and the quiver Hecke algebras: lemmas

Rouquier's category `B` is compared with the quiver Hecke algebras `R(ν) = KLRAlgebra Q ν`:
the arrows of `B` between two words with the letters of `ν` map to `R(ν)`, the identity of the
word `w` going to the idempotent `1_w`, a dot or a crossing between two words to the generator
`x_{a,w}` or `τ_{a,w}` at the corresponding strand, and a composite to the product.

## Main definitions and results

* `KLRAlgebra.Seq.ofWord`: the sequence of `Seq ν` of a word with the letters of `ν`.
* `KacMoody.layerKLR`, `KacMoody.diagKLR`: the element of `R(ν)` of a layer and of a span of
  diagrams of `B`.
* `KacMoody.wordIdem_mul_diagKLR_eq_zero`: the relations of `B` hold in `R(ν)`.
* `KacMoody.halfKLR`: the linear maps from the arrows of `B` to `R(ν)`, with
  `KacMoody.halfKLR_id`, `KacMoody.halfKLR_comp`, `KacMoody.halfKLR_dot` and
  `KacMoody.halfKLR_cross`.
* `KacMoody.halfId_edge_ne_zero`: for two colours joined by an edge the identity of
  `E_0 E_1 E_0` is not zero, and `KacMoody.halfCross_braid_sub_of_adj`: there the two ways of
  crossing the three strands differ by this identity.
* `KacMoody.halfDot_edge_ne`: for two colours joined by an edge and `2 ≠ 0` in `k`, the dots on
  the first and on the third strand of `E_0 E_1 E_0` are different.

## Conventions

A product of diagrams of `B` is read from its first factor to its last, and a product in `R(ν)`
from its last factor to its first: the comparison reverses the order of the factors, and is
built as an algebra map to the opposite of `R(ν)`.
-/

universe u w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KLRAlgebra

variable {I : Type u} {ν : Multiset I}

/-- A word with the letters of `ν` has as many letters as `ν`. -/
theorem card_of_word {w : List I} (h : (w : Multiset I) = ν) : Multiset.card ν = w.length := by
  rw [← h]
  rfl

/-- The sequence of `Seq ν` with the letters of a word `w` whose letters are those of `ν`. -/
def Seq.ofWord (w : List I) (h : (w : Multiset I) = ν) : Seq ν :=
  ⟨fun a => w[a.1]'(lt_of_lt_of_eq a.2 (card_of_word h)), by
    subst h
    exact (Fin.univ_val_map (fun a : Fin w.length => w[a.1])).trans
      (congrArg _ List.ofFn_getElem)⟩

/-- The letter of the sequence of a word at the position after a prefix `u`. -/
theorem Seq.ofWord_apply {w : List I} (h : (w : Multiset I) = ν) {u v : List I} {s : I}
    (hw : u ++ s :: v = w) (b : Fin (Multiset.card ν)) (hb : b.1 = u.length) :
    Seq.ofWord w h b = s := by
  subst hw
  change (u ++ s :: v)[b.1]'_ = s
  simp [hb]

/-- Exchanging two neighbouring letters of a word does not change its letters. -/
theorem coe_swap_mid {u v : List I} {s t : I} {w w' : List I} (hw : u ++ s :: t :: v = w)
    (hw' : u ++ t :: s :: v = w') (h : (w : Multiset I) = ν) : (w' : Multiset I) = ν := by
  subst hw hw' h
  exact Multiset.coe_eq_coe.2 (List.Perm.append_left u (List.Perm.swap s t v))

/-- The sequence of a word with two neighbouring letters exchanged. -/
theorem Seq.ofWord_swap {w w' : List I} (h : (w : Multiset I) = ν) (h' : (w' : Multiset I) = ν)
    {u v : List I} {s t : I} (hw : u ++ s :: t :: v = w) (hw' : u ++ t :: s :: v = w')
    (a : Fin (Multiset.card ν - 1)) (ha : a.1 = u.length) :
    (Seq.ofWord w h).swap a = Seq.ofWord w' h' := by
  subst hw hw'
  have hc := card_of_word h
  simp only [List.length_append, List.length_cons] at hc
  ext b
  rw [Seq.swap_apply]
  by_cases h1 : b = lo a
  · subst h1
    rw [Equiv.swap_apply_left, Seq.ofWord_apply h (u := u ++ [s]) (v := v) (s := t) (by simp)
        (hi a) (by simp [ha]),
      Seq.ofWord_apply h' (u := u) (v := s :: v) (s := t) rfl (lo a) ha]
  by_cases h2 : b = hi a
  · subst h2
    rw [Equiv.swap_apply_right, Seq.ofWord_apply h (u := u) (v := t :: v) (s := s) rfl (lo a) ha,
      Seq.ofWord_apply h' (u := u ++ [t]) (v := v) (s := s) (by simp) (hi a) (by simp [ha])]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hb1 : b.1 ≠ u.length := fun e => h1 (Fin.ext (by rw [lo_val, ha, e]))
  have hb2 : b.1 ≠ u.length + 1 := fun e => h2 (Fin.ext (by rw [hi_val, ha, e]))
  change (u ++ s :: t :: v)[b.1]'_ = (u ++ t :: s :: v)[b.1]'_
  rcases lt_or_gt_of_ne hb1 with hlt | hgt
  · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
  · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    obtain ⟨n, hn⟩ : ∃ n, b.1 - u.length = n + 2 := ⟨b.1 - u.length - 2, by omega⟩
    simp [hn]

/-- The first of two neighbouring letters of a word with the letters of `ν` stands at a position
of `Fin (Multiset.card ν - 1)`. -/
theorem length_lt_card_sub_one {u v : List I} {s t : I}
    (h : ((u ++ s :: t :: v : List I) : Multiset I) = ν) : u.length < Multiset.card ν - 1 := by
  rw [card_of_word h]
  simp

/-- The second of three neighbouring letters of a word with the letters of `ν` stands at a
position of `Fin (Multiset.card ν - 1)`. -/
theorem length_succ_lt_card_sub_one {u v : List I} {s t r : I}
    (h : ((u ++ s :: t :: r :: v : List I) : Multiset I) = ν) :
    u.length + 1 < Multiset.card ν - 1 := by
  rw [card_of_word h]
  simp

/-- The first of two neighbouring letters of the sequence of a word. -/
theorem Seq.ofWord_lo {u v : List I} {s t : I}
    (h : ((u ++ s :: t :: v : List I) : Multiset I) = ν) (a : Fin (Multiset.card ν - 1))
    (ha : a.1 = u.length) : Seq.ofWord _ h (lo a) = s :=
  Seq.ofWord_apply h rfl (lo a) ha

/-- The second of two neighbouring letters of the sequence of a word. -/
theorem Seq.ofWord_hi {u v : List I} {s t : I}
    (h : ((u ++ s :: t :: v : List I) : Multiset I) = ν) (a : Fin (Multiset.card ν - 1))
    (ha : a.1 = u.length) : Seq.ofWord _ h (hi a) = t :=
  Seq.ofWord_apply h (u := u ++ [s]) (v := v) (s := t) (by simp) (hi a) (by simp [ha])

/-- The third of three neighbouring letters of the sequence of a word. -/
theorem Seq.ofWord_hi_succ {u v : List I} {s t r : I}
    (h : ((u ++ s :: t :: r :: v : List I) : Multiset I) = ν) (b : Fin (Multiset.card ν - 1))
    (hb : b.1 = u.length + 1) : Seq.ofWord _ h (hi b) = r :=
  Seq.ofWord_apply h (u := u ++ [s, t]) (v := v) (s := r) (by simp) (hi b) (by simp [hb])

/-- The word of a sequence of `Seq ν` has the letters of `ν`. -/
theorem Seq.coe_ofFn (i : Seq ν) : ((List.ofFn i.1 : List I) : Multiset I) = ν :=
  (Fin.univ_val_map i.1).symm.trans i.2

/-- A sequence of `Seq ν` is the sequence of its word. -/
theorem Seq.ofWord_ofFn (i : Seq ν) : Seq.ofWord (List.ofFn i.1) i.coe_ofFn = i := by
  ext a
  change (List.ofFn i.1)[a.1]'_ = i a
  rw [List.getElem_ofFn]

end KLRAlgebra

namespace KacMoody

open KLRAlgebra MulOpposite

section Elements

variable {I : Type u} {k : Type w} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (ν : Multiset I)

/-- The idempotent of `R(ν)` of a word `w`: it is `1_w` if the letters of `w` are those of `ν`,
and zero otherwise. -/
noncomputable def wordIdem (w : List I) : KLRAlgebra Q ν :=
  open Classical in
  if h : (w : Multiset I) = ν then idem Q (Seq.ofWord w h) else 0

/-- The element of `R(ν)` of a layer of a diagram of `B`: a dot between the words `u` and `v`
is the dot on the strand number `u.length` of the sequence of the word of the layer, a crossing
between `u` and `v` is the crossing of the strands number `u.length` and `u.length + 1`, and a
layer whose word does not have the letters of `ν` is zero. -/
noncomputable def layerKLR : Layer I (HalfGen I) → KLRAlgebra Q ν
  | (u, (s, none), v) =>
    open Classical in
    if h : ((u ++ s :: v : List I) : Multiset I) = ν then
      dot Q ⟨u.length, by rw [card_of_word h]; simp⟩ (Seq.ofWord _ h)
    else 0
  | (u, (s, some t), v) =>
    open Classical in
    if h : ((u ++ s :: t :: v : List I) : Multiset I) = ν then
      cross Q ⟨u.length, by rw [card_of_word h]; simp⟩ (Seq.ofWord _ h)
    else 0

/-- The comparison of the diagrams of `B` with `R(ν)`: the algebra map from the free algebra on
the layers to the opposite of `R(ν)` given by `KacMoody.layerKLR`. The opposite algebra appears
because a product of diagrams is read from the first factor to the last, and a product in
`R(ν)` from the last factor to the first. -/
noncomputable def preKLR : PreCell k I (HalfGen I) →ₐ[k] (KLRAlgebra Q ν)ᵐᵒᵖ :=
  FreeAlgebra.lift k fun l => op (layerKLR Q ν l)

/-- The element of `R(ν)` of a span of diagrams of `B`: the product of the elements
`KacMoody.layerKLR` of its layers, the first layer on the right. -/
noncomputable def diagKLR (m : PreCell k I (HalfGen I)) : KLRAlgebra Q ν :=
  unop (preKLR Q ν m)

variable {Q ν}

/-- If the letters of `w` are those of `ν`, the idempotent of `w` is that of its sequence. -/
theorem wordIdem_of_eq {w : List I} (h : (w : Multiset I) = ν) :
    wordIdem Q ν w = idem Q (Seq.ofWord w h) :=
  dif_pos h

/-- If the letters of `w` are not those of `ν`, the idempotent of `w` is zero. -/
theorem wordIdem_of_ne {w : List I} (h : (w : Multiset I) ≠ ν) : wordIdem Q ν w = 0 :=
  dif_neg h

/-- The element `wordIdem Q ν w` is idempotent. -/
theorem wordIdem_mul_self (w : List I) : wordIdem Q ν w * wordIdem Q ν w = wordIdem Q ν w := by
  by_cases h : (w : Multiset I) = ν
  · rw [wordIdem_of_eq h, idem_mul_idem]
  · rw [wordIdem_of_ne h, mul_zero]

/-- The element of a dot after the prefix `u` is the dot on the strand number `u.length`. -/
theorem layerKLR_dot {w : List I} (h : (w : Multiset I) = ν) {u v : List I} {s : I}
    (hw : u ++ s :: v = w) (b : Fin (Multiset.card ν)) (hb : b.1 = u.length) :
    layerKLR Q ν (u, (s, none), v) = dot Q b (Seq.ofWord w h) := by
  subst hw
  obtain rfl : b = ⟨u.length, by rw [card_of_word h]; simp⟩ := Fin.ext hb
  exact dif_pos h

/-- The element of a crossing after the prefix `u` is the crossing of the strands number `u.length`
and `u.length + 1`. -/
theorem layerKLR_cross {w : List I} (h : (w : Multiset I) = ν) {u v : List I} {s t : I}
    (hw : u ++ s :: t :: v = w) (a : Fin (Multiset.card ν - 1)) (ha : a.1 = u.length) :
    layerKLR Q ν (u, (s, some t), v) = cross Q a (Seq.ofWord w h) := by
  subst hw
  obtain rfl : a = ⟨u.length, by rw [card_of_word h]; simp⟩ := Fin.ext ha
  exact dif_pos h

/-- The element of a dot is zero if the letters of its word are not those of `ν`. -/
theorem layerKLR_dot_of_ne {u v : List I} {s : I}
    (h : ((u ++ s :: v : List I) : Multiset I) ≠ ν) : layerKLR Q ν (u, (s, none), v) = 0 :=
  dif_neg h

/-- The element of a crossing is zero if the letters of its word are not those of `ν`. -/
theorem layerKLR_cross_of_ne {u v : List I} {s t : I}
    (h : ((u ++ s :: t :: v : List I) : Multiset I) ≠ ν) :
    layerKLR Q ν (u, (s, some t), v) = 0 :=
  dif_neg h

/-- The comparison of diagrams on a single layer. -/
@[simp]
theorem preKLR_ι (l : Layer I (HalfGen I)) :
    preKLR Q ν (FreeAlgebra.ι k l) = op (layerKLR Q ν l) := by
  simp [preKLR]

/-- A layer starts at the idempotent of its source word and ends at the idempotent of its
target word. -/
theorem layerKLR_corner (l : Layer I (HalfGen I)) :
    wordIdem Q ν (l.1 ++ HalfGen.cod l.2.1 ++ l.2.2) * layerKLR Q ν l = layerKLR Q ν l ∧
      layerKLR Q ν l * wordIdem Q ν (l.1 ++ HalfGen.dom l.2.1 ++ l.2.2) = layerKLR Q ν l := by
  obtain ⟨u, ⟨s, (_ | t)⟩, v⟩ := l
  · change wordIdem Q ν (u ++ [s] ++ v) * _ = _ ∧ _ * wordIdem Q ν (u ++ [s] ++ v) = _
    have e : u ++ [s] ++ v = u ++ s :: v := by simp
    rw [e]
    by_cases h : ((u ++ s :: v : List I) : Multiset I) = ν
    · rw [wordIdem_of_eq h, layerKLR_dot h rfl ⟨u.length, by rw [card_of_word h]; simp⟩ rfl,
        idem_mul_dot, dot_mul_idem]
      exact ⟨rfl, rfl⟩
    · rw [wordIdem_of_ne h, layerKLR_dot_of_ne h, mul_zero]
      exact ⟨rfl, rfl⟩
  · change wordIdem Q ν (u ++ [t, s] ++ v) * _ = _ ∧ _ * wordIdem Q ν (u ++ [s, t] ++ v) = _
    have e : u ++ [s, t] ++ v = u ++ s :: t :: v := by simp
    have e' : u ++ [t, s] ++ v = u ++ t :: s :: v := by simp
    rw [e, e']
    by_cases h : ((u ++ s :: t :: v : List I) : Multiset I) = ν
    · have h' := coe_swap_mid (u := u) (v := v) rfl rfl h
      have ha : u.length < Multiset.card ν - 1 := by rw [card_of_word h]; simp
      rw [wordIdem_of_eq h, wordIdem_of_eq h', layerKLR_cross h rfl ⟨u.length, ha⟩ rfl,
        ← Seq.ofWord_swap h h' rfl rfl ⟨u.length, ha⟩ rfl, idem_mul_cross, cross_mul_idem]
      exact ⟨rfl, rfl⟩
    · rw [wordIdem_of_ne h, layerKLR_cross_of_ne h, mul_zero, zero_mul]
      exact ⟨rfl, rfl⟩

/-- The empty diagram goes to one. -/
@[simp]
theorem diagKLR_one : diagKLR Q ν (1 : PreCell k I (HalfGen I)) = 1 := by
  simp [diagKLR]

/-- The span zero goes to zero. -/
@[simp]
theorem diagKLR_zero : diagKLR Q ν (0 : PreCell k I (HalfGen I)) = 0 := by
  simp [diagKLR]

/-- A product of diagrams goes to the product of their elements in the opposite order. -/
theorem diagKLR_mul (m n : PreCell k I (HalfGen I)) :
    diagKLR Q ν (m * n) = diagKLR Q ν n * diagKLR Q ν m := by
  simp [diagKLR]

/-- The element of a sum of diagrams is the sum of their elements. -/
theorem diagKLR_add (m n : PreCell k I (HalfGen I)) :
    diagKLR Q ν (m + n) = diagKLR Q ν m + diagKLR Q ν n := by
  simp [diagKLR]

/-- The element of a difference of diagrams is the difference of their elements. -/
theorem diagKLR_sub (m n : PreCell k I (HalfGen I)) :
    diagKLR Q ν (m - n) = diagKLR Q ν m - diagKLR Q ν n := by
  simp [diagKLR]

/-- The element of a multiple of a diagram is the multiple of its element. -/
theorem diagKLR_smul (c : k) (m : PreCell k I (HalfGen I)) :
    diagKLR Q ν (c • m) = c • diagKLR Q ν m := by
  simp [diagKLR]

/-- The element of a diagram with a single layer is that of the layer. -/
theorem diagKLR_ι (l : Layer I (HalfGen I)) :
    diagKLR Q ν (FreeAlgebra.ι k l) = layerKLR Q ν l := by
  simp [diagKLR]

/-- The element of the diagram that consists of one dot. -/
theorem diagKLR_dot {x : List I} (h : (x : Multiset I) = ν) {u v : List I} {s : I}
    (hx : u ++ s :: v = x) (b : Fin (Multiset.card ν)) (hb : b.1 = u.length) :
    diagKLR Q ν (FreeAlgebra.ι k (u, (s, none), v)) = dot Q b (Seq.ofWord x h) :=
  (diagKLR_ι _).trans (layerKLR_dot h hx b hb)

/-- The element of the diagram that consists of one crossing. -/
theorem diagKLR_cross {x : List I} (h : (x : Multiset I) = ν) {u v : List I} {s t : I}
    (hx : u ++ s :: t :: v = x) (a : Fin (Multiset.card ν - 1)) (ha : a.1 = u.length) :
    diagKLR Q ν (FreeAlgebra.ι k (u, (s, some t), v)) = cross Q a (Seq.ofWord x h) :=
  (diagKLR_ι _).trans (layerKLR_cross h hx a ha)

/-- A dot on a word whose letters are not those of `ν` goes to zero. -/
theorem diagKLR_dot_of_ne {x : List I} (h : (x : Multiset I) ≠ ν) {u v : List I} {s : I}
    (hx : u ++ s :: v = x) : diagKLR Q ν (FreeAlgebra.ι k (u, (s, none), v)) = 0 := by
  subst hx
  exact (diagKLR_ι _).trans (layerKLR_dot_of_ne h)

/-- A crossing on a word whose letters are not those of `ν` goes to zero. -/
theorem diagKLR_cross_of_ne {x : List I} (h : (x : Multiset I) ≠ ν) {u v : List I} {s t : I}
    (hx : u ++ s :: t :: v = x) : diagKLR Q ν (FreeAlgebra.ι k (u, (s, some t), v)) = 0 := by
  subst hx
  exact (diagKLR_ι _).trans (layerKLR_cross_of_ne h)

/-- The comparison commutes with the evaluation of a polynomial at two diagrams whose elements
commute. -/
theorem diagKLR_evalTwo (p : MvPolynomial (Fin 2) k) (x y : PreCell k I (HalfGen I))
    (hxy : Commute (diagKLR Q ν x) (diagKLR Q ν y)) :
    diagKLR Q ν (evalTwo p 1 x y) = evalTwo p 1 (diagKLR Q ν x) (diagKLR Q ν y) := by
  have e : preKLR Q ν (evalTwo p 1 x y) =
      op (evalTwo p 1 (unop (preKLR Q ν x)) (unop (preKLR Q ν y))) := by
    rw [map_evalTwo, map_one]
    exact evalTwo_op p (Commute.one_left _) (Commute.one_left _) hxy
  exact congrArg unop e

/-- The comparison commutes with the divided difference of a polynomial at diagrams whose elements
commute. -/
theorem diagKLR_divDiff (p : MvPolynomial (Fin 2) k) (x y z : PreCell k I (HalfGen I))
    (hxy : Commute (diagKLR Q ν x) (diagKLR Q ν y))
    (hxz : Commute (diagKLR Q ν x) (diagKLR Q ν z))
    (hzy : Commute (diagKLR Q ν z) (diagKLR Q ν y)) :
    diagKLR Q ν (divDiff p 1 x y z) =
      divDiff p 1 (diagKLR Q ν x) (diagKLR Q ν y) (diagKLR Q ν z) := by
  have e : preKLR Q ν (divDiff p 1 x y z) =
      op (divDiff p 1 (unop (preKLR Q ν x)) (unop (preKLR Q ν y)) (unop (preKLR Q ν z))) := by
    rw [map_divDiff, map_one]
    exact divDiff_op p (Commute.one_left _) (Commute.one_left _) (Commute.one_left _) hxy hxz hzy
  exact congrArg unop e

/-- A span of diagrams from the word `x` to the word `y` goes, in `R(ν)`, from the idempotent
of `x` to the idempotent of `y`. -/
theorem wordIdem_mul_diagKLR {x y : List I} {m : PreCell k I (HalfGen I)}
    (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () x y) :
    wordIdem Q ν y * diagKLR Q ν m = diagKLR Q ν m * wordIdem Q ν x := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction d generalizing x with
    | nil =>
      rw [isDiag_nil_iff] at hd
      subst hd
      simp
    | cons l d ih =>
      obtain ⟨-, -, rfl, h4⟩ := hd
      rw [List.map_cons, List.prod_cons, diagKLR_mul, ← mul_assoc, ih h4, diagKLR_ι, mul_assoc,
        (layerKLR_corner l).1, mul_assoc, (layerKLR_corner l).2]
  | zero => simp
  | add m m' _ _ ih ih' => rw [diagKLR_add, mul_add, add_mul, ih, ih']
  | smul c m _ ih => rw [diagKLR_smul, mul_smul_comm, smul_mul_assoc, ih]

end Elements

section Relations

variable {I : Type u} {k : Type w} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
  {ν : Multiset I}

section TwoStrands

variable {u v : List I} {s t : I} (h : ((u ++ s :: t :: v : List I) : Multiset I) = ν)
  (a : Fin (Multiset.card ν - 1)) (ha : a.1 = u.length)

include ha

/-- The crossing of the letters `s` and `t` that follow the prefix `u`. -/
theorem diagKLR_cross_two :
    diagKLR Q ν (FreeAlgebra.ι k (u, (s, some t), v)) = cross Q a (Seq.ofWord _ h) :=
  diagKLR_cross h rfl a ha

/-- The crossing of the same letters after their exchange. -/
theorem diagKLR_cross_two_swap :
    diagKLR Q ν (FreeAlgebra.ι k (u, (t, some s), v)) =
      cross Q a ((Seq.ofWord _ h).swap a) := by
  have h' := coe_swap_mid (u := u) (v := v) rfl rfl h
  rw [Seq.ofWord_swap h h' rfl rfl a ha]
  exact diagKLR_cross h' rfl a ha

/-- The dot on the first of the two letters. -/
theorem diagKLR_dot_lo :
    diagKLR Q ν (FreeAlgebra.ι k (u, (s, none), t :: v)) = dot Q (lo a) (Seq.ofWord _ h) :=
  diagKLR_dot h rfl (lo a) ha

/-- The dot on the second of the two letters. -/
theorem diagKLR_dot_hi :
    diagKLR Q ν (FreeAlgebra.ι k (u ++ [s], (t, none), v)) = dot Q (hi a) (Seq.ofWord _ h) :=
  diagKLR_dot h (by simp) (hi a) (by simp [ha])

/-- The dot on the first of the two letters after their exchange. -/
theorem diagKLR_dot_lo_swap :
    diagKLR Q ν (FreeAlgebra.ι k (u, (t, none), s :: v)) =
      dot Q (lo a) ((Seq.ofWord _ h).swap a) := by
  have h' := coe_swap_mid (u := u) (v := v) rfl rfl h
  rw [Seq.ofWord_swap h h' rfl rfl a ha]
  exact diagKLR_dot h' rfl (lo a) ha

/-- The dot on the second of the two letters after their exchange. -/
theorem diagKLR_dot_hi_swap :
    diagKLR Q ν (FreeAlgebra.ι k (u ++ [t], (s, none), v)) =
      dot Q (hi a) ((Seq.ofWord _ h).swap a) := by
  have h' := coe_swap_mid (u := u) (v := v) rfl rfl h
  rw [Seq.ofWord_swap h h' rfl rfl a ha]
  exact diagKLR_dot h' (by simp) (hi a) (by simp [ha])

end TwoStrands

/-- The relation `τ_st ; τ_ts = Q_st(x₁, x₂)` of `B` holds in `R(ν)`. -/
theorem wordIdem_mul_diagKLR_rel_cross_cross {s t : I} (hst : s ≠ t) (u v : List I) :
    wordIdem Q ν (u ++ s :: t :: v) *
      diagKLR Q ν (FreeAlgebra.ι k (u, (s, some t), v) * FreeAlgebra.ι k (u, (t, some s), v) -
        evalTwo (Q s t) 1 (FreeAlgebra.ι k (u, (s, none), t :: v))
          (FreeAlgebra.ι k (u ++ [s], (t, none), v))) = 0 := by
  by_cases h : ((u ++ s :: t :: v : List I) : Multiset I) = ν
  swap
  · rw [wordIdem_of_ne h, zero_mul]
  obtain ⟨a, ha⟩ : ∃ a : Fin (Multiset.card ν - 1), a.1 = u.length :=
    ⟨⟨u.length, length_lt_card_sub_one h⟩, rfl⟩
  have hs := Seq.ofWord_lo h a ha
  have ht := Seq.ofWord_hi h a ha
  rw [diagKLR_sub, diagKLR_mul, diagKLR_evalTwo, diagKLR_cross_two h a ha,
    diagKLR_cross_two_swap h a ha, diagKLR_dot_lo h a ha, diagKLR_dot_hi h a ha,
    cross_mul_cross_of_ne Q (by rw [hs, ht]; exact hst), hs, ht, wordIdem_of_eq h,
    evalTwo_eq_mul, mul_sub, ← mul_assoc, idem_mul_idem, sub_self]
  rw [diagKLR_dot_lo h a ha, diagKLR_dot_hi h a ha]
  exact dot_mul_dot_comm ..

/-- The relation `τ_ss ; τ_ss = 0` of `B` holds in `R(ν)`. -/
theorem diagKLR_rel_cross_cross_self (s : I) (u v : List I) :
    diagKLR Q ν (FreeAlgebra.ι k (u, (s, some s), v) * FreeAlgebra.ι k (u, (s, some s), v)) =
      0 := by
  by_cases h : ((u ++ s :: s :: v : List I) : Multiset I) = ν
  swap
  · rw [diagKLR_mul, diagKLR_cross_of_ne h rfl, mul_zero]
  obtain ⟨a, ha⟩ : ∃ a : Fin (Multiset.card ν - 1), a.1 = u.length :=
    ⟨⟨u.length, length_lt_card_sub_one h⟩, rfl⟩
  have hs := Seq.ofWord_lo h a ha
  have ht := Seq.ofWord_hi h a ha
  rw [diagKLR_mul]
  conv_lhs =>
    arg 1
    rw [diagKLR_cross_two_swap h a ha]
  rw [diagKLR_cross_two h a ha, cross_mul_cross_of_eq Q (by rw [hs, ht])]

/-- The relation `x₁ ; τ_st = τ_st ; x₂` of `B`, `s ≠ t`, holds in `R(ν)`. -/
theorem diagKLR_rel_dot_cross {s t : I} (hst : s ≠ t) (u v : List I) :
    diagKLR Q ν (FreeAlgebra.ι k (u, (s, none), t :: v) * FreeAlgebra.ι k (u, (s, some t), v) -
      FreeAlgebra.ι k (u, (s, some t), v) * FreeAlgebra.ι k (u ++ [t], (s, none), v)) = 0 := by
  by_cases h : ((u ++ s :: t :: v : List I) : Multiset I) = ν
  swap
  · rw [diagKLR_sub, diagKLR_mul, diagKLR_mul, diagKLR_cross_of_ne h rfl, zero_mul, mul_zero,
      sub_self]
  obtain ⟨a, ha⟩ : ∃ a : Fin (Multiset.card ν - 1), a.1 = u.length :=
    ⟨⟨u.length, length_lt_card_sub_one h⟩, rfl⟩
  have hs := Seq.ofWord_lo h a ha
  have ht := Seq.ofWord_hi h a ha
  rw [diagKLR_sub, diagKLR_mul, diagKLR_mul, diagKLR_cross_two h a ha, diagKLR_dot_lo h a ha,
    diagKLR_dot_hi_swap h a ha, cross_mul_dot_lo_of_ne Q (by rw [hs, ht]; exact hst), sub_self]

/-- The relation `x₂ ; τ_st = τ_st ; x₁` of `B`, `s ≠ t`, holds in `R(ν)`. -/
theorem diagKLR_rel_dot_cross' {s t : I} (hst : s ≠ t) (u v : List I) :
    diagKLR Q ν (FreeAlgebra.ι k (u ++ [s], (t, none), v) * FreeAlgebra.ι k (u, (s, some t), v) -
      FreeAlgebra.ι k (u, (s, some t), v) * FreeAlgebra.ι k (u, (t, none), s :: v)) = 0 := by
  by_cases h : ((u ++ s :: t :: v : List I) : Multiset I) = ν
  swap
  · rw [diagKLR_sub, diagKLR_mul, diagKLR_mul, diagKLR_cross_of_ne h rfl, zero_mul, mul_zero,
      sub_self]
  obtain ⟨a, ha⟩ : ∃ a : Fin (Multiset.card ν - 1), a.1 = u.length :=
    ⟨⟨u.length, length_lt_card_sub_one h⟩, rfl⟩
  have hs := Seq.ofWord_lo h a ha
  have ht := Seq.ofWord_hi h a ha
  rw [diagKLR_sub, diagKLR_mul, diagKLR_mul, diagKLR_cross_two h a ha, diagKLR_dot_hi h a ha,
    diagKLR_dot_lo_swap h a ha, cross_mul_dot_hi_of_ne Q (by rw [hs, ht]; exact hst), sub_self]

/-- The relation `x₁ ; τ_ss - τ_ss ; x₂ = 1` of `B` holds in `R(ν)`. -/
theorem wordIdem_mul_diagKLR_rel_nil (s : I) (u v : List I) :
    wordIdem Q ν (u ++ s :: s :: v) *
      diagKLR Q ν (FreeAlgebra.ι k (u, (s, none), s :: v) * FreeAlgebra.ι k (u, (s, some s), v) -
        FreeAlgebra.ι k (u, (s, some s), v) * FreeAlgebra.ι k (u ++ [s], (s, none), v) - 1) =
      0 := by
  by_cases h : ((u ++ s :: s :: v : List I) : Multiset I) = ν
  swap
  · rw [wordIdem_of_ne h, zero_mul]
  obtain ⟨a, ha⟩ : ∃ a : Fin (Multiset.card ν - 1), a.1 = u.length :=
    ⟨⟨u.length, length_lt_card_sub_one h⟩, rfl⟩
  have hs := Seq.ofWord_lo h a ha
  have ht := Seq.ofWord_hi h a ha
  rw [diagKLR_sub, diagKLR_sub, diagKLR_mul, diagKLR_mul, diagKLR_one, diagKLR_cross_two h a ha,
    diagKLR_dot_lo h a ha, diagKLR_dot_hi h a ha, cross_mul_dot_lo_of_eq Q (by rw [hs, ht]),
    add_sub_cancel_left, wordIdem_of_eq h, mul_sub, idem_mul_idem, mul_one, sub_self]

/-- The relation `x₂ ; τ_ss - τ_ss ; x₁ = -1` of `B` holds in `R(ν)`. -/
theorem wordIdem_mul_diagKLR_rel_nil' (s : I) (u v : List I) :
    wordIdem Q ν (u ++ s :: s :: v) *
      diagKLR Q ν (FreeAlgebra.ι k (u ++ [s], (s, none), v) *
        FreeAlgebra.ι k (u, (s, some s), v) -
        FreeAlgebra.ι k (u, (s, some s), v) * FreeAlgebra.ι k (u, (s, none), s :: v) + 1) =
      0 := by
  by_cases h : ((u ++ s :: s :: v : List I) : Multiset I) = ν
  swap
  · rw [wordIdem_of_ne h, zero_mul]
  obtain ⟨a, ha⟩ : ∃ a : Fin (Multiset.card ν - 1), a.1 = u.length :=
    ⟨⟨u.length, length_lt_card_sub_one h⟩, rfl⟩
  have hs := Seq.ofWord_lo h a ha
  have ht := Seq.ofWord_hi h a ha
  rw [diagKLR_add, diagKLR_sub, diagKLR_mul, diagKLR_mul, diagKLR_one, diagKLR_cross_two h a ha,
    diagKLR_dot_lo h a ha, diagKLR_dot_hi h a ha, ← cross_mul_dot_hi_of_eq Q (by rw [hs, ht]),
    sub_add_cancel_left, wordIdem_of_eq h, mul_add, mul_neg, idem_mul_idem, mul_one,
    neg_add_cancel]

section ThreeStrands

variable {u v : List I} {s t r : I} (h : ((u ++ s :: t :: r :: v : List I) : Multiset I) = ν)
  (a b : Fin (Multiset.card ν - 1)) (ha : a.1 = u.length) (hb : b.1 = u.length + 1)

include ha hb

/-- The first way of crossing three strands, in `R(ν)`. -/
theorem diagKLR_braid_left :
    diagKLR Q ν (FreeAlgebra.ι k (u, (s, some t), r :: v) *
        FreeAlgebra.ι k (u ++ [t], (s, some r), v) * FreeAlgebra.ι k (u, (t, some r), s :: v)) =
      cross Q a (((Seq.ofWord _ h).swap a).swap b) * cross Q b ((Seq.ofWord _ h).swap a) *
        cross Q a (Seq.ofWord _ h) := by
  have h1 := coe_swap_mid (u := u) (v := r :: v) rfl rfl h
  have h2 := coe_swap_mid (u := u ++ [t]) (v := v) (s := s) (t := r)
    (w' := u ++ t :: r :: s :: v) (by simp) (by simp) h1
  rw [Seq.ofWord_swap h h1 rfl rfl a ha,
    Seq.ofWord_swap h1 h2 (u := u ++ [t]) (v := v) (s := s) (t := r) (by simp) (by simp) b
      (by simp [hb]),
    diagKLR_mul, diagKLR_mul, diagKLR_cross h rfl a ha,
    diagKLR_cross h1 (u := u ++ [t]) (v := v) (by simp) b (by simp [hb]),
    diagKLR_cross h2 rfl a ha, mul_assoc]

/-- The second way of crossing three strands, in `R(ν)`. -/
theorem diagKLR_braid_right :
    diagKLR Q ν (FreeAlgebra.ι k (u ++ [s], (t, some r), v) *
        FreeAlgebra.ι k (u, (s, some r), t :: v) * FreeAlgebra.ι k (u ++ [r], (s, some t), v)) =
      cross Q b (((Seq.ofWord _ h).swap b).swap a) * cross Q a ((Seq.ofWord _ h).swap b) *
        cross Q b (Seq.ofWord _ h) := by
  have h1 := coe_swap_mid (u := u ++ [s]) (v := v) (s := t) (t := r)
    (w' := u ++ s :: r :: t :: v) (by simp) (by simp) h
  have h2 := coe_swap_mid (u := u) (v := t :: v) rfl rfl h1
  rw [Seq.ofWord_swap h h1 (u := u ++ [s]) (v := v) (s := t) (t := r) (by simp) (by simp) b
      (by simp [hb]),
    Seq.ofWord_swap h1 h2 rfl rfl a ha,
    diagKLR_mul, diagKLR_mul,
    diagKLR_cross h (u := u ++ [s]) (v := v) (by simp) b (by simp [hb]),
    diagKLR_cross h1 rfl a ha,
    diagKLR_cross h2 (u := u ++ [r]) (v := v) (by simp) b (by simp [hb]), mul_assoc]

end ThreeStrands

/-- The braid relation of `B` without a correction term holds in `R(ν)`. -/
theorem diagKLR_rel_braid {s t r : I} (hstr : s ≠ r ∨ (s = t ∧ t = r)) (u v : List I) :
    diagKLR Q ν (FreeAlgebra.ι k (u, (s, some t), r :: v) *
        FreeAlgebra.ι k (u ++ [t], (s, some r), v) * FreeAlgebra.ι k (u, (t, some r), s :: v) -
      FreeAlgebra.ι k (u ++ [s], (t, some r), v) *
        FreeAlgebra.ι k (u, (s, some r), t :: v) * FreeAlgebra.ι k (u ++ [r], (s, some t), v)) =
      0 := by
  by_cases h : ((u ++ s :: t :: r :: v : List I) : Multiset I) = ν
  swap
  · rw [diagKLR_sub, diagKLR_mul, diagKLR_mul, diagKLR_mul, diagKLR_mul,
      diagKLR_cross_of_ne h rfl, diagKLR_cross_of_ne h (u := u ++ [s]) (v := v) (by simp)]
    simp
  obtain ⟨a, ha⟩ : ∃ a : Fin (Multiset.card ν - 1), a.1 = u.length :=
    ⟨⟨u.length, length_lt_card_sub_one h⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin (Multiset.card ν - 1), b.1 = u.length + 1 :=
    ⟨⟨u.length + 1, length_succ_lt_card_sub_one h⟩, rfl⟩
  have h1 := Seq.ofWord_lo h a ha
  have h2 := Seq.ofWord_hi h a ha
  have h3 := Seq.ofWord_hi_succ h b hb
  rw [diagKLR_sub, diagKLR_braid_left h a b ha hb, diagKLR_braid_right h a b ha hb,
    braid Q _ (hb.trans (congrArg (· + 1) ha.symm)) (by
      rw [h1, h2, h3]
      rintro ⟨e1, e2⟩
      rcases hstr with e | ⟨e, -⟩
      · exact e e1
      · exact e2 e), sub_self]

/-- The braid relation of `B` with its correction term holds in `R(ν)`. -/
theorem wordIdem_mul_diagKLR_rel_braid {s t : I} (hst : s ≠ t) (u v : List I) :
    wordIdem Q ν (u ++ s :: t :: s :: v) *
      diagKLR Q ν (FreeAlgebra.ι k (u, (s, some t), s :: v) *
          FreeAlgebra.ι k (u ++ [t], (s, some s), v) * FreeAlgebra.ι k (u, (t, some s), s :: v) -
        FreeAlgebra.ι k (u ++ [s], (t, some s), v) *
          FreeAlgebra.ι k (u, (s, some s), t :: v) * FreeAlgebra.ι k (u ++ [s], (s, some t), v) -
        divDiff (Q s t) 1 (FreeAlgebra.ι k (u, (s, none), t :: s :: v))
          (FreeAlgebra.ι k (u ++ [s], (t, none), s :: v))
          (FreeAlgebra.ι k (u ++ [s, t], (s, none), v))) = 0 := by
  by_cases h : ((u ++ s :: t :: s :: v : List I) : Multiset I) = ν
  swap
  · rw [wordIdem_of_ne h, zero_mul]
  obtain ⟨a, ha⟩ : ∃ a : Fin (Multiset.card ν - 1), a.1 = u.length :=
    ⟨⟨u.length, length_lt_card_sub_one h⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin (Multiset.card ν - 1), b.1 = u.length + 1 :=
    ⟨⟨u.length + 1, length_succ_lt_card_sub_one h⟩, rfl⟩
  have h1 := Seq.ofWord_lo h a ha
  have h2 := Seq.ofWord_hi h a ha
  have h3 := Seq.ofWord_hi_succ h b hb
  have e1 : diagKLR Q ν (FreeAlgebra.ι k (u, (s, none), t :: s :: v)) =
      dot Q (lo a) (Seq.ofWord _ h) :=
    diagKLR_dot h rfl _ ha
  have e2 : diagKLR Q ν (FreeAlgebra.ι k (u ++ [s], (t, none), s :: v)) =
      dot Q (hi a) (Seq.ofWord _ h) :=
    diagKLR_dot h (by simp) _ (by simp [ha])
  have e3 : diagKLR Q ν (FreeAlgebra.ι k (u ++ [s, t], (s, none), v)) =
      dot Q (hi b) (Seq.ofWord _ h) :=
    diagKLR_dot h (by simp) _ (by simp [hb])
  rw [diagKLR_sub, diagKLR_sub, diagKLR_braid_left h a b ha hb,
    diagKLR_braid_right h a b ha hb,
    diagKLR_divDiff _ _ _ _ (by rw [e1, e2]; exact dot_mul_dot_comm ..)
      (by rw [e1, e3]; exact dot_mul_dot_comm ..) (by rw [e3, e2]; exact dot_mul_dot_comm ..),
    e1, e2, e3,
    braid_of_eq Q (hb.trans (congrArg (· + 1) ha.symm)) (by rw [h1, h3])
      (by rw [h1, h2]; exact hst), h1, h2,
    add_sub_cancel_left, wordIdem_of_eq h, divDiff_eq_mul, mul_sub, ← mul_assoc, idem_mul_idem,
    sub_self]

/-- The interchange law holds in `R(ν)`: generators on disjoint strands commute. -/
theorem diagKLR_exch (p q r : List I) (g g' : HalfGen I) :
    diagKLR Q ν (FreeAlgebra.ι k (p, g, q ++ HalfGen.dom g' ++ r) *
        FreeAlgebra.ι k (p ++ HalfGen.cod g ++ q, g', r) -
      FreeAlgebra.ι k (p ++ HalfGen.dom g ++ q, g', r) *
        FreeAlgebra.ι k (p, g, q ++ HalfGen.cod g' ++ r)) = 0 := by
  rw [diagKLR_sub, diagKLR_mul, diagKLR_mul]
  obtain ⟨s, (_ | t)⟩ := g <;> obtain ⟨s', (_ | t')⟩ := g' <;>
    simp only [HalfGen.dom, HalfGen.cod]
  · by_cases h : ((p ++ s :: (q ++ s' :: r) : List I) : Multiset I) = ν
    swap
    · rw [diagKLR_dot_of_ne h (u := p) (v := q ++ [s'] ++ r) (by simp), mul_zero, zero_mul,
        sub_self]
    have hc := card_of_word h
    simp only [List.length_append, List.length_cons] at hc
    have hl : (p ++ [s] ++ q).length = p.length + 1 + q.length := by
      simp only [List.length_append, List.length_cons, List.length_nil]
    obtain ⟨a, ha⟩ : ∃ a : Fin (Multiset.card ν), a.1 = p.length :=
      ⟨⟨p.length, by omega⟩, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin (Multiset.card ν), b.1 = (p ++ [s] ++ q).length :=
      ⟨⟨p.length + 1 + q.length, by omega⟩, hl.symm⟩
    rw [diagKLR_dot h (u := p) (v := q ++ [s'] ++ r) (by simp) a ha,
      diagKLR_dot h (u := p ++ [s] ++ q) (v := r) (by simp) b hb, dot_mul_dot_comm, sub_self]
  · by_cases h : ((p ++ s :: (q ++ s' :: t' :: r) : List I) : Multiset I) = ν
    swap
    · rw [diagKLR_dot_of_ne h (u := p) (v := q ++ [s', t'] ++ r) (by simp),
        diagKLR_cross_of_ne h (u := p ++ [s] ++ q) (v := r) (by simp), mul_zero, mul_zero,
        sub_self]
    have hc := card_of_word h
    simp only [List.length_append, List.length_cons] at hc
    have hl : (p ++ [s] ++ q).length = p.length + 1 + q.length := by
      simp only [List.length_append, List.length_cons, List.length_nil]
    have h' := coe_swap_mid (u := p ++ [s] ++ q) (v := r) (s := s') (t := t')
      (w' := p ++ s :: (q ++ t' :: s' :: r)) (by simp) (by simp) h
    obtain ⟨b, hb⟩ : ∃ b : Fin (Multiset.card ν), b.1 = p.length :=
      ⟨⟨p.length, by omega⟩, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a : Fin (Multiset.card ν - 1), a.1 = (p ++ [s] ++ q).length :=
      ⟨⟨p.length + 1 + q.length, by omega⟩, hl.symm⟩
    rw [diagKLR_dot h (u := p) (v := q ++ [s', t'] ++ r) (by simp) b hb,
      diagKLR_cross h (u := p ++ [s] ++ q) (v := r) (by simp) a ha,
      diagKLR_dot h' (u := p) (v := q ++ [t', s'] ++ r) (by simp) b hb,
      ← Seq.ofWord_swap h h' (u := p ++ [s] ++ q) (v := r) (s := s') (t := t') (by simp)
        (by simp) a ha,
      cross_mul_dot_far Q _ (fun e => by have := congrArg Fin.val e; rw [lo_val] at this; omega)
        (fun e => by have := congrArg Fin.val e; rw [hi_val] at this; omega), sub_self]
  · by_cases h : ((p ++ s :: t :: (q ++ s' :: r) : List I) : Multiset I) = ν
    swap
    · rw [diagKLR_cross_of_ne h (u := p) (v := q ++ [s'] ++ r) (by simp),
        diagKLR_dot_of_ne h (u := p ++ [s, t] ++ q) (v := r) (by simp), mul_zero, mul_zero,
        sub_self]
    have hc := card_of_word h
    simp only [List.length_append, List.length_cons] at hc
    have hl : (p ++ [s, t] ++ q).length = p.length + 2 + q.length := by
      simp only [List.length_append, List.length_cons, List.length_nil]
    have hl' : (p ++ [t, s] ++ q).length = p.length + 2 + q.length := by
      simp only [List.length_append, List.length_cons, List.length_nil]
    have h' := coe_swap_mid (u := p) (v := q ++ s' :: r) rfl rfl h
    obtain ⟨a, ha⟩ : ∃ a : Fin (Multiset.card ν - 1), a.1 = p.length :=
      ⟨⟨p.length, by omega⟩, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin (Multiset.card ν), b.1 = p.length + 2 + q.length :=
      ⟨⟨p.length + 2 + q.length, by omega⟩, rfl⟩
    rw [diagKLR_cross h (u := p) (v := q ++ [s'] ++ r) (by simp) a ha,
      diagKLR_dot h' (u := p ++ [t, s] ++ q) (v := r) (by simp) b (hb.trans hl'.symm),
      diagKLR_dot h (u := p ++ [s, t] ++ q) (v := r) (by simp) b (hb.trans hl.symm),
      ← Seq.ofWord_swap h h' rfl rfl a ha,
      cross_mul_dot_far Q _ (fun e => by have := congrArg Fin.val e; rw [lo_val] at this; omega)
        (fun e => by have := congrArg Fin.val e; rw [hi_val] at this; omega), sub_self]
  · by_cases h : ((p ++ s :: t :: (q ++ s' :: t' :: r) : List I) : Multiset I) = ν
    swap
    · rw [diagKLR_cross_of_ne h (u := p) (v := q ++ [s', t'] ++ r) (by simp),
        diagKLR_cross_of_ne h (u := p ++ [s, t] ++ q) (v := r) (by simp), mul_zero, mul_zero,
        sub_self]
    have hc := card_of_word h
    simp only [List.length_append, List.length_cons] at hc
    have hl : (p ++ [s, t] ++ q).length = p.length + 2 + q.length := by
      simp only [List.length_append, List.length_cons, List.length_nil]
    have hl' : (p ++ [t, s] ++ q).length = p.length + 2 + q.length := by
      simp only [List.length_append, List.length_cons, List.length_nil]
    have h1 := coe_swap_mid (u := p) (v := q ++ s' :: t' :: r) rfl rfl h
    have h2 := coe_swap_mid (u := p ++ [s, t] ++ q) (v := r) (s := s') (t := t')
      (w' := p ++ s :: t :: (q ++ t' :: s' :: r)) (by simp) (by simp) h
    obtain ⟨a, ha⟩ : ∃ a : Fin (Multiset.card ν - 1), a.1 = p.length :=
      ⟨⟨p.length, by omega⟩, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin (Multiset.card ν - 1), b.1 = p.length + 2 + q.length :=
      ⟨⟨p.length + 2 + q.length, by omega⟩, rfl⟩
    rw [diagKLR_cross h (u := p) (v := q ++ [s', t'] ++ r) (by simp) a ha,
      diagKLR_cross h1 (u := p ++ [t, s] ++ q) (v := r) (by simp) b (hb.trans hl'.symm),
      diagKLR_cross h (u := p ++ [s, t] ++ q) (v := r) (by simp) b (hb.trans hl.symm),
      diagKLR_cross h2 (u := p) (v := q ++ [t', s'] ++ r) (by simp) a ha,
      ← Seq.ofWord_swap h h1 rfl rfl a ha,
      ← Seq.ofWord_swap h h2 (u := p ++ [s, t] ++ q) (v := r) (s := s') (t := t') (by simp)
        (by simp) b (hb.trans hl.symm),
      ← cross_mul_cross_far Q _ (a := a) (b := b) (by omega), sub_self]

/-- The relations of `B` hold in `R(ν)`: a relation between diagrams ending at the word `y` is
killed by the idempotent of `y`. -/
theorem wordIdem_mul_diagKLR_eq_zero {x y : List I} {m : PreCell k I (HalfGen I)}
    (hm : m ∈ ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod (fun _ x y => halfRel k Q x y) () x y) :
    wordIdem Q ν y * diagKLR Q ν m = 0 := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨u, v, x', y', ρ, α, β, hR, hρ, hα, hβ, rfl⟩ := hm
    have key : wordIdem Q ν (u ++ y' ++ v) * diagKLR Q ν (whisk k u v ρ) = 0 := by
      rcases hR with hR | hR
      · rcases hR with ⟨s, t, hst, rfl, rfl, rfl⟩ | ⟨s, rfl, rfl, rfl⟩ |
          ⟨s, t, hst, rfl, rfl, rfl⟩ | ⟨s, t, hst, rfl, rfl, rfl⟩ | ⟨s, rfl, rfl, rfl⟩ |
          ⟨s, rfl, rfl, rfl⟩ | ⟨s, t, r, hstr, rfl, rfl, rfl⟩ |
          ⟨s, t, hst, rfl, rfl, rfl⟩
        · have h := wordIdem_mul_diagKLR_rel_cross_cross (Q := Q) (ν := ν) hst u v
          simpa only [map_sub, map_mul, map_evalTwo, map_one, halfCross, halfDot, whisk_ι,
            List.append_nil, List.nil_append, List.append_assoc, List.cons_append] using h
        · have h := diagKLR_rel_cross_cross_self (Q := Q) (ν := ν) s u v
          have e : whisk k u v (halfCross k [] s s [] * halfCross k [] s s []) =
              FreeAlgebra.ι k (u, (s, some s), v) * FreeAlgebra.ι k (u, (s, some s), v) := by
            simp only [map_mul, halfCross, whisk_ι, List.append_nil, List.nil_append]
          rw [e, h, mul_zero]
        · have h := diagKLR_rel_dot_cross (Q := Q) (ν := ν) hst u v
          have e : whisk k u v (halfDot k [] s [t] * halfCross k [] s t [] -
                halfCross k [] s t [] * halfDot k [t] s []) =
              FreeAlgebra.ι k (u, (s, none), t :: v) * FreeAlgebra.ι k (u, (s, some t), v) -
                FreeAlgebra.ι k (u, (s, some t), v) *
                  FreeAlgebra.ι k (u ++ [t], (s, none), v) := by
            simp only [map_sub, map_mul, halfCross, halfDot, whisk_ι, List.append_nil,
              List.nil_append, List.cons_append]
          rw [e, h, mul_zero]
        · have h := diagKLR_rel_dot_cross' (Q := Q) (ν := ν) hst u v
          have e : whisk k u v (halfDot k [s] t [] * halfCross k [] s t [] -
                halfCross k [] s t [] * halfDot k [] t [s]) =
              FreeAlgebra.ι k (u ++ [s], (t, none), v) * FreeAlgebra.ι k (u, (s, some t), v) -
                FreeAlgebra.ι k (u, (s, some t), v) *
                  FreeAlgebra.ι k (u, (t, none), s :: v) := by
            simp only [map_sub, map_mul, halfCross, halfDot, whisk_ι, List.append_nil,
              List.nil_append, List.cons_append]
          rw [e, h, mul_zero]
        · have h := wordIdem_mul_diagKLR_rel_nil (Q := Q) (ν := ν) s u v
          simpa only [map_sub, map_mul, map_one, halfCross, halfDot, whisk_ι,
            List.append_nil, List.nil_append, List.append_assoc, List.cons_append] using h
        · have h := wordIdem_mul_diagKLR_rel_nil' (Q := Q) (ν := ν) s u v
          simpa only [map_sub, map_add, map_mul, map_one, halfCross, halfDot, whisk_ι,
            List.append_nil, List.nil_append, List.append_assoc, List.cons_append] using h
        · have h := diagKLR_rel_braid (Q := Q) (ν := ν) hstr u v
          have e : whisk k u v (halfCross k [] s t [r] * halfCross k [t] s r [] *
                  halfCross k [] t r [s] -
                halfCross k [s] t r [] * halfCross k [] s r [t] * halfCross k [r] s t []) =
              FreeAlgebra.ι k (u, (s, some t), r :: v) *
                  FreeAlgebra.ι k (u ++ [t], (s, some r), v) *
                  FreeAlgebra.ι k (u, (t, some r), s :: v) -
                FreeAlgebra.ι k (u ++ [s], (t, some r), v) *
                  FreeAlgebra.ι k (u, (s, some r), t :: v) *
                  FreeAlgebra.ι k (u ++ [r], (s, some t), v) := by
            simp only [map_sub, map_mul, halfCross, whisk_ι, List.append_nil,
              List.nil_append, List.cons_append]
          rw [e, h, mul_zero]
        · have h := wordIdem_mul_diagKLR_rel_braid (Q := Q) (ν := ν) hst u v
          simpa only [map_sub, map_mul, map_divDiff, map_one, halfCross, halfDot, whisk_ι,
            List.append_nil, List.nil_append, List.append_assoc, List.cons_append] using h
      · obtain ⟨p, g, q, g', r, -, -, rfl⟩ := hR
        have h := diagKLR_exch (Q := Q) (ν := ν) (u ++ p) q (r ++ v) g g'
        have e : whisk k u v (FreeAlgebra.ι k (p, g, q ++ HalfGen.dom g' ++ r) *
                FreeAlgebra.ι k (p ++ HalfGen.cod g ++ q, g', r) -
              FreeAlgebra.ι k (p ++ HalfGen.dom g ++ q, g', r) *
                FreeAlgebra.ι k (p, g, q ++ HalfGen.cod g' ++ r)) =
            FreeAlgebra.ι k (u ++ p, g, q ++ HalfGen.dom g' ++ (r ++ v)) *
                FreeAlgebra.ι k (u ++ p ++ HalfGen.cod g ++ q, g', r ++ v) -
              FreeAlgebra.ι k (u ++ p ++ HalfGen.dom g ++ q, g', r ++ v) *
                FreeAlgebra.ι k (u ++ p, g, q ++ HalfGen.cod g' ++ (r ++ v)) := by
          simp only [map_sub, map_mul, whisk_ι, List.append_assoc]
        rw [e, h, mul_zero]
    rw [diagKLR_mul, diagKLR_mul, ← mul_assoc, wordIdem_mul_diagKLR hβ, mul_assoc,
      ← mul_assoc (wordIdem Q ν _), key, zero_mul, mul_zero]
  | zero => simp
  | add m m' _ _ ih ih' => rw [diagKLR_add, mul_add, ih, ih', add_zero]
  | smul c m _ ih => rw [diagKLR_smul, mul_smul_comm, ih, smul_zero]

end Relations

section Comparison

variable {I : Type u} {k : Type w} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (ν : Multiset I)

/-- `KacMoody.diagKLR` as a linear map. -/
noncomputable def diagKLRLinear : PreCell k I (HalfGen I) →ₗ[k] KLRAlgebra Q ν :=
  (opLinearEquiv k).symm.toLinearMap ∘ₗ (preKLR Q ν).toLinearMap

/-- The comparison of the arrows of `B` between two words with `R(ν)`: the class of a span of
diagrams `m` from the word `x` to the word `y` is sent to `1_y` times the element of `m`. -/
noncomputable def homKLR (x y : List I) :
    Hom₂ k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
      (fun _ x y => halfRel k Q x y) () x y →ₗ[k] KLRAlgebra Q ν :=
  Submodule.liftQ _
    ((LinearMap.mulLeft k (wordIdem Q ν y) ∘ₗ diagKLRLinear Q ν) ∘ₗ
      (cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
        () x y).subtype)
    (fun _ hm => wordIdem_mul_diagKLR_eq_zero hm)

/-- The comparison of Rouquier's category `B` with the quiver Hecke algebra `R(ν)`: the linear
map from the arrows between two objects of `B` to `R(ν)` which sends the class of a span of
diagrams `m` ending at the word `y` to `1_y` times the element of `m` in `R(ν)`. It is zero
unless the two words have the letters of `ν`. -/
noncomputable def halfKLR (f g : (PresentedBicategory.mk () : PresentedBicategory k
      (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
      fun _ x y => halfRel k Q x y) ⟶ PresentedBicategory.mk ()) :
    (f ⟶ g) →ₗ[k] KLRAlgebra Q ν :=
  homKLR Q ν f.1 g.1

variable {Q ν}

/-- The comparison on the class of a span of diagrams. -/
theorem halfKLR_cell {f g : (PresentedBicategory.mk () : PresentedBicategory k
      (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
      fun _ x y => halfRel k Q x y) ⟶ PresentedBicategory.mk ()}
    {m : PreCell k I (HalfGen I)}
    (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () f.1 g.1) :
    halfKLR Q ν f g (cell f g m hm) = wordIdem Q ν g.1 * diagKLR Q ν m :=
  rfl

/-- The comparison sends the identity of the object of a word to the idempotent of the
word. -/
theorem halfKLR_id (f : (PresentedBicategory.mk () : PresentedBicategory k
      (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
      fun _ x y => halfRel k Q x y) ⟶ PresentedBicategory.mk ()) :
    halfKLR Q ν f f (𝟙 f) = wordIdem Q ν f.1 := by
  rw [id_eq_cell, halfKLR_cell, diagKLR_one, mul_one]

/-- The comparison sends a composite of arrows to the product in `R(ν)`, the arrow applied
last on the left. -/
theorem halfKLR_comp {f g h : (PresentedBicategory.mk () : PresentedBicategory k
      (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
      fun _ x y => halfRel k Q x y) ⟶ PresentedBicategory.mk ()}
    (η : f ⟶ g) (θ : g ⟶ h) :
    halfKLR Q ν f h (η ≫ θ) = halfKLR Q ν g h θ * halfKLR Q ν f g η := by
  obtain ⟨m, hm, rfl⟩ := exists_cell η
  obtain ⟨n, hn, rfl⟩ := exists_cell θ
  have e := wordIdem_mul_diagKLR (Q := Q) (ν := ν) hn
  rw [cell_comp_cell, halfKLR_cell, halfKLR_cell, halfKLR_cell, diagKLR_mul]
  calc wordIdem Q ν h.1 * (diagKLR Q ν n * diagKLR Q ν m) =
        wordIdem Q ν h.1 * wordIdem Q ν h.1 * diagKLR Q ν n * diagKLR Q ν m := by
        rw [wordIdem_mul_self, mul_assoc]
    _ = wordIdem Q ν h.1 * (diagKLR Q ν n * wordIdem Q ν g.1) * diagKLR Q ν m := by
        rw [← e]
        simp only [mul_assoc]
    _ = wordIdem Q ν h.1 * diagKLR Q ν n * (wordIdem Q ν g.1 * diagKLR Q ν m) := by
        simp only [mul_assoc]

/-- The comparison sends a dot between the words `u` and `v` to the element of its layer. -/
theorem halfKLR_dot (u v : List I) (s : I) :
    halfKLR Q ν _ _ ((halfWord v : (PresentedBicategory.mk () : PresentedBicategory k
      (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
      fun _ x y => halfRel k Q x y) ⟶ PresentedBicategory.mk ()) ◁
      (halfDotCell s ▷ halfWord u)) = layerKLR Q ν (u, (s, none), v) := by
  have e : (halfWord v : (PresentedBicategory.mk () : PresentedBicategory k
      (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
      fun _ x y => halfRel k Q x y) ⟶ PresentedBicategory.mk ()) ◁
        (halfDotCell s ▷ halfWord u) =
      cell (halfWord v ≫ halfWord [s] ≫ halfWord u) (halfWord v ≫ halfWord [s] ≫ halfWord u)
        (FreeAlgebra.ι k (u, (s, none), v))
        (by simpa [halfDot, halfWord] using halfDot_mem_cells (k := k) u s v) := by
    simp only [halfDotCell, cell_whiskerRight, whiskerLeft_cell]
    exact cell_congr (by simp [halfDot, halfWord, whisk_ι])
  rw [e, halfKLR_cell, diagKLR_ι]
  exact (layerKLR_corner (u, (s, none), v)).1

/-- The comparison sends a crossing between the words `u` and `v` to the element of its
layer. -/
theorem halfKLR_cross (u v : List I) (s t : I) :
    halfKLR Q ν _ _ ((halfWord v : (PresentedBicategory.mk () : PresentedBicategory k
      (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
      fun _ x y => halfRel k Q x y) ⟶ PresentedBicategory.mk ()) ◁
      (halfCrossCell s t ▷ halfWord u)) = layerKLR Q ν (u, (s, some t), v) := by
  have e : (halfWord v : (PresentedBicategory.mk () : PresentedBicategory k
      (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
      fun _ x y => halfRel k Q x y) ⟶ PresentedBicategory.mk ()) ◁
        (halfCrossCell s t ▷ halfWord u) =
      cell (halfWord v ≫ (halfWord [t] ≫ halfWord [s]) ≫ halfWord u)
        (halfWord v ≫ (halfWord [s] ≫ halfWord [t]) ≫ halfWord u)
        (FreeAlgebra.ι k (u, (s, some t), v))
        (by simpa [halfCross, halfWord] using halfCross_mem_cells (k := k) u s t v) := by
    simp only [halfCrossCell, cell_whiskerRight, whiskerLeft_cell]
    exact cell_congr (by simp [halfCross, halfWord, whisk_ι])
  rw [e, halfKLR_cell, diagKLR_ι]
  exact (layerKLR_corner (u, (s, some t), v)).1

/-- A word is its first `n` letters, the letter number `n` and the remaining letters. -/
theorem take_append_cons_drop (w : List I) (n : ℕ) (hn : n < w.length) :
    w.take n ++ w[n] :: w.drop (n + 1) = w := by
  rw [← List.drop_eq_getElem_cons hn, List.take_append_drop]

/-- A word is its first `n` letters, the letters number `n` and `n + 1` and the remaining
letters. -/
theorem take_append_cons_cons_drop (w : List I) (n : ℕ) (hn : n + 1 < w.length) :
    w.take n ++ w[n] :: w[n + 1] :: w.drop (n + 2) = w := by
  rw [← List.drop_eq_getElem_cons hn, ← List.drop_eq_getElem_cons (by omega),
    List.take_append_drop]

/-- The idempotent of the word of a sequence. -/
theorem wordIdem_ofFn (i : Seq ν) : wordIdem Q ν (List.ofFn i.1) = idem Q i := by
  rw [wordIdem_of_eq i.coe_ofFn, Seq.ofWord_ofFn]

/-- The dot on the strand `a` of the word of a sequence `i` is `x_{a,i}`. -/
theorem layerKLR_ofFn_dot (i : Seq ν) (a : Fin (Multiset.card ν)) :
    layerKLR Q ν ((List.ofFn i.1).take a, (i a, none), (List.ofFn i.1).drop (a + 1)) =
      dot Q a i := by
  have hl : a.1 < (List.ofFn i.1).length := by rw [List.length_ofFn]; exact a.2
  have h := layerKLR_dot (Q := Q) i.coe_ofFn (u := (List.ofFn i.1).take a)
    (v := (List.ofFn i.1).drop (a + 1)) (s := i a)
    (by
      have := take_append_cons_drop (List.ofFn i.1) a hl
      rwa [List.getElem_ofFn] at this) a
    (by rw [List.length_take, min_eq_left hl.le])
  rw [h, Seq.ofWord_ofFn]

/-- The crossing of the strands `a`, `a + 1` of the word of a sequence `i` is `τ_{a,i}`. -/
theorem layerKLR_ofFn_cross (i : Seq ν) (a : Fin (Multiset.card ν - 1)) :
    layerKLR Q ν ((List.ofFn i.1).take a, (i (lo a), some (i (hi a))),
      (List.ofFn i.1).drop (a + 2)) = cross Q a i := by
  have hl : a.1 + 1 < (List.ofFn i.1).length := by rw [List.length_ofFn]; omega
  have h := layerKLR_cross (Q := Q) i.coe_ofFn (u := (List.ofFn i.1).take a)
    (v := (List.ofFn i.1).drop (a + 2)) (s := i (lo a)) (t := i (hi a))
    (by
      have := take_append_cons_cons_drop (List.ofFn i.1) a hl
      rwa [List.getElem_ofFn, List.getElem_ofFn] at this) a
    (by rw [List.length_take, min_eq_left (by omega)])
  rw [h, Seq.ofWord_ofFn]

end Comparison

section Adjacent

variable {I : Type u} {k : Type w} [CommRing k]
  {R : Unit → List I → List I → Set (PreCell k I (HalfGen I))}

/-- For the matrix of a graph and two vertices `s`, `t` joined by an edge, the two ways of
crossing the three strands of `E_s E_t E_s` differ by the identity. -/
theorem halfCross_braid_sub_of_adj (G : SimpleGraph I)
    (hR : ∀ x y, halfRel k (graphDatum G) x y ⊆ R () x y) {s t : I} (h : G.Adj s t) :
    (halfWord [s] : (PresentedBicategory.mk () : PresentedBicategory k
      (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶
        PresentedBicategory.mk ()) ◁ halfCrossCell s t ≫
        (α_ _ _ _).inv ≫ halfCrossCell s s ▷ halfWord [t] ≫ (α_ _ _ _).hom ≫
          halfWord [s] ◁ halfCrossCell t s -
      (α_ _ _ _).inv ≫ halfCrossCell t s ▷ halfWord [s] ≫ (α_ _ _ _).hom ≫
        halfWord [t] ◁ halfCrossCell s s ≫ (α_ _ _ _).inv ≫
          halfCrossCell s t ▷ halfWord [s] ≫ (α_ _ _ _).hom = 𝟙 _ := by
  have h1 := halfCross_braid_sub_of_eq_pow_add_pow hR h.ne 1 1
    (by simp [graphDatum, h.ne, h])
  simpa [End.one_def] using h1

end Adjacent

section Edge

variable (k : Type w) [CommRing k]

/-- The letters of the word `0 1 0` are those of `edgeNu`. -/
theorem coe_edge_word : (([0, 1, 0] : List (Fin 2)) : Multiset (Fin 2)) = edgeNu := by
  decide

/-- For two colours joined by an edge and a nontrivial ring of coefficients, the identity of
`E_0 E_1 E_0` is not zero. -/
theorem halfId_edge_ne_zero [Nontrivial k] :
    𝟙 (halfWord [0, 1, 0] : (PresentedBicategory.mk () : PresentedBicategory k
      (fun (_ : Fin 2) (a : Unit) => a) (fun _ : HalfGen (Fin 2) => ()) HalfGen.dom HalfGen.cod
      fun _ x y => halfRel k (graphDatum (⊤ : SimpleGraph (Fin 2))) x y) ⟶
        PresentedBicategory.mk ()) ≠ 0 := by
  intro h
  have h1 := congrArg (halfKLR (graphDatum (k := k) (⊤ : SimpleGraph (Fin 2))) edgeNu _ _) h
  rw [halfKLR_id, map_zero] at h1
  have h2 : wordIdem (graphDatum (k := k) (⊤ : SimpleGraph (Fin 2))) edgeNu [0, 1, 0] = 0 := h1
  rw [wordIdem_of_eq coe_edge_word] at h2
  exact idem_edge_ne_zero k _ h2

/-- For two colours joined by an edge and a ring of coefficients in which `2 ≠ 0`, the dot on
the first strand of `E_0 E_1 E_0` is not the dot on its third strand. -/
theorem halfDot_edge_ne (h2 : (2 : k) ≠ 0) :
    halfDotCell 0 ▷ (halfWord [1] ≫ halfWord [0]) ≠
      (halfWord [0] : (PresentedBicategory.mk () : PresentedBicategory k
        (fun (_ : Fin 2) (a : Unit) => a) (fun _ : HalfGen (Fin 2) => ()) HalfGen.dom
        HalfGen.cod fun _ x y => halfRel k (graphDatum (⊤ : SimpleGraph (Fin 2))) x y) ⟶
          PresentedBicategory.mk ()) ◁ (halfWord [1] ◁ halfDotCell 0) := by
  intro h
  have e1 : halfDotCell 0 ▷ ((halfWord [1] : (PresentedBicategory.mk () : PresentedBicategory k
        (fun (_ : Fin 2) (a : Unit) => a) (fun _ : HalfGen (Fin 2) => ()) HalfGen.dom
        HalfGen.cod fun _ x y => halfRel k (graphDatum (⊤ : SimpleGraph (Fin 2))) x y) ⟶
          PresentedBicategory.mk ()) ≫ halfWord [0]) =
      cell (halfWord [0] ≫ halfWord [1] ≫ halfWord [0])
        (halfWord [0] ≫ halfWord [1] ≫ halfWord [0])
        (FreeAlgebra.ι k ([0, 1], (0, none), []))
        (by simpa [halfDot, halfWord] using halfDot_mem_cells (k := k) [0, 1] (0 : Fin 2) []) := by
    simp only [halfDotCell, cell_whiskerRight]
    exact cell_congr (by simp [halfDot, halfWord, whisk_ι])
  have e2 : (halfWord [0] : (PresentedBicategory.mk () : PresentedBicategory k
        (fun (_ : Fin 2) (a : Unit) => a) (fun _ : HalfGen (Fin 2) => ()) HalfGen.dom
        HalfGen.cod fun _ x y => halfRel k (graphDatum (⊤ : SimpleGraph (Fin 2))) x y) ⟶
          PresentedBicategory.mk ()) ◁ (halfWord [1] ◁ halfDotCell 0) =
      cell (halfWord [0] ≫ halfWord [1] ≫ halfWord [0])
        (halfWord [0] ≫ halfWord [1] ≫ halfWord [0])
        (FreeAlgebra.ι k ([], (0, none), [1, 0]))
        (by simpa [halfDot, halfWord] using halfDot_mem_cells (k := k) [] (0 : Fin 2) [1, 0]) := by
    simp only [halfDotCell, whiskerLeft_cell]
    exact cell_congr (by simp [halfDot, halfWord, whisk_ι])
  have h1 := congrArg (halfKLR (graphDatum (k := k) (⊤ : SimpleGraph (Fin 2))) edgeNu _ _) h
  rw [e1, e2, halfKLR_cell, halfKLR_cell, diagKLR_ι, diagKLR_ι] at h1
  have c1 := (layerKLR_corner (Q := graphDatum (k := k) (⊤ : SimpleGraph (Fin 2))) (ν := edgeNu)
    ([0, 1], ((0 : Fin 2), none), [])).1
  have c2 := (layerKLR_corner (Q := graphDatum (k := k) (⊤ : SimpleGraph (Fin 2))) (ν := edgeNu)
    ([], ((0 : Fin 2), none), [1, 0])).1
  have h3 : layerKLR (graphDatum (k := k) (⊤ : SimpleGraph (Fin 2))) edgeNu
      ([0, 1], ((0 : Fin 2), none), []) =
      layerKLR (graphDatum (k := k) (⊤ : SimpleGraph (Fin 2))) edgeNu
        ([], ((0 : Fin 2), none), [1, 0]) := c1.symm.trans (h1.trans c2)
  rw [layerKLR_dot coe_edge_word (u := [0, 1]) (v := []) rfl ⟨2, by decide⟩ rfl,
    layerKLR_dot coe_edge_word (u := []) (v := [1, 0]) rfl ⟨0, by decide⟩ rfl] at h3
  exact dot_edge_ne k h2 ⟨0, by decide⟩ ⟨2, by decide⟩ _ rfl rfl rfl h3.symm

end Edge

end KacMoody
