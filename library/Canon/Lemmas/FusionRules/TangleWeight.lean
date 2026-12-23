import Canon.FusionRules.TangleWord
import Canon.Lemmas.FusionRules.GroupLine

/-!
# The weight of a word of elementary tangles

For a function `β` of two labels with values in a field `k`, the weight of a word of elementary
tangles is the product of `β a b` over the crossings `X₊` of a strand labelled `a` over a strand
labelled `b`, and of `(β b a)⁻¹` over the crossings `X₋`; cups and caps have weight `1`. For a
commutative group `G` with `â = a⁻¹` the product of the labels of a row is the same below and
above a word, so the weight acts on the lines `W^x_l` of the group: this is the shape of the
maps that a pointed braided fusion category gives to tangles.

## Main definitions

* `FusionRules.TangleLetter.weight`, `FusionRules.TangleWord.weight`: the weight of an
  elementary tangle and of a word.
* `FusionRules.vecTangleMap β w x`: the map `W^x_r → W^x_{r'}` of the lines of a commutative
  group that multiplies by the weight of the word `w` from `r` to `r'`.
* `FusionRules.TangleLetter.linking`: the additive weight of an elementary tangle.
* `FusionRules.TangleWord.target`: the row above a list of simple tangles that starts at a given
  row.
-/

namespace FusionRules

universe u u'

variable {k : Type*} [Field k] {M : Type u} {dual : M → M}

namespace TangleWord

/-- Induction on a word of elementary tangles: a property of all words holds if it holds for
the empty words and passes from a word to the word with one more simple tangle below. -/
theorem induction_on {motive : ∀ {r r' : List M}, TangleWord dual r r' → Prop} {r r' : List M}
    (w : TangleWord dual r r') (nil : ∀ r, motive (nil r : TangleWord dual r r))
    (cons : ∀ (p : List M) (g : TangleLetter M) (s : List M) {r r' r'' : List M}
      (h : r = p ++ g.bottom dual ++ s) (h' : r' = p ++ g.top dual ++ s)
      (w : TangleWord dual r' r''), motive w → motive (cons p g s h h' w)) : motive w := by
  obtain ⟨l, hl⟩ := w
  induction l generalizing r with
  | nil =>
    cases hl
    exact nil _
  | cons t l ih =>
    obtain ⟨p, g, s⟩ := t
    exact cons p g s hl.1 rfl ⟨l, hl.2⟩ (ih hl.2)

/-- The empty word followed by a word `v` is `v`. -/
theorem nil_comp {r r' : List M} (v : TangleWord dual r r') : (nil r).comp v = v :=
  rfl

/-- A word with first letter `g` followed by a word `v` is the word with first letter `g` whose rest
is the rest of the first word followed by `v`. -/
theorem cons_comp (p : List M) (g : TangleLetter M) (s : List M) {r r' r'' r₃ : List M}
    (h : r = p ++ g.bottom dual ++ s) (h' : r' = p ++ g.top dual ++ s)
    (w : TangleWord dual r' r'') (v : TangleWord dual r'' r₃) :
    (cons p g s h h' w).comp v = cons p g s h h' (w.comp v) := by
  subst h'
  rfl

/-- The empty word with parallel strands on its two sides is the empty word `ofEq` between the two
equal rows. -/
theorem whisker_nil (p s : List M) {d r r' : List M} (h : r = p ++ d ++ s)
    (h' : r' = p ++ d ++ s) :
    (nil d : TangleWord dual d d).whisker p s h h' = ofEq (h.trans h'.symm) :=
  rfl

/-- A word with first letter `g` between the strands `q` and `t`, with the parallel strands `p` and
`s` on its two sides, has the first letter `g` between `p ++ q` and `t ++ s`, and its rest is the
rest of the word with `p` and `s` on its two sides. -/
theorem whisker_cons (p s q : List M) (g : TangleLetter M) (t : List M) {d d' c r r' : List M}
    (e : d = q ++ g.bottom dual ++ t) (e' : d' = q ++ g.top dual ++ t)
    (w : TangleWord dual d' c) (h : r = p ++ d ++ s) (h' : r' = p ++ c ++ s) :
    (cons q g t e e' w).whisker p s h h' =
      cons (p ++ q) g (t ++ s) (by rw [h, e]; simp) rfl
        (w.whisker p s (by rw [e']; simp) h') := by
  subst e'
  rfl

/-- Changing the labels of the empty word on the row `r` by `f` gives the empty word on the row
`r.map f`. -/
theorem map_nil {N : Type u'} {dual' : N → N} (f : M → N)
    (hf : ∀ a, f (dual a) = dual' (f a)) (r : List M) :
    (nil r : TangleWord dual r r).map f hf = nil (r.map f) :=
  rfl

/-- Changing the labels of a word by `f` changes the labels of its first letter and of the strands
beside it by `f`, and the rest is the rest of the word with its labels changed by `f`. -/
theorem map_cons {N : Type u'} {dual' : N → N} (f : M → N)
    (hf : ∀ a, f (dual a) = dual' (f a)) (p : List M) (g : TangleLetter M) (s : List M)
    {r r' r'' : List M} (h : r = p ++ g.bottom dual ++ s) (h' : r' = p ++ g.top dual ++ s)
    (w : TangleWord dual r' r'') :
    (cons p g s h h' w).map f hf =
      cons (p.map f) (g.map f) (s.map f)
        (by rw [h, TangleLetter.bottom_map f hf]; simp)
        (by rw [h', TangleLetter.top_map f hf]; simp) (w.map f hf) := by
  subst h'
  rfl

end TangleWord

/-- The weight of an elementary tangle for a function `β` of two labels: `β a b` for the
crossing `X₊` of a strand labelled `a` over a strand labelled `b`, `(β b a)⁻¹` for the crossing
`X₋`, which is the inverse of the crossing `X₊` with the labels `b` and `a`, and `1` for a cup
and for a cap. -/
noncomputable def TangleLetter.weight (β : M → M → k) : TangleLetter M → k
  | crossing a b => β a b
  | crossingInv a b => (β b a)⁻¹
  | cup _ => 1
  | cap _ => 1

/-- The weight of a word of elementary tangles for a function `β` of two labels: the product of
the weights of its elementary tangles. -/
noncomputable def TangleWord.weight (β : M → M → k) {r r' : List M} (w : TangleWord dual r r') :
    k :=
  (w.1.map fun t => t.2.1.weight β).prod

namespace TangleWord

/-- The weight of the empty word is `1`. -/
theorem weight_nil (β : M → M → k) (r : List M) : (nil r : TangleWord dual r r).weight β = 1 :=
  List.prod_nil

/-- The weight of a word is the weight of its first letter times the weight of the rest. -/
theorem weight_cons (β : M → M → k) (p : List M) (g : TangleLetter M) (s : List M)
    {r r' r'' : List M} (h : r = p ++ g.bottom dual ++ s) (h' : r' = p ++ g.top dual ++ s)
    (w : TangleWord dual r' r'') : (cons p g s h h' w).weight β = g.weight β * w.weight β :=
  List.prod_cons

/-- The weight of the empty word `ofEq h` between two equal rows is `1`. -/
theorem weight_ofEq (β : M → M → k) {r r' : List M} (h : r = r') :
    (ofEq h : TangleWord dual r r').weight β = 1 :=
  List.prod_nil

/-- The weight of one word above another is the product of the weights. -/
theorem weight_comp (β : M → M → k) {r r' r'' : List M} (w : TangleWord dual r r')
    (v : TangleWord dual r' r'') : (w.comp v).weight β = w.weight β * v.weight β := by
  change ((w.1 ++ v.1).map _).prod = _
  rw [List.map_append, List.prod_append]
  rfl

/-- Parallel strands beside a word do not change its weight. -/
theorem weight_whisker (β : M → M → k) (p s : List M) {d c r r' : List M}
    (w : TangleWord dual d c) (h : r = p ++ d ++ s) (h' : r' = p ++ c ++ s) :
    (w.whisker p s h h').weight β = w.weight β := by
  change ((w.1.map _).map _).prod = _
  rw [List.map_map]
  rfl

/-- The weight of a word with changed labels is the weight of the word for the function of the
changed labels. -/
theorem weight_map {N : Type u'} {dual' : N → N} (β : N → N → k) (f : M → N)
    (hf : ∀ a, f (dual a) = dual' (f a)) {r r' : List M} (w : TangleWord dual r r') :
    (w.map f hf).weight β = w.weight fun a b => β (f a) (f b) := by
  change ((w.1.map _).map _).prod = (w.1.map _).prod
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rcases t with ⟨p, ⟨a, b⟩ | ⟨a, b⟩ | a | a, s⟩ <;> rfl

/-- For labels in a commutative group with `â = a⁻¹`, the rows below and above a word have the
same product. -/
theorem prod_eq {G : Type u} [CommGroup G] {r r' : List G}
    (w : TangleWord (fun a : G => a⁻¹) r r') : r.prod = r'.prod := by
  induction w using induction_on with
  | nil r => rfl
  | cons p g s h h' w ih =>
    rw [← ih, h, h']
    rcases g with ⟨a, b⟩ | ⟨a, b⟩ | a | a
    · simp [TangleLetter.bottom, TangleLetter.top, mul_left_comm]
    · simp [TangleLetter.bottom, TangleLetter.top, mul_left_comm]
    · simp [TangleLetter.bottom, TangleLetter.top]
    · simp [TangleLetter.bottom, TangleLetter.top]

end TangleWord

/-- The additive weight of an elementary tangle for a function `c` of two labels with values in
a commutative group: `c a b` for the crossing `X₊` of a strand labelled `a` over a strand
labelled `b`, `-c b a` for the crossing `X₋`, and `0` for a cup and for a cap. -/
def TangleLetter.linking {A : Type*} [AddCommGroup A] (c : M → M → A) : TangleLetter M → A
  | crossing a b => c a b
  | crossingInv a b => -c b a
  | cup _ => 0
  | cap _ => 0

/-- The row above a list of simple tangles that starts at the row `r`, if every simple tangle
starts at the row where the one before ends. -/
def TangleWord.target [DecidableEq M] (dual : M → M) :
    List (List M × TangleLetter M × List M) → List M → Option (List M)
  | [], r => some r
  | (p, g, s) :: w, r =>
    if r = p ++ g.bottom dual ++ s then target dual w (p ++ g.top dual ++ s) else none

/-- The row above a list `w` of simple tangles that starts at the row `r` is `r'` exactly when `w`
is a word from `r` to `r'`. -/
theorem TangleWord.target_eq_some_iff [DecidableEq M]
    (w : List (List M × TangleLetter M × List M)) (r r' : List M) :
    target dual w r = some r' ↔ IsWord dual w r r' := by
  induction w generalizing r with
  | nil => exact Option.some_inj
  | cons t w ih =>
    obtain ⟨p, g, s⟩ := t
    by_cases h : r = p ++ g.bottom dual ++ s
    · rw [target, if_pos h, ih]
      exact (and_iff_right h).symm
    · rw [target, if_neg h]
      exact ⟨fun h' => absurd h' (by simp), fun h' => absurd h'.1 h⟩

variable {G : Type} [CommGroup G]

/-- The map `W^x_r → W^x_{r'}` between the lines of a commutative group `G` given by a word `w`
of elementary tangles from `r` to `r'` with labels in `G`, where `â = a⁻¹`, and a function `β`
of two labels: the multiplication by the weight of `w`. -/
noncomputable def vecTangleMap (β : G → G → k) {r r' : List G}
    (w : TangleWord (fun a : G => a⁻¹) r r') (x : G) : vecSpace k G x r →ₗ[k] vecSpace k G x r' :=
  w.weight β • (Line.congr (by rw [w.prod_eq])).toLinearMap

/-- The map `vecTangleMap β w x` multiplies the scalar that a vector is by the weight of `w`. -/
theorem val_vecTangleMap (β : G → G → k) {r r' : List G}
    (w : TangleWord (fun a : G => a⁻¹) r r') (x : G) (v : vecSpace k G x r) :
    Line.val (x = r'.prod) (vecTangleMap β w x v) = w.weight β * Line.val (x = r.prod) v :=
  rfl

end FusionRules
