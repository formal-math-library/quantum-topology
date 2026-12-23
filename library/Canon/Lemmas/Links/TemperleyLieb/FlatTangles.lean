/-
The element of the Temperley–Lieb algebra given by a tangle without boxes.
-/
import Canon.Lemmas.Links.PlanarAlgebra.FlatTangles
import Canon.Lemmas.TemperleyLieb.GeneratorAlgebra
import Canon.TemperleyLieb.Linearization

/-!
# Tangles without boxes in the Temperley–Lieb algebra

A tangle without boxes with `k` end points on each edge gives an element of the Temperley–Lieb
algebra on `k` strands: the diagram that is left when its closed loops are removed, times the loop
value `δ` to the number of these loops. Stacking tangles multiplies the elements, the tangle `E i`
goes to a generator, and a further closed loop multiplies the element by `δ`.

## Main definition

* `Published.Links.FlatTangles.ofFlat δ S`: the element of the tangle `S`.
-/

namespace Published.Links.FlatTangles

open PlanarAlgebraB TemperleyLiebB TemperleyLiebB.Diagram TemperleyLiebB.lin TemperleyLiebB.TL

universe u

variable {K : Type u} [CommRing K] (δ : K)

/-- Diagrams with their numbers of points rewritten are stacked like the diagrams themselves. -/
theorem cast_comp_cast {l m p l' m' p' : ℕ} (hl : l = l') (hm : m = m') (hp : p = p')
    (a : Diagram l m) (b : Diagram m p) :
    (a.cast hl hm).comp (b.cast hm hp) = (a.comp b).cast hl hp ∧
      (a.cast hl hm).loops (b.cast hm hp) = a.loops b := by
  subst hl hm hp
  exact ⟨rfl, rfl⟩

/-- A cup between vertical strands under a cap at the same place: vertical strands and one closed
loop. -/
theorem insertCup_comp_insertCap (i q : ℕ) :
    (((Diagram.id i).tensor (Diagram.rainbowCup 1)).tensor (Diagram.id q)).comp
        (((Diagram.id i).tensor (Diagram.rainbowCap 1)).tensor (Diagram.id q)) =
          Diagram.id (i + 0 + q) ∧
      (((Diagram.id i).tensor (Diagram.rainbowCup 1)).tensor (Diagram.id q)).loops
        (((Diagram.id i).tensor (Diagram.rainbowCap 1)).tensor (Diagram.id q)) = 1 := by
  have h1 : (Diagram.rainbowCup 1).comp (Diagram.rainbowCap 1) = Diagram.id 0 := by decide
  have h2 : (Diagram.rainbowCup 1).loops (Diagram.rainbowCap 1) = 1 := by decide
  constructor
  · rw [tensor_comp, tensor_comp, h1, id_comp, id_comp, tensor_id, tensor_id]
  · rw [loops_tensor, loops_tensor, h2, loops_id_left, loops_id_left]

/-- A cap between vertical strands under a cup at the same place: the diagram of a generator, and no
closed loop. -/
theorem insertCap_comp_insertCup (i q : ℕ) :
    (((Diagram.id i).tensor (Diagram.rainbowCap 1)).tensor (Diagram.id q)).comp
        (((Diagram.id i).tensor (Diagram.rainbowCup 1)).tensor (Diagram.id q)) =
          Diagram.cupCap i (by omega) ∧
      (((Diagram.id i).tensor (Diagram.rainbowCap 1)).tensor (Diagram.id q)).loops
        (((Diagram.id i).tensor (Diagram.rainbowCup 1)).tensor (Diagram.id q)) = 0 := by
  have h1 : ((Diagram.rainbowCap 1).comp (Diagram.rainbowCup 1)).1 = capCup := by decide
  have h2 : (Diagram.rainbowCap 1).loops (Diagram.rainbowCup 1) = 0 := by decide
  constructor
  · rw [tensor_comp, tensor_comp, id_comp, id_comp]
    refine eq_cupCap_of_isCupCapAt _ ?_
    have h3 : IsCupCapAt ((Diagram.rainbowCap 1).comp (Diagram.rainbowCup 1)).1 0 := by
      rw [h1]
      exact isCupCapAt_capCup
    exact (h3.idPartner_tensorPartner i).tensorPartner_idPartner q
  · rw [loops_tensor, loops_tensor, h2, loops_id_left, loops_id_left]

/-- Vertical strands stacked under a diagram change nothing. -/
theorem id_stackPair {a b : ℕ} (p : Diagram a b × ℕ) : stackPair (Diagram.id a, 0) p = p := by
  refine Prod.ext (Diagram.id_comp p.1) ?_
  show 0 + p.2 + (Diagram.id a).loops p.1 = p.2
  rw [Diagram.loops_id_left, Nat.zero_add, Nat.add_zero]

/-- A closed loop in a row of strings: vertical strands and one circle. -/
theorem removeCircles_loop {c i : ℕ} (hi : i ≤ c) :
    removeCircles (TangleB.ofWord [Slice.cap i, Slice.cup i] (valid_cap_cup hi)) =
      (Diagram.id c, 1) := by
  have key : ∀ {q₁ q₂ a b : ℕ} (_ : q₁ = q₂) (h1 : i + 0 + q₁ = a) (h2 : i + (1 + 1) + q₁ = b)
      (h3 : i + (1 + 1) + q₂ = b) (h4 : i + 0 + q₂ = c) (h5 : a = c),
      stackPair (stackPair ((Diagram.id a).cast h5 rfl, 0)
        ((((Diagram.id i).tensor (Diagram.rainbowCup 1)).tensor (Diagram.id q₁)).cast h1 h2, 0))
        ((((Diagram.id i).tensor (Diagram.rainbowCap 1)).tensor (Diagram.id q₂)).cast h3 h4, 0) =
      (Diagram.id c, 1) := by
    intro q₁ q₂ a b hq h1 h2 h3 h4 h5
    subst hq h1 h2 h4
    obtain ⟨e1, e2⟩ := insertCup_comp_insertCap i q₁
    refine (congrArg (fun p => stackPair p _) (id_stackPair _)).trans (Prod.ext e1 ?_)
    exact (Nat.zero_add _).trans e2
  exact key (q₁ := c - 0 + 2 - 2 - i) (q₂ := c - i) (by omega) _ _ _ _ _

/-- A cup above a cap at the same place: the diagram of a generator, without circle. -/
theorem removeCircles_cup_cap {k i : ℕ} (hi : i + 2 ≤ k) :
    removeCircles (TangleB.ofWord [Slice.cup i, Slice.cap i] (valid_cup_cap false hi)) =
      (Diagram.cupCap i hi, 0) := by
  have key : ∀ {q₁ q₂ a b : ℕ} (_ : q₁ = q₂) (h1 : i + (1 + 1) + q₁ = a) (h2 : i + 0 + q₁ = b)
      (h3 : i + 0 + q₂ = b) (h4 : i + (1 + 1) + q₂ = k) (h5 : a = k),
      stackPair (stackPair ((Diagram.id a).cast h5 rfl, 0)
        ((((Diagram.id i).tensor (Diagram.rainbowCap 1)).tensor (Diagram.id q₁)).cast h1 h2, 0))
        ((((Diagram.id i).tensor (Diagram.rainbowCup 1)).tensor (Diagram.id q₂)).cast h3 h4, 0) =
      (Diagram.cupCap i hi, 0) := by
    intro q₁ q₂ a b hq h1 h2 h3 h4 h5
    subst hq h1 h2 h4
    obtain ⟨e1, e2⟩ := insertCap_comp_insertCup i q₁
    refine (congrArg (fun p => stackPair p _) (id_stackPair _)).trans (Prod.ext e1 ?_)
    exact (Nat.zero_add _).trans e2
  exact key (q₁ := k - 2 + 0 - i) (q₂ := k - 2 - i) (by omega) _ _ _ _ _

/-- The circles of three stacked tangles, the middle one being a closed loop in a row of strings:
one circle more than without it, and the same diagram. -/
theorem removeCircles_insert_loop {a b c i : ℕ} {u v : List (Slice NoLabel)}
    (hu : Valid false a u c) (hv : Valid false c v b) (hi : i ≤ c)
    (h : Valid false a (u ++ v) b) (h' : Valid false a (u ++ [Slice.cap i, Slice.cup i] ++ v) b) :
    removeCircles (TangleB.ofWord _ h') =
      ((removeCircles (TangleB.ofWord _ h)).1, (removeCircles (TangleB.ofWord _ h)).2 + 1) := by
  have e1 : removeCircles (TangleB.ofWord _ h) =
      stackPair (removeCircles (TangleB.ofWord v hv)) (removeCircles (TangleB.ofWord u hu)) :=
    removeCircles_comp (TangleB.ofWord u hu) (TangleB.ofWord v hv)
  have e2 : removeCircles (TangleB.ofWord _ h') =
      stackPair (removeCircles (TangleB.ofWord v hv))
        (stackPair (removeCircles (TangleB.ofWord _ (valid_cap_cup hi)))
          (removeCircles (TangleB.ofWord u hu))) :=
    (removeCircles_comp (TangleB.ofWord _ (hu.append (valid_cap_cup hi)))
      (TangleB.ofWord v hv)).trans (congrArg (stackPair (removeCircles (TangleB.ofWord v hv)))
        (removeCircles_comp (TangleB.ofWord u hu) (TangleB.ofWord _ (valid_cap_cup hi))))
  have e3 : stackPair (Diagram.id c, 1) (removeCircles (TangleB.ofWord u hu)) =
      ((removeCircles (TangleB.ofWord u hu)).1, (removeCircles (TangleB.ofWord u hu)).2 + 1) := by
    refine Prod.ext (Diagram.id_comp _) ?_
    show 1 + _ + (Diagram.id c).loops _ = _
    rw [Diagram.loops_id_left, Nat.add_zero, Nat.add_comm]
  rw [e1, e2, removeCircles_loop hi, e3]
  refine Prod.ext rfl ?_
  show _ + (_ + 1) + _ = _ + _ + _ + 1
  ring

/-- The element of the Temperley–Lieb algebra on `k` strands of a tangle without boxes with `k` end
points on each edge: the diagram that is left when the closed loops are removed, times `δ` to the
number of these loops. -/
noncomputable def ofFlat {k : ℕ} (S : TangleB NoLabel false k k) : TL K δ k :=
  δ ^ (removeCircles S).2 • basis K δ k (removeCircles S).1

/-- The tangle of vertical strings gives the unit. -/
theorem ofFlat_one (k : ℕ) : ofFlat δ (1 : TangleB NoLabel false k k) = 1 := by
  show δ ^ 0 • basis K δ k (Diagram.id k) = 1
  rw [pow_zero, one_smul, basis_id]

/-- Stacking tangles multiplies their elements, the first factor being the tangle on top. -/
theorem ofFlat_mul {k : ℕ} (S S' : TangleB NoLabel false k k) :
    ofFlat δ (S * S') = ofFlat δ S * ofFlat δ S' := by
  have h := removeCircles_comp S S'
  have e : S * S' = S.comp S' := rfl
  rw [ofFlat, e, h, ofFlat, ofFlat, smul_mul_smul_comm, basis_mul_basis, smul_smul, pow_add,
    pow_add, mul_comm (δ ^ (removeCircles S').2)]

/-- The tangle `E i` gives the generator with a cup and a cap on the strands `i` and `i + 1`,
counted from `1`. -/
theorem ofFlat_jonesE {k i : ℕ} (hi : i + 1 < k) :
    ofFlat δ (TangleB.jonesE k (i + 1)) = gen K δ i hi := by
  have h : (TangleB.jonesE k (i + 1) : TangleB NoLabel false k k) =
      TangleB.ofWord [Slice.cup i, Slice.cap i] (valid_cup_cap false hi) := by
    unfold TangleB.jonesE
    rw [dif_pos ⟨Nat.le_add_left 1 i, hi⟩]
    rfl
  rw [h, ofFlat, removeCircles_cup_cap, pow_zero, one_smul, gen_eq]

/-- A further closed loop multiplies the element by `δ`. -/
theorem ofFlat_insert_loop {k c i : ℕ} {u v : List (Slice NoLabel)} (hu : Valid false k u c)
    (hv : Valid false c v k) (hi : i ≤ c) (h : Valid false k (u ++ v) k)
    (h' : Valid false k (u ++ [Slice.cap i, Slice.cup i] ++ v) k) :
    ofFlat δ (TangleB.ofWord _ h') = δ • ofFlat δ (TangleB.ofWord _ h) := by
  rw [ofFlat, removeCircles_insert_loop hu hv hi h h', ofFlat, smul_smul, pow_succ']

end Published.Links.FlatTangles
