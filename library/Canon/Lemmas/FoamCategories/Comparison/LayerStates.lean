/-
The states of the layers of a diagram without unbounded weights.
-/
import Canon.FoamCategories.ColouredHomology
import Canon.Lemmas.FoamCategories.Comparison.KilledDiagram
import Canon.Lemmas.FoamCategories.Complexes.StateSplitting
import Canon.Lemmas.FoamCategories.Invariance.CurlMoves

/-!
# The states of a layer

Without the unbounded weights the complex of a crossing of two forward strands has one term for
each state `t` of the crossing, in the degree `t - b` at a positive and `b - t` at a negative
crossing, `b` the colour of the first strand.  The other terms vanish since a weight of theirs
leaves the bounds.

* `FoamCat.LayerState`, `FoamCat.layerDegree`: the states of a layer and their degrees.
* `FoamCat.layerTerm`, `FoamCat.layerDiff`: their terms and the differential between them.
* `FoamCat.isZero_killedLayer_X`: **the other terms vanish**.
* `FoamCat.layerSplitting`: the complex of a layer split over its states.
* `FoamCat.nonempty_layerTerm_iso`: **a term is a shifted product of divided powers**.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits KacMoody Diagram.Layered
  MatrixFactorization PresentedBicategory
open scoped ZeroObject

noncomputable section

namespace FoamCat

open ColouredKR (signOf)

variable {n : ℕ}

/-- The states of a layer: those of its crossing, seen with both strands upwards, the second
strand at the bottom left. -/
@[reducible] def LayerState : LinkLayer n → Type
  | (_, .inr (.inr (.inr (x, y, _))), _) => CrossingState y.colour x.colour
  | (_, .inl _, _) => Unit
  | (_, .inr (.inl _), _) => Unit
  | (_, .inr (.inr (.inl _)), _) => Unit

instance : ∀ l : LinkLayer n, Fintype (LayerState l)
  | (_, .inr (.inr (.inr (x, y, _))), _) =>
    inferInstanceAs (Fintype (CrossingState y.colour x.colour))
  | (_, .inl _, _) => inferInstanceAs (Fintype Unit)
  | (_, .inr (.inl _), _) => inferInstanceAs (Fintype Unit)
  | (_, .inr (.inr (.inl _)), _) => inferInstanceAs (Fintype Unit)

/-- The degree of the term of a state in the complex of its layer. -/
def layerDegree : ∀ l : LinkLayer n, LayerState l → ℤ
  | (_, .inr (.inr (.inr (x, _, over))), _), t => signOf (!over) * ((t.1 : ℕ) - (x.colour : ℤ))
  | (_, .inl _, _), _ => 0
  | (_, .inr (.inl _), _), _ => 0
  | (_, .inr (.inr (.inl _)), _), _ => 0

/-- Different states have different degrees. -/
theorem layerDegree_injective : ∀ l : LinkLayer n, Function.Injective (layerDegree l)
  | (_, .inr (.inr (.inr (x, y, over))), _) => fun t t' h => by
    have h' : ((t.1 : ℕ) : ℤ) = (t'.1 : ℕ) := by
      cases over <;> simpa [layerDegree, signOf] using h
    exact Subtype.ext (Fin.ext (by exact_mod_cast h'))
  | (_, .inl _, _) => fun _ _ _ => rfl
  | (_, .inr (.inl _), _) => fun _ _ _ => rfl
  | (_, .inr (.inr (.inl _)), _) => fun _ _ _ => rfl

/-- Both strands of a crossing of the layer run forwards. -/
def IsForwardLayer : LinkLayer n → Prop
  | (_, .inr (.inr (.inr (x, y, _))), _) => x.forward = true ∧ y.forward = true
  | (_, .inl _, _) => True
  | (_, .inr (.inl _), _) => True
  | (_, .inr (.inr (.inl _)), _) => True

/-- The strands of the crossing of a layer whose strands run forwards. -/
theorem IsForwardLayer.forward {l : LinkLayer n} (hl : IsForwardLayer l) {x y : Strand n}
    {over : Bool} (h : l.2.1 = Piece.cross x y over) : x.forward = true ∧ y.forward = true := by
  obtain ⟨p, g, q⟩ := l
  obtain rfl : g = _ := h
  exact hl

/-- The letters of a layer at a state: the word of its divided powers. -/
def layerLetters (s : ℕ) : ∀ l : LinkLayer n, LayerState l → List (ℤˣ × ℕ × ℕ)
  | (_, .inl _, _), _ => []
  | (p, .inr (.inl x), q), _ => capWord s p x q
  | (p, .inr (.inr (.inl x)), q), _ => cupWord s p x q
  | (p, .inr (.inr (.inr (x, y, over))), _), t =>
    if (bif over then decide (y.colour < x.colour) else decide (x.colour < y.colour)) then
      [(1, p.length, y.colour + t.1 - x.colour), (-1, p.length, (t.1 : ℕ))]
    else [(-1, p.length, (t.1 : ℕ)), (1, p.length, y.colour + t.1 - x.colour)]

variable (k : Type u) [Field k] (s : ℕ)

/-- The term of a state in the complex of a layer without unbounded weights. -/
abbrev layerTerm (l : LinkLayer n) (t : LayerState l) :
    killedWeight (k := k) n (stageWeight s (l.dom Strand.reverse PEmpty.elim)) ⟶
      killedWeight n (stageWeight s (l.cod Strand.reverse PEmpty.elim)) :=
  (killedLayer k s l).1.X (layerDegree l t)

/-- The differential between the terms of two states. -/
abbrev layerDiff (l : LinkLayer n) (t t' : LayerState l) :
    layerTerm k s l t ⟶ layerTerm k s l t' :=
  (killedLayer k s l).1.d (layerDegree l t) (layerDegree l t')

variable {k s}

/-- The weight after equal letters. -/
theorem wordAct_replicate_gl {m : ℕ} (σ : ℤˣ) (i : Fin (m - 1)) (lam : Fin m → ℤ) :
    ∀ b : ℕ, wordAct (act (glRoot m)) (List.replicate b (σ, i)) lam =
      lam + (b : ℤ) • ((σ : ℤ) • glRoot m i)
  | 0 => by simp
  | b + 1 => by
    rw [List.replicate_succ, wordAct_cons, wordAct_replicate_gl σ i lam b, act]
    push_cast
    simp [add_smul]
    abel

/-- A product of two blocks whose right one leaves the bounds is killed. -/
theorem isZero_toKilled_twoBlock {m : ℕ} {ε : ℤˣ} {i : Fin (m - 1)} {a b : ℕ}
    {lam : Fin m → ℤ}
    (hab : (ε : ℤ) * (QuantumGroup.ReductiveDatum.gl m).coroot i lam = (b : ℤ) - a) (t : ℤ)
    (j : Fin m) (hbad : (lam + (b : ℤ) • ((↑(-ε) : ℤ) • glRoot m i)) j < 0) :
    IsZero ((toKilled (k := k) n lam (glReflect i lam)).obj
      (blocksObj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
        (QuantumGroup.glCartan m)
        (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j)
        (fun i => glQ_self k i) (glQ_isWeightedHomogeneous k) ε i lam a b hab t)) := by
  refine (IsZero.iff_id_eq_zero _).2 (id_killedFunctor_blocksObj_eq_zero hab t le_rfl ?_)
  show ¬ IsBounded n _
  rw [wordAct_replicate_gl]
  intro hb
  have := hb j
  omega

/-- The labels at a crossing of two forward strands. -/
theorem stageWeight_forward_pair {p q : List (Strand n)} {x y : Strand n}
    (hp : p.length < 2 * s - 1) (hx : x.forward = true) (hy : y.forward = true) :
    stageWeight s (p ++ [x, y] ++ q) ⟨p.length, by omega⟩ = x.colour ∧
      stageWeight s (p ++ [x, y] ++ q) ⟨p.length + 1, by omega⟩ = y.colour := by
  simpa [Strand.label, hx, hy] using stageWeight_apply_pair p q x y hp

/-- The height of the weight before a crossing of two forward strands. -/
theorem coroot_stageWeight_forward {p q : List (Strand n)} {x y : Strand n}
    (hp : p.length < 2 * s - 1) (hx : x.forward = true) (hy : y.forward = true) :
    (QuantumGroup.ReductiveDatum.gl (2 * s)).coroot ⟨p.length, hp⟩
      (stageWeight s (p ++ [x, y] ++ q)) = (x.colour : ℤ) - y.colour := by
  rw [coroot_apply_gl _ _ (x := ⟨p.length, by omega⟩) (y := ⟨p.length + 1, by omega⟩) rfl rfl,
    (stageWeight_forward_pair hp hx hy).1, (stageWeight_forward_pair hp hx hy).2]

/-- The shift of a crossing of two forward strands. -/
theorem crossingShift_forward {x y : Strand n} (hx : x.forward = true) (hy : y.forward = true)
    (over : Bool) : crossingShift x y over = signOf (!over) * (min x.colour y.colour : ℕ) := by
  cases over <;> simp [crossingShift, strandCrossingSign, signOf, hx, hy]

/-- A degree of the complex of a crossing is that of a state if it lies between those of the
extreme ones. -/
theorem mem_range_layerDegree {p q : List (Strand n)} {x y : Strand n} {over : Bool} {d : ℤ}
    (h₀ : 0 ≤ signOf (!over) * d + (min x.colour y.colour : ℕ)) (h₁ : signOf (!over) * d ≤ 0) :
    d ∈ Set.range (layerDegree ((p, .inr (.inr (.inr (x, y, over))), q) : LinkLayer n)) := by
  refine ⟨⟨⟨((x.colour : ℤ) + signOf (!over) * d).toNat, by omega⟩, ?_⟩, ?_⟩
  · simp only
    omega
  · cases over <;> simp [layerDegree, signOf] at h₀ h₁ ⊢ <;> omega

/-- The terms of the complex of a crossing outside the degrees of its states are killed. -/
theorem isZero_killedCrossing_outside {p q : List (Strand n)} {x y : Strand n} {over : Bool}
    (hp : p.length < 2 * s - 1) (hx : x.forward = true) (hy : y.forward = true)
    {mu : Fin (2 * s) → ℤ}
    (h : glReflect ⟨p.length, hp⟩ (stageWeight s (p ++ [x, y] ++ q)) = mu) {d : ℤ}
    (hd : d ∉ Set.range (layerDegree ((p, .inr (.inr (.inr (x, y, over))), q) : LinkLayer n))) :
    IsZero ((killedCrossing k n x y over ⟨p.length, hp⟩ _ mu h).1.X d) := by
  by_cases hlive : (glCrossingShape k x y over ⟨p.length, hp⟩
      (stageWeight s (p ++ [x, y] ++ q))).live d
  swap
  · exact isZero_killedCrossing_X x y over h hlive
  obtain ⟨_, ⟨e⟩⟩ := nonempty_killedCrossing_X (n := n) x y over h hlive
  subst h
  refine IsZero.of_iso ?_ e
  have hco := coroot_stageWeight_forward (q := q) hp hx hy
  have hK := crossingShift_forward hx hy over
  obtain ⟨hl, hr⟩ := stageWeight_forward_pair (q := q) hp hx hy
  have hd' : ¬ (0 ≤ signOf (!over) * d + (min x.colour y.colour : ℕ) ∧ signOf (!over) * d ≤ 0) :=
    fun h => hd (mem_range_layerDegree h.1 h.2)
  cases over
  · simp only [signOf, Bool.not_false, if_true, one_mul] at hd' hK
    have h0 : 0 ≤ d + crossingShift x y false := hlive
    refine isZero_toKilled_twoBlock (ε := rickardSign _) (rickardSign_mul _ _) _ ?_ ?_
    · exact if (x.colour : ℤ) < y.colour then ⟨p.length, by omega⟩
        else ⟨p.length + 1, by omega⟩
    · rw [hco]
      unfold rickardSign
      by_cases hlt : (x.colour : ℤ) < y.colour
      · rw [if_neg (by omega), if_pos hlt, Units.val_neg, Units.val_one, neg_one_smul, smul_neg,
          ← neg_smul, add_zsmul_glRoot_apply_left _ _ rfl, hl]
        omega
      · rw [if_pos (by omega), if_neg hlt, neg_neg, Units.val_one, one_smul,
          add_zsmul_glRoot_apply_right _ _ rfl, hr]
        omega
  · simp only [signOf, Bool.not_true, Bool.false_eq_true, if_false, neg_one_mul] at hd' hK
    have h0 : d + crossingShift x y true ≤ 0 := hlive
    refine isZero_toKilled_twoBlock (ε := rickardInvSign _) (rickardInvSign_mul _ _) _ ?_ ?_
    · exact if (y.colour : ℤ) < x.colour then ⟨p.length, by omega⟩
        else ⟨p.length + 1, by omega⟩
    · rw [hco]
      unfold rickardInvSign
      by_cases hlt : (y.colour : ℤ) < x.colour
      · rw [if_pos (by omega), if_pos hlt, Units.val_neg, Units.val_one, neg_one_smul, smul_neg,
          ← neg_smul, add_zsmul_glRoot_apply_left _ _ rfl, hl]
        omega
      · rw [if_neg (by omega), if_neg hlt, neg_neg, Units.val_one, one_smul,
          add_zsmul_glRoot_apply_right _ _ rfl, hr]
        omega

/-- **The terms of the complex of a layer outside the degrees of its states vanish.** -/
theorem isZero_killedLayer_X : ∀ l : LinkLayer n, IsForwardLayer l →
    ∀ d, d ∉ Set.range (layerDegree l) → IsZero ((killedLayer k s l).1.X d)
  | (_, .inl f, _), _, _, _ => f.elim
  | (_, .inr (.inl _), _), _, d, hd =>
    (toKilled n _ _).map_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ d
      fun e => hd ⟨(), e.symm⟩)
  | (_, .inr (.inr (.inl _)), _), _, d, hd =>
    (toKilled n _ _).map_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ d
      fun e => hd ⟨(), e.symm⟩)
  | (p, .inr (.inr (.inr (x, y, over))), q), hl, d, hd => by
    change IsZero ((toKilled (k := k) n _ _).obj ((if hp : p.length < 2 * s - 1 then
      glCrossingComplex (k := k) x y over ⟨p.length, hp⟩
        (stageWeight s (p ++ [x, y] ++ q)) (stageWeight s (p ++ [y, x] ++ q))
      else (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj 0).X d))
    split
    · rename_i hp
      exact isZero_killedCrossing_outside hp hl.1 hl.2 (stageWeight_cross p x y q hp) hd
    · exact (toKilled n _ _).map_isZero
        ((HomologicalComplex.eval _ _ d).map_isZero
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map_isZero (isZero_zero _)))

/-- The complex of a layer split over its states. -/
def layerSplitting (l : LinkLayer n) (hl : IsForwardLayer l) :
    Splitting (killedLayer k s l).1 (LayerState l) :=
  Splitting.ofIsZero _ (layerDegree l) (layerDegree_injective l) (isZero_killedLayer_X l hl)

/-- The term of a state of a crossing is the product of divided powers of its rungs. -/
theorem nonempty_killedCrossing_state {p q : List (Strand n)} {x y : Strand n} {over : Bool}
    (hp : p.length < 2 * s - 1) (hx : x.forward = true) (hy : y.forward = true)
    {mu : Fin (2 * s) → ℤ}
    (h : glReflect ⟨p.length, hp⟩ (stageWeight s (p ++ [x, y] ++ q)) = mu)
    (t : LayerState ((p, .inr (.inr (.inr (x, y, over))), q) : LinkLayer n)) :
    ∃ hw : stageWeight s (p ++ [x, y] ++ q) + QuantumGroup.Udot.wtDiv (glRoot (2 * s))
        (nodeWord (2 * s) (layerLetters s ((p, .inr (.inr (.inr (x, y, over))), q)) t)) = mu,
      Nonempty ((killedCrossing k n x y over ⟨p.length, hp⟩ _ mu h).1.X
          (layerDegree ((p, .inr (.inr (.inr (x, y, over))), q) : LinkLayer n) t) ≅
        (toKilled (k := k) n _ mu).obj (glDivPowObj
          (nodeWord (2 * s) (layerLetters s ((p, .inr (.inr (.inr (x, y, over))), q)) t))
          _ mu hw (-layerDegree ((p, .inr (.inr (.inr (x, y, over))), q) : LinkLayer n) t))) := by
  have h₁ : (t.1 : ℕ) ≤ x.colour := Nat.lt_succ_iff.mp t.1.isLt
  have h₂ := t.2
  have hco := coroot_stageWeight_forward (q := q) hp hx hy
  have hK := crossingShift_forward hx hy over
  set d := layerDegree ((p, .inr (.inr (.inr (x, y, over))), q) : LinkLayer n) t with hd
  let S := glCrossingShape k x y over ⟨p.length, hp⟩ (stageWeight s (p ++ [x, y] ++ q))
  have key : S.live d ∧ S.qShift d = -d ∧
      S.word d = nodeWord (2 * s) (layerLetters s ((p, .inr (.inr (.inr (x, y, over))), q)) t) := by
    cases over
    · simp only [layerDegree, signOf, Bool.not_false, if_true, one_mul] at hd hK
      simp only [S, glCrossingShape, glRickardShape, rickardShape, BlockShape.shift, hco, hK,
        layerLetters, cond_false]
      refine ⟨by omega, ?_, ?_⟩
      · simp [QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA,
          QuantumGroup.CartanDatum.ofSymm]
        omega
      · by_cases hlt : x.colour < y.colour
        · simp [twoBlock, rickardSign, nodeWord, hp, hlt]
          omega
        · simp [twoBlock, rickardSign, nodeWord, hp, hlt, not_lt.1 hlt]
          omega
    · simp only [layerDegree, signOf, Bool.not_true, Bool.false_eq_true, if_false, neg_one_mul]
        at hd hK
      simp only [S, glCrossingShape, glRickardShape, rickardInvShape, BlockShape.shift, hco, hK,
        layerLetters, cond_true]
      refine ⟨by omega, ?_, ?_⟩
      · simp [QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA,
          QuantumGroup.CartanDatum.ofSymm]
        omega
      · by_cases hlt : y.colour < x.colour
        · simp [twoBlock, rickardInvSign, nodeWord, hp, hlt]
          omega
        · simp [twoBlock, rickardInvSign, nodeWord, hp, hlt, not_lt.1 hlt]
          omega
  obtain ⟨hw, e⟩ := nonempty_killedCrossing_X (n := n) x y over h key.1
  obtain ⟨-, hq, hword⟩ := key
  revert hw
  rw [show (glCrossingShape k x y over _ _).word d = _ from hword,
    show (glCrossingShape k x y over _ _).qShift d = -d from hq]
  exact fun hw e => ⟨hw, e⟩

/-- **A term of a layer is a shifted product of divided powers.** -/
theorem nonempty_layerTerm_iso : ∀ l : LinkLayer n, IsForwardLayer l →
    (l.dom Strand.reverse PEmpty.elim).length ≤ 2 * s →
    (l.cod Strand.reverse PEmpty.elim).length ≤ 2 * s →
    Even (l.dom Strand.reverse PEmpty.elim).length → ∀ t,
    ∃ hw : stageWeight s (l.dom Strand.reverse PEmpty.elim) +
        QuantumGroup.Udot.wtDiv (glRoot (2 * s)) (nodeWord (2 * s) (layerLetters s l t)) =
      stageWeight s (l.cod Strand.reverse PEmpty.elim),
      Nonempty (layerTerm k s l t ≅ (toKilled (k := k) n _ _).obj
        (glDivPowObj (nodeWord (2 * s) (layerLetters s l t)) _ _ hw (-layerDegree l t)))
  | (_, .inl f, _), _, _, _, _, _ => f.elim
  | (p, .inr (.inl x), q), _, hd, _, he, _ => by
    simp only [Layer.dom, Piece.dom, List.length_append, List.length_cons, List.length_nil]
      at hd he
    have hw : stageWeight s (p ++ [x.reverse, x] ++ q) + QuantumGroup.Udot.wtDiv (glRoot (2 * s))
        (nodeWord (2 * s) (capWord s p x q)) = stageWeight s (p ++ [] ++ q) := by
      simpa using stageWeight_cap (s := s) p x q
        (by obtain ⟨c, hc⟩ := he; exact ⟨c - 1, by omega⟩) (by omega)
    refine ⟨hw, ⟨(toKilled n _ _).mapIso
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _ ≪≫
        eqToIso ((dif_pos hw).trans ((glDividedPower_eq_glDivPowObj _ _ _ hw).trans ?_)))⟩⟩
    exact congrArg (glDivPowObj (k := k) _ _ _ hw) neg_zero.symm
  | (p, .inr (.inr (.inl x)), q), _, _, hc, he, _ => by
    simp only [Layer.dom, Layer.cod, Piece.dom, Piece.cod, List.length_append, List.length_cons,
      List.length_nil] at hc he
    have hw : stageWeight s (p ++ [] ++ q) + QuantumGroup.Udot.wtDiv (glRoot (2 * s))
        (nodeWord (2 * s) (cupWord s p x q)) = stageWeight s (p ++ [x, x.reverse] ++ q) := by
      simpa using stageWeight_cup (s := s) p x q (by simpa using he) (by omega)
    refine ⟨hw, ⟨(toKilled n _ _).mapIso
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _ ≪≫
        eqToIso ((dif_pos hw).trans ((glDividedPower_eq_glDivPowObj _ _ _ hw).trans ?_)))⟩⟩
    exact congrArg (glDivPowObj (k := k) _ _ _ hw) neg_zero.symm
  | (p, .inr (.inr (.inr (x, y, over))), q), hl, hd, _, _, t => by
    simp only [Layer.dom, Piece.dom, List.length_append, List.length_cons, List.length_nil] at hd
    have hp : p.length < 2 * s - 1 := by omega
    obtain ⟨hw, ⟨e⟩⟩ := nonempty_killedCrossing_state (k := k) (q := q) (over := over) hp hl.1 hl.2
      (stageWeight_cross p x y q hp) t
    refine ⟨hw, ⟨eqToIso ?_ ≪≫ e⟩⟩
    change ((toKilled (k := k) n _ _).obj ((if hp : p.length < 2 * s - 1 then
      glCrossingComplex (k := k) x y over ⟨p.length, hp⟩
        (stageWeight s (p ++ [x, y] ++ q)) (stageWeight s (p ++ [y, x] ++ q))
      else (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj 0).X _)) = _
    rw [dif_pos hp]
    rfl

end FoamCat

end
