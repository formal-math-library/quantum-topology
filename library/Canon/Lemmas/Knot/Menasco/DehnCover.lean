/-
The Dehn group of a prime alternating code acting on a cover of a square complex.
-/
import Canon.Lemmas.Diagram.PrimeAlternating
import Canon.Lemmas.Knot.Menasco.CoverTree
import Canon.Lemmas.Knot.Menasco.DehnGroup

/-!
# The Dehn group of a prime alternating code

The Dehn group of a diagram code is the fundamental group of the square complex with one vertex
above and one below the diagram, an edge for each region and a square for each crossing.  For an
alternating code the regions fall into two colours, which alternate round each square, and
primality says that a corner is determined by its vertex and its two edges.  So the group acts
freely on the cover of `Canon.Lemmas.Knot.Menasco.CoverTree`, a meridian moves the base along a
white and a black edge, and it follows that the centraliser of a meridian is commutative.

## Main results

* `Knot.DehnGroup.commute_of_commute_meridian`: elements commuting with one meridian of a prime
  alternating code commute with one another;
* `Knot.DehnGroup.meridian_ne_one`: the meridians of an alternating code are not trivial.
-/

namespace Knot

open Diagram

namespace Menasco

namespace SquareData

variable {H V K : Type*} (S : SquareData H V K)

/-- Following two paths one after the other. -/
theorem walkTo_append (l l' : List (H ⊕ V)) (w : S.Vertex) :
    S.walkTo (l ++ l') w = S.walkTo l (S.walkTo l' w) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.cons_append, walkTo, ih]; rfl

/-- The reversed path leads back. -/
theorem walkTo_reverse_walkTo (l : List (H ⊕ V)) (w : S.Vertex) :
    S.walkTo l.reverse (S.walkTo l w) = w := by
  induction l generalizing w with
  | nil => rfl
  | cons x l ih =>
    rw [List.reverse_cons, walkTo_append]
    simp only [walkTo, S.step_step, ih]

/-- The end of a reversed word lies over the same vertex. -/
theorem wordSide_reverse (l : List (H ⊕ V)) : wordSide l.reverse = wordSide l := by
  have key : ∀ (l l' : List (H ⊕ V)), wordSide (l ++ l') = xor (wordSide l) (wordSide l') := by
    intro l l'
    induction l with
    | nil => simp [wordSide]
    | cons x l ih => simp [wordSide, ih]
  induction l with
  | nil => rfl
  | cons x l ih => simp [wordSide, key, ih]

/-- A translation on a path from the base. -/
theorem translate_walkTo {t : S.Vertex} (ht : S.vside t = false) (l : List (H ⊕ V)) :
    S.translate t (S.walkTo l S.base) = S.walkTo l t := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [walkTo, S.translate_step ht, ih]; rfl

/-- Two translations that undo one another at the base undo one another. -/
theorem translate_translate {t t' : S.Vertex} (ht : S.vside t = false)
    (ht' : S.vside t' = false) (h : S.translate t t' = S.base) (w : S.Vertex) :
    S.translate t (S.translate t' w) = w := by
  rw [S.eq_walkTo_of_commute (f := fun w => S.translate t (S.translate t' w))
    (fun x w => by simp only [S.translate_step ht', S.translate_step ht]) w]
  have e : S.translate t' S.base = t' := rfl
  rw [e, h]
  exact Subtype.ext (S.walkTo_base w.2)

/-- The translation to a vertex over the base as a bijection. -/
noncomputable def translateEquiv (t : S.Vertex) (ht : S.vside t = false) :
    Equiv.Perm S.Vertex where
  toFun := S.translate t
  invFun := S.translate (S.walkTo t.1.reverse S.base)
  left_inv w := by
    refine S.translate_translate ?_ ht ?_ w
    · rw [S.vside_walkTo _ rfl, wordSide_reverse]; exact ht
    · calc S.walkTo t.1 (S.walkTo t.1.reverse S.base)
          = S.walkTo t.1.reverse.reverse (S.walkTo t.1.reverse S.base) := by rw [List.reverse_reverse]
        _ = S.base := S.walkTo_reverse_walkTo _ _
  right_inv w := by
    refine S.translate_translate ht ?_ ?_ w
    · rw [S.vside_walkTo _ rfl, wordSide_reverse]; exact ht
    · rw [S.translate_walkTo ht]
      have e : S.walkTo t.1 S.base = t := Subtype.ext (S.walkTo_base t.2)
      conv_lhs => arg 3; rw [← e]
      exact S.walkTo_reverse_walkTo _ _

/-- A bijection of the cover that commutes with the edges is the identity if it fixes the
base. -/
theorem eq_one_of_commute {f : Equiv.Perm S.Vertex}
    (hf : ∀ x w, f (S.step x w) = S.step x (f w)) (h : f S.base = S.base) : f = 1 := by
  refine Equiv.ext fun w => ?_
  rw [S.eq_walkTo_of_commute hf w, h]
  exact Subtype.ext (S.walkTo_base w.2)

end SquareData

variable (D : PD)

/-- The regions of a code, as the classes of corners on one boundary walk. -/
abbrev Region : Type := Quotient (Equiv.Perm.SameCycle.setoid D.nextCorner)

/-- The square complex of a prime code: a square for each crossing, whose corners are the darts,
and an edge for each region. -/
noncomputable def squareData (hp : D.IsPrime) : SquareData (Region D) (Region D) D.Dart where
  side d := D.isOver d
  wh d := if D.isOver d then ⟦d⟧ else ⟦D.rot d⟧
  bl d := if D.isOver d then ⟦D.rot d⟧ else ⟦d⟧
  nb d := if D.isOver d then D.rot d else (d.1, d.2 - 1)
  nw d := if D.isOver d then (d.1, d.2 - 1) else D.rot d
  nb_nb d := by
    by_cases h : D.isOver d = true <;> simp_all [PD.rot, D.isOver_rot, D.isOver_sub_one]
  nw_nw d := by
    by_cases h : D.isOver d = true <;> simp_all [PD.rot, D.isOver_rot, D.isOver_sub_one]
  nb_nw d := by
    obtain ⟨c, i⟩ := d
    have h : i - 1 - 1 = i + 1 + 1 := (by decide : ∀ j : ZMod 4, j - 1 - 1 = j + 1 + 1) i
    by_cases ho : D.isOver (c, i) = true <;> simp_all [PD.rot, D.isOver_rot, D.isOver_sub_one]
  bl_nb d := by
    by_cases h : D.isOver d = true <;> simp_all [PD.rot, D.isOver_rot, D.isOver_sub_one]
  wh_nw d := by
    by_cases h : D.isOver d = true <;> simp_all [PD.rot, D.isOver_rot, D.isOver_sub_one]
  side_nb d := by
    by_cases h : D.isOver d = true <;> simp_all [PD.rot, D.isOver_rot, D.isOver_sub_one]
  side_nw d := by
    by_cases h : D.isOver d = true <;> simp_all [PD.rot, D.isOver_rot, D.isOver_sub_one]
  ext d d' hs hw hb := by
    have key : ∀ e : D.Dart, D.nextCorner.SameCycle (D.edge e) (D.rot e) := fun e =>
      ⟨1, by rw [zpow_one, PD.nextCorner_edge]⟩
    rw [← hs] at hw hb
    have h : D.nextCorner.SameCycle d d' ∧ D.nextCorner.SameCycle (D.rot d) (D.rot d') := by
      cases ho : D.isOver d
      · simp only [ho, Bool.false_eq_true, if_false] at hw hb
        exact ⟨Quotient.exact hb, Quotient.exact hw⟩
      · simp only [ho, if_true] at hw hb
        exact ⟨Quotient.exact hw, Quotient.exact hb⟩
    exact (hp.2 d d' h.1 ((key d).trans (h.2.trans (key d').symm))).symm

/-- The edge of the region of a corner, coloured by the kind of the corner. -/
def letter (d : D.Dart) : Region D ⊕ Region D :=
  if D.isOver d then .inl ⟦d⟧ else .inr ⟦d⟧

/-- In an alternating code the coloured edge does not change along a region. -/
theorem letter_nextCorner (ha : D.IsAlternating) (d : D.Dart) :
    letter D (D.nextCorner d) = letter D d := by
  have h : D.nextCorner.SameCycle d (D.nextCorner d) := ⟨1, by simp⟩
  have e : (⟦D.nextCorner d⟧ : Region D) = ⟦d⟧ := Quotient.sound h.symm
  simp only [letter, ha.isOver_eq_of_sameCycle h, e]

variable (d₀ : D.Dart) (hp : D.IsPrime)

/-- The vertex to which the generator of the region of a corner takes the base. -/
noncomputable def generatorTarget (d : D.Dart) : (squareData D hp).Vertex :=
  (squareData D hp).step (letter D d₀)
    ((squareData D hp).step (letter D d) (squareData D hp).base)

/-- It lies over the base vertex. -/
theorem vside_generatorTarget (d : D.Dart) :
    (squareData D hp).vside (generatorTarget D d₀ hp d) = false := by
  simp [generatorTarget, SquareData.vside_step]
  rfl

/-- The translation of a generator. -/
noncomputable def generatorPerm (d : D.Dart) : Equiv.Perm (squareData D hp).Vertex :=
  (squareData D hp).translateEquiv _ (vside_generatorTarget D d₀ hp d)

/-- The translations of the generators commute with the edges. -/
theorem generatorPerm_step (d : D.Dart) (x : Region D ⊕ Region D)
    (w : (squareData D hp).Vertex) :
    generatorPerm D d₀ hp d ((squareData D hp).step x w) =
      (squareData D hp).step x (generatorPerm D d₀ hp d w) :=
  (squareData D hp).translate_step (vside_generatorTarget D d₀ hp d) x w

/-- The quotient of two generators takes the base along two edges. -/
theorem generatorPerm_mul_inv_base (d e : D.Dart) :
    (generatorPerm D d₀ hp d * (generatorPerm D d₀ hp e)⁻¹) (squareData D hp).base =
      (squareData D hp).step (letter D e) ((squareData D hp).step (letter D d)
        (squareData D hp).base) := by
  set S := squareData D hp
  have h0 : ∀ y, generatorPerm D d₀ hp y S.base = generatorTarget D d₀ hp y := fun y => rfl
  have h1 : (generatorPerm D d₀ hp e)⁻¹ S.base =
      S.step (letter D e) (S.step (letter D d₀) S.base) := by
    rw [Equiv.Perm.inv_eq_iff_eq, generatorPerm_step, generatorPerm_step, h0, generatorTarget,
      S.step_step, S.step_step]
  rw [Equiv.Perm.mul_apply, h1, generatorPerm_step, generatorPerm_step, h0, generatorTarget,
    S.step_step]

variable (ha : D.IsAlternating)

include ha in
/-- The translations of the generators satisfy the relations of Dehn's presentation. -/
theorem lift_generatorPerm_eq_one :
    ∀ r ∈ dehnRels D d₀, FreeGroup.lift (generatorPerm D d₀ hp) r = 1 := by
  set S := squareData D hp
  set T := generatorPerm D d₀ hp
  have hT : ∀ d x w, T d (S.step x w) = S.step x (T d w) := generatorPerm_step D d₀ hp
  rintro r ((⟨d, rfl⟩ | rfl) | ⟨d, hd, rfl⟩)
  · have e : T (D.nextCorner d) = T d := by
      simp only [T, generatorPerm, generatorTarget, letter_nextCorner D ha]
    simp [e]
  · refine S.eq_one_of_commute (fun x w => by simp [hT]) ?_
    simp only [FreeGroup.lift_apply_of]
    show generatorTarget D d₀ hp d₀ = S.base
    rw [generatorTarget, S.step_step]
  · have hinv : ∀ d x w, (T d)⁻¹ (S.step x w) = S.step x ((T d)⁻¹ w) := fun d x w => by
      rw [Equiv.Perm.inv_eq_iff_eq, hT]
      simp
    have hmul : ∀ a b x w, (T a * (T b)⁻¹) (S.step x w) = S.step x ((T a * (T b)⁻¹) w) :=
      fun a b x w => by simp only [Equiv.Perm.mul_apply, hinv, hT]
    obtain ⟨c, i⟩ := d
    have h1 : D.isOver (c, i + 1) = false := by rw [D.isOver_rot, hd]; rfl
    have h2 : D.isOver (c, i + 1 + 1) = true := by rw [D.isOver_rot, h1]; rfl
    have h3 : D.isOver (c, i + 1 + 1 + 1) = false := by rw [D.isOver_rot, h2]; rfl
    have h4 : i + 1 + 1 + 1 + 1 = i := (by decide : ∀ j : ZMod 4, j + 1 + 1 + 1 + 1 = j) i
    have key : T (c, i) * (T (c, i + 1))⁻¹ = T (c, i + 1 + 1 + 1) * (T (c, i + 1 + 1))⁻¹ := by
      refine Equiv.ext fun w => ?_
      rw [S.eq_walkTo_of_commute (hmul _ _) w, S.eq_walkTo_of_commute (hmul _ _) w]
      congr 1
      rw [generatorPerm_mul_inv_base, generatorPerm_mul_inv_base]
      simp only [letter, h1, h2, h3, (show D.isOver (c, i) = true from hd), if_true,
        Bool.false_eq_true, if_false]
      have hsq := S.step_square (k := (c, i + 1 + 1 + 1)) (w := S.base) h3
      simp only [S, squareData, h3, Bool.false_eq_true, if_false, PD.rot, h4,
        (show D.isOver (c, i) = true from hd), if_true, add_sub_cancel_right, h2] at hsq
      exact hsq
    simp only [PD.rot, _root_.map_mul, map_inv, FreeGroup.lift_apply_of, key]
    group

/-- The Dehn group of a prime alternating code acts on the cover. -/
noncomputable def dehnAction : DehnGroup D d₀ →* Equiv.Perm (squareData D hp).Vertex :=
  PresentedGroup.toGroup (lift_generatorPerm_eq_one D d₀ hp ha)

/-- A generator acts by its translation. -/
theorem dehnAction_of (d : D.Dart) :
    dehnAction D d₀ hp ha (DehnGroup.of D d₀ d) = generatorPerm D d₀ hp d :=
  PresentedGroup.toGroup.of _

/-- The action commutes with the edges. -/
theorem dehnAction_step (g : DehnGroup D d₀) (x : Region D ⊕ Region D)
    (w : (squareData D hp).Vertex) :
    dehnAction D d₀ hp ha g ((squareData D hp).step x w) =
      (squareData D hp).step x (dehnAction D d₀ hp ha g w) := by
  have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := dehnRels D d₀))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  induction hg using Subgroup.closure_induction generalizing w with
  | mem g hg =>
    obtain ⟨d, rfl⟩ := hg
    exact (congrArg (fun p : Equiv.Perm _ => p _) (dehnAction_of D d₀ hp ha d)).trans
      ((generatorPerm_step D d₀ hp d x w).trans
        (congrArg ((squareData D hp).step x)
          (congrArg (fun p : Equiv.Perm _ => p w) (dehnAction_of D d₀ hp ha d)).symm))
  | one => simp
  | mul g h _ _ hg hh => simp [hg, hh]
  | inv g _ hg =>
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hg]
    simp

/-- The values of the edges: the generators of their regions. -/
def regionValue (r : Region D ⊕ Region D) : DehnGroup D d₀ :=
  Quotient.lift (DehnGroup.of D d₀) (fun d d' h => by
    obtain ⟨k, rfl⟩ := h
    induction k generalizing d with
    | zero => simp
    | succ n ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ← ih, DehnGroup.of_nextCorner]
    | pred n ih =>
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ← ih]
      conv_lhs => rw [show d = D.nextCorner (D.nextCorner⁻¹ d) by simp]
      exact DehnGroup.of_nextCorner D d₀ _) (r.elim id id)

/-- The squares are relations for the generators. -/
theorem isSquareRelation_regionValue :
    (squareData D hp).IsSquareRelation (regionValue D d₀) := by
  rintro ⟨c, i⟩ (hk : D.isOver (c, i) = false)
  have h1 : D.isOver (c, i + 1) = true := by rw [D.isOver_rot, hk]; rfl
  have h3 : D.isOver (c, i - 1) = true := by rw [D.isOver_sub_one, hk]; rfl
  have h := DehnGroup.of_crossing D d₀ h1
  rw [mul_eq_one_iff_eq_inv] at h
  simp only [squareData, hk, h1, h3, PD.rot, Bool.false_eq_true, if_false, if_true, regionValue,
    Sum.elim_inl, Sum.elim_inr, id_eq, Quotient.lift_mk]
  simp only [DehnGroup.meridian, PD.rot, mul_inv_rev, inv_inv] at h
  rw [show i + 1 + 1 + 1 + 1 = i from (by decide : ∀ j : ZMod 4, j + 1 + 1 + 1 + 1 = j) i,
    show i + 1 + 1 + 1 = i - 1 from (by decide : ∀ j : ZMod 4, j + 1 + 1 + 1 = j - 1) i] at h
  exact h

/-- Translating multiplies the values on the left. -/
theorem value_dehnAction (g : DehnGroup D d₀) (w : (squareData D hp).Vertex) :
    SquareData.value (regionValue D d₀) (dehnAction D d₀ hp ha g w).1 =
      g * SquareData.value (regionValue D d₀) w.1 := by
  have hq := isSquareRelation_regionValue D d₀ hp
  have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := dehnRels D d₀))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  induction hg using Subgroup.closure_induction generalizing w with
  | mem g hg =>
    obtain ⟨d, rfl⟩ := hg
    refine (congrArg (fun p : Equiv.Perm _ => SquareData.value (regionValue D d₀) (p w).1)
      (dehnAction_of D d₀ hp ha d)).trans ?_
    show SquareData.value (regionValue D d₀) ((squareData D hp).walkTo w.1 _).1 = _
    rw [(squareData D hp).value_walkTo hq _ (vside_generatorTarget D d₀ hp d), generatorTarget,
      (squareData D hp).value_step hq, (squareData D hp).value_step hq,
      (squareData D hp).vside_step]
    have e : ∀ y, regionValue D d₀ (letter D y) = DehnGroup.of D d₀ y := fun y => by
      unfold letter
      split <;> rfl
    simp [SquareData.base, SquareData.value, SquareData.vside, wordSide, e, DehnGroup.of_base]
    rfl
  | one => simp
  | mul g h _ _ hg hh => simp [hg, hh, mul_assoc]
  | inv g _ hg =>
    have h := hg ((dehnAction D d₀ hp ha g⁻¹) w)
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply] at h
    rw [h, inv_mul_cancel_left]

end Menasco

namespace DehnGroup

variable {D : PD} {d₀ : D.Dart}

open Menasco in
/-- **The centraliser of a meridian of a prime alternating code is commutative**: two elements
that commute with the loop round one arc commute with one another. -/
theorem commute_of_commute_meridian (ha : D.IsAlternating) (hp : D.IsPrime) (d : D.Dart)
    {g g' : DehnGroup D d₀} (hg : Commute g (meridian D d₀ d))
    (hg' : Commute g' (meridian D d₀ d)) : Commute g g' := by
  let : MulAction (DehnGroup D d₀) (squareData D hp).Vertex :=
    MulAction.compHom _ (dehnAction D d₀ hp ha)
  have hfree : ∀ g : DehnGroup D d₀, g • (squareData D hp).base = (squareData D hp).base →
      g = 1 := fun g h => by
    have e := value_dehnAction D d₀ hp ha g (squareData D hp).base
    rw [show dehnAction D d₀ hp ha g (squareData D hp).base = (squareData D hp).base from h] at e
    simpa [SquareData.base, SquareData.value] using e.symm
  have hG : ∀ (g : DehnGroup D d₀) x (w : (squareData D hp).Vertex),
      g • (squareData D hp).step x w = (squareData D hp).step x (g • w) :=
    fun g x w => dehnAction_step D d₀ hp ha g x w
  have hb : ∀ a b, (of D d₀ a * (of D d₀ b)⁻¹) • (squareData D hp).base =
      (squareData D hp).step (letter D b) ((squareData D hp).step (letter D a)
        (squareData D hp).base) := fun a b => by
    show dehnAction D d₀ hp ha (of D d₀ a * (of D d₀ b)⁻¹) _ = _
    rw [map_mul, map_inv, dehnAction_of, dehnAction_of, generatorPerm_mul_inv_base]
  cases ho : D.isOver d
  · -- the inverse loop passes a white and then a black edge
    refine (squareData D hp).commute_of_commute_diagonal hG hfree (m := (meridian D d₀ d)⁻¹)
      (a := ⟦D.rot d⟧) (b := ⟦d⟧) ?_ hg.inv_right hg'.inv_right
    rw [meridian, mul_inv_rev, inv_inv, hb, letter, letter, PD.isOver_rot_eq_not, ho]
    rfl
  · refine (squareData D hp).commute_of_commute_diagonal hG hfree (m := meridian D d₀ d)
      (a := ⟦d⟧) (b := ⟦D.rot d⟧) ?_ hg hg'
    rw [meridian, hb, letter, letter, PD.isOver_rot_eq_not, ho]
    rfl

/-- The loop round an arc of an alternating code is not trivial. -/
theorem meridian_ne_one (ha : D.IsAlternating) (d : D.Dart) : meridian D d₀ d ≠ 1 := by
  let v : D.Dart → Multiplicative (ZMod 2) := fun e =>
    .ofAdd ((if D.isOver e then 1 else 0) - if D.isOver d₀ then 1 else 0)
  have hv : ∀ r ∈ dehnRels D d₀, FreeGroup.lift v r = 1 := by
    rintro r ((⟨e, rfl⟩ | rfl) | ⟨e, he, rfl⟩)
    · have h : D.isOver (D.nextCorner e) = D.isOver e :=
        ha.isOver_eq_of_sameCycle ⟨1, by simp⟩
      simp [v, h]
    · simp [v]
    · simp only [Set.mem_ofPred_eq] at he
      simp only [_root_.map_mul, map_inv, FreeGroup.lift_apply_of, v, PD.isOver_rot_eq_not, he]
      cases D.isOver d₀ <;> decide
  intro h
  have e := congrArg (PresentedGroup.toGroup hv) h
  rw [meridian, _root_.map_mul, map_inv, of, of, PresentedGroup.toGroup.of,
    PresentedGroup.toGroup.of, map_one] at e
  simp only [v, PD.isOver_rot_eq_not] at e
  revert e
  cases D.isOver d <;> cases D.isOver d₀ <;> decide

end DehnGroup

end Knot
