/-
The marks of a marked tangle diagram do not matter: its complex is the complex of the dart
wiring.
-/
import Canon.Lemmas.KhovanovRozansky.Moves.MarkRoot
import Canon.Lemmas.KhovanovRozansky.Moves.ContractList

/-!
# The marks do not matter

The complex of a marked oriented tangle diagram is, up to equivalence, the complex of the root
wiring of the diagram, whatever the marks: the arcs between consecutive marks are contracted, and
a closed component without crossings that carries marks becomes an arc from one variable to
itself and then a circle.  The dart wiring contracts onto the same root wiring, so the complex of
the marked diagram is equivalent to the complex of the dart wiring.

The elementary operations on wirings are taken as the hypothesis
`KhovanovRozansky.WiringCalculus n`.

* `KhovanovRozansky.WiringCalculus.complexEquiv_strict_rootComplex`: the complex of a marked
  diagram is equivalent to the complex of its root wiring.
* `KhovanovRozansky.WiringCalculus.complexEquiv_strict_dartComplex`: it is equivalent to the
  complex of the dart wiring.
-/

open MatrixFactorization

namespace KhovanovRozansky

section Lists

variable {α β : Type*}

/-- Concatenating the lists `[g x]` for the `x` of `L` with `p x = true`, and `[]` for the others,
gives `(L.filter p).map g`. -/
theorem flatMap_ite_singleton (L : List α) (p : α → Bool) (g : α → β) :
    L.flatMap (fun x => if p x = true then [g x] else []) = (L.filter p).map g := by
  induction L with
  | nil => rfl
  | cons x t ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    by_cases h : p x = true <;> simp [h]

/-- The concatenation of the lists `[g x h]` over the `x` of `L` with `P x`, and `[]` over the
others, has as many elements as `L` has elements with `P x`. -/
theorem length_flatMap_dite_singleton (L : List α) (P : α → Prop) [DecidablePred P]
    (g : ∀ x, P x → β) :
    (L.flatMap fun x => if h : P x then [g x h] else []).length =
      (L.filter fun x => decide (P x)).length := by
  induction L with
  | nil => rfl
  | cons x t ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.filter_cons]
    by_cases h : P x <;> simp [h, Nat.add_comm]

/-- The number of elements of a list that do not satisfy `P` plus the number of those that do is the
length of the list. -/
theorem length_filter_not_add_length_filter (L : List α) (P : α → Prop) [DecidablePred P] :
    (L.filter fun x => decide (¬P x)).length + (L.filter fun x => decide (P x)).length =
      L.length := by
  induction L with
  | nil => rfl
  | cons x t ih =>
    simp only [decide_not] at ih ⊢
    by_cases h : P x <;> simp [h] <;> omega

end Lists

variable {a b : ℕ} (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D)

/-- The variables of the closed components without crossings that carry a mark. -/
def markedLoopVars : List (RootDart D o ⊕ MarkedLoop D m) :=
  (List.finRange D.loops).flatMap fun l =>
    if h : m.loopMarks l ≠ 0 then [Sum.inr ⟨l, h⟩] else []

/-- The list `markedLoopVars D o m` has no repetition. -/
theorem nodup_markedLoopVars : (markedLoopVars D o m).Nodup := by
  unfold markedLoopVars
  refine List.nodup_flatMap.2 ⟨fun l _ => ?_, (List.nodup_finRange D.loops).imp ?_⟩
  · split_ifs <;> simp
  · intro l l' hll' x hx hx'
    dsimp only at hx hx'
    by_cases h : m.loopMarks l ≠ 0
    · by_cases h' : m.loopMarks l' ≠ 0
      · rw [dif_pos h, List.mem_singleton] at hx
        rw [dif_pos h', List.mem_singleton, hx] at hx'
        simp only [Sum.inr.injEq, Subtype.mk.injEq] at hx'
        exact hll' hx'
      · rw [dif_neg h'] at hx'
        simp at hx'
    · rw [dif_neg h] at hx
      simp at hx

/-- An element of `RootDart D o ⊕ MarkedLoop D m` is not in the image of `Sum.inl` if and only if it
lies in `markedLoopVars D o m`. -/
theorem mem_markedLoopVars (x : RootDart D o ⊕ MarkedLoop D m) :
    x ∉ Set.range (Sum.inl : RootDart D o → RootDart D o ⊕ MarkedLoop D m) ↔
      x ∈ markedLoopVars D o m := by
  rcases x with x | ⟨l, h⟩
  · constructor
    · intro hx
      exact absurd ⟨x, rfl⟩ hx
    · intro hx
      unfold markedLoopVars at hx
      obtain ⟨l, -, hl⟩ := List.mem_flatMap.1 hx
      split_ifs at hl <;> simp at hl
  · constructor
    · intro _
      exact List.mem_flatMap.2 ⟨l, List.mem_finRange l, by
        rw [dif_pos h]
        exact List.mem_singleton.2 rfl⟩
    · rintro _ ⟨y, hy⟩
      simp at hy

/-- The closed components without crossings that carry a mark and those that carry none are
`D.loops` in number. -/
theorem length_markedLoopVars :
    (markedLoopVars D o m).length + m.marklessLoops.length = D.loops := by
  unfold markedLoopVars Marking.marklessLoops
  rw [length_flatMap_dite_singleton]
  have h := length_filter_not_add_length_filter (List.finRange D.loops)
    (fun l => m.loopMarks l = 0)
  rw [List.length_finRange] at h
  exact h

/-- The factors of the root wiring, with a circle only for the closed components without
marks. -/
def rootKeptCodes : List (PieceCode (RootDart D o)) :=
  ((List.finRange D.numCrossings).map fun c => (crossingCode D o c).map (rootDart D o)) ++
    (((allDarts D).filter fun d => o.out d && (!d.isLeft && !(D.edge d).isLeft)).map fun d =>
      PieceCode.arc (rootDart D o d) (rootDart D o (D.edge d))) ++
    m.marklessLoops.map fun _ => PieceCode.circle

/-- The factors of the wiring of a marked diagram other than the contracted arcs. -/
def markRestCodes : List (PieceCode (m.Mark o)) :=
  List.ofFn (markCrossingCode D o m) ++ (markKept D o m).map (fun p => PieceCode.arc p.1 p.2) ++
    m.marklessLoops.map fun _ => PieceCode.circle

/-- The list `markCodes D o m` is a permutation of the arcs for the contracted arcs followed by
`markRestCodes D o m`. -/
theorem markCodes_perm :
    (markCodes D o m).Perm
      ((markContracted D o m).map (fun p => PieceCode.arc p.1 p.2) ++ markRestCodes D o m) := by
  have h := (arcs_perm D o m).map (fun p => PieceCode.arc p.1 p.2)
  rw [List.map_append] at h
  unfold markCodes markRestCodes
  refine ((List.Perm.append_left _ h).append_right _).trans ?_
  rw [← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add]
  abel

/-- Renaming the marks in `markRestCodes D o m` by `markRoot D o m` gives a permutation of one arc
from `t` to `t` for each `t` of `markedLoopVars D o m`, followed by `rootKeptCodes D o m` on the
root darts. -/
theorem map_markRoot_markRestCodes_perm :
    ((markRestCodes D o m).map (PieceCode.map (markRoot D o m))).Perm
      ((markedLoopVars D o m).map (fun t => PieceCode.arc t t) ++
        (rootKeptCodes D o m).map (PieceCode.map Sum.inl)) := by
  have hc : (List.ofFn (markCrossingCode D o m)).map (PieceCode.map (markRoot D o m)) =
      ((List.finRange D.numCrossings).map fun c => (crossingCode D o c).map (rootDart D o)).map
        (PieceCode.map Sum.inl) := by
    rw [List.ofFn_eq_map, List.map_map, List.map_map]
    exact List.map_congr_left fun c _ => map_markRoot_markCrossingCode D o m c
  have hseg : ∀ d, (segKept D o m d).map
      (PieceCode.map (markRoot D o m) ∘ fun p => PieceCode.arc p.1 p.2) =
      if (o.out d && (!d.isLeft && !(D.edge d).isLeft)) = true then
        [PieceCode.map Sum.inl (PieceCode.arc (rootDart D o d) (rootDart D o (D.edge d)))]
      else [] := by
    intro d
    refine (map_segKept D o m d).trans ?_
    refine if_congr (by simp) rfl rfl
  have hloop : ∀ l, (loopKept D o m l).map
      (PieceCode.map (markRoot D o m) ∘ fun p => PieceCode.arc p.1 p.2) =
      (if h : m.loopMarks l ≠ 0 then [(Sum.inr ⟨l, h⟩ : RootDart D o ⊕ MarkedLoop D m)]
        else []).map fun t => PieceCode.arc t t := by
    intro l
    refine (map_loopKept D o m l).trans ?_
    split_ifs <;> rfl
  have hk : ((markKept D o m).map (fun p => PieceCode.arc p.1 p.2)).map
      (PieceCode.map (markRoot D o m)) =
      (((allDarts D).filter fun d => o.out d && (!d.isLeft && !(D.edge d).isLeft)).map fun d =>
        PieceCode.arc (rootDart D o d) (rootDart D o (D.edge d))).map (PieceCode.map Sum.inl) ++
      (markedLoopVars D o m).map (fun t => PieceCode.arc t t) := by
    rw [List.map_map]
    unfold markKept markedLoopVars
    rw [List.map_append, List.map_flatMap, List.map_flatMap, List.map_flatMap]
    simp only [hseg, hloop]
    rw [flatMap_ite_singleton, List.map_map]
    rfl
  have hcirc : (m.marklessLoops.map fun _ => (PieceCode.circle : PieceCode (m.Mark o))).map
      (PieceCode.map (markRoot D o m)) =
      (m.marklessLoops.map fun _ => (PieceCode.circle : PieceCode (RootDart D o))).map
        (PieceCode.map Sum.inl) := by
    rw [List.map_map, List.map_map]
    rfl
  unfold markRestCodes rootKeptCodes
  rw [List.map_append, List.map_append, List.map_append, List.map_append, hc, hk, hcirc]
  rw [← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add]
  abel

/-- One circle for each element of `markedLoopVars D o m`, followed by `rootKeptCodes D o m`, is a
permutation of `rootCodes D o`. -/
theorem rootKeptCodes_perm :
    (List.replicate (markedLoopVars D o m).length PieceCode.circle ++ rootKeptCodes D o m).Perm
      (rootCodes D o) := by
  have h : m.marklessLoops.map (fun _ => (PieceCode.circle : PieceCode (RootDart D o))) =
      List.replicate m.marklessLoops.length PieceCode.circle := by
    simp
  have h2 : List.replicate D.loops (PieceCode.circle : PieceCode (RootDart D o)) =
      List.replicate (markedLoopVars D o m).length PieceCode.circle ++
        List.replicate m.marklessLoops.length PieceCode.circle := by
    rw [← List.replicate_add, length_markedLoopVars]
  unfold rootKeptCodes rootCodes
  rw [h, h2]
  rw [← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add]
  abel

variable {n : ℕ}

/-- The potentials of the factors of the root wiring add up to the potential of the end
points. -/
theorem wiringPiece_rootKeptCodes_fst (ε : Fin a ⊕ Fin b → Bool)
    (hε : ∀ p, o.out (Sum.inr p) = ε p) :
    (wiringPiece n (rootKeptCodes D o m)).1 =
      MvPolynomial.rename (rootBoundary D o) (boundaryPotential n ε) := by
  have h1 := congrArg (MvPolynomial.rename (markRoot D o m))
    ((wiringPiece_fst_of_perm (n := n) (markCodes_perm D o m)).symm.trans
      (wiringPiece_markCodes_fst D o m n ε hε))
  have h0 : (wiringPiece n (((markContracted D o m).map fun p => PieceCode.arc p.1 p.2).map
      (PieceCode.map (markRoot D o m)))).1 = 0 := by
    rw [wiringPiece_fst, List.map_map, List.map_map]
    refine List.sum_eq_zero ?_
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    show PieceCode.potential n (PieceCode.arc (markRoot D o m p.1) (markRoot D o m p.2)) = 0
    rw [(markContracted_spec D o m p hp).2]
    exact sub_self _
  have h0' : (wiringPiece n ((markedLoopVars D o m).map fun t => PieceCode.arc t t)).1 = 0 := by
    rw [wiringPiece_fst, List.map_map]
    refine List.sum_eq_zero ?_
    intro x hx
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
    exact sub_self _
  rw [wiringPiece_append_fst, map_add, ← wiringPiece_map_fst, ← wiringPiece_map_fst, h0, zero_add,
    wiringPiece_fst_of_perm (map_markRoot_markRestCodes_perm D o m), wiringPiece_append_fst, h0',
    zero_add, wiringPiece_map_fst, MvPolynomial.rename_rename] at h1
  have hb : markRoot D o m ∘ m.boundaryMark o = Sum.inl ∘ rootBoundary D o := rfl
  rw [hb, ← MvPolynomial.rename_rename] at h1
  exact MvPolynomial.rename_injective _ Sum.inl_injective h1

/-- The map `rootBoundary D o` from the end points to the root darts is injective. -/
theorem rootBoundary_injective : Function.Injective (rootBoundary D o) :=
  fun _ _ h => Sum.inr_injective (congrArg Subtype.val h)

/-- **The wiring of a marking contracts onto the root wiring.**  Given the calculus of wirings,
the complex of a marked oriented tangle diagram is equivalent to the complex of its root wiring:
the arcs between the marks of a segment are contracted, all but the last one on a segment between
two end points; on a closed component without crossings all arcs but one are contracted, and the
remaining arc from a variable to itself is replaced by a circle. -/
theorem WiringCalculus.complexEquiv_strict_rootComplex (C : WiringCalculus n)
    (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D) (ε : Fin a ⊕ Fin b → Bool)
    (hε : ∀ p, o.out (Sum.inr p) = ε p) :
    ComplexEquiv (complex.strict n D o m ε hε) (rootComplex n D o ε) := by
  have hb : m.boundaryMark o = rootMark D o m ∘ (Sum.inl ∘ rootBoundary D o) :=
    funext fun p => (rootMark_boundary D o m p).symm
  have hw1 : (wiringPiece n ((markContracted D o m).map (fun p => PieceCode.arc p.1 p.2) ++
      markRestCodes D o m)).1 =
      MvPolynomial.rename (rootMark D o m ∘ (Sum.inl ∘ rootBoundary D o))
        (boundaryPotential n ε) := by
    rw [← hb, ← wiringPiece_fst_of_perm (markCodes_perm D o m)]
    exact wiringPiece_markCodes_fst D o m n ε hε
  rw [strict_eq_wiringComplex, hb]
  refine (C.perm (markCodes_perm D o m) _ _).trans ?_
  refine (C.contractList (rootMark D o m) (rootMark_injective D o m) (markRoot D o m)
    (markRoot_rootMark D o m) (markContracted D o m) (markRank D o m)
    (fun p hp => (markContracted_spec D o m p hp).1)
    (by rw [map_contractRemoved_markContracted]; exact nodup_markRemoved D o m)
    (fun x => by rw [map_contractRemoved_markContracted]; exact mem_markRemoved_iff D o m x)
    (fun p hp => (markContracted_spec D o m p hp).2) (Sum.inl ∘ rootBoundary D o)
    (Sum.inl_injective.comp (rootBoundary_injective D o)) (boundaryPotential n ε)
    (markRestCodes D o m) hw1).trans ?_
  refine (C.perm (map_markRoot_markRestCodes_perm D o m) _ _).trans ?_
  refine (C.loopList Sum.inl Sum.inl_injective (markedLoopVars D o m) (nodup_markedLoopVars D o m)
    (mem_markedLoopVars D o m) (rootBoundary D o) (rootBoundary_injective D o)
    (boundaryPotential n ε) (rootKeptCodes D o m)
    (wiringPiece_rootKeptCodes_fst D o m ε hε)).trans ?_
  exact C.perm (rootKeptCodes_perm D o m) _ _

/-- **The marks do not matter.**  Given the calculus of wirings, the complex of a marked oriented
tangle diagram is equivalent to the complex of its dart wiring, for every marking. -/
theorem WiringCalculus.complexEquiv_strict_dartComplex (C : WiringCalculus n)
    (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D) (ε : Fin a ⊕ Fin b → Bool)
    (hε : ∀ p, o.out (Sum.inr p) = ε p) :
    ComplexEquiv (complex.strict n D o m ε hε) (dartComplex n D o ε) :=
  (C.complexEquiv_strict_rootComplex D o m ε hε).trans
    (C.complexEquiv_dartComplex_rootComplex D o ε hε).symm

end KhovanovRozansky
