/-
The arrows of a state as vectors on the circles of the odd Khovanov cube.
-/
import Canon.Lemmas.Khovanov.Odd.EdgeMapCompose
import Canon.Lemmas.Diagram.Pieces
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The arrows of a state as vectors on its circles

In every state the arrow at a crossing, turned where the crossing is resolved by `1`, gives the
difference of the circle at its tail and the circle at its head.  These vectors generate the
kernel of the map from the circles to the pieces of the diagram, and along an edge the transfer
of circles carries them to those of the next state up to multiples of the vector of the edge.
This is the presentation of the odd Khovanov complex by its arrows, after Bloom.

* `KhovanovOdd.arrowVec`, `KhovanovOdd.arrowSum`: the vectors and their combinations.
* `KhovanovOdd.exists_arrow_unit`: they are differences at any two opposite darts, with signs.
* `KhovanovOdd.sum_smul_dartDiff_eq_zero_iff`: combinations tested on functions of darts.
* `KhovanovOdd.sub_section_mem_range`: the arrows generate the kernel of the map to pieces.
* `KhovanovOdd.transfer_arrowVec`, `KhovanovOdd.transfer_dartCircle`: the change along an edge.
-/

namespace KhovanovOdd

open Diagram OddKhovanov Function

variable {D : PD}

/-- A function on darts that is constant on the circles of a state. -/
def IsCircleConst (D : PD) (s : D.State) (f : D.Dart → ℤ) : Prop :=
  ∀ x y, D.dartCircle s x = D.dartCircle s y → f x = f y

/-- The vector of the arrow at `c` in the state `s`, turned if `c` is resolved by `1` there. -/
noncomputable def arrowVec (a : Arrows D) (s : D.State) (c : D.Crossing) : D.Circle s →₀ ℤ :=
  Finsupp.single (D.dartCircle s (if s c then a.turnedTail c else a.tail c)) 1 -
    Finsupp.single (D.dartCircle s (if s c then a.turnedHead c else a.head c)) 1

/-- The difference of the circles through two opposite darts. -/
noncomputable def dartDiff (s : D.State) (c : D.Crossing) (i : ZMod 4) : D.Circle s →₀ ℤ :=
  Finsupp.single (D.dartCircle s (c, i)) 1 - Finsupp.single (D.dartCircle s (c, i + 2)) 1

/-- The sign by which turning the arrow changes its vector, read at a dart. -/
def turnSign (D : PD) (c : D.Crossing) (i : ZMod 4) (b : Bool) : ℤˣ :=
  if b && !D.isOver (c, i) then -1 else 1

/-- The opposite difference. -/
theorem dartDiff_add_two (s : D.State) (c : D.Crossing) (i : ZMod 4) :
    dartDiff s c (i + 2) = -dartDiff s c i := by
  rw [dartDiff, dartDiff, add_assoc, show (2 : ZMod 4) + 2 = 0 from by decide, add_zero, neg_sub]

/-- Two darts joined by the smoothing lie on one circle. -/
theorem dartCircle_succ (s : D.State) (c : D.Crossing) (i : ZMod 4) :
    D.dartCircle s (c, if D.isOver (c, i) = s c then i + 1 else i - 1) = D.dartCircle s (c, i) := by
  have h := D.dartCircle_smooth s (c, i)
  unfold PD.smooth at h
  split_ifs at h ⊢ <;> exact h

/-- The difference at the next dart. -/
theorem dartDiff_add_one (s : D.State) (c : D.Crossing) (i : ZMod 4) :
    dartDiff s c (i + 1) =
      (if D.isOver (c, i) = s c then (1 : ℤ) else -1) • dartDiff s c i := by
  have h2 : D.isOver (c, i + 2) = D.isOver (c, i) := by
    rw [show i + 2 = i + 1 + 1 by ring, D.isOver_rot, D.isOver_rot, Bool.not_not]
  have a := dartCircle_succ s c i
  have b := dartCircle_succ s c (i + 2)
  rw [h2] at b
  by_cases h : D.isOver (c, i) = s c
  · rw [if_pos h] at a b ⊢
    rw [one_smul, dartDiff, dartDiff, a, show i + 1 + 2 = i + 2 + 1 by ring, b]
  · rw [if_neg h] at a b ⊢
    rw [neg_one_smul, dartDiff, dartDiff, neg_sub, show i + 1 + 2 = i - 1 by
      rw [add_assoc, sub_eq_add_neg, show (1 : ZMod 4) + 2 = -1 from by decide], a,
      show i + 1 = i + 2 - 1 by ring, b]

/-- **The vector of an arrow at any pair of opposite darts**: the difference there times a sign
that changes with the state as the turn prescribes. -/
theorem exists_arrow_unit (a : Arrows D) (c : D.Crossing) (i : ZMod 4) :
    ∃ η : ℤˣ, ∀ s : D.State,
      arrowVec a s c = ((η * turnSign D c i (s c) : ℤˣ) : ℤ) • dartDiff s c i := by
  obtain ⟨t, ht, he, ht'⟩ : ∃ t : ZMod 4, a.tail c = (c, t) ∧ a.head c = (c, t + 2) ∧
      (t = 0 ∨ t = 2) := by
    unfold Arrows.tail Arrows.head
    cases a c
    · exact ⟨0, rfl, rfl, Or.inl rfl⟩
    · exact ⟨2, rfl, rfl, Or.inr rfl⟩
  have harr : ∀ s : D.State, arrowVec a s c = dartDiff s c (if s c then t + 1 else t) := by
    intro s
    unfold arrowVec Arrows.turnedTail Arrows.turnedHead
    rw [ht, he]
    cases s c
    · rfl
    · simp only [if_true, dartDiff, PD.rot, add_right_comm]
  obtain ⟨k, rfl⟩ : ∃ k, t = i + k := ⟨t - i, by ring⟩
  have four : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases four k with rfl | rfl | rfl | rfl
  · refine ⟨1, fun s => ?_⟩
    rw [harr, one_mul, add_zero]
    cases hs : s c
    · simp [turnSign]
    · rw [if_pos rfl, dartDiff_add_one, hs]
      cases ho : D.isOver (c, i) <;> simp [turnSign, ho]
  · refine ⟨if D.isOver (c, i) then -1 else 1, fun s => ?_⟩
    rw [harr]
    cases hs : s c
    · rw [if_neg (by simp), dartDiff_add_one, hs]
      cases ho : D.isOver (c, i) <;> simp [turnSign, ho]
    · rw [if_pos rfl, add_assoc, show (1 : ZMod 4) + 1 = 2 from by decide, dartDiff_add_two]
      cases ho : D.isOver (c, i) <;> simp [turnSign, ho]
  · refine ⟨-1, fun s => ?_⟩
    rw [harr]
    cases hs : s c
    · rw [if_neg (by simp), dartDiff_add_two]
      simp [turnSign]
    · rw [if_pos rfl, show i + 2 + 1 = i + 1 + 2 by ring, dartDiff_add_two, dartDiff_add_one, hs]
      cases ho : D.isOver (c, i) <;> simp [turnSign, ho]
  · refine ⟨if D.isOver (c, i) then 1 else -1, fun s => ?_⟩
    rw [harr]
    cases hs : s c
    · rw [if_neg (by simp), show i + 3 = i + 1 + 2 by
        rw [add_assoc, show (1 : ZMod 4) + 2 = 3 from by decide], dartDiff_add_two,
        dartDiff_add_one, hs]
      cases ho : D.isOver (c, i) <;> simp [turnSign, ho]
    · rw [if_pos rfl, add_assoc, show (3 : ZMod 4) + 1 = 0 from by decide, add_zero]
      cases ho : D.isOver (c, i) <;> simp [turnSign, ho]

/-- The combinations of the vectors of the arrows of a state. -/
noncomputable def arrowSum (a : Arrows D) (s : D.State) :
    (D.Crossing → ℤ) →ₗ[ℤ] (D.Circle s →₀ ℤ) :=
  Fintype.linearCombination ℤ (arrowVec a s)

/-- The value of a combination. -/
theorem arrowSum_apply (a : Arrows D) (s : D.State) (x : D.Crossing → ℤ) :
    arrowSum a s x = ∑ c, x c • arrowVec a s c :=
  Fintype.linearCombination_apply ℤ _ x

/-- A function on darts as a functional on the circles of a state. -/
noncomputable def circleEval (s : D.State) (f : D.Dart → ℤ) : (D.Circle s →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ
    (show D.Circle s → ℤ from Sum.elim (fun d => f d.1) fun _ => 0)

/-- The functional of a function that is constant on circles, on a circle through a dart. -/
theorem circleEval_single {s : D.State} {f : D.Dart → ℤ} (hf : IsCircleConst D s f)
    (d : D.Dart) : circleEval s f (Finsupp.single (D.dartCircle s d) 1) = f d := by
  rw [circleEval, Finsupp.linearCombination_single, one_smul]
  exact hf _ _ ((D.dartCircle_eq_iff_circleSetoid s _ _).2
    (Setoid.symm' _ (D.circleSetoid_circleRoot s d)))

/-- **Combinations of differences tested on functions**: one vanishes exactly if the pairing
with every function that is constant on circles vanishes. -/
theorem sum_smul_dartDiff_eq_zero_iff (s : D.State) (i : D.Crossing → ZMod 4)
    (y : D.Crossing → ℤ) :
    ∑ c, y c • dartDiff s c (i c) = 0 ↔ ∀ f, IsCircleConst D s f →
      ∑ c, y c * (f (c, i c) - f (c, i c + 2)) = 0 := by
  have key : ∀ f, IsCircleConst D s f → circleEval s f (∑ c, y c • dartDiff s c (i c)) =
      ∑ c, y c * (f (c, i c) - f (c, i c + 2)) := fun f hf => by
    simp only [map_sum, map_smul, smul_eq_mul, dartDiff, map_sub, circleEval_single hf]
  constructor
  · intro h f hf
    rw [← key f hf, h, map_zero]
  · intro h
    ext C
    rcases D.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨l, rfl⟩
    · have hf : IsCircleConst D s fun x => if D.dartCircle s x = D.dartCircle s d then 1 else 0 :=
        fun x y hxy => by simp only [hxy]
      simpa [dartDiff, Finsupp.finsetSum_apply, Finsupp.single_apply] using h _ hf
    · simp [dartDiff, Finsupp.finsetSum_apply, Ne.symm (D.dartCircle_ne_loopCircle s _ l)]

/-- The pieces of a code: classes of crossings and components without crossings. -/
abbrev Piece (D : PD) : Type := Quotient D.pieceSetoid ⊕ Fin D.loops

/-- The piece of a circle. -/
def circlePiece (s : D.State) : D.Circle s → Piece D :=
  Sum.map (fun d => Quotient.mk D.pieceSetoid d.1.1) id

/-- Darts on one circle are at crossings of one piece. -/
theorem pieceSetoid_of_dartCircle {s : D.State} {x y : D.Dart}
    (h : D.dartCircle s x = D.dartCircle s y) : D.pieceSetoid x.1 y.1 := by
  have hle : StateCircles.circleSetoid D.edge (D.smooth s) ≤
      Setoid.comap Prod.fst D.pieceSetoid := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · exact Relation.ReflTransGen.single ⟨x.2, rfl⟩
    · show D.pieceSetoid x.1 (D.smooth s x).1
      rw [D.smooth_fst]
  exact hle ((D.dartCircle_eq_iff_circleSetoid s x y).1 h)

/-- The piece of the circle through a dart. -/
theorem circlePiece_dartCircle (s : D.State) (d : D.Dart) :
    circlePiece s (D.dartCircle s d) = Sum.inl (Quotient.mk D.pieceSetoid d.1) :=
  congrArg Sum.inl (Quotient.sound (Setoid.symm' _ (pieceSetoid_of_dartCircle
    ((D.dartCircle_eq_iff_circleSetoid s _ _).2 (D.circleSetoid_circleRoot s d)))))

/-- A circle in every piece: the one at the dart `0` of a chosen crossing. -/
noncomputable def pieceCircle (s : D.State) : Piece D → D.Circle s :=
  Sum.elim (fun q => D.dartCircle s (q.out, 0)) (D.loopCircle s)

/-- The chosen circle of a piece lies in it. -/
theorem circlePiece_pieceCircle (s : D.State) (p : Piece D) :
    circlePiece s (pieceCircle s p) = p := by
  rcases p with q | l
  · exact (circlePiece_dartCircle s _).trans (congrArg Sum.inl (Quotient.out_eq q))
  · rfl

/-- The arrows do not leave their pieces. -/
theorem pieceMap_arrowVec (a : Arrows D) (s : D.State) (c : D.Crossing) :
    Finsupp.lmapDomain ℤ ℤ (circlePiece s) (arrowVec a s c) = 0 := by
  rw [arrowVec, map_sub, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single, circlePiece_dartCircle,
    circlePiece_dartCircle, sub_eq_zero]
  cases s c <;> rfl

/-- **The arrows generate the kernel of the map to pieces**: a vector minus its image in the
chosen circles of the pieces is a combination of arrows. -/
theorem sub_section_mem_range (a : Arrows D) (s : D.State) (v : D.Circle s →₀ ℤ) :
    v - Finsupp.lmapDomain ℤ ℤ (pieceCircle s) (Finsupp.lmapDomain ℤ ℤ (circlePiece s) v) ∈
      LinearMap.range (arrowSum a s) := by
  set P := LinearMap.range (arrowSum a s)
  let E : D.Dart → D.Circle s →₀ ℤ := fun x => Finsupp.single (D.dartCircle s x) 1
  have hdiff : ∀ c i, dartDiff s c i ∈ P := by
    intro c i
    obtain ⟨η, hη⟩ := exists_arrow_unit a c i
    have hm : arrowVec a s c ∈ P := ⟨Pi.single c 1, by
      rw [arrowSum, Fintype.linearCombination_apply_single, one_smul]⟩
    have e := P.smul_mem (((η * turnSign D c i (s c) : ℤˣ) : ℤ)) hm
    rwa [hη s, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] at e
  have hopp : ∀ c i, E (c, i) - E (c, i + 2) ∈ P := fun c i => hdiff c i
  have hzero : ∀ c i, E (c, i) - E (c, 0) ∈ P := by
    intro c i
    have four : ∀ j : ZMod 4, j = 0 ∨ j = 2 ∨ j = 1 ∨ j = 3 := by decide
    have h20 : E (c, (2 : ZMod 4)) - E (c, 0) ∈ P := by
      simpa only [neg_sub, zero_add] using P.neg_mem (hopp c 0)
    rcases four i with rfl | rfl | hi
    · rw [sub_self]
      exact P.zero_mem
    · exact h20
    · have e := dartCircle_succ s c i
      split_ifs at e with hh <;> rcases hi with rfl | rfl
      · show E (c, 1) - E (c, 0) ∈ P
        rw [show E (c, (1 : ZMod 4)) = E (c, 2) from (congrArg (Finsupp.single · 1) e).symm]
        exact h20
      · rw [show E (c, (3 : ZMod 4)) = E (c, 0) from (congrArg (Finsupp.single · 1) e).symm,
          sub_self]
        exact P.zero_mem
      · rw [show E (c, (1 : ZMod 4)) = E (c, 0) from (congrArg (Finsupp.single · 1) e).symm,
          sub_self]
        exact P.zero_mem
      · rw [show E (c, (3 : ZMod 4)) = E (c, 2) from (congrArg (Finsupp.single · 1) e).symm]
        exact h20
  have hpiece : ∀ c c', D.pieceSetoid c c' → E (c, 0) - E (c', 0) ∈ P := by
    intro c c' h
    induction h with
    | refl => rw [sub_self]; exact P.zero_mem
    | @tail b b' _ hb ih =>
      obtain ⟨i, rfl⟩ := hb
      obtain ⟨d, hd⟩ : ∃ d, D.edge (b, i) = d := ⟨_, rfl⟩
      rw [hd]
      have he : E d = E (b, i) := by
        rw [← hd]
        exact congrArg (Finsupp.single · 1) (D.dartCircle_edge s _)
      have h' := P.sub_mem (P.add_mem ih (P.neg_mem (hzero b i)))
        (P.neg_mem (hzero d.1 d.2))
      rw [show (d.1, d.2) = d from rfl, he] at h'
      convert h' using 1
      abel
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]
    exact P.add_mem hf hg
  | single C r =>
    rw [Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, ← Finsupp.smul_single_one C, ← Finsupp.smul_single_one _ r,
      ← smul_sub]
    refine P.smul_mem r ?_
    rcases D.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨l, rfl⟩
    · rw [circlePiece_dartCircle]
      have e := P.add_mem (hzero d.1 d.2)
        (hpiece d.1 (Quotient.mk D.pieceSetoid d.1).out (Setoid.symm' _ (Quotient.mk_out d.1)))
      rw [sub_add_sub_cancel] at e
      exact e
    · show Finsupp.single (D.loopCircle s l) (1 : ℤ) - Finsupp.single (D.loopCircle s l) 1 ∈ P
      rw [sub_self]
      exact P.zero_mem

/-- The transfer along an edge, modulo the vector of the edge, sends a circle to the circle
through the same dart. -/
theorem transfer_dartCircle (a : Arrows D) {s : D.State} {c : D.Crossing} (hc : s c = false)
    (d : D.Dart) :
    Finsupp.single (circleTransfer D s (update s c true) (D.dartCircle s d)) (1 : ℤ) -
      Finsupp.single (D.dartCircle (update s c true) d) 1 ∈
        Submodule.span ℤ {arrowVec a (update s c true) c} := by
  set t := update s c true with ht
  by_cases h : D.dartCircle s (c, 0) = D.dartCircle s (c, 2)
  · obtain ⟨η, hη⟩ := exists_arrow_unit a c 0
    have hd : dartDiff t c 0 ∈ Submodule.span ℤ {arrowVec a t c} := by
      have e := Submodule.smul_mem _ (((η * turnSign D c 0 (t c) : ℤˣ) : ℤ))
        (Submodule.mem_span_singleton_self (R := ℤ) (arrowVec a t c))
      nth_rw 2 [hη t] at e
      rwa [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] at e
    have R0 := (D.isPlanar.mergeOrSplit_dart s c hc 0).split 
      (by rwa [zero_add, D.circleOf_edgeOf, D.circleOf_edgeOf])
    rcases (R0.2.2 (D.edgeOf (D.circleRoot s d)) (D.edgeOf d)).1
      ((D.dartCircle_eq_iff_circleSetoid s _ _).2
        (Setoid.symm' _ (D.circleSetoid_circleRoot s d))) with hh | ⟨hx, hy⟩
    · rw [D.circleOf_edgeOf, D.circleOf_edgeOf] at hh
      show Finsupp.single (D.dartCircle t (D.circleRoot s d)) (1 : ℤ) - _ ∈ _
      rw [hh, sub_self]
      exact Submodule.zero_mem _
    · simp only [D.circleOf_edgeOf] at hx hy
      show Finsupp.single (D.dartCircle t (D.circleRoot s d)) (1 : ℤ) - _ ∈ _
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy]
      · rw [sub_self]
        exact Submodule.zero_mem _
      · exact hd
      · rw [← neg_sub]
        exact Submodule.neg_mem _ hd
      · rw [sub_self]
        exact Submodule.zero_mem _
  · rw [circleTransfer_dartCircle fun _ _ => dartCircle_of_merge hc h, sub_self]
    exact Submodule.zero_mem _

/-- **The arrows along an edge**: their transfers are the arrows of the next state modulo the
vector of the edge. -/
theorem transfer_arrowVec (a : Arrows D) {s : D.State} {c : D.Crossing} (hc : s c = false)
    (b : D.Crossing) :
    Finsupp.lmapDomain ℤ ℤ (circleTransfer D s (update s c true)) (arrowVec a s b) -
      arrowVec a (update s c true) b ∈ Submodule.span ℤ {arrowVec a (update s c true) c} := by
  set t := update s c true with ht
  set N := Submodule.span ℤ {arrowVec a t c}
  have h1 : ∀ x y, Finsupp.lmapDomain ℤ ℤ (circleTransfer D s t)
      (Finsupp.single (D.dartCircle s x) 1 - Finsupp.single (D.dartCircle s y) 1) -
      (Finsupp.single (D.dartCircle t x) 1 - Finsupp.single (D.dartCircle t y) 1) ∈ N := by
    intro x y
    rw [map_sub, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, sub_sub_sub_comm]
    exact N.sub_mem (transfer_dartCircle a hc x) (transfer_dartCircle a hc y)
  have h2 := h1 (if s b then a.turnedTail b else a.tail b)
    (if s b then a.turnedHead b else a.head b)
  rw [← arrowVec] at h2
  by_cases hb : b = c
  · subst hb
    refine (Submodule.sub_mem_iff_left N (Submodule.mem_span_singleton_self _)).2 ?_
    rw [hc] at h2
    simp only [Bool.false_eq_true, if_false] at h2
    obtain ⟨i, e1, e2⟩ : ∃ i, a.tail b = (b, i) ∧ a.head b = (b, i + 2) := by
      unfold Arrows.tail Arrows.head
      cases a b
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨2, rfl, rfl⟩
    obtain ⟨η, hη⟩ := exists_arrow_unit a b i
    have hd : dartDiff t b i ∈ N := by
      have e := N.smul_mem (((η * turnSign D b i (t b) : ℤˣ) : ℤ))
        (Submodule.mem_span_singleton_self (R := ℤ) (arrowVec a t b))
      rw [hη t, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] at e
      exact e
    rw [e1, e2] at h2
    exact (N.sub_mem_iff_left hd).1 h2
  · rwa [show arrowVec a t b = Finsupp.single
      (D.dartCircle t (if s b then a.turnedTail b else a.tail b)) 1 -
      Finsupp.single (D.dartCircle t (if s b then a.turnedHead b else a.head b)) 1 by
        rw [arrowVec, ht, update_of_ne hb]]

end KhovanovOdd
