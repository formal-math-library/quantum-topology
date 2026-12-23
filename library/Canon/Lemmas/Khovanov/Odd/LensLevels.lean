/-
The cancelling levels of a lens in the odd cube.
-/
import Canon.Lemmas.Diagram.LensCircles
import Canon.Lemmas.Khovanov.LensFamilies
import Canon.Lemmas.Khovanov.LadybugPlanar
import Canon.Lemmas.Khovanov.Odd.CircleCube

/-!
# The cancellations of a lens in the odd cube of resolutions

Let four crossings of a diagram code form a lens with a strand through it.  The eight families of
`KhovanovB.Lens.cancels` are removed from the odd cube of the code: four of them are quotients,
removed one after the other by descending levels, the other four are subcomplexes, added one
after the other by ascending levels.  Between the two remain exactly the states in which the two
crossings of the lens are smoothed along the braid.  This is the cancellation part of the
invariance of odd Khovanov homology under the third Reidemeister move.
-/

namespace KhovanovOdd

namespace Lens

open Diagram Diagram.PD KhovanovB Function
open KhovanovB.Lens (cancels direction position side smallVertex over flip)

/-- The order in which the families that form quotients are removed. -/
def quotientOrder (mirror : Bool) : List (Fin 8) :=
  if mirror then [1, 3, 4, 5] else [0, 2, 6, 7]

/-- The order in which the families that form subcomplexes are added. -/
def subOrder (mirror : Bool) : List (Fin 8) :=
  if mirror then [0, 2, 6, 7] else [1, 3, 4, 5]

/-- The level of a set of kept labels of the small circle: nothing, only the unit, everything. -/
def levelOf (unit gen : Bool) : Fin 3 :=
  if gen then 2 else if unit then 1 else 0

/-- The levels after the first `n` quotient families are removed, on smoothings of the lens. -/
def quotientLevel (mirror : Bool) (n : Fin 5) (g : Fin 4 → Bool) : Fin 3 :=
  levelOf (!((quotientOrder mirror).take n.val).any fun k => cancels mirror k g false false)
    (!((quotientOrder mirror).take n.val).any fun k => cancels mirror k g true true)

/-- The levels after the first `n` subcomplex families are added, on smoothings of the lens. -/
def subLevel (mirror : Bool) (n : Fin 5) (g : Fin 4 → Bool) : Fin 3 :=
  levelOf (((subOrder mirror).take n.val).any fun k => cancels mirror k g false false)
    (((subOrder mirror).take n.val).any fun k => cancels mirror k g true true)

/-- The crossing along which the `n`-th family of an order is paired. -/
def orderDirection (l : List (Fin 8)) (n : Fin 4) : Fin 4 :=
  direction (l.getD n.val 0)

/-- Levels on smoothings of the lens that the edges of the cube keep. -/
def ClassesClosed (mirror : Bool) (L : (Fin 4 → Bool) → Fin 3) : Prop :=
  ∀ (g : Fin 4 → Bool) (j : Option (Fin 4)), (∀ i, j = some i → g i = !over mirror i) →
    L g = 0 ∨ L (flip g j) = 2 ∨ L g = 1 ∧ L (flip g j) = 1 ∧
      ((lensPresent true g = true ∧ lensPresent true (flip g j) = true) ∨
        (lensPresent true g = false ∧ lensPresent true (flip g j) = false ∧
          lensPresent false g = true ∧ lensPresent false (flip g j) = true))

/-- A small circle on the side that is read at a smoothing passes through the crossing `i`, with
the opposite dart off it. -/
def SmallAt (g : Fin 4 → Bool) (i : Fin 4) : Prop :=
  lensPresent (lensPresent true g) g = true ∧ ∃ k : ZMod 4,
    lensCircle (lensPresent true g) (i, k) = true ∧
      lensCircle (lensPresent true g) (i, k + 2) = false

/-- Levels on smoothings of the lens that differ by one cancelling pattern along `i`. -/
def ClassesPaired (mirror : Bool) (L L' : (Fin 4 → Bool) → Fin 3) (i : Fin 4) : Prop :=
  ∀ g : Fin 4 → Bool, g i = !over mirror i →
    (L g = L' g ∧ L (flip g (some i)) = L' (flip g (some i))) ∨
    (L g = 1 ∧ L' g = 0 ∧ L (flip g (some i)) = 2 ∧ L' (flip g (some i)) = 0 ∧ SmallAt g i) ∨
    (L g = 2 ∧ L' g = 0 ∧ L (flip g (some i)) = 2 ∧ L' (flip g (some i)) = 1 ∧
      SmallAt (flip g (some i)) i)

instance (mirror : Bool) (L : (Fin 4 → Bool) → Fin 3) : Decidable (ClassesClosed mirror L) := by
  unfold ClassesClosed; infer_instance

instance (g : Fin 4 → Bool) (i : Fin 4) : Decidable (SmallAt g i) := by
  unfold SmallAt; infer_instance

instance (mirror : Bool) (L L' : (Fin 4 → Bool) → Fin 3) (i : Fin 4) :
    Decidable (ClassesPaired mirror L L' i) := by
  unfold ClassesPaired; infer_instance

set_option maxRecDepth 100000 in
/-- All the levels of a lens are closed. -/
theorem classesClosed : ∀ (mirror : Bool) (n : Fin 5),
    ClassesClosed mirror (quotientLevel mirror n) ∧ ClassesClosed mirror (subLevel mirror n) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Consecutive levels differ by cancelling patterns. -/
theorem classesPaired : ∀ (mirror : Bool) (n : Fin 4),
    ClassesPaired mirror (quotientLevel mirror n.castSucc) (quotientLevel mirror n.succ)
        (orderDirection (quotientOrder mirror) n) ∧
      ClassesPaired mirror (subLevel mirror n.succ) (subLevel mirror n.castSucc)
        (orderDirection (subOrder mirror) n) := by
  decide +kernel

/-- The levels start at everything and at nothing, descend and ascend; at the end they are equal
off the face along the braid, are everything and nothing on it, and the smoothings from which an
edge at one of the two crossings enters the face have the level nothing. -/
theorem level_facts : ∀ (mirror : Bool) (g : Fin 4 → Bool),
    quotientLevel mirror 0 g = 2 ∧ subLevel mirror 0 g = 0 ∧
      (∀ n : Fin 4, quotientLevel mirror n.succ g ≤ quotientLevel mirror n.castSucc g ∧
        subLevel mirror n.castSucc g ≤ subLevel mirror n.succ g) ∧
      subLevel mirror 4 g ≤ quotientLevel mirror 4 g ∧
      (g 0 = false ∧ g 3 = false → quotientLevel mirror 4 g = 2 ∧ subLevel mirror 4 g = 0) ∧
      (¬(g 0 = false ∧ g 3 = false) → quotientLevel mirror 4 g = subLevel mirror 4 g) ∧
      ∀ i : Fin 4, (i = 0 ∨ i = 3) → g 0 = false → g 3 = false → over mirror i = false →
        quotientLevel mirror 4 (flip g (some i)) = 0 := by
  decide +kernel

variable {R : Type*} [CommRing R] {D : PD} {mirror : Bool} {a : Fin 4 → D.Dart}
  {p q : D.Crossing → D.Edge} {ε : D.State → D.Crossing → ℤˣ}

/-- The point at which the small circle of a state is read. -/
def point (D : PD) (a : Fin 4 → D.Dart) (v : D.State) : D.Edge :=
  D.edgeOf (D.lensDart a (if lensPresent true (D.lensVertex a v) then (1, 2) else (0, 2)))

/-- The points on the small circle of a state are the arcs through its darts. -/
theorem circleOf_eq_point_iff (h : D.IsLensAt mirror a) {v : D.State}
    (hs : lensPresent (lensPresent true (D.lensVertex a v)) (D.lensVertex a v) = true)
    (x : D.Edge) :
    D.circleOf v x = D.circleOf v (point D a v) ↔
      ∃ y : Fin 4 × ZMod 4, lensCircle (lensPresent true (D.lensVertex a v)) y = true ∧
        x = D.edgeOf (D.lensDart a y) := by
  set σ := lensPresent true (D.lensVertex a v) with hσ
  have hb := KhovanovB.Lens.lensCircle_base σ
  have hpt : D.circleOf v (point D a v) =
      D.dartCircle v (D.lensDart a (if σ then (1, 2) else (0, 2))) := rfl
  rw [hpt]
  constructor
  · intro hx
    rcases x with x | l
    · induction x using Quotient.inductionOn with
      | _ d =>
        by_contra hne
        refine h.dartCircle_ne_of_lensCircle σ hs hb (d := d) ?_ hx.symm
        rintro ⟨y, hy, rfl⟩
        exact hne ⟨y, hy, rfl⟩
    · exact absurd hx.symm (D.dartCircle_ne_loopCircle v _ l)
  · rintro ⟨y, hy, rfl⟩
    exact h.dartCircle_eq_of_lensCircle σ hs hy hb

/-- The marks of every crossing lie on the arcs through two opposite darts. -/
def IsMarking (D : PD) (p q : D.Crossing → D.Edge) : Prop :=
  ∀ c, ∃ i : ZMod 4, p c = D.edgeOf (c, i) ∧ q c = D.edgeOf (c, i + 2)

/-- Levels on smoothings of the lens as levels of the states. -/
def stateLevel (D : PD) (a : Fin 4 → D.Dart) (L : (Fin 4 → Bool) → Fin 3) (v : D.State) : Fin 3 :=
  L (D.lensVertex a v)

/-- A dart that two smoothings leave on the small circle keeps the marks of other crossings off
it. -/
theorem circleOf_mark_ne (h : D.IsLensAt mirror a) (hm : IsMarking D p q) {v : D.State}
    {c : D.Crossing}
    (hs : lensPresent (lensPresent true (D.lensVertex a v)) (D.lensVertex a v) = true)
    (hc : ∀ y : Fin 4 × ZMod 4,
      lensCircle (lensPresent true (D.lensVertex a v)) y = true → (a y.1).1 ≠ c) :
    D.circleOf v (p c) ≠ D.circleOf v (point D a v) ∧
      D.circleOf v (q c) ≠ D.circleOf v (point D a v) := by
  have key : ∀ i : ZMod 4, D.dartCircle v (c, i) ≠ D.circleOf v (point D a v) := by
    intro i hi
    refine h.dartCircle_ne_of_lensCircle _ hs (KhovanovB.Lens.lensCircle_base _) (d := (c, i))
      ?_ hi.symm
    rintro ⟨y, hy, hye⟩
    exact hc y hy (congrArg Prod.fst hye)
  obtain ⟨i, e, e'⟩ := hm c
  rw [e, e']
  exact ⟨key _, key _⟩

/-- **Closed classes give closed levels.** -/
theorem levelsClosed (h : D.IsLensAt mirror a) (hm : IsMarking D p q)
    {L : (Fin 4 → Bool) → Fin 3} (hL : ClassesClosed mirror L) :
    LevelsClosed D.circleOf p q (point D a) (stateLevel D a L) := by
  intro v c hc
  obtain ⟨j, hj, hjc, hji⟩ := KhovanovB.Lens.exists_lensVertex_update h v c hc
  rcases hL (D.lensVertex a v) j hji with h0 | h2 | ⟨h1, h1', hside⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl (by rw [stateLevel, hj]; exact h2))
  · refine Or.inr (Or.inr ⟨h1, by rw [stateLevel, hj]; exact h1', ?_⟩)
    obtain ⟨hv, hu, hσ⟩ :
        lensPresent (lensPresent true (D.lensVertex a v)) (D.lensVertex a v) = true ∧
        lensPresent (lensPresent true (D.lensVertex a v))
          (D.lensVertex a (update v c true)) = true ∧
        lensPresent true (D.lensVertex a (update v c true)) =
          lensPresent true (D.lensVertex a v) := by
      rw [hj]
      rcases hside with ⟨x, y⟩ | ⟨x, y, z, w⟩
      · simp [x, y]
      · simp [x, y, z, w]
    have hoff : ∀ y : Fin 4 × ZMod 4,
        lensCircle (lensPresent true (D.lensVertex a v)) y = true → (a y.1).1 ≠ c := by
      intro y hy hyc
      rw [hj, hjc y.1 hyc] at hu
      exact KhovanovB.Lens.ne_of_lensPresent _ _ y.1 hv hu y hy rfl
    obtain ⟨hp, hq⟩ := circleOf_mark_ne h hm hv hoff
    refine ⟨hp, hq, fun x => ?_⟩
    rw [circleOf_eq_point_iff h hv, circleOf_eq_point_iff h (by rw [hσ]; exact hu), hσ]

/-- The marks at a crossing on the small circle are on two circles, one of which is the small
one. -/
theorem smallAt_circleOf (h : D.IsLensAt mirror a) (hm : IsMarking D p q) {v : D.State}
    {i : Fin 4} (hs : SmallAt (D.lensVertex a v) i) :
    D.circleOf v (p (a i).1) ≠ D.circleOf v (q (a i).1) ∧
      (D.circleOf v (point D a v) = D.circleOf v (p (a i).1) ∨
        D.circleOf v (point D a v) = D.circleOf v (q (a i).1)) := by
  obtain ⟨hs, k, hk, hk2⟩ := hs
  have hne := h.dartCircle_ne_of_lensCircle _ hs hk
    (d := D.lensDart a (i, k + 2)) (by rw [h.mem_image_lensCircle_iff, hk2]; simp)
  have hW : D.circleOf v (point D a v) = D.dartCircle v (D.lensDart a (i, k)) :=
    h.dartCircle_eq_of_lensCircle _ hs (KhovanovB.Lens.lensCircle_base _) hk
  rw [D.lensDart_add_two] at hne
  obtain ⟨m, x, y⟩ := hm (a i).1
  rw [x, y]
  -- every dart of the crossing is on one of the two circles through a pair of opposite darts
  have cover : ∀ l : ZMod 4, D.dartCircle v ((a i).1, l) = D.dartCircle v ((a i).1, m) ∨
      D.dartCircle v ((a i).1, l) = D.dartCircle v ((a i).1, m + 2) := fun l => by
    rcases D.dartCircle_pair_zero v (a i).1 m with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
      rcases KhovanovB.LadybugFace.dartCircle_eq_or v (a i).1 l with f | f <;> simp [e, e', f]
  refine ⟨fun e => hne ?_, ?_⟩
  · have e' : D.dartCircle v ((a i).1, m) = D.dartCircle v ((a i).1, m + 2) := e
    show D.dartCircle v ((a i).1, (a i).2 + k) = _
    rcases cover ((a i).2 + k) with f | f <;> rcases cover ((a i).2 + k + 2) with g | g <;>
      simp [f, g, e']
  · exact (cover ((a i).2 + k)).imp (fun e => hW.trans e) fun e => hW.trans e

/-- **Paired classes give paired levels.** -/
theorem levelsPaired (h : D.IsLensAt mirror a) (hm : IsMarking D p q)
    (hP : IsPointCube D.circleOf p q) {L L' : (Fin 4 → Bool) → Fin 3} {i : Fin 4}
    (hL : ClassesPaired mirror L L' i) :
    LevelsPaired D.circleOf p q (point D a) (stateLevel D a L) (stateLevel D a L') (a i).1 := by
  intro v hv
  obtain ⟨hup, hgi⟩ := KhovanovB.Lens.lensVertex_update h v i hv
  simp only [stateLevel, hup]
  rcases hL (D.lensVertex a v) hgi with e | ⟨h1, h2, h3, h4, hs⟩ | ⟨h1, h2, h3, h4, hs⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl ⟨h1, h2, h3, h4, smallAt_circleOf h hm hs⟩)
  · rw [← hup] at hs
    obtain ⟨hne, hw⟩ := smallAt_circleOf h hm hs
    refine Or.inr (Or.inr ⟨h1, h2, h3, h4, ?_, hw⟩)
    by_contra he
    exact hne ((hP v (a i).1 hv).merge he).2.1

variable (R) in
/-- The family of the cube left by the quotient families of a lens. -/
noncomputable def upperPart (D : PD) (mirror : Bool) (a : Fin 4 → D.Dart) (j : ℤ) :
    D.State → Submodule R (ExteriorAlgebra R (D.Edge → R)) :=
  levelPart R D.circleOf (point D a) j (stateLevel D a (quotientLevel mirror 4))

variable (R) in
/-- The union of the subcomplex families of a lens. -/
noncomputable def lowerPart (D : PD) (mirror : Bool) (a : Fin 4 → D.Dart) (j : ℤ) :
    D.State → Submodule R (ExteriorAlgebra R (D.Edge → R)) :=
  levelPart R D.circleOf (point D a) j (stateLevel D a (subLevel mirror 4))

/-- A lower level has the smaller part. -/
theorem levelPart_mono {w : D.State → D.Edge} {j : ℤ} {L L' : D.State → Fin 3} {v : D.State}
    (h : L v ≤ L' v) : levelPart R D.circleOf w j L v ≤ levelPart R D.circleOf w j L' v := by
  revert h
  unfold levelPart
  intro h
  split_ifs <;> first | exact bot_le | exact le_rfl | exact inf_le_left | omega

/-- **The cancellations of a lens**: the quotient by what is left and the union of the added
families are both acyclic. -/
theorem relAcyclic_lens (h : D.IsLensAt mirror a) (hm : IsMarking D p q)
    (hP : IsPointCube D.circleOf p q) (hε : IsOddSign R D.circleOf p q ε) (j : ℤ) :
    let C := circleCube hP D.circleOf_surjective hε j
    C.RelAcyclic C.obj (upperPart R D mirror a j) ∧
      C.RelAcyclic (lowerPart R D mirror a j) (fun _ => ⊥) ∧
      C.IsStable (upperPart R D mirror a j) := by
  intro C
  let Q : Fin 5 → D.State → Submodule R (ExteriorAlgebra R (D.Edge → R)) := fun n =>
    levelPart R D.circleOf (point D a) j (stateLevel D a (quotientLevel mirror n))
  let S : Fin 5 → D.State → Submodule R (ExteriorAlgebra R (D.Edge → R)) := fun n =>
    levelPart R D.circleOf (point D a) j (stateLevel D a (subLevel mirror n))
  have hQs : ∀ n, C.IsStable (Q n) := fun n =>
    (levelsClosed h hm (classesClosed mirror n).1).isStable hP D.circleOf_surjective hε j
  have hSs : ∀ n, C.IsStable (S n) := fun n =>
    (levelsClosed h hm (classesClosed mirror n).2).isStable hP D.circleOf_surjective hε j
  have hQle : ∀ n v, Q n v ≤ C.obj v := fun n v => levelPart_le _ j _ v
  have hSle : ∀ n v, S n v ≤ C.obj v := fun n v => levelPart_le _ j _ v
  have hQd : ∀ (n : Fin 4) v, Q n.succ v ≤ Q n.castSucc v := fun n v =>
    levelPart_mono ((level_facts mirror _).2.2.1 n).1
  have hSd : ∀ (n : Fin 4) v, S n.castSucc v ≤ S n.succ v := fun n v =>
    levelPart_mono ((level_facts mirror _).2.2.1 n).2
  have hQ0 : Q 0 = C.obj := funext fun v => by
    show levelPart R D.circleOf (point D a) j (stateLevel D a (quotientLevel mirror 0)) v = _
    rw [levelPart, stateLevel, (level_facts mirror _).1]
    rfl
  have hS0 : S 0 = fun _ => ⊥ := funext fun v => by
    show levelPart R D.circleOf (point D a) j (stateLevel D a (subLevel mirror 0)) v = _
    rw [levelPart, stateLevel, (level_facts mirror _).2.1]
    rfl
  have hQA : ∀ n : Fin 4, C.RelAcyclic (Q n.castSucc) (Q n.succ) := fun n =>
    relAcyclic_levelPart hP D.circleOf_surjective hε j
      (levelsClosed h hm (classesClosed mirror _).1) (levelsClosed h hm (classesClosed mirror _).1)
      _ (levelsPaired h hm hP (classesPaired mirror n).1)
  have hSA : ∀ n : Fin 4, C.RelAcyclic (S n.succ) (S n.castSucc) := fun n =>
    relAcyclic_levelPart hP D.circleOf_surjective hε j
      (levelsClosed h hm (classesClosed mirror _).2) (levelsClosed h hm (classesClosed mirror _).2)
      _ (levelsPaired h hm hP (classesPaired mirror n).2)
  refine ⟨?_, ?_, hQs 4⟩
  · show C.RelAcyclic C.obj (Q 4)
    rw [← hQ0]
    exact (((hQA 0).trans (hQle _) (hQd 0) (hQd 1) (hQs _) (hQA 1)).trans (hQle _)
      (fun v => (hQd 1 v).trans (hQd 0 v)) (hQd 2) (hQs _) (hQA 2)).trans (hQle _)
      (fun v => (hQd 2 v).trans ((hQd 1 v).trans (hQd 0 v))) (hQd 3) (hQs _) (hQA 3)
  · show C.RelAcyclic (S 4) fun _ => ⊥
    rw [← hS0]
    exact (((hSA 3).trans (hSle _) (hSd 3) (hSd 2) (hSs _) (hSA 2)).trans (hSle _)
      (fun v => (hSd 2 v).trans (hSd 3 v)) (hSd 1) (hSs _) (hSA 1)).trans (hSle _)
      (fun v => (hSd 1 v).trans ((hSd 2 v).trans (hSd 3 v))) (hSd 0) (hSs _) (hSA 0)

end Lens

end KhovanovOdd
