/-
The chain maps between switched cubes of placed diagrams are placed.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.ConeMaps
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.PlacedMaps
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.PlacedMatch

/-!
# The maps of switched cubes in all placed diagrams

When the maps of a matching of the two cubes of placed diagrams have terms and keep the degrees,
the chain maps between the cubes switched at crossings are lists of pieces in the disc component by
component, have degree zero and are natural.

* `KhovanovStudies.LasagnaBraid.IsPlacedMatch`: such matchings, with `symm` and
  `isPlacedMatch_placedMatch`.
* `KhovanovStudies.LasagnaBraid.isPlacedMap_firstHomotopy`, `isPlacedMap_lastHomotopy`: the
  homotopies of the faces are placed.
* `KhovanovStudies.LasagnaBraid.IsPlacedMatch.firstToLastMap`,
  `IsPlacedMatch.lastToFirstMap`: the chain maps are placed.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.BraidModel GlFoam.BraidCorner FloerLinks.ThirdMove

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
-- the corner spaces are state spaces, whose instances are slow to unify

/-- The corner spaces as a module: instances for the search to find at once. -/
local instance (priority := 1100) pieceModule (P : Placed) (N : ℕ) (l : Bool)
    (o : Fin P.m → Fin 2) (x : BraidCorner) : Module (SymPoly N ℤ) (PlacedSpace P N l o x) :=
  inferInstance

/-- All corners together as a module. -/
local instance (priority := 1100) allCornersModule (P : Placed) (N : ℕ) (l : Bool)
    (o : Fin P.m → Fin 2) : Module (SymPoly N ℤ) (∀ x, PlacedSpace P N l o x) :=
  inferInstance

variable {N : ℕ} {l l' : Bool}

/-- The step down is a placed part of degree zero. -/
theorem isPlacedPart_down (l : Bool) {i : Fin 3} {x y : BraidCorner} (h : IsDrop i x y) :
    IsPlacedPart (N := N) l l 0 fun P o => (placedCube P N l o).down h :=
  ⟨hasTerms_down l h, fun P =>
    isShiftedPart_of_isNaturalPart l (isNaturalPart_cubeMap N ℤ (P.isPositive_three l) h)⟩

/-- The step up is a placed part of degree two. -/
theorem isPlacedPart_up (l : Bool) {i : Fin 3} {x y : BraidCorner} (h : IsDrop i x y) :
    IsPlacedPart (N := N) l l 2 fun P o => (placedCube P N l o).up h :=
  ⟨hasTerms_up l h, fun P => isShiftedPart_up l h⟩

/-- The section is a placed part of degree zero. -/
theorem isPlacedPart_sec (l : Bool) :
    IsPlacedPart (N := N) l l 0 fun P o => (placedCube P N l o).sec :=
  ⟨(hasTerms_middleMaps l).1, fun P => (isShiftedPart_middleMaps (P := P) l).1⟩

/-- The retraction is a placed part of degree minus two. -/
theorem isPlacedPart_ret (l : Bool) :
    IsPlacedPart (N := N) l l (-2) fun P o => (placedCube P N l o).ret :=
  ⟨(hasTerms_middleMaps l).2, fun P => (isShiftedPart_middleMaps (P := P) l).2⟩

/-- The turn is a placed part of degree zero. -/
theorem isPlacedPart_turn (l : Bool) :
    IsPlacedPart (N := N) l l 0 fun P o => (placedCube P N l o).turn := by
  simpa using! (isPlacedPart_down (N := N) l (show IsDrop 0 .ac .c by decide)).comp
    (isPlacedPart_sec l)

/-- The way back is a placed part of degree zero. -/
theorem isPlacedPart_turnBack (l : Bool) :
    IsPlacedPart (N := N) l l 0 fun P o => (placedCube P N l o).turnBack := by
  simpa using! (isPlacedPart_ret (N := N) l).comp
    (isPlacedPart_up l (show IsDrop 0 .ac .c by decide))

/-- A component of the degree that the switchings ask. -/
theorem IsPlacedPart.at_switched {w w' : Fin 3 → Bool} {d n : ℤ} {x y : BraidCorner}
    {φ : ∀ (P : Placed) o, PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N l' o y}
    (h : IsPlacedPart l l' n φ) (hh : switchedHeight w' y = switchedHeight w x + d)
    (hs : switchedShift N w' y - switchedShift N w x = n) :
    switchedHeight w' y = switchedHeight w x + d ∧
      IsPlacedPart l l' (switchedShift N w' y - switchedShift N w x) φ :=
  ⟨hh, hs ▸ h⟩

/-- The nine pairs of corners of the map of the faces have degree zero. -/
theorem switched_firstToLast (s u : Bool) {x y : BraidCorner}
    (h : (x, y) ∈ [(BraidCorner.none, BraidCorner.none), (.b, .a), (.c, .b), (.bc, .ab),
      (.abc, .abc), (.ab, .bc), (.ac, .bc), (.ab, .ac), (.ac, .ac)]) :
    switchedHeight ![u, u, s] y = switchedHeight ![s, u, u] x + 0 ∧
      switchedShift N ![u, u, s] y - switchedShift N ![s, u, u] x = 0 := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  cases s <;> cases u <;>
    simp [switchedHeight, switchedShift, Fin.sum_univ_three, BraidCorner.mask] <;> ring

/-- The nine pairs of the map the other way have degree zero. -/
theorem switched_lastToFirst (s u : Bool) {x y : BraidCorner}
    (h : (x, y) ∈ [(BraidCorner.none, BraidCorner.none), (.a, .b), (.b, .c), (.ab, .bc),
      (.abc, .abc), (.bc, .ab), (.ac, .ab), (.bc, .ac), (.ac, .ac)]) :
    switchedHeight ![s, u, u] y = switchedHeight ![u, u, s] x + 0 ∧
      switchedShift N ![s, u, u] y - switchedShift N ![u, u, s] x = 0 := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  cases s <;> cases u <;>
    simp [switchedHeight, switchedShift, Fin.sum_univ_three, BraidCorner.mask] <;> ring

/-- The pairs of the homotopy at the first crossing lower the height by one. -/
theorem switched_firstHomotopy (s : Bool) :
    ((switchedHeight ![s, false, false] .abc = switchedHeight ![s, false, false] .ac + -1 ∧
        switchedShift N ![s, false, false] .abc - switchedShift N ![s, false, false] .ac = 0) ∧
      (switchedHeight ![s, false, false] .ac = switchedHeight ![s, false, false] .a + -1 ∧
        switchedShift N ![s, false, false] .ac - switchedShift N ![s, false, false] .a = 0)) ∧
    ((switchedHeight ![s, true, true] .ac = switchedHeight ![s, true, true] .abc + -1 ∧
        switchedShift N ![s, true, true] .ac - switchedShift N ![s, true, true] .abc = -2) ∧
      (switchedHeight ![s, true, true] .a = switchedHeight ![s, true, true] .ac + -1 ∧
        switchedShift N ![s, true, true] .a - switchedShift N ![s, true, true] .ac = -2)) := by
  cases s <;>
    simp [switchedHeight, switchedShift, Fin.sum_univ_three, BraidCorner.mask] <;> ring_nf <;>
    trivial

/-- The pairs of the homotopy at the last crossing lower the height by one. -/
theorem switched_lastHomotopy (s : Bool) :
    ((switchedHeight ![false, false, s] .abc = switchedHeight ![false, false, s] .ac + -1 ∧
        switchedShift N ![false, false, s] .abc - switchedShift N ![false, false, s] .ac = 0) ∧
      (switchedHeight ![false, false, s] .ac = switchedHeight ![false, false, s] .c + -1 ∧
        switchedShift N ![false, false, s] .ac - switchedShift N ![false, false, s] .c = 0)) ∧
    ((switchedHeight ![true, true, s] .ac = switchedHeight ![true, true, s] .abc + -1 ∧
        switchedShift N ![true, true, s] .ac - switchedShift N ![true, true, s] .abc = -2) ∧
      (switchedHeight ![true, true, s] .c = switchedHeight ![true, true, s] .ac + -1 ∧
        switchedShift N ![true, true, s] .c - switchedShift N ![true, true, s] .ac = -2)) := by
  cases s <;>
    simp [switchedHeight, switchedShift, Fin.sum_univ_three, BraidCorner.mask] <;> ring_nf <;>
    trivial

/-- The homotopy of the face at `a` is placed. -/
theorem isPlacedMap_firstHomotopy (l s u : Bool) :
    IsPlacedMap (N := N) l l ![s, u, u] ![s, u, u] (-1)
      fun P o => (placedCube P N l o).firstHomotopy u := by
  have hd := switched_firstHomotopy (N := N) s
  refine isPlacedMap_crossMap fun x y => ?_
  cases u <;> cases x <;> cases y
  case false.ac.abc =>
    refine .inr (IsPlacedPart.at_switched ?_ hd.1.1.1 hd.1.1.2)
    simpa [SplitCube.firstHomotopyEntry] using!
      ((isPlacedPart_up l (show IsDrop 1 .abc .ac by decide)).comp
        ((isPlacedPart_sec l).comp (isPlacedPart_ret l))).neg
  case false.a.ac => exact .inr ((isPlacedPart_sec l).at_switched hd.1.2.1 hd.1.2.2)
  case true.abc.ac =>
    refine .inr (IsPlacedPart.at_switched ?_ hd.2.1.1 hd.2.1.2)
    simpa [SplitCube.firstHomotopyEntry] using! ((isPlacedPart_sec l).comp
      ((isPlacedPart_ret l).comp
        (isPlacedPart_down l (show IsDrop 1 .abc .ac by decide)))).neg
  case true.ac.a => exact .inr ((isPlacedPart_ret l).at_switched hd.2.2.1 hd.2.2.2)
  all_goals exact .inl fun _ _ => rfl

/-- The homotopy of the face at `c` is placed. -/
theorem isPlacedMap_lastHomotopy (l s u : Bool) :
    IsPlacedMap (N := N) l l ![u, u, s] ![u, u, s] (-1)
      fun P o => (placedCube P N l o).lastHomotopy u := by
  have hd := switched_lastHomotopy (N := N) s
  refine isPlacedMap_crossMap fun x y => ?_
  cases u <;> cases x <;> cases y
  case false.ac.abc =>
    refine .inr (IsPlacedPart.at_switched ?_ hd.1.1.1 hd.1.1.2)
    simpa [SplitCube.lastHomotopyEntry] using!
      ((isPlacedPart_up l (show IsDrop 1 .abc .ac by decide)).comp
        ((isPlacedPart_sec l).comp (isPlacedPart_ret l))).neg
  case false.c.ac =>
    refine .inr (IsPlacedPart.at_switched ?_ hd.1.2.1 hd.1.2.2)
    simpa [SplitCube.lastHomotopyEntry] using!
      ((isPlacedPart_sec l).comp (isPlacedPart_turnBack l)).neg
  case true.abc.ac =>
    refine .inr (IsPlacedPart.at_switched ?_ hd.2.1.1 hd.2.1.2)
    simpa [SplitCube.lastHomotopyEntry] using! ((isPlacedPart_sec l).comp
      ((isPlacedPart_ret l).comp
        (isPlacedPart_down l (show IsDrop 1 .abc .ac by decide)))).neg
  case true.ac.c =>
    refine .inr (IsPlacedPart.at_switched ?_ hd.2.2.1 hd.2.2.2)
    simpa [SplitCube.lastHomotopyEntry] using!
      ((isPlacedPart_turn l).comp (isPlacedPart_ret l)).neg
  all_goals exact .inl fun _ _ => rfl

/-- A placed map read in an equal degree. -/
theorem IsPlacedMap.of_eq {w w' : Fin 3 → Bool} {d d' : ℤ}
    {Φ : ∀ (P : Placed) o, (∀ x, PlacedSpace P N l o x) →ₗ[SymPoly N ℤ]
      ∀ y, PlacedSpace P N l' o y}
    (h : IsPlacedMap l l' w w' d Φ) (e : d = d') : IsPlacedMap l l' w w' d' Φ :=
  e ▸ h

/-- **A matching in all placed diagrams** whose maps have terms and keep the degrees. -/
structure IsPlacedMatch
    (m : ∀ (P : Placed) o, SplitMatch (placedCube P N l o) (placedCube P N l' o)) : Prop where
  /-- The map at the top. -/
  top : IsPlacedPart l l' 0 fun P o => (m P o).top
  /-- The map back at the top. -/
  topBack : IsPlacedPart l' l 0 fun P o => (m P o).topBack
  /-- The first upper pair. -/
  ab : IsPlacedPart l l' 0 fun P o => (m P o).ab.toLinearMap
  /-- The first upper pair, back. -/
  abBack : IsPlacedPart l' l 0 fun P o => (m P o).ab.symm.toLinearMap
  /-- The last upper pair. -/
  bc : IsPlacedPart l l' 0 fun P o => (m P o).bc.toLinearMap
  /-- The last upper pair, back. -/
  bcBack : IsPlacedPart l' l 0 fun P o => (m P o).bc.symm.toLinearMap
  /-- The middle lower corner. -/
  b : IsPlacedPart l l' 0 fun P o => (m P o).b.toLinearMap
  /-- The middle lower corner, back. -/
  bBack : IsPlacedPart l' l 0 fun P o => (m P o).b.symm.toLinearMap
  /-- The last lower corner. -/
  c : IsPlacedPart l l' 0 fun P o => (m P o).c.toLinearMap
  /-- The last lower corner, back. -/
  cBack : IsPlacedPart l' l 0 fun P o => (m P o).c.symm.toLinearMap
  /-- The bottom. -/
  none : IsPlacedPart l l' 0 fun P o => (m P o).none.toLinearMap
  /-- The bottom, back. -/
  noneBack : IsPlacedPart l' l 0 fun P o => (m P o).none.symm.toLinearMap

namespace IsPlacedMatch

variable {m : ∀ (P : Placed) o, SplitMatch (placedCube P N l o) (placedCube P N l' o)}

/-- The matching read backwards is one too. -/
theorem symm (hm : IsPlacedMatch m) : IsPlacedMatch fun P o => (m P o).symm where
  top := hm.topBack
  topBack := hm.top
  ab := hm.bcBack
  abBack := hm.bc.congr fun _ _ => rfl
  bc := hm.abBack
  bcBack := hm.ab.congr fun _ _ => rfl
  b := hm.cBack
  bBack := hm.c.congr fun _ _ => rfl
  c := hm.bBack
  cBack := hm.b.congr fun _ _ => rfl
  none := hm.noneBack
  noneBack := hm.none.congr fun _ _ => rfl

variable (hm : IsPlacedMatch m) (s u : Bool)
include hm

/-- The map of the faces is placed, the moving crossing first. -/
theorem firstToLast : IsPlacedMap l l' ![s, u, u] ![u, u, s] 0
    fun P o => (m P o).firstToLast := by
  have eab : IsPlacedPart (N := N) l l' 0 fun P o => -((m P o).ab.toLinearMap ∘ₗ
      (placedCube P N l o).up (show IsDrop 1 .ab .a by decide) ∘ₗ (placedCube P N l o).ret) := by
    simpa using! (hm.ab.comp ((isPlacedPart_up l (show IsDrop 1 .ab .a by decide)).comp
      (isPlacedPart_ret l))).neg
  have eac : IsPlacedPart (N := N) l l' 0 fun P o => -((placedCube P N l' o).sec ∘ₗ
      (placedCube P N l' o).turnBack ∘ₗ
      (placedCube P N l' o).down (show IsDrop 1 .bc .c by decide) ∘ₗ (m P o).ab.toLinearMap) := by
    simpa using! ((isPlacedPart_sec l').comp ((isPlacedPart_turnBack l').comp
      ((isPlacedPart_down l' (show IsDrop 1 .bc .c by decide)).comp hm.ab))).neg
  have emid : IsPlacedPart (N := N) l l' 0 fun P o => (placedCube P N l' o).sec ∘ₗ
      (placedCube P N l' o).turnBack ∘ₗ
      (placedCube P N l' o).down (show IsDrop 1 .bc .c by decide) ∘ₗ (m P o).ab.toLinearMap ∘ₗ
      (placedCube P N l o).up (show IsDrop 1 .ab .a by decide) ∘ₗ (placedCube P N l o).ret := by
    simpa using! (isPlacedPart_sec l').comp ((isPlacedPart_turnBack l').comp
      ((isPlacedPart_down l' (show IsDrop 1 .bc .c by decide)).comp
        (hm.ab.comp ((isPlacedPart_up l (show IsDrop 1 .ab .a by decide)).comp
          (isPlacedPart_ret l)))))
  have eba : IsPlacedPart (N := N) l l' 0 fun P o =>
      (placedCube P N l' o).turnBack ∘ₗ (m P o).b.toLinearMap := by
    simpa using! (isPlacedPart_turnBack l').comp hm.b
  have hd := fun {x y : BraidCorner} h => switched_firstToLast (N := N) s u (x := x) (y := y) h
  refine isPlacedMap_crossMap fun x y => ?_
  cases x <;> cases y
  case none.none => exact .inr (hm.none.at_switched (hd (by decide)).1 (hd (by decide)).2)
  case b.a => exact .inr (eba.at_switched (hd (by decide)).1 (hd (by decide)).2)
  case c.b => exact .inr (hm.c.at_switched (hd (by decide)).1 (hd (by decide)).2)
  case bc.ab => exact .inr (hm.bc.at_switched (hd (by decide)).1 (hd (by decide)).2)
  case abc.abc => exact .inr (hm.top.at_switched (hd (by decide)).1 (hd (by decide)).2)
  case ab.bc => exact .inr (hm.ab.at_switched (hd (by decide)).1 (hd (by decide)).2)
  case ac.bc => exact .inr (eab.at_switched (hd (by decide)).1 (hd (by decide)).2)
  case ab.ac => exact .inr (eac.at_switched (hd (by decide)).1 (hd (by decide)).2)
  case ac.ac => exact .inr (emid.at_switched (hd (by decide)).1 (hd (by decide)).2)
  all_goals exact .inl fun _ _ => rfl

/-- The map of the faces is placed, the moving crossing last. -/
theorem lastToFirst : IsPlacedMap l l' ![u, u, s] ![s, u, u] 0
    fun P o => (m P o).lastToFirst := by
  have eab : IsPlacedPart (N := N) l l' 0 fun P o => -((m P o).bc.toLinearMap ∘ₗ
      (placedCube P N l o).up (show IsDrop 1 .bc .c by decide) ∘ₗ (placedCube P N l o).turn ∘ₗ
      (placedCube P N l o).ret) := by
    simpa using! (hm.bc.comp ((isPlacedPart_up l (show IsDrop 1 .bc .c by decide)).comp
      ((isPlacedPart_turn l).comp (isPlacedPart_ret l)))).neg
  have eac : IsPlacedPart (N := N) l l' 0 fun P o => -((placedCube P N l' o).sec ∘ₗ
      (placedCube P N l' o).down (show IsDrop 1 .ab .a by decide) ∘ₗ (m P o).bc.toLinearMap) := by
    simpa using! ((isPlacedPart_sec l').comp
      ((isPlacedPart_down l' (show IsDrop 1 .ab .a by decide)).comp hm.bc)).neg
  have emid : IsPlacedPart (N := N) l l' 0 fun P o => (placedCube P N l' o).sec ∘ₗ
      (placedCube P N l' o).down (show IsDrop 1 .ab .a by decide) ∘ₗ (m P o).bc.toLinearMap ∘ₗ
      (placedCube P N l o).up (show IsDrop 1 .bc .c by decide) ∘ₗ (placedCube P N l o).turn ∘ₗ
      (placedCube P N l o).ret := by
    simpa using! (isPlacedPart_sec l').comp
      ((isPlacedPart_down l' (show IsDrop 1 .ab .a by decide)).comp
        (hm.bc.comp ((isPlacedPart_up l (show IsDrop 1 .bc .c by decide)).comp
          ((isPlacedPart_turn l).comp (isPlacedPart_ret l)))))
  have eab' : IsPlacedPart (N := N) l l' 0 fun P o =>
      (m P o).c.toLinearMap ∘ₗ (placedCube P N l o).turn := by
    simpa using! hm.c.comp (isPlacedPart_turn l)
  have hd := fun {x y : BraidCorner} h => switched_lastToFirst (N := N) s u (x := x) (y := y) h
  refine isPlacedMap_crossMap fun x y => ?_
  cases x <;> cases y
  case none.none => exact .inr (hm.none.at_switched (hd (by decide)).1 (hd (by decide)).2)
  case a.b => exact .inr (eab'.at_switched (hd (by decide)).1 (hd (by decide)).2)
  case b.c => exact .inr (hm.b.at_switched (hd (by decide)).1 (hd (by decide)).2)
  case ab.bc => exact .inr (hm.ab.at_switched (hd (by decide)).1 (hd (by decide)).2)
  case abc.abc => exact .inr (hm.top.at_switched (hd (by decide)).1 (hd (by decide)).2)
  case bc.ab => exact .inr (hm.bc.at_switched (hd (by decide)).1 (hd (by decide)).2)
  case ac.ab => exact .inr (eab.at_switched (hd (by decide)).1 (hd (by decide)).2)
  case bc.ac => exact .inr (eac.at_switched (hd (by decide)).1 (hd (by decide)).2)
  case ac.ac => exact .inr (emid.at_switched (hd (by decide)).1 (hd (by decide)).2)
  all_goals exact .inl fun _ _ => rfl

/-- **The chain map from the cube with the moving crossing first is placed.** -/
theorem firstToLastMap : IsPlacedMap l l' ![s, u, u] ![u, u, s] 0
    fun P o => (m P o).firstToLastMap u s := by
  have hF := hm.firstToLast s u
  have hD : IsPlacedMap l l' ![s, u, u] ![u, u, s] 1
      fun P o => (m P o).firstToLastDefect s :=
    ((hF.comp (isPlacedMap_edge l 0 s rfl)).of_eq (add_zero 1)).sub
      (((isPlacedMap_edge l' 2 s rfl).comp hF).of_eq (zero_add 1))
  cases s
  · exact hF.add ((hD.comp (isPlacedMap_firstHomotopy l false u)).of_eq (neg_add_cancel 1))
  · exact hF.sub (((isPlacedMap_lastHomotopy l' true u).comp hD).of_eq (add_neg_cancel 1))

/-- **The chain map from the cube with the moving crossing last is placed.** -/
theorem lastToFirstMap : IsPlacedMap l l' ![u, u, s] ![s, u, u] 0
    fun P o => (m P o).lastToFirstMap u s := by
  have hF := hm.lastToFirst s u
  have hD : IsPlacedMap l l' ![u, u, s] ![s, u, u] 1
      fun P o => (m P o).lastToFirstDefect s :=
    ((hF.comp (isPlacedMap_edge l 2 s rfl)).of_eq (add_zero 1)).sub
      (((isPlacedMap_edge l' 0 s rfl).comp hF).of_eq (zero_add 1))
  cases s
  · exact hF.add ((hD.comp (isPlacedMap_lastHomotopy l false u)).of_eq (neg_add_cancel 1))
  · exact hF.sub (((isPlacedMap_firstHomotopy l' true u).comp hD).of_eq (add_neg_cancel 1))

end IsPlacedMatch

/-- **The matching of placed diagrams is placed.** -/
theorem isPlacedMatch_placedMatch (N : ℕ) :
    IsPlacedMatch (N := N) fun P o => placedMatch P N o where
  top := ⟨hasTerms_placedMatch.1.1, fun P => (isShiftedPart_placedMatch (P := P)).1.1⟩
  topBack := ⟨hasTerms_placedMatch.1.2, fun P => (isShiftedPart_placedMatch (P := P)).1.2⟩
  ab := ⟨hasTerms_placedMatch.2.1.1.1, fun P => (isShiftedPart_placedMatch (P := P)).2.1.1.1⟩
  abBack := ⟨hasTerms_placedMatch.2.1.1.2, fun P => (isShiftedPart_placedMatch (P := P)).2.1.1.2⟩
  bc := ⟨hasTerms_placedMatch.2.1.2.1, fun P => (isShiftedPart_placedMatch (P := P)).2.1.2.1⟩
  bcBack := ⟨hasTerms_placedMatch.2.1.2.2, fun P => (isShiftedPart_placedMatch (P := P)).2.1.2.2⟩
  b := ⟨hasTerms_placedMatch.2.2.1.1, fun P => (isShiftedPart_placedMatch (P := P)).2.2.1.1⟩
  bBack := ⟨hasTerms_placedMatch.2.2.1.2, fun P => (isShiftedPart_placedMatch (P := P)).2.2.1.2⟩
  c := ⟨hasTerms_placedMatch.2.2.2.1.1, fun P => (isShiftedPart_placedMatch (P := P)).2.2.2.1.1⟩
  cBack := ⟨hasTerms_placedMatch.2.2.2.1.2, fun P => (isShiftedPart_placedMatch (P := P)).2.2.2.1.2⟩
  none := ⟨hasTerms_placedMatch.2.2.2.2.1, fun P => (isShiftedPart_placedMatch (P := P)).2.2.2.2.1⟩
  noneBack := ⟨hasTerms_placedMatch.2.2.2.2.2, fun P =>
    (isShiftedPart_placedMatch (P := P)).2.2.2.2.2⟩

end KhovanovStudies.LasagnaBraid

end
