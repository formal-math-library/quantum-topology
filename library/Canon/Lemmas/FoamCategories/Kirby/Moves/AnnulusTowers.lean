/-
The towers at the two ends of the movie of an annulus.
-/
import Canon.Lemmas.FoamCategories.Kirby.Moves.MarkedRows
import Canon.Lemmas.FoamCategories.Kirby.States.LayerNormal
import Canon.Lemmas.FoamCategories.Kirby.Windows.MarkSquares

/-!
# The towers of the movie of an annulus

The movie of an annulus between two parallels begins with a small circle at the marked point and
ends with two turnbacks back to back there.  So its first and last tower are towers of colours with
one stage changed, and the last is the tower of two turnbacks that have gone all the way round.

## Main definitions

* `FoamCat.markedPlace`: the place of the circle, or of the turnbacks, among all strands.

## Main results

* `FoamCat.exists_circle_cut`, `FoamCat.exists_gap_cut`: the stage at the marked point.
* `FoamCat.movieTower_last_eq`: the last tower as a tower of turnbacks.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T)
  {t : Fin r → ℤ} {m : Fin r → ℕ} {i : Fin r} {a : ℕ} {δ : ℤ}

/-- The place among all strands at the marked point of `i`, in the cable of the multiplicities
`m'`, of a turnback with `a` of the `n` parallels of `i` on its left. -/
def markedPlace (m' : Fin r → ℕ) (i : Fin r) (a n : ℕ) : ℕ :=
  (((levelWord u T.layers (M.point i).1).take (M.point i).2).map fun x => cableBase m' x.1).sum +
    if ((levelWord u T.layers (M.point i).1)[(M.point i).2]?).elim true Prod.snd then min a n
    else n - a

/-- The marked turnbacks have room. -/
theorem markedPlace_add_le (m : Fin r → ℕ) (i : Fin r) {n c : ℕ} (ha : a ≤ n)
    (hc : m i = n + c) :
    markedPlace M m i a n + c ≤ (markStrands T m (M.point i).1).sum := by
  obtain ⟨-, d, hd⟩ := M.exists_point_strand i
  obtain ⟨hP, hd'⟩ := List.getElem?_eq_some_iff.1 hd
  have e : (markStrands T m (M.point i).1).sum =
      (((levelWord u T.layers (M.point i).1).take (M.point i).2).map
        fun x => cableBase m x.1).sum + (m i + (((levelWord u T.layers (M.point i).1).drop
          ((M.point i).2 + 1)).map fun x => cableBase m x.1).sum) := by
    conv_lhs => rw [markStrands, ← List.take_append_drop (M.point i).2
      (levelWord u T.layers (M.point i).1), List.drop_eq_getElem_cons hP, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons, hd']
    rfl
  rw [e, hc, markedPlace]
  split_ifs <;> omega

/-- The shifts of the colours, changed at one component. -/
theorem neg_sub_single (t : Fin r → ℤ) (i : Fin r) (δ : ℤ) :
    (fun c => -(t - Pi.single i δ : Fin r → ℤ) c) = fun c => -t c + if c = i then δ else 0 := by
  funext c
  rcases eq_or_ne c i with rfl | h
  · simp; ring
  · simp [h]

/-- Without segments, the shift at the marked point is that of the colours. -/
theorem turnbackTower_nil_shift :
    M.turnbackTower t m i [] a δ = M.colourTower (t - Pi.single i δ) m := by
  refine Eq.trans ?_ (M.turnbackTower_nil (t - (Pi.single i δ : Fin r → ℤ)) m i a)
  refine congrArg (fun q => M.addShifts q (normalizedTower _ (blockTower _ _))) ?_
  rw [← neg_sub_single]
  simp only [ite_self, add_zero]

/-- With the whole way round, the tower is that of the colours with two circles more. -/
theorem turnbackTower_path_shift :
    M.turnbackTower t m i (M.path i) a δ = M.colourTower (t - Pi.single i δ) (addTwo m i) := by
  rw [M.turnbackTower_path t m i a (tY := t - (Pi.single i δ : Fin r → ℤ)) (mY := addTwo m i)
    (by simp [addTwo]) (fun c hc => by simp [addTwo, hc]) (by simp), M.turnbackTower_nil]

/-- The shift of a level, with the shift of the colours at one component changed. -/
theorem levelShift_sub_single_mark (δ : ℤ) (j : ℕ) :
    M.levelShift (fun c => -(t - Pi.single i δ : Fin r → ℤ) c) j =
      M.levelShift (fun c => -t c) j + if j = (M.point i).1 then δ else 0 := by
  rw [neg_sub_single, M.levelShift_add]
  simp only [eq_comm]

/-- **The stages of the colours at the marked point**, for shifts that differ there. -/
theorem exists_colour_cut (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r) (δ : ℤ) :
    ∃ (pre post : List TowerStage) (h q : ℤ), pre.length = 2 * (M.point i).1 ∧
      towerAfter u.length pre = (markStrands T m (M.point i).1).sum ∧
      M.colourTower t m = pre ++ ([(h, q, [])] ++ post) ∧
      M.colourTower (t - Pi.single i δ) m = pre ++ ([(h, q + δ, [])] ++ post) := by
  have hj := (M.exists_point_strand i).1
  have h₀ := M.isMarkTower_colour m t hj
  have h₁ := M.isMarkTower_colour m (t - Pi.single i δ) hj
  obtain ⟨pre, post, b, hl, hm, e₀, e₁, -⟩ := h₀.exists_stages h₁ h₁
    (fun j hj => by rw [levelShift_sub_single_mark, if_neg hj, add_zero])
    (fun j hj => by rw [levelShift_sub_single_mark, if_neg hj, add_zero])
  rw [h₀.sideWord_straight_level fun _ => rfl] at e₀ e₁
  rw [levelShift_sub_single_mark, if_pos rfl, ← add_assoc] at e₁
  exact ⟨pre, post, b, _, hl, hm, e₀, e₁⟩

/-- A stage with another word. -/
abbrev withWord (x : TowerStage) (w : List PlanarPiece) : TowerStage := (x.1, x.2.1, w)

/-- A tower of blocks with pieces at one junction only. -/
theorem blockTower_single (D : List (List (TangleLayer r))) (l : ℕ) (w : List PlanarPiece) :
    blockTower D (fun j => if l = j then w else []) =
      (blockTower D fun _ => []).modify (2 * l) fun x => withWord x w := by
  have h : ∀ S : List TowerStage, S.modify (2 * l) (fun x => withWord x w) =
      S.mapIdx fun j x => if 2 * l = j then withWord x w else x := fun S => by
    ext1 j
    simp only [List.getElem?_modify, List.getElem?_mapIdx]
    rfl
  have e : D.length = (D.map fun ls => TowerStage.balanced (ls.map PlanarPiece.ofLayer)).length :=
    (List.length_map _).symm
  rw [h, blockTower, blockTower, e, mapIdx_flatMap_range]
  refine List.flatMap_congr fun j _ => ?_
  rcases eq_or_ne l j with rfl | hj
  · simp [Function.comp_def]
  · simp [hj, Function.comp_def, show ¬ 2 * l = 2 * j + 1 by omega]

/-- The normalisation does not see the words. -/
theorem normalizedTower_withWord (ν : Option (ℤ → ℤ × ℤ)) (S : List TowerStage) (l : ℕ)
    (w : List PlanarPiece) : normalizedTower ν (S.modify l fun x => withWord x w) =
      (normalizedTower ν S).modify l fun x => withWord x w := by
  have h : ∀ g : TowerStage → ℤ, (∀ x, g (withWord x w) = g x) →
      (S.modify l fun x => withWord x w).map g = S.map g := fun g hg => by
    ext1 j
    rw [List.getElem?_map, List.getElem?_modify, List.getElem?_map]
    cases S[j]? with
    | none => rfl
    | some x =>
      simp only [Option.map_eq_map, Option.map_some]
      split_ifs <;> simp [hg]
  rw [normalizedTower, normalizedTower, h _ fun _ => rfl, h _ fun _ => rfl]
  cases S <;> cases l <;> simp [TowerStage.addShift]

/-- Shifts are added at the marked points whatever the words. -/
theorem addShifts_withWord (q : Fin r → ℤ) (S : List TowerStage) (l : ℕ)
    (w : List PlanarPiece) : M.addShifts q (S.modify l fun x => withWord x w) =
      (M.addShifts q S).modify l fun x => withWord x w := by
  ext1 j
  simp only [addShifts, List.getElem?_mapIdx, List.getElem?_modify]
  cases S[j]? with
  | none => rfl
  | some x =>
    simp only [Option.map_eq_map, Option.map_some]
    split_ifs <;> simp

/-- A tower of colours with pieces at the marked point of one component, in which the shift is
changed by `δ`. -/
theorem addShifts_single (m' : Fin r → ℕ) (w : List PlanarPiece) :
    M.addShifts (fun j => -t j + if j = i then δ else 0) (normalizedTower none
      (blockTower (cabledLayers T.layers (segmentBase T.layers m')) fun j =>
        if (M.point i).1 = j then w else [])) =
      (M.colourTower (t - Pi.single i δ) m').modify (2 * (M.point i).1) fun x => withWord x w := by
  rw [blockTower_single, normalizedTower_withWord, addShifts_withWord, ← neg_sub_single]
  rfl

/-- **The small circle** is a junction through a row with two parallels more at the marked
point. -/
theorem rowWord_circle {A : List ℕ}
    (hA : A = (levelWord u T.layers (M.point i).1).map fun x => cableBase m x.1) :
    rowWord a (levelWord u T.layers (M.point i).1) A (A.set (M.point i).2 (m i + 2)) ++
        rowWord a (levelWord u T.layers (M.point i).1) (A.set (M.point i).2 (m i + 2)) A =
      [.cup (markedPlace M m i a (m i)), .cap (markedPlace M m i a (m i))] := by
  obtain ⟨-, d, hx⟩ := M.exists_point_strand i
  have hAP : A[(M.point i).2]? = some (m i) := by simp [hA, hx, cableBase]
  obtain ⟨h₁, h₂⟩ := rowWord_set (a := a) hx hAP
  rw [h₁, h₂]
  have e : (A.take (M.point i).2).sum + turnbackPlace a (some i, d) (m i) (m i + 2) =
      markedPlace M m i a (m i) := by
    simp [markedPlace, hA, hx, turnbackPlace, List.map_take]
  rw [e]
  rfl

/-- **The gap** is a junction through a row with two parallels less at the marked point. -/
theorem rowWord_gap {A : List ℕ}
    (hA : A = (levelWord u T.layers (M.point i).1).map fun x => cableBase (addTwo m i) x.1) :
    rowWord a (levelWord u T.layers (M.point i).1) A (A.set (M.point i).2 (m i)) ++
        rowWord a (levelWord u T.layers (M.point i).1) (A.set (M.point i).2 (m i)) A =
      [.cap (markedPlace M (addTwo m i) i a (m i)),
        .cup (markedPlace M (addTwo m i) i a (m i))] := by
  obtain ⟨-, d, hx⟩ := M.exists_point_strand i
  have hP := (List.getElem?_eq_some_iff.1 hx).1
  have hAP : A[(M.point i).2]? = some (m i + 2) := by simp [hA, hx, addTwo, cableBase]
  have hset : (A.set (M.point i).2 (m i)).set (M.point i).2 (m i + 2) = A := by
    obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.1 hAP
    rw [List.set_set, ← e, List.set_getElem_self]
  obtain ⟨h₁, h₂⟩ := rowWord_set (a := a) (A := A.set (M.point i).2 (m i)) (b := m i) hx
    (by simp [hA, hP])
  rw [hset] at h₁ h₂
  rw [h₁, h₂]
  have e : ((A.set (M.point i).2 (m i)).take (M.point i).2).sum +
      turnbackPlace a (some i, d) (m i) (m i + 2) = markedPlace M (addTwo m i) i a (m i) := by
    rw [List.take_set_of_le le_rfl]
    simp [markedPlace, hA, hx, turnbackPlace, List.map_take]
  rw [e]
  rfl

/-- **Straight junctions.**  Where all segments have the multiplicities of the colours `m'`, there
are pieces only at the marked level, if the junction there passes through another row. -/
theorem annulus_junction (m' : Fin r → ℕ) {n : ℕ} {w : List PlanarPiece}
    (hw : ∀ A : List ℕ, A = (levelWord u T.layers (M.point i).1).map (fun x => cableBase m' x.1) →
      rowWord a (levelWord u T.layers (M.point i).1) A (A.set (M.point i).2 n) ++
        rowWord a (levelWord u T.layers (M.point i).1) (A.set (M.point i).2 n) A = w) (j : ℕ) :
    (let turnbacks := rowWord a (levelWord u T.layers j)
      let below := belowMultiplicities u T.layers (cableBase m) (segmentBase T.layers m') j
      let above := aboveMultiplicities u T.layers (cableBase m) (segmentBase T.layers m') j
      if (M.point i).1 = j then
        turnbacks below (below.set (M.point i).2 n) ++ turnbacks (below.set (M.point i).2 n) above
      else turnbacks below above) = if (M.point i).1 = j then w else [] := by
  rcases le_or_gt j T.layers.length with hj | hj
  · obtain ⟨h₁, h₂⟩ := multiplicities_straight T (base := cableBase m) rfl m' hj
    simp only [h₁, h₂, rowWord_self]
    split_ifs with h
    · subst h
      exact hw _ rfl
    · rfl
  · have hne := ((M.exists_point_strand i).1.trans_lt hj).ne
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hj)
    simp [hne, levelWord, List.getElem?_eq_none (Nat.lt_succ_iff.1 hj), rowWord, junctionWord]

/-- The first tower of the movie has a small circle at the marked point. -/
theorem movieTower_zero : M.movieTower t m i a δ 0 =
    (M.colourTower (t - Pi.single i δ) m).modify (2 * (M.point i).1) fun x =>
      withWord x [.cup (markedPlace M m i a (m i)), .cap (markedPlace M m i a (m i))] := by
  have h : grownMultiplicity T.layers m [] = segmentBase T.layers m := funext fun s => by
    simp [grownMultiplicity]
  rw [← addShifts_single, movieTower, annulusTower]
  simp only [List.take_zero, h, true_or, and_true, if_true]
  exact congrArg (fun J => M.addShifts _ (normalizedTower _ (blockTower _ J)))
    (funext (annulus_junction M m fun _ => rowWord_circle M))

/-- The last tower of the movie has two turnbacks back to back at the marked point. -/
theorem movieTower_last {p : ℕ} (hp : (M.path i).length ≤ p) : M.movieTower t m i a δ p =
    (M.colourTower (t - Pi.single i δ) (addTwo m i)).modify (2 * (M.point i).1) fun x =>
      withWord x [.cap (markedPlace M (addTwo m i) i a (m i)),
        .cup (markedPlace M (addTwo m i) i a (m i))] := by
  have h2 := M.one_lt_length_path i
  have h : grownMultiplicity T.layers m (M.path i) = segmentBase T.layers (addTwo m i) :=
    funext (M.segmentBase_path i (by simp [addTwo]) fun c hc => by simp [addTwo, hc])
  rw [← addShifts_single, movieTower, annulusTower]
  simp only [if_neg (show p ≠ 0 by omega), hp, or_true, and_true, List.take_of_length_le hp, h]
  exact congrArg (fun J => M.addShifts _ (normalizedTower _ (blockTower _ J)))
    (funext (annulus_junction M (addTwo m i) fun _ => rowWord_gap M))

/-- **A small circle at the marked point**: the first tower of the movie. -/
theorem exists_circle_cut (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r) (a : ℕ) (δ : ℤ) :
    ∃ (pre post : List TowerStage) (h q : ℤ), pre.length = 2 * (M.point i).1 ∧
      towerAfter u.length pre = (markStrands T m (M.point i).1).sum ∧
      M.colourTower t m = pre ++ ([(h, q, [])] ++ post) ∧
      M.movieTower t m i a δ 0 = pre ++ ([(h, q + δ, [.cup (markedPlace M m i a (m i)),
        .cap (markedPlace M m i a (m i))])] ++ post) := by
  obtain ⟨pre, post, h, q, hl, hm, e, e'⟩ := exists_colour_cut M t m i δ
  refine ⟨pre, post, h, q, hl, hm, e, ?_⟩
  rw [movieTower_zero, e']
  exact modify_cut _ hl _ _

/-- **Two turnbacks back to back at the marked point**: the last tower of the movie. -/
theorem exists_gap_cut (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r) (a : ℕ) (δ : ℤ) {p : ℕ}
    (hp : (M.path i).length ≤ p) :
    ∃ (pre post : List TowerStage) (h q : ℤ), pre.length = 2 * (M.point i).1 ∧
      towerAfter u.length pre = (markStrands T (addTwo m i) (M.point i).1).sum ∧
      M.colourTower t (addTwo m i) = pre ++ ([(h, q, [])] ++ post) ∧
      M.movieTower t m i a δ p = pre ++ ([(h, q + δ,
        [.cap (markedPlace M (addTwo m i) i a (m i)),
          .cup (markedPlace M (addTwo m i) i a (m i))])] ++ post) := by
  obtain ⟨pre, post, h, q, hl, hm, e, e'⟩ := exists_colour_cut M t (addTwo m i) i δ
  refine ⟨pre, post, h, q, hl, hm, e, ?_⟩
  rw [movieTower_last M hp, e']
  exact modify_cut _ hl _ _

/-- **The last tower of the movie is a turn all the way round.** -/
theorem movieTower_last_eq (ha : a ≤ m i) {p : ℕ} (hp : (M.path i).length ≤ p) :
    M.movieTower t m i a δ p =
      M.turnTower (M.soloPairs m i a a (M.lastStep i)).1 (M.soloPairs m i a a (M.lastStep i)).2 m
        (t - Pi.single i δ) := by
  obtain ⟨h₀, hW, hoff⟩ := SoloMoves.isMarkTower_fullObj M ha (t - (Pi.single i δ : Fin r → ℤ))
  obtain ⟨hj, d, hd⟩ := M.exists_point_strand i
  have h₁ := M.isMarkTower_colour (addTwo m i) (t - (Pi.single i δ : Fin r → ℤ)) hj
  obtain ⟨pre, post, b, hl, hm, e₀, e₁, -⟩ := h₀.exists_stages h₁ h₁ (fun _ _ => rfl)
    fun _ _ => rfl
  obtain ⟨p, p', ew, -, -, -, -, u₁, u₂⟩ := h₀.sideWord_turnback hd hW hoff
  rw [ew] at e₀
  rw [h₁.sideWord_straight_level fun _ => rfl] at e₁
  rw [movieTower_last M hp, e₀, e₁]
  refine (modify_cut _ hl _ _).trans ?_
  have hg : p = markedPlace M (addTwo m i) i a (m i) ∧
      p' = markedPlace M (addTwo m i) i a (m i) := by
    cases d
    · obtain ⟨v₁, -, v₃, -⟩ := u₂ rfl
      rw [v₁, v₃]
      simp [markedStrand, markedPlace, hd, addTwo]
    · obtain ⟨v₁, -, v₃, -⟩ := u₁ rfl
      rw [v₁, v₃]
      simp [markedStrand, markedPlace, hd, ha]
  rw [hg.1, hg.2]
  rfl

/-- In between the tower is that of the two turnbacks. -/
theorem movieTower_of_lt {p : ℕ} (h₀ : p ≠ 0) (hp : p < (M.path i).length) :
    M.movieTower t m i a δ p = M.turnbackTower t m i ((M.path i).take p) a δ := by
  rw [movieTower, annulusTower]
  simp only [h₀, Nat.not_le.2 hp, or_self, and_false, if_false]
  rfl

end FoamCat

end
