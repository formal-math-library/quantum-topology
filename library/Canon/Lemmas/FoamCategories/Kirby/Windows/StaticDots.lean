/-
Dots of parallels at the marked points while an annulus is on its way.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.CircuitDot
import Canon.Lemmas.FoamCategories.Kirby.Windows.Config
import Canon.Lemmas.FoamCategories.Kirby.Windows.PointDots
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SatelliteFamily

/-!
# Dots at the marked points

While an annulus is on its way between two parallels, every parallel of the cable passes the
marked point of its component, perhaps moved past the two new ones.  It carries one dot there,
seen from below and from above.

## Main definitions

* `FoamCat.TangleMarking.markPlace`: the place of a parallel on one side of a marked point.
* `FoamCat.TangleMarking.IsParallelDot`: the dot of a parallel, seen from both sides.

## Main results

* `FoamCat.IsLevelDot.isPointDot`: dots of levels are dots of points.
* `FoamCat.strandAfter_pointPiece`: a parallel passes the words of a turn at a mark.
* `FoamCat.TangleMarking.exists_isParallelDot`: the dots exist.
* `FoamCat.TangleMarking.markPlace_markedStrand`: in cables they are at the marked strands.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {k : Type} [CommRing k]

/-- **Dots of levels are dots of points.** -/
theorem IsLevelDot.isPointDot {u : List Bool} {ls : List (TangleLayer r)}
    {base : Option (Fin r) → ℕ} {μ : ℕ × ℕ → ℕ} {P : ℕ → List (ℕ × List PlanarPiece)}
    {q : ℕ → ℤ} {b j : ℕ} {x : ℕ ⊕ ℕ}
    {hS : towerAfter u.length (stateTower ls base μ P q) = b}
    {hS' : towerAfter u.length (stateTower ls base μ P (bumpShift q j)) = b}
    {f : towerArrow k u.length (stateTower ls base μ P q) hS ⟶
      towerArrow k u.length (stateTower ls base μ P (bumpShift q j)) hS'}
    (h : IsLevelDot j x f) : IsPointDot (2 * j) x f := by
  obtain ⟨hw, y, rfl, hf⟩ := h
  exact ⟨_, _, _, _, _, hw, _, by simp [IsPointAt], hf⟩

/-- The place of a parallel among `A`, if two new ones may have been put in at the place `a`. -/
def grownPlace (a n A p : ℕ) : ℕ := if a ≤ p ∧ A = n + 2 then p + 2 else p

/-- **A parallel passes the words of a turn at a mark**: none, a cup, or a cap and a cup when
there are two parallels more below. -/
theorem strandAfter_pointPiece {a n x A B : ℕ} {up : Bool} {w : List PlanarPiece} (ha : a ≤ n)
    (hx : x < n) (hA : A = n ∨ A = n + 2) (hB : B = n ∨ B = n + 2)
    (hw : IsPointWord up A B w)
    (h : w = [] ∨ w = [.cup a] ∨ w = [.cap a, .cup a] ∧ A = n + 2) :
    strandAfter (pointPiece up A B w).2
        (if up then grownPlace a n A x else A - 1 - grownPlace a n A x) =
      some (if up then grownPlace a n B x else B - 1 - grownPlace a n B x) := by
  obtain ⟨f, f', -⟩ := hw
  cases up <;> rcases h with rfl | rfl | ⟨rfl, hA'⟩ <;>
    simp [Fits, wordAfter, PlanarPiece.after, PlanarPiece.place, PlanarPiece.ins] at f f' <;>
    simp [pointPiece, turnWord, turnPiece, PlanarPiece.after, strandAfter, grownPlace] <;>
    split_ifs <;> first | rfl | omega | (congr 1; omega)

namespace TangleMarking

variable {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T)

/-- The place of the parallel `x` of the component `c` above or below its marked point. -/
def markPlace (m : Fin r → ℕ) (a : ℕ) (μ : ℕ × ℕ → ℕ) (c : Fin r) (x : ℕ) (above : Bool) :
    ℕ ⊕ ℕ :=
  junctionPlace u T.layers (cableBase m) μ above (M.point c)
    (grownPlace a (m c)
      ((if above then aboveMultiplicities u T.layers (cableBase m) μ (M.point c).1
        else belowMultiplicities u T.layers (cableBase m) μ (M.point c).1).getD (M.point c).2 0) x)

/-- The map is the dot of the parallel `x` of the component `c`, seen from below and above. -/
def IsParallelDot (m : Fin r → ℕ) (a : ℕ) (μ : ℕ × ℕ → ℕ) (c : Fin r) (x : ℕ) {n b : ℕ}
    {S S' : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    (f : towerArrow k n S hS ⟶ towerArrow k n S' hS') : Prop :=
  ∀ above, IsPointDot (2 * (M.point c).1) (M.markPlace m a μ c x above) f

/-- A dot lowers the shift at its marked point by two. -/
theorem levelShift_bump {c : Fin r} {τ τ' : Fin r → ℤ} (h : IsDotStep c τ τ') :
    M.levelShift (fun j => -τ' j) =
      bumpShift (M.levelShift fun j => -τ j) (M.point c).1 := by
  funext j
  have e : (fun l => -τ' l) = fun l => -τ l + if l = c then 2 else 0 := by
    funext l
    rcases eq_or_ne l c with rfl | hl
    · have := h.self
      rw [if_pos rfl]
      omega
    · rw [if_neg hl, h.other l hl, add_zero]
  rw [e, M.levelShift_add τ c 2 j, bumpShift]
  by_cases hj : j = (M.point c).1
  · rw [if_pos hj, if_pos hj.symm]
  · rw [if_neg hj, if_neg (Ne.symm hj), add_zero]

variable {m : Fin r → ℕ} {a : ℕ}

/-- **The dot of a parallel exists** where it passes the word at its marked point. -/
theorem exists_isParallelDot {ν : ℕ × ℕ → ℕ} {W : ℕ × ℕ → List PlanarPiece}
    (hcfg : IsConfig u T.layers (cableBase m) ν W) {c : Fin r} {x : ℕ}
    (hpass : ∀ (d : Bool) (A B : ℕ),
      (levelWord u T.layers (M.point c).1)[(M.point c).2]? = some (some c, d) →
      (belowMultiplicities u T.layers (cableBase m) ν (M.point c).1)[(M.point c).2]? = some A →
      (aboveMultiplicities u T.layers (cableBase m) ν (M.point c).1)[(M.point c).2]? = some B →
      (if d then grownPlace a (m c) A x else A - 1 - grownPlace a (m c) A x) < A ∧
        strandAfter (pointPiece d A B (W (M.point c))).2
            (if d then grownPlace a (m c) A x else A - 1 - grownPlace a (m c) A x) =
          some (if d then grownPlace a (m c) B x else B - 1 - grownPlace a (m c) B x))
    {τ τ' : Fin r → ℤ} (h : IsDotStep c τ τ') {b : ℕ}
    (hS : towerAfter u.length (stateTower T.layers (cableBase m) ν
      (configPieces u T.layers (cableBase m) ν W) (M.levelShift fun j => -τ j)) = b)
    (hS' : towerAfter u.length (stateTower T.layers (cableBase m) ν
      (configPieces u T.layers (cableBase m) ν W) (M.levelShift fun j => -τ' j)) = b) :
    ∃ f : towerArrow k u.length _ hS ⟶ towerArrow k u.length _ hS',
      M.IsParallelDot m a ν c x f := by
  obtain ⟨hj, d, hd⟩ := M.exists_point_strand c
  revert hS'
  rw [show stateTower T.layers (cableBase m) ν (configPieces u T.layers (cableBase m) ν W)
      (M.levelShift fun j => -τ' j) = stateTower T.layers (cableBase m) ν
      (configPieces u T.layers (cableBase m) ν W)
      (bumpShift (M.levelShift fun j => -τ j) (M.point c).1) by rw [M.levelShift_bump h]]
  intro hS'
  have hlev := hcfg _ hj
  obtain ⟨y, A, B, hy, hA, hB, epc, -⟩ := hlev.getElem (List.getElem?_eq_some_iff.1 hd).1
  obtain rfl : y = (some c, d) := Option.some_injective _ (hy.symm.trans hd)
  obtain ⟨hlt, hs⟩ := hpass d A B hd hA hB
  have hsl := slidesPlaces_point (k := k) hcfg.isState hj epc hlt hs
  obtain ⟨y₁, y₂, hy₁, hy₂, -⟩ := hsl.exists_stageDot (h := 0) (q := 0)
    (hw := (fits_sideWord (hcfg.isState.fits _ hj)).2)
  obtain ⟨f, hf⟩ := exists_isLevelDot (k := k) (hS := hS) (hS' := hS') hcfg.isState rfl hj y₁
  obtain ⟨f', hf'⟩ := exists_isLevelDot (k := k) (hS := hS) (hS' := hS') hcfg.isState rfl hj y₂
  rw [hy₁] at hf
  rw [hy₂] at hf'
  obtain rfl : f = f' := by simpa using hf.eq_smul_junction hsl hf'
  have eA : sideBottoms (configPieces u T.layers (cableBase m) ν W (M.point c).1) =
      belowMultiplicities u T.layers (cableBase m) ν (M.point c).1 := hlev.spec.2.1
  have eB : sideTops (configPieces u T.layers (cableBase m) ν W (M.point c).1) =
      aboveMultiplicities u T.layers (cableBase m) ν (M.point c).1 := hlev.spec.2.2.1
  refine ⟨f, fun above => ?_⟩
  rw [eA] at hf
  rw [eB] at hf'
  cases above
  · convert hf.isPointDot using 1
    simp [markPlace, junctionPlace, hd, hA, List.getD]
  · convert hf'.isPointDot using 1
    simp [markPlace, junctionPlace, hd, hB, List.getD]

/-- The dot of a parallel is unique. -/
theorem IsParallelDot.unique {μ : ℕ × ℕ → ℕ} {c : Fin r} {x n b : ℕ} {S S' : List TowerStage}
    {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {f f' : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    (hf : M.IsParallelDot m a μ c x f) (hf' : M.IsParallelDot m a μ c x f') : f = f' :=
  (hf false).eq (hf' false)

/-- **The marked strand** is the place below the mark of a parallel in the cable. -/
theorem markPlace_markedStrand {μ : ℕ × ℕ → ℕ} {m' : Fin r → ℕ}
    (hμ : μ = segmentBase T.layers m') {c : Fin r} {x : ℕ} :
    M.markPlace m a μ c x false =
      Sum.inl (M.markedStrand m' c (grownPlace a (m c) (m' c) x)) := by
  obtain ⟨hj, d, hd⟩ := M.exists_point_strand c
  have e : belowMultiplicities u T.layers (cableBase m) μ (M.point c).1 =
      (levelWord u T.layers (M.point c).1).map fun y => cableBase m' y.1 := by
    rw [← belowMultiplicities_colours m' hj, hμ]
    cases (M.point c).1 with
    | zero => simp [belowMultiplicities, levelWord, cableBase]
    | succ j => rfl
  have hn : ((levelWord u T.layers (M.point c).1).map fun y => cableBase m' y.1).getD
      (M.point c).2 0 = m' c := by
    simp [List.getD, hd, cableBase]
  simp only [markPlace, junctionPlace, Bool.false_eq_true, if_false, e, hn, markedStrand,
    List.map_take]


end TangleMarking

end FoamCat

end
