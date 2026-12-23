/-
The shifts of a cable tower against the oriented ones.
-/
import Canon.Lemmas.FoamCategories.Kirby.BandSumFraming
import Canon.Lemmas.FoamCategories.Kirby.TowerRows

/-!
# The shifts of a cable and its writhe

The parallels of a strand are directed alternately, so the signs of the crossings of two cabled
strands cancel unless both multiplicities are odd.  The writhe of a cable is thus that of the
crossings between odd strands and depends on the multiplicities only through their parities.  The
tower of a cable has half of its crossings, rounded down, off its degrees.

## Main results

* `FoamCat.crossingSum_eq_sub`: the writhe from the numbers of positive and negative crossings.
* `FoamCat.crossingSum_cable`: **the writhe of a cable**.
* `FoamCat.crossingSum_cable_eq_of_parity`: it sees only parities.
* `FoamCat.sum_hShift_levelTower`: **half of the crossings** is off the homological degree.
-/

open Diagram.Layered

namespace FoamCat

variable {r : ℕ}

/-- The sum of the signs of the directions of alternately directed parallels. -/
theorem sum_sign_parallelStrands (n : ℕ) (x : TangleStrand r) :
    ((parallelStrands n x).map fun z => if z.2 then (1 : ℤ) else -1).sum =
      if Odd n then (if x.2 then 1 else -1) else 0 := by
  have h : ∀ n : ℕ, ((List.range n).map fun i => if Even i then (1 : ℤ) else -1).sum =
      if Odd n then 1 else 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      rcases Nat.even_or_odd n with hn | hn <;>
        simp [hn, Nat.not_odd_iff_even.2, Nat.not_even_iff_odd.2]
  have hneg : ∀ n : ℕ, ((List.range n).map fun i => if Even i then (-1 : ℤ) else 1).sum =
      -((List.range n).map fun i => if Even i then (1 : ℤ) else -1).sum := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append, ih]
      rcases Nat.even_or_odd n with hn | hn <;>
        simp [hn, Nat.not_even_iff_odd.2] <;> ring
  obtain ⟨c, d⟩ := x
  cases d
  · simp only [parallelStrands, Bool.false_eq_true, if_false, List.map_reverse, List.sum_reverse,
      List.map_map]
    rw [show ((fun z : TangleStrand r => if z.2 then (1 : ℤ) else -1) ∘ TangleStrand.reverse ∘
        fun j => (c, decide (Even j))) = fun i : ℕ => if Even i then (-1 : ℤ) else 1 from
      funext fun i => by by_cases hi : Even i <;> simp [TangleStrand.reverse, hi], hneg, h]
    split_ifs <;> simp
  · simp only [parallelStrands, if_true, List.map_map]
    rw [show ((fun z : TangleStrand r => if z.2 then (1 : ℤ) else -1) ∘
        fun j => (c, decide (Even j))) = fun i : ℕ => if Even i then (1 : ℤ) else -1 from
      funext fun i => by by_cases hi : Even i <;> simp [hi], h]

/-- The signed crossings of two cabled strands. -/
theorem sum_crossingSign_parallelStrands (m n : ℕ) (x y : TangleStrand r) (o : Bool) :
    ((parallelStrands m x).map fun z =>
        ((parallelStrands n y).map fun w => crossingSign z w o).sum).sum =
      if Odd m ∧ Odd n then crossingSign x y o else 0 := by
  have hs : ∀ z w : TangleStrand r, crossingSign z w o =
      (if o then 1 else -1) * (if z.2 then 1 else -1) * if w.2 then 1 else -1 := fun z w => by
    obtain ⟨a, da⟩ := z; obtain ⟨b, db⟩ := w
    cases da <;> cases db <;> simp [crossingSign]
  simp only [hs, List.sum_map_mul_left, sum_sign_parallelStrands, List.sum_map_mul_right]
  by_cases hm : Odd m <;> by_cases hn : Odd n <;> simp [hm, hn]

/-- **The writhe** of a diagram is the number of its positive crossings less that of its negative
ones. -/
theorem crossingSum_eq_sub (ls : List (TangleLayer r)) :
    crossingSum (fun _ _ => True) ls = (crossingCount 1 ls : ℤ) - crossingCount (-1) ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have h := crossingSum_append (fun _ _ => True) [l] ls
    rw [List.singleton_append] at h
    rw [h, ih]
    obtain ⟨p, g, q⟩ := l
    rcases g with f | x | x | ⟨⟨c, x⟩, ⟨d, y⟩, o⟩
    · exact f.elim
    · simp [crossingCount, crossingSum]
    · simp [crossingCount, crossingSum]
    · cases x <;> cases y <;> cases o <;> simp [crossingCount, crossingSum, crossingSign] <;> ring

variable {u : List Bool} (ls : List (TangleLayer r)) (m : Fin r → ℕ)

/-- The multiplicity of the two strands of a crossing in a cable, and their parallels. -/
theorem cable_crossing_parallels {j : ℕ} {p q : List (TangleStrand r)} {x y : TangleStrand r}
    {o : Bool} (hl : ls[j]? = some (p, .inr (.inr (.inr (x, y, o))), q)) :
    ((((layerSegments ((p, .inr (.inr (.inr (x, y, o))), q) : TangleLayer r) j)[p.length]?).elim []
        fun σ => parallelStrands (segmentBase ls m (j, p.length)) σ.strand) =
          parallelStrands (cableBase m x.1) x) ∧
     (((layerSegments ((p, .inr (.inr (.inr (x, y, o))), q) : TangleLayer r) j)[p.length + 1]?).elim
        [] fun σ => parallelStrands (segmentBase ls m (j, p.length + 1)) σ.strand) =
          parallelStrands (cableBase m y.1) y := by
  have h := map_strand_layerSegments ((p, .inr (.inr (.inr (x, y, o))), q) : TangleLayer r) j
  have key : ∀ s z, (((layerSegments ((p, .inr (.inr (.inr (x, y, o))), q) : TangleLayer r) j).map
      Segment.strand))[s]? = some z →
      ((layerSegments ((p, .inr (.inr (.inr (x, y, o))), q) : TangleLayer r) j)[s]?).elim []
          (fun σ => parallelStrands (segmentBase ls m (j, s)) σ.strand) =
        parallelStrands (cableBase m z.1) z := fun s z hz => by
    rw [List.getElem?_map, Option.map_eq_some_iff] at hz
    obtain ⟨σ, hσ, rfl⟩ := hz
    simp [segmentBase, segmentAt, hl, hσ]
  exact ⟨key _ _ (by rw [h]; simp), key _ _ (by rw [h]; simp)⟩

/-- **The writhe of a cable** is that of the crossings between strands of odd multiplicity. -/
theorem crossingSum_cableLayer_segmentBase {j : ℕ} {l : TangleLayer r} (hl : ls[j]? = some l) :
    crossingSum (fun _ _ => True) (cableLayer (fun s => ((layerSegments l j)[s]?).elim [] fun σ =>
        parallelStrands (segmentBase ls m (j, s)) σ.strand) l) =
      crossingSum (fun a b => Odd (cableBase m a) ∧ Odd (cableBase m b)) [l] := by
  obtain ⟨p, g, q⟩ := l
  rw [crossingSum_cableLayer]
  rcases g with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  · simp [crossingSum]
  · simp [crossingSum]
  · obtain ⟨h₁, h₂⟩ := cable_crossing_parallels ls m hl
    simp only [h₁, h₂, if_true, sum_crossingSign_parallelStrands]
    simp [crossingSum]

/-- **The writhe of a cable.** -/
theorem crossingSum_cable :
    crossingSum (fun _ _ => True) (ls.zipIdx.flatMap fun lj =>
      cableLayer (fun s => ((layerSegments lj.1 lj.2)[s]?).elim [] fun σ =>
        parallelStrands (segmentBase ls m (lj.2, s)) σ.strand) lj.1) =
      crossingSum (fun a b => Odd (cableBase m a) ∧ Odd (cableBase m b)) ls := by
  have key : ∀ L : List (TangleLayer r × ℕ), (∀ lj ∈ L, ls[lj.2]? = some lj.1) →
      crossingSum (fun _ _ => True) (L.flatMap fun lj =>
        cableLayer (fun s => ((layerSegments lj.1 lj.2)[s]?).elim [] fun σ =>
          parallelStrands (segmentBase ls m (lj.2, s)) σ.strand) lj.1) =
        crossingSum (fun a b => Odd (cableBase m a) ∧ Odd (cableBase m b)) (L.map Prod.fst) := by
    intro L hL
    induction L with
    | nil => rfl
    | cons lj L ih =>
      rw [List.flatMap_cons, crossingSum_append, ih fun z hz => hL z (List.mem_cons_of_mem _ hz),
        crossingSum_cableLayer_segmentBase ls m (hL lj List.mem_cons_self), ← crossingSum_append]
      rfl
  rw [key _ fun lj h => (List.mem_zipIdx_iff_getElem? (x := lj)).1 h, List.zipIdx_map_fst]

/-- **The writhe of a cable sees only the parities of the multiplicities**, so two more parallels
of a component do not change it. -/
theorem crossingSum_cable_eq_of_parity {m' : Fin r → ℕ} (h : ∀ i, Odd (m' i) ↔ Odd (m i)) :
    crossingSum (fun _ _ => True) (ls.zipIdx.flatMap fun lj =>
      cableLayer (fun s => ((layerSegments lj.1 lj.2)[s]?).elim [] fun σ =>
        parallelStrands (segmentBase ls m' (lj.2, s)) σ.strand) lj.1) =
      crossingSum (fun _ _ => True) (ls.zipIdx.flatMap fun lj =>
        cableLayer (fun s => ((layerSegments lj.1 lj.2)[s]?).elim [] fun σ =>
          parallelStrands (segmentBase ls m (lj.2, s)) σ.strand) lj.1) := by
  have hb : ∀ a, Odd (cableBase m' a) ↔ Odd (cableBase m a) := fun a => by
    cases a with
    | none => rfl
    | some i => exact h i
  rw [crossingSum_cable, crossingSum_cable]
  simp only [crossingSum, hb]

/-- **Half of the crossings of a tower**, rounded down, is off its homological degree. -/
theorem sum_hShift_levelTower {base : Option (Fin r) → ℕ} {μ : ℕ × ℕ → ℕ}
    (hμ : ∀ s σ, segmentAt ls s = some σ → μ s % 2 = base σ.strand.1 % 2) (a : ℕ) (q : ℕ → ℤ) :
    ((levelTower u ls base μ a q).map TowerStage.hShift).sum =
      -((((levelTower u ls base μ a q).map TowerStage.crossings).sum / 2 : ℕ) : ℤ) := by
  let C : ℕ → ℕ := fun j => (ls[j]?).elim 0 fun l => (layerStage μ l j).crossings
  have hsum : ∀ js : List ℕ, ((js.flatMap (levelStages u ls base μ a q)).map
      TowerStage.crossings).sum = 2 * (js.map fun j => C j / 2).sum + (js.map fun j => C j % 2).sum ∧
      ((js.flatMap (levelStages u ls base μ a q)).map TowerStage.hShift).sum =
        (js.map (junctionBalance ls base)).sum - ((js.map fun j => C j / 2).sum : ℕ) := by
    intro js
    induction js with
    | nil => exact ⟨rfl, rfl⟩
    | cons j js ih =>
      have hj : (junctionStage u ls base μ a q j).crossings = 0 := wordCrossings_junctionWord _ _ _
      have hC : ((levelStages u ls base μ a q j).map TowerStage.crossings).sum = C j ∧
          ((levelStages u ls base μ a q j).map TowerStage.hShift).sum =
            junctionBalance ls base j - ((C j / 2 : ℕ) : ℤ) := by
        have hb : (junctionStage u ls base μ a q j).hShift = junctionBalance ls base j := rfl
        have hl : ∀ l : TangleLayer r, (layerStage μ l j).hShift =
            -(((layerStage μ l j).crossings / 2 : ℕ) : ℤ) := fun _ => rfl
        simp only [levelStages, C, List.map_cons, List.sum_cons, hj, hb]
        cases ls[j]? with
        | none => simp
        | some l => simp only [Option.elim_some, List.map_cons, List.sum_cons, List.map_nil,
            List.sum_nil, hl, Nat.zero_add, add_zero, sub_eq_add_neg, and_self]
      simp only [List.flatMap_cons, List.map_append, List.sum_append, ih.1, ih.2, hC.1, hC.2,
        List.map_cons, List.sum_cons]
      constructor
      · omega
      · push_cast
        ring
  have hbal : ((List.range (ls.length + 1)).map (junctionBalance ls base)).sum =
      -((oddCrossings base ls / 2 : ℕ) : ℤ) := by
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
      List.sum_eq_zero (fun z hz => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
        simp [junctionBalance]), add_zero]
    simp [junctionBalance]
  have hodd : ((List.range (ls.length + 1)).map fun j => C j % 2).sum = oddCrossings base ls := by
    rw [List.range_succ, List.map_append, List.sum_append, oddCrossings]
    have h₀ : C ls.length = 0 := by simp [C]
    rw [List.map_singleton, List.sum_singleton, h₀, Nat.zero_mod, add_zero]
    congr 1
    refine List.ext_getElem (by simp) fun j hj hj' => ?_
    have hl := List.getElem?_eq_getElem (l := ls) (i := j) (by simpa using hj)
    have h := layerCrossings_cabled_mod_two hμ hl
    rw [oddCrossings, List.map_singleton, List.sum_singleton] at h
    simp only [List.getElem_map, List.getElem_range, C, hl]
    exact h
  obtain ⟨h₁, h₂⟩ := hsum (List.range (ls.length + 1))
  rw [levelTower, h₁, h₂, hbal, hodd]
  omega

end FoamCat
