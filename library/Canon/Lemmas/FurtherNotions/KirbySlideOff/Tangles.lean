/-
The framed tangles of the normal forms before and after the slide of a 1-handle over another one.
-/
import Canon.Lemmas.FurtherNotions.KirbyAssembly.Passed
import Canon.Lemmas.FurtherNotions.KirbyAssembly.Pushed
import Canon.Lemmas.FurtherNotions.KirbyErase.CapCups
import Canon.Lemmas.FurtherNotions.KirbySlideOff.CrossedSlab
import Canon.Lemmas.FurtherNotions.KirbySteps.NestedCaps

/-!
# The tangles before and after the slide

The strands on the right foot of a standing 1-handle are joined by nested maxima to the first
strands on the left foot of the next one, or they run in front of this one to its right.  Both
tangles are drawn in place, on slabs of the height `6` with explicit strands, and they agree above
these slabs.

## Main results

* `FurtherNotions.KirbySlideOff.exists_joinedSlab`, `FurtherNotions.KirbySlideOff.exists_crossedSlab`: the
  slabs.
* `FurtherNotions.KirbySlideOff.exists_slidTangles`: the framed tangles.
-/

open CategoryTheory MonoidalCategory Set
open FurtherNotions.AdjoinedStates FurtherNotions.KirbyHandles FurtherNotions.KirbyHandles.Undotted
open FurtherNotions.RelativeHandlebody FurtherNotions.KirbyErase FurtherNotions.KirbySteps
open scoped Topology

noncomputable section

namespace FurtherNotions.KirbySlideOff

variable {a c a' c' m n p : ℕ} {f : ℝ → ℝ} {v w x : ℝ} {P : Finset ℝ}

/-- The strands on a foot stand in their order. -/
theorem offset_lt_offset {i j : ℕ} (h : i < j) : offset n i < offset n j := by
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : ((i : ℝ) + 1) / (n + 1) < ((j : ℝ) + 1) / (n + 1) := by
    gcongr
  rw [offset, offset]
  linarith

/-! ### Nested maxima -/

/-- The ends of the bent lines on the right. -/
theorem apply_mirror
    (hfn : ∀ j < n, f (2 * v + 1 / 2 + offset n j) = 2 * v + 1 / 2 + offset (n + m) j) {j : ℕ}
    (hj : j < n) : f (2 * (2 * v) - (2 * v - 1 / 2 + offset n j)) =
      2 * v + 1 / 2 + offset (n + m) (n - 1 - j) := by
  rw [← hfn _ (by omega), offset_rev hj]
  ring_nf

/-- The feet of the bent lines. -/
theorem exists_bendMap_eq_iff (hfv : ∀ x ≤ 2 * v, f x = x)
    (hfn : ∀ j < n, f (2 * v + 1 / 2 + offset n j) = 2 * v + 1 / 2 + offset (n + m) j) :
    (∃ j < n, ∃ t ∈ Icc (0 : ℝ) 1,
      (x, (0 : ℝ)) = TangleB.bendMap f (2 * v) (2 * v - 1 / 2 + offset n j, t)) ↔
      (∃ j < n, x = 2 * v - 1 / 2 + offset n j) ∨
        ∃ j < n, x = 2 * v + 1 / 2 + offset (n + m) j := by
  have h1 {j : ℕ} (hj : j < n) : 2 * v - 1 / 2 + offset n j ≤ 2 * v := by
    linarith [(abs_lt.1 (abs_offset_lt hj)).2]
  constructor
  · rintro ⟨j, hj, t, ht, e⟩
    have h3 := (TangleB.min_le_smoothHump t).trans
      (TangleB.smoothHump_le_bendMap_snd f (p := (_, t)) (h1 hj))
    rw [← e, min_le_iff] at h3
    obtain h3 | h3 := h3
    · obtain rfl : t = 0 := le_antisymm h3 ht.1
      rw [TangleB.bendMap_of_le _ _ (by norm_num), hfv _ (h1 hj)] at e
      exact Or.inl ⟨j, hj, congrArg Prod.fst e⟩
    · obtain rfl : t = 1 := le_antisymm ht.2 (sub_nonpos.1 h3)
      rw [TangleB.bendMap_of_ge _ _ (by norm_num), apply_mirror hfn hj] at e
      exact Or.inr ⟨n - 1 - j, by omega, congrArg Prod.fst e⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · refine ⟨j, hj, 0, by simp, ?_⟩
      rw [TangleB.bendMap_of_le _ _ (by norm_num), hfv _ (h1 hj)]
    · refine ⟨n - 1 - j, by omega, 1, by simp, ?_⟩
      rw [TangleB.bendMap_of_ge _ _ (by norm_num), apply_mirror hfn (by omega), sub_self,
        show n - 1 - (n - 1 - j) = j by omega]

/-- The places at the top of the two slabs, on the right: the last `m` of `n + m` strands on the
left foot of the handle `v`, and all strands on its right foot. -/
def rightPlaces (v : ℝ) (n m : ℕ) : Set ℝ :=
  {x | ∃ j < n + m, n ≤ j ∧ x = 2 * v + 1 / 2 + offset (n + m) j ∨
    x = 2 * v + 3 / 2 + offset (n + m) j}

/-- There are `2 * m + n` places on the right. -/
theorem exists_finset_rightPlaces (v : ℝ) (n m : ℕ) :
    ∃ Z : Finset ℝ, Z.card = m + (n + m) ∧ (Z : Set ℝ) = rightPlaces v n m := by
  have hinj (x₀ : ℝ) (i : ℕ) : Function.Injective fun j => x₀ + offset (n + m) (i + j) :=
    fun j j' h => Nat.add_left_cancel (offset_injective (add_left_cancel h))
  refine ⟨(Finset.range m).image (fun j => 2 * v + 1 / 2 + offset (n + m) (n + j)) ∪
    (Finset.range (n + m)).image fun j => 2 * v + 3 / 2 + offset (n + m) (0 + j), ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (hinj _ _),
      Finset.card_image_of_injective _ (hinj _ _), Finset.card_range, Finset.card_range]
    refine Finset.disjoint_left.2 fun x h h' => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨j', hj', e⟩ := Finset.mem_image.1 h'
    rw [Finset.mem_range] at hj hj'
    linarith [(abs_lt.1 (abs_offset_lt (show n + j < n + m by omega))).2,
      (abs_lt.1 (abs_offset_lt (show 0 + j' < n + m by omega))).1]
  · ext x
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_range, mem_union, mem_image, mem_Iio,
      rightPlaces, mem_ofPred_eq, zero_add]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      exacts [⟨n + j, by omega, Or.inl ⟨by omega, rfl⟩⟩, ⟨j, hj, Or.inr rfl⟩]
    · rintro ⟨j, hj, ⟨h, rfl⟩ | rfl⟩
      exacts [Or.inl ⟨j - n, by omega, by rw [Nat.add_sub_cancel' h]⟩, Or.inr ⟨j, hj, rfl⟩]

/-- The places on the right lie over the feet of the handle `v`. -/
theorem lt_of_mem_rightPlaces (h : x ∈ rightPlaces v n m) : 2 * v < x ∧ x < 2 * v + 2 := by
  obtain ⟨j, hj, ⟨-, rfl⟩ | rfl⟩ := h <;> constructor <;>
    linarith [abs_lt.1 (abs_offset_lt hj)]

/-- **The slab with nested maxima.** -/
theorem exists_joinedSlab (hf : TangleB.IsIncrDiffeo f) (hfv : ∀ x ≤ 2 * v, f x = x)
    (hfn : ∀ j < n, f (2 * v + 1 / 2 + offset n j) = 2 * v + 1 / 2 + offset (n + m) j)
    (hv : 1 ≤ v) (hP : ∀ x ∈ P, 0 < x ∧ x < 2 * v - 1) (hPc : P.card = p) (hw : 2 * v + 2 ≤ w) :
    ∃ (a c : ℕ) (D : FramedTangleB a c), Draws (bundle p ◁ maxima n ▷ bundle (m + (n + m))) D ∧
      (D.width = w ∧ D.height = 6 ∧ D.toTangleB.HasVerticalEnds ∧ D.HasBlackboardEnds) ∧
      D.framing = upright ((↑P ∪ rightPlaces v n m) ×ˢ Icc 0 6 ∪ {u | ∃ j < n, ∃ t ∈ Icc (0 : ℝ) 1,
        u = TangleB.bendMap f (2 * v) (2 * v - 1 / 2 + offset n j, t)}) ∧
      (∀ x, (x, 0, 0) ∈ D.carrier ↔ x ∈ P ∨ (∃ j < n, x = 2 * v - 1 / 2 + offset n j) ∨
        (∃ j < n + m, x = 2 * v + 1 / 2 + offset (n + m) j) ∨
          ∃ j < n + m, x = 2 * v + 3 / 2 + offset (n + m) j) ∧
      ∀ x, (x, 0, 6) ∈ D.carrier ↔ x ∈ P ∨ x ∈ rightPlaces v n m := by
  have hs {n j : ℕ} (h : j < n) := abs_lt.1 (abs_offset_lt h)
  obtain ⟨Z, hZc, hZ⟩ := exists_finset_rightPlaces v n m
  have hfx {j : ℕ} (hj : j < n) : f (2 * v - 1 / 2 + offset n j) = 2 * v - 1 / 2 + offset n j :=
    hfv _ (by linarith [hs hj])
  have hy (i) := hP _ (Finset.orderEmbOfFin_mem P hPc i)
  have hz (i) : Z.orderEmbOfFin hZc i ∈ rightPlaces v n m :=
    hZ ▸ Finset.orderEmbOfFin_mem Z hZc i
  have hz' (i) := lt_of_mem_rightPlaces (hz i)
  obtain ⟨a, c, D, hD, hDw, hDh, hDv, hDb, hDf⟩ := exists_draws_bent hf (C := 2 * v) (w := w)
    (H := 6) (y := P.orderEmbOfFin hPc) (x := fun j : Fin n => 2 * v - 1 / 2 + offset n j)
    (z := Z.orderEmbOfFin hZc) (P.orderEmbOfFin hPc).strictMono
    (fun i j h => by simpa using offset_lt_offset h) (Z.orderEmbOfFin hZc).strictMono
    (fun i => by linarith [hs i.2]) (fun i => by constructor <;> linarith [hy i])
    (fun i => by
      rw [hfx i.2, apply_mirror hfn i.2]
      constructor <;> linarith [hs i.2, hs (show n - 1 - i < n + m by omega)])
    (fun i => by constructor <;> linarith [hz' i])
    (fun i j => by linarith [hfx j.2, hs j.2, hy i])
    (fun i j => by linarith [hy i, hz' j])
    (fun i j => by
      rw [apply_mirror hfn i.2]
      obtain ⟨j', hj', ⟨h1, h2⟩ | h2⟩ := hz j
      · rw [h2]
        linarith [offset_lt_offset (n := n + m) (show n - 1 - i < j' by omega)]
      · linarith [hs hj', hs (show n - 1 - i < n + m by omega)]) (by linarith) (by norm_num)
    fun i => by linarith [hs i.2]
  have hbend : {u : ℝ × ℝ | ∃ i : Fin n, ∃ t ∈ Icc (0 : ℝ) 1,
      u = TangleB.bendMap f (2 * v) (2 * v - 1 / 2 + offset n i, t)} = {u | ∃ j < n,
        ∃ t ∈ Icc (0 : ℝ) 1, u = TangleB.bendMap f (2 * v) (2 * v - 1 / 2 + offset n j, t)} := by
    ext u
    exact ⟨fun ⟨i, h⟩ => ⟨i, i.2, h⟩, fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, h⟩⟩
  rw [Finset.range_orderEmbOfFin, Finset.range_orderEmbOfFin, hZ, hbend] at hDf
  refine ⟨a, c, D, hD, ⟨hDw, hDh, hDv, hDb⟩, hDf, fun x => ?_, fun x => ?_⟩
  · have h := exists_bendMap_eq_iff (x := x) hfv hfn
    rw [mem_carrier_iff_of_framing_eq hDf, mem_union, mem_ofPred_eq, h, mem_prod,
      and_iff_left (by norm_num), mem_union, Finset.mem_coe, or_assoc]
    refine or_congr_right ?_
    constructor
    · rintro (⟨j, hj, ⟨-, h⟩ | h⟩ | h | ⟨j, hj, h⟩)
      exacts [.inr (.inl ⟨j, hj, h⟩), .inr (.inr ⟨j, hj, h⟩), .inl h, .inr (.inl ⟨j, by omega, h⟩)]
    · rintro (h | ⟨j, hj, h⟩ | ⟨j, hj, h⟩)
      · exact .inr (.inl h)
      · obtain hj' | hj' := lt_or_ge j n
        exacts [.inr (.inr ⟨j, hj', h⟩), .inl ⟨j, hj, .inl ⟨hj', h⟩⟩]
      · exact .inl ⟨j, hj, .inr h⟩
  · rw [mem_carrier_iff_of_framing_eq hDf, mem_union, or_iff_left, mem_prod,
      and_iff_left (by norm_num)]
    · exact Iff.rfl
    · rintro ⟨j, hj, t, -, e⟩
      have h := TangleB.bendMap_snd_le f (C := 2 * v) (p := (2 * v - 1 / 2 + offset n j, t))
        (by linarith [hs hj])
      rw [← e] at h
      linarith [hs hj]

/-! ### Strands in front of others -/

/-- Two increasing rows, the second one above the first. -/
theorem strictMono_append {k l : ℕ} {y : Fin k → ℝ} {z : Fin l → ℝ} (hy : StrictMono y)
    (hz : StrictMono z) (h : ∀ i j, y i < z j) : StrictMono (Fin.append y z) := by
  intro i j hij
  rw [Fin.lt_def] at hij
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    induction j using Fin.addCases with
    | left j => exact (hy hij).trans_eq (Fin.append_left y z j).symm
    | right j => exact (h i j).trans_eq (Fin.append_right y z j).symm
  | right i =>
    induction j using Fin.addCases with
    | left j => exact absurd hij (by simp; omega)
    | right j => simpa using hz (Fin.lt_def.2 (by simpa using hij))

/-- The framed points of the slab with strands in front of others. -/
def crossedFrames (v : ℝ) (n m : ℕ) (P : Set ℝ) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {q | q.2 = (0, -1, 0) ∧ q.1.2.2 ∈ Icc (0 : ℝ) 6 ∧
    ((q.1.1 ∈ P ∧ q.1.2.1 = 0) ∨ (∃ j < n, (q.1.1, q.1.2.1) = frontStrand
        (2 * v - 1 / 2 + offset n j) (2 * v + 3 / 2 + offset (n + m) (m + j)) q.1.2.2) ∨
      q.1.2.1 = 0 ∧ ∃ j < m,
        q.1.1 = 2 * v + 1 / 2 + offset m j + TangleB.Curve.smoothStep q.1.2.2 *
          (offset (n + m) (n + j) - offset m j) ∨
        q.1.1 = 2 * v + 3 / 2 + offset m j + TangleB.Curve.smoothStep q.1.2.2 *
          (offset (n + m) j - offset m j))}

/-- **The slab with strands in front of others.** -/
theorem exists_crossedSlab (hv : 1 ≤ v) (hP : ∀ x ∈ P, 0 < x ∧ x < 2 * v - 1) (hPc : P.card = p)
    (hw : 2 * v + 2 ≤ w) : ∃ (a c : ℕ) (D : FramedTangleB a c),
      Draws (bundle p ◁ (β_ (bundle n) (bundle (m + m))).hom) D ∧
      (D.width = w ∧ D.height = 6 ∧ D.toTangleB.HasVerticalEnds ∧ D.HasBlackboardEnds) ∧
      D.framing = crossedFrames v n m P ∧
      (∀ x, (x, 0, 0) ∈ D.carrier ↔ x ∈ P ∨ (∃ j < n, x = 2 * v - 1 / 2 + offset n j) ∨
        (∃ j < m, x = 2 * v + 1 / 2 + offset m j) ∨ ∃ j < m, x = 2 * v + 3 / 2 + offset m j) ∧
      ∀ x, (x, 0, 6) ∈ D.carrier ↔ x ∈ P ∨ x ∈ rightPlaces v n m := by
  have hs {n j : ℕ} (h : j < n) := abs_lt.1 (abs_offset_lt h)
  have hy (i) := hP _ (Finset.orderEmbOfFin_mem P hPc i)
  have hN (i : Fin m) : n + i < n + m := by omega
  have hN' (i : Fin m) : (i : ℕ) < n + m := by omega
  have hN'' (i : Fin n) : m + i < n + m := by omega
  obtain ⟨z, hz⟩ : ∃ z : Fin (m + m) → ℝ, z = Fin.append (fun j => 2 * v + 1 / 2 + offset m j)
    fun j => 2 * v + 3 / 2 + offset m j := ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z' : Fin (m + m) → ℝ,
    z' = Fin.append (fun j => 2 * v + 1 / 2 + offset (n + m) (n + j))
      fun j => 2 * v + 3 / 2 + offset (n + m) j := ⟨_, rfl⟩
  have hzw (i) : 2 * v < z i ∧ z i < 2 * v + 2 := by
    rw [hz]
    induction i using Fin.addCases with
    | left j => rw [Fin.append_left]; constructor <;> linarith [hs j.2]
    | right j => rw [Fin.append_right]; constructor <;> linarith [hs j.2]
  have hzw' (i) : 2 * v < z' i ∧ z' i < 2 * v + 2 := by
    rw [hz']
    induction i using Fin.addCases with
    | left j => rw [Fin.append_left]; constructor <;> linarith [hs (hN j)]
    | right j => rw [Fin.append_right]; constructor <;> linarith [hs (hN' j)]
  obtain ⟨a, c, D, hD, hDw, hDh, hDv, hDb, hDf⟩ := exists_draws_crossed (w := w)
    (y := P.orderEmbOfFin hPc) (x := fun j : Fin n => 2 * v - 1 / 2 + offset n j)
    (x' := fun j : Fin n => 2 * v + 3 / 2 + offset (n + m) (m + j)) (z := z) (z' := z')
    (P.orderEmbOfFin hPc).strictMono (fun i j h => by simpa using offset_lt_offset h)
    (fun i j h => by simpa using offset_lt_offset (Nat.add_lt_add_left h m))
    (hz ▸ strictMono_append (fun i j h => by simpa using offset_lt_offset h)
      (fun i j h => by simpa using offset_lt_offset h) fun i j => by linarith [hs i.2, hs j.2])
    (hz' ▸ strictMono_append
      (fun i j h => by simpa using offset_lt_offset (Nat.add_lt_add_left h n))
      (fun i j h => by simpa using offset_lt_offset h) fun i j => by
        linarith [hs (hN i), hs (hN' j)])
    (fun i => by constructor <;> linarith [hy i])
    (fun i => by constructor <;> linarith [hs i.2])
    (fun i => by constructor <;> linarith [hs (hN'' i)])
    (fun i => by constructor <;> linarith [hzw i]) (fun i => by constructor <;> linarith [hzw' i])
    (fun i j => by linarith [hy i, hs j.2]) (fun i j => by linarith [hy i, hs (hN'' j)])
    (fun i j => by linarith [hy i, hzw j]) (fun i j => by linarith [hy i, hzw' j])
    (fun i j => by linarith [hs i.2, hzw j]) (fun i j => by linarith [hs i.2, hzw' j])
    (fun i j => by
      rw [hz']
      induction i using Fin.addCases with
      | left i =>
        rw [Fin.append_left]
        linarith [hs (hN i), hs (hN'' j)]
      | right i =>
        rw [Fin.append_right]
        linarith [offset_lt_offset (n := n + m) (show (i : ℕ) < m + j by omega)]) (by linarith)
  have hf : D.framing = crossedFrames v n m P := by
    rw [hDf]
    ext ⟨⟨x, y, r⟩, u⟩
    have h1 : (∃ i, (x, y) = (P.orderEmbOfFin hPc i, (0 : ℝ))) ↔ x ∈ (P : Set ℝ) ∧ y = 0 := by
      rw [← Finset.range_orderEmbOfFin P hPc]
      constructor
      · rintro ⟨i, e⟩
        exact ⟨⟨i, (congrArg Prod.fst e).symm⟩, congrArg Prod.snd e⟩
      · rintro ⟨⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
    have h3 : (∃ i, (x, y) = (z i + TangleB.Curve.smoothStep r * (z' i - z i), (0 : ℝ))) ↔
        y = 0 ∧ ∃ j < m, x = 2 * v + 1 / 2 + offset m j + TangleB.Curve.smoothStep r *
            (offset (n + m) (n + j) - offset m j) ∨
          x = 2 * v + 3 / 2 + offset m j + TangleB.Curve.smoothStep r *
            (offset (n + m) j - offset m j) := by
      have e1 (j : Fin m) : z' (Fin.castAdd m j) - z (Fin.castAdd m j) =
          offset (n + m) (n + j) - offset m j := by
        rw [hz, hz', Fin.append_left, Fin.append_left, add_sub_add_left_eq_sub]
      have e2 (j : Fin m) : z' (Fin.natAdd m j) - z (Fin.natAdd m j) =
          offset (n + m) j - offset m j := by
        rw [hz, hz', Fin.append_right, Fin.append_right, add_sub_add_left_eq_sub]
      constructor
      · rintro ⟨i, e⟩
        refine ⟨congrArg Prod.snd e, ?_⟩
        induction i using Fin.addCases with
        | left j =>
          rw [e1, hz, Fin.append_left] at e
          exact ⟨j, j.2, .inl (congrArg Prod.fst e)⟩
        | right j =>
          rw [e2, hz, Fin.append_right] at e
          exact ⟨j, j.2, .inr (congrArg Prod.fst e)⟩
      · rintro ⟨rfl, j, hj, rfl | rfl⟩
        · exact ⟨Fin.castAdd m ⟨j, hj⟩, by rw [e1, hz, Fin.append_left]⟩
        · exact ⟨Fin.natAdd m ⟨j, hj⟩, by rw [e2, hz, Fin.append_right]⟩
    constructor
    · rintro ⟨_, hr, hu, rfl, h⟩
      exact ⟨hu, hr, h.imp h1.1 (Or.imp (fun ⟨i, h⟩ => ⟨i, i.2, h⟩) h3.1)⟩
    · rintro ⟨hu, hr, h⟩
      exact ⟨_, hr, hu, rfl, h.imp h1.2 (Or.imp (fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, h⟩) h3.2)⟩
  have key : ∀ x, ∀ r ∈ Icc (0 : ℝ) 6, (x, 0, r) ∈ D.carrier ↔
      x ∈ P ∨ (∃ j < n, (x, (0 : ℝ)) = frontStrand (2 * v - 1 / 2 + offset n j)
          (2 * v + 3 / 2 + offset (n + m) (m + j)) r) ∨ ∃ j < m,
        x = 2 * v + 1 / 2 + offset m j + TangleB.Curve.smoothStep r *
            (offset (n + m) (n + j) - offset m j) ∨
          x = 2 * v + 3 / 2 + offset m j + TangleB.Curve.smoothStep r *
            (offset (n + m) j - offset m j) := by
    intro x r hr
    rw [mem_carrier_iff_exists_framing, hf]
    constructor
    · rintro ⟨ν, -, -, h⟩
      exact h.imp And.left (Or.imp_right And.right)
    · exact fun h => ⟨_, rfl, hr, h.imp (⟨·, rfl⟩) (Or.imp_right (⟨rfl, ·⟩))⟩
  refine ⟨a, c, D, hD, ⟨hDw, hDh, hDv, hDb⟩, hf, fun x => ?_, fun x => ?_⟩
  · rw [key x 0 (by norm_num), TangleB.Curve.smoothStep_of_le (by norm_num)]
    simp only [frontStrand_of_le (zero_le_one (α := ℝ)), zero_mul, add_zero, Prod.mk.injEq,
      and_true, and_or_left, exists_or]
  · rw [key x 6 (by norm_num), TangleB.Curve.smoothStep_of_ge (by norm_num)]
    simp only [frontStrand_of_ge (show (4 : ℝ) ≤ 6 by norm_num), one_mul, add_add_sub_cancel,
      Prod.mk.injEq, and_true]
    refine or_congr_right ?_
    constructor
    · rintro (⟨j, hj, h⟩ | ⟨j, hj, h | h⟩)
      exacts [⟨m + j, by omega, .inr h⟩, ⟨n + j, by omega, .inl ⟨by omega, h⟩⟩,
        ⟨j, by omega, .inr h⟩]
    · rintro ⟨j, hj, ⟨h1, h⟩ | h⟩
      · exact .inr ⟨j - n, by omega, .inl (by rwa [Nat.add_sub_cancel' h1])⟩
      · obtain h1 | h1 := lt_or_ge j m
        · exact .inr ⟨j, h1, .inr h⟩
        · exact .inl ⟨j - m, by omega, by rwa [Nat.add_sub_cancel' h1]⟩

/-! ### The tangles -/

/-- **A framed tangle on a slab of the height `6`.** -/
theorem exists_onSlab {A B V : Undotted} {L : A ⟶ B} {T : B ⟶ V} {D : FramedTangleB a c}
    {G : FramedTangleB a' c'} (hD : Draws L D) (hDh : D.height = 6)
    (hDv : D.toTangleB.HasVerticalEnds) (hDb : D.HasBlackboardEnds) (hG : Draws T G)
    (hGw : G.width = D.width) (hGh : G.height = 1) (hGv : G.toTangleB.HasVerticalEnds)
    (hGb : G.HasBlackboardEnds) (h : ∀ x, (x, 0, 0) ∈ G.carrier ↔ (x, 0, 6) ∈ D.carrier) :
    ∃ (a c : ℕ) (S : FramedTangleB a c), Draws (L ≫ T) S ∧ S.height = 7 ∧
      S.toTangleB.HasVerticalEnds ∧ S.HasBlackboardEnds ∧
      S.framing = (fun q => (q.1 + (0, 0, 6), q.2)) '' G.framing ∪ D.framing ∧
      (∀ x, (x, 0, 0) ∈ S.carrier ↔ (x, 0, 0) ∈ D.carrier) ∧
      ∀ x, (x, 0, 7) ∈ S.carrier ↔ (x, 0, 1) ∈ G.carrier := by
  obtain ⟨a, c, S, hS, -, hSh, hSv, hSb, hSf⟩ := hD.exists_comp hG hGw (by rwa [hDh]) hDv hDb hGv
    hGb
  rw [hDh, union_comm] at hSf
  have key {x z : ℝ} : (x, 0, z) ∈ S.carrier ↔
      (x, 0, z - 6) ∈ G.carrier ∨ (x, 0, z) ∈ D.carrier := by
    rw [mem_carrier_iff_segments, hSf, mem_segments_union, mem_segments_add,
      ← mem_carrier_iff_segments, ← mem_carrier_iff_segments]
    simp
  refine ⟨a, c, S, hS, by rw [hSh, hDh, hGh]; norm_num, hSv, hSb, hSf, fun x => ?_, fun x => ?_⟩
  · rw [key, or_iff_right]
    intro h
    have := (G.toTangleB.snd_snd_mem_Icc_of_mem_carrier h).1
    norm_num at this
  · rw [key, or_iff_left]
    · norm_num
    · intro h
      have := (D.toTangleB.snd_snd_mem_Icc_of_mem_carrier h).2
      rw [hDh] at this
      norm_num at this

/-- A maximum between rows of strands, in the order of the two sides. -/
theorem draws_maxima {W A A' B M N : Undotted} {f : A ⊗ B ⟶ 𝟙_ Undotted} {S : FramedTangleB a c}
    (h : Draws ((W ⊗ A') ◁ (f ▷ (M ⊗ N))) S) :
    Draws ((α_ W (A' ⊗ A) ((B ⊗ M) ⊗ N)).hom ≫ W ◁ ((α_ A' A ((B ⊗ M) ⊗ N)).hom ≫
      A' ◁ ((α_ A (B ⊗ M) N).inv ≫ ((α_ A B M).inv ≫ f ▷ M ≫ (λ_ M).hom) ▷ N))) S := by
  have e : (α_ W (A' ⊗ A) ((B ⊗ M) ⊗ N)).hom ≫ W ◁ ((α_ A' A ((B ⊗ M) ⊗ N)).hom ≫
      A' ◁ ((α_ A (B ⊗ M) N).inv ≫ ((α_ A B M).inv ≫ f ▷ M ≫ (λ_ M).hom) ▷ N)) =
      ((α_ W (A' ⊗ A) ((B ⊗ M) ⊗ N)).hom ≫ W ◁ (α_ A' A ((B ⊗ M) ⊗ N)).hom ≫
        (α_ W A' (A ⊗ ((B ⊗ M) ⊗ N))).inv ≫ (W ⊗ A') ◁ (A ◁ (α_ B M N).hom ≫
          (α_ A B (M ⊗ N)).inv)) ≫
      (W ⊗ A') ◁ (f ▷ (M ⊗ N)) ≫ (W ⊗ A') ◁ (λ_ (M ⊗ N)).hom ≫ (α_ W A' (M ⊗ N)).hom := by
    monoidal
  rw [e]
  simp only [PROB.Presented.associator_eq, PROB.Presented.leftUnitor_eq, eqToIso.hom, eqToIso.inv,
    whiskerLeft_eqToHom, eqToHom_trans]
  exact h.conj _ _

/-- A braiding between rows of strands, in the order of the two sides. -/
theorem draws_braiding {W A A' M N : Undotted} {S : FramedTangleB a c} (e' : M ⊗ A = N)
    (h : Draws ((W ⊗ A') ◁ (β_ A (M ⊗ M)).hom) S) :
    Draws ((α_ W (A' ⊗ A) (M ⊗ M)).hom ≫ W ◁ ((α_ A' A (M ⊗ M)).hom ≫
      A' ◁ ((β_ A (M ⊗ M)).hom ≫ (α_ M M A).hom ≫ M ◁ eqToHom e'))) S := by
  have e : (α_ W (A' ⊗ A) (M ⊗ M)).hom ≫ W ◁ ((α_ A' A (M ⊗ M)).hom ≫
      A' ◁ ((β_ A (M ⊗ M)).hom ≫ (α_ M M A).hom ≫ M ◁ eqToHom e')) =
      ((α_ W (A' ⊗ A) (M ⊗ M)).hom ≫ W ◁ (α_ A' A (M ⊗ M)).hom ≫ (α_ W A' (A ⊗ M ⊗ M)).inv) ≫
      (W ⊗ A') ◁ (β_ A (M ⊗ M)).hom ≫ (α_ W A' ((M ⊗ M) ⊗ A)).hom ≫
        W ◁ A' ◁ ((α_ M M A).hom ≫ M ◁ eqToHom e') := by
    monoidal
  rw [e]
  simp only [PROB.Presented.associator_eq, eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom,
    eqToHom_trans]
  exact h.conj _ _

/-- The ends of the legs on the ceiling. -/
theorem mem_upperLegs_iff_lowerLegs {t : ℕ} {k : ℕ → ℕ} {h : ℝ} :
    !₂[x, 0, h + 1] ∈ upperLegs t (h + 2) 1 ↔ !₂[x, 0, 1] ∈ lowerLegs t 0 k 1 := by
  simp [lowerLegs, upperLegs, add_assoc, one_add_one_eq_two, show (2 : ℝ) - 1 = 1 by norm_num]

/-- The places of the legs of two more standing handles. -/
theorem mem_lowerLegs_add_two {s r v : ℕ} (hv : v = s + r + 1) {k : ℕ → ℕ} :
    !₂[x, 0, 1] ∈ lowerLegs s (r + 2) k 1 ↔
      (!₂[x, 0, 1] ∈ lowerLegs s r k 1 ∨ ∃ j < k r, x = 2 * v - 3 / 2 + offset (k r) j) ∨
        (∃ j < k r, x = 2 * v - 1 / 2 + offset (k r) j) ∨
        (∃ j < k (r + 1), x = 2 * v + 1 / 2 + offset (k (r + 1)) j) ∨
          ∃ j < k (r + 1), x = 2 * v + 3 / 2 + offset (k (r + 1)) j := by
  have e (a b : ℝ) (h : a = b) (n : ℕ) :
      (∃ j < n, x = a + offset n j) ↔ ∃ j < n, x = b + offset n j := by rw [h]
  have key (a b c d e : Prop) : (a ∨ b ∨ c) ∨ d ∨ e ↔ (a ∨ b) ∨ c ∨ d ∨ e := by tauto
  rw [mem_lowerLegs_succ, mem_lowerLegs_succ, hv, key]
  refine or_congr (or_congr_right (e _ _ ?_ _)) (or_congr (e _ _ ?_ _)
    (or_congr (e _ _ ?_ _) (e _ _ ?_ _))) <;> push_cast <;> ring

variable {s t : ℕ}

/-- **The framed tangles before and after the slide.** -/
theorem exists_slidTangles (l : List ℕ) (m n : ℕ) (T : withStates KirbyHandles.legs
      (bundle (2 * s)) l ⊗ (bundle n ⊗ bundle m ⊗ bundle (n + m)) ⟶ bundle (2 * t))
    {v : ℕ} (hv : v = s + l.length + 1) {f : ℝ → ℝ} (hf : TangleB.IsIncrDiffeo f)
    (hfv : ∀ x ≤ 2 * (v : ℝ), f x = x)
    (hfn : ∀ j < n, f (2 * v + 1 / 2 + offset n j) = 2 * v + 1 / 2 + offset (n + m) j) :
    ∃ (a b a' b' : ℕ) (S : FramedTangleB a b) (S' : FramedTangleB a' b') (P : Set ℝ)
      (F : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))),
      Draws (joined l m n T).hom S ∧ Draws (crossed l m n T).hom S' ∧
      IsPlaced s t (l.length + 2) (joined l m n T).legNumber S ∧
      IsPlaced s t (l.length + 2) (crossed l m n T).legNumber S' ∧
      S'.height = S.height ∧ 7 ≤ S.height ∧
      (∀ᶠ r : ℝ in 𝓝 0, ∀ q ∈ F, 6 ≤ (q.1 + r • q.2).2.2) ∧
      (∀ x, x ∈ P ↔ x < 2 * v - 1 ∧
        !₂[x, 0, 1] ∈ lowerLegs s (l.length + 2) (joined l m n T).legNumber 1) ∧
      S.framing = F ∪ upright ((P ∪ rightPlaces v n m) ×ˢ Icc 0 6 ∪
        {u | ∃ j < n, ∃ t ∈ Icc (0 : ℝ) 1,
          u = TangleB.bendMap f (2 * v) (2 * v - 1 / 2 + offset n j, t)}) ∧
      S'.framing = F ∪ crossedFrames v n m P := by
  obtain ⟨k, hk⟩ : ∃ k, k = (joined l m n T).legNumber := ⟨_, rfl⟩
  obtain ⟨k', hk'⟩ : ∃ k', k' = (crossed l m n T).legNumber := ⟨_, rfl⟩
  rw [← hk, ← hk']
  have hlt {i : ℕ} (hi : i < l.length + 1) : k i = (n :: l).reverse.getD i 0 :=
    hk ▸ NormalForm.legNumber_of_lt _ _ _ hi
  have hlt' {i : ℕ} (hi : i < l.length + 1) : k' i = (n :: l).reverse.getD i 0 :=
    hk' ▸ NormalForm.legNumber_of_lt _ _ _ hi
  have hkn : k l.length = n := (hlt (Nat.lt_succ_self _)).trans (NormalForm.getD_reverse_cons l n)
  have hkn' : k' l.length = n :=
    (hlt' (Nat.lt_succ_self _)).trans (NormalForm.getD_reverse_cons l n)
  have hkN : k (l.length + 1) = n + m := hk ▸ NormalForm.legNumber_length _ _ _
  have hkN' : k' (l.length + 1) = m := hk' ▸ NormalForm.legNumber_length _ _ _
  have hs {n j : ℕ} (h : j < n) := abs_lt.1 (abs_offset_lt h)
  have hv0 : (2 : ℝ) * v = 2 * (s + l.length) + 2 := by
    rw [hv]
    push_cast
    ring
  have hv1 : (1 : ℝ) ≤ v := by
    rw [hv]
    exact_mod_cast Nat.le_add_left 1 _
  have ht0 : (0 : ℝ) ≤ t := t.cast_nonneg
  -- the places on the left
  obtain ⟨P₀, hP₀c, hP₀w, hP₀⟩ := exists_finset_lowerLegs s l.length k
  obtain ⟨U, hU⟩ : ∃ U : Finset ℝ, U = (Finset.range n).image fun j =>
    2 * (v : ℝ) - 3 / 2 + offset n j := ⟨_, rfl⟩
  have hUm : ∀ x, x ∈ U ↔ ∃ j < n, x = 2 * v - 3 / 2 + offset n j := fun x => by
    simp [hU, eq_comm]
  have hUw : ∀ x ∈ U, 2 * v - 2 < x ∧ x < 2 * v - 1 := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := (hUm x).1 hx
    constructor <;> linarith [hs hj]
  have hPm : ∀ x, x ∈ P₀ ∪ U ↔ !₂[x, 0, 1] ∈ lowerLegs s l.length k 1 ∨
      ∃ j < n, x = 2 * v - 3 / 2 + offset n j := fun x => by
    rw [Finset.mem_union, hP₀, hUm]
  have hPw : ∀ x ∈ P₀ ∪ U, 0 < x ∧ x < 2 * v - 1 := fun x hx => by
    obtain h | h := Finset.mem_union.1 hx
    · constructor <;> linarith [hP₀w x h]
    · constructor <;> linarith [hUw x h]
  have hPc : (P₀ ∪ U).card =
      (withStates KirbyHandles.legs (bundle (2 * s)) l ⊗ bundle n).rank := by
    rw [Finset.card_union_of_disjoint, hP₀c, hU, Finset.card_image_of_injective _ fun j j' h =>
      offset_injective (add_left_cancel h), Finset.card_range]
    · refine congrArg (· + n) (Eq.trans ?_ (NormalForm.rank_withStates_eq_sum l n).symm)
      exact congrArg (2 * (s + ·)) (Finset.sum_congr rfl fun (i : Fin l.length) _ =>
        hlt (Nat.lt_succ_of_lt i.2))
    · exact Finset.disjoint_left.2 fun x h h' => by linarith [hP₀w x h, hUw x h']
  -- the slabs
  obtain ⟨_, _, D, hD, ⟨hDw, hDh, hDv, hDb⟩, hDf, hD0, hD6⟩ := exists_joinedSlab hf hfv hfn hv1 hPw
    hPc (w := 2 * v + 2 + 2 * t) (by linarith)
  obtain ⟨_, _, D', hD', ⟨hDw', hDh', hDv', hDb'⟩, hDf', hD0', hD6'⟩ := exists_crossedSlab (n := n)
    (m := m) hv1 hPw hPc (w := 2 * v + 2 + 2 * t) (by linarith)
  -- the common upper part
  obtain ⟨R, hRc, hRw, hR⟩ := exists_finset_lowerLegs t 0 k
  obtain ⟨Z, hZc, hZ⟩ := exists_finset_rightPlaces v n m
  have hZm : ∀ x, x ∈ Z ↔ x ∈ rightPlaces v n m := Set.ext_iff.1 hZ
  obtain ⟨_, _, G, hG, hGw, hGh, hGv, hGb, hG0, hG1⟩ := exists_draws_places T
    (w := 2 * v + 2 + 2 * t) (P := P₀ ∪ U ∪ Z) (Q := R) (by linarith) one_pos (fun x hx => by
      obtain h | h := Finset.mem_union.1 hx
      · constructor <;> linarith [hPw x h]
      · constructor <;> linarith [lt_of_mem_rightPlaces ((hZm x).1 h)]) (fun x hx => by
        have := hRw x hx
        push_cast at this
        constructor <;> linarith) (by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun x h h' => by
        linarith [hPw x h, lt_of_mem_rightPlaces ((hZm x).1 h')]), hPc, hZc]
      exact Nat.add_assoc _ _ _) (hRc.trans (by simp))
  have hG0 : ∀ x, (x, 0, 0) ∈ G.carrier ↔ x ∈ P₀ ∪ U ∨ x ∈ rightPlaces v n m := fun x => by
    rw [hG0, Finset.mem_union, hZm]
  -- the tangles on the slabs
  obtain ⟨a, b, S, hS, hSh, hSv, hSb, hSf, hS0, hS7⟩ := exists_onSlab
    (draws_maxima (W := withStates KirbyHandles.legs (bundle (2 * s)) l) (A := bundle n)
      (A' := bundle n) (B := bundle n) (M := bundle m) (N := bundle (n + m)) hD) hDh hDv hDb hG
    (hGw.trans hDw.symm) hGh hGv hGb fun x => (hG0 x).trans (hD6 x).symm
  obtain ⟨a', b', S', hS', hSh', hSv', hSb', hSf', hS0', hS7'⟩ := exists_onSlab
    (draws_braiding (W := withStates KirbyHandles.legs (bundle (2 * s)) l) (A := bundle n)
      (A' := bundle n) (M := bundle m) (congrArg PROB.Presented.mk (Nat.add_comm m n)) hD') hDh'
    hDv' hDb' hG (hGw.trans hDw'.symm) hGh hGv hGb fun x => (hG0 x).trans (hD6' x).symm
  rw [Category.assoc] at hS hS'
  refine ⟨a, b, a', b', S, S', (P₀ ∪ U : Finset ℝ), _, hS, hS',
    ⟨hSv, hSb, fun x => ?_, fun x => ?_⟩, ⟨hSv', hSb', fun x => ?_, fun x => ?_⟩,
    hSh'.trans hSh.symm, hSh.ge, ?_, fun x => ?_, hSf.trans (congrArg _ hDf),
    hSf'.trans (congrArg _ hDf')⟩
  · rw [hS0, hD0, hPm, mem_lowerLegs_add_two hv, hkn, hkN]
  · rw [mem_upperLegs_iff_lowerLegs (k := k), ← hR, ← hG1, ← hS7, hSh]
  · rw [hS0', hD0', hPm, mem_lowerLegs_add_two hv, hkn', hkN',
      lowerLegs_congr fun i hi => (hlt (by omega)).trans (hlt' (by omega)).symm]
  · rw [mem_upperLegs_iff_lowerLegs (k := k), ← hR, ← hG1, ← hS7', hSh']
  · obtain ⟨ε, hε, he⟩ := exists_isThin hGb
    refine Metric.eventually_nhds_iff.2 ⟨ε, hε, fun r hr => ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have h4 := ((he ε hε le_rfl).mem_box !₂[(q.1 + r • q.2).1, (q.1 + r • q.2).2.1,
      (q.1 + r • q.2).2.2] ⟨q, hq, r, by simpa using hr.le, rfl⟩).2.2.2.1
    have e : (q.1 + (0, 0, 6) + r • q.2).2.2 = 6 + (q.1 + r • q.2).2.2 := by
      simp only [Prod.snd_add]
      ring
    rw [e]
    exact le_add_of_nonneg_right h4
  · rw [mem_lowerLegs_add_two hv, hkn, hkN, ← hPm]
    constructor
    · exact fun hx => ⟨(hPw x hx).2, Or.inl hx⟩
    · rintro ⟨hx, h | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩⟩
      · exact h
      all_goals linarith [hs hj]

end FurtherNotions.KirbySlideOff

end
