/-
The cable of the code with one curl is drawn by its word.
-/
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Khovanov.CableBound.CableReading
import Canon.Lemmas.Khovanov.CableBound.KinkedCircleWord

/-!
# The drawing of the cable of the kinked circle

The one crossing of the code `Diagram.Example.kinkCode true` is the grid of the word `circleWord n`:
the band at the top left returns to the bottom left round the loop of the curl, and the band at the
top right to the bottom right round the circle.

## Main results

* `KhovanovB.CableDrawing.circleSides`: the sides of the grid.
* `KhovanovB.CableDrawing.draws_circleWord`: the cube of the points is drawn by the word.
-/

namespace KhovanovB

namespace PlatWord

variable {β : Type*}

/-- The bands of the word of the kinked circle. -/
def circleLinks : List ((ℕ × ℕ) × (ℕ × ℕ)) := [((0, 0), (0, 1)), ((0, 2), (0, 3))]

/-- The new names of a reading of the word of the kinked circle, in order. -/
def circleNames (n : ℕ) (U V : ℕ → ℕ → ℕ → β) : List β :=
  band n (fun b => V 0 b 0) ++ kinkNames n (U 0) (V 0)

theorem glue_circleLinks_iff {n : ℕ} {U V : ℕ → ℕ → ℕ → β} :
    Glue (fun _ => true) circleLinks n U V ↔
      (∀ q < n, V 0 q n = U 0 (n - 1 - q) 0) ∧ ∀ q < n, U 0 q n = V 0 (n - 1 - q) 0 := by
  have hr : ∀ q < n, n - 1 - (n - 1 - q) = q := fun q hq => by omega
  simp only [Glue, circleLinks, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, bandAt, lab, if_true, Nat.sub_zero]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · have := h1 (n - 1 - q) (by omega)
    rw [hr q hq] at this
    exact this.symm
  · have := h2 (n - 1 - q) (by omega)
    rw [hr q hq] at this
    exact this
  · rw [h1 (n - 1 - q) (by omega), hr q hq]
  · rw [h2 (n - 1 - q) (by omega), hr q hq]

/-- **Every labelling that agrees along the bands is a reading.** -/
theorem reads_circleWord [Nonempty β] {n : ℕ} {U V : ℕ → ℕ → ℕ → β}
    (h : Glue (fun _ => true) circleLinks n U V) :
    Reads false (circleWord n) [] (circleNames n U V) (gridsCode (fun _ => true) 1 n U V) [] := by
  obtain ⟨h1, h2⟩ := glue_circleLinks_iff.1 h
  refine reads_append.2 ⟨circleNames n U V, gridsCode (fun _ => true) 1 n U V,
    band n (fun q => U 0 (n - 1 - q) n) ++ (band n (fun q => V 0 (n - 1 - q) 0) ++ []), [], 0,
    reads_append.2 ⟨_, _, _, _, _,
      (reads_peaks (p := 0) (A := []) rfl).2 ⟨fun b => V 0 b 0, rfl, rfl, rfl⟩,
      reads_kinkCable.2 ⟨U 0, V 0, fun b _ => rfl, h1, rfl, rfl, rfl⟩, rfl, ?_⟩,
    (reads_valleys (p := 0) (A := []) rfl).2 ⟨rfl, rfl, fun q hq => ?_, rfl⟩,
    (List.append_nil _).symm, (add_zero _).symm⟩
  · simp [gridsCode]
  · show V 0 (n - 1 - q) 0 = U 0 (n - 1 - (n - 1 - q)) n
    rw [show n - 1 - (n - 1 - q) = q by omega, h2 q hq]

/-- **Every reading is a labelling that agrees along the bands.** -/
theorem exists_glue_of_reads_circleWord [Nonempty β] {n : ℕ} {N : List β}
    {C : Multiset (Quad β)} (h : Reads false (circleWord n) [] N C []) :
    ∃ U V, Glue (fun _ => true) circleLinks n U V ∧ N = circleNames n U V := by
  obtain ⟨_, _, _, _, _, h12, h3, rfl, -⟩ := reads_append.1 h
  obtain ⟨_, _, _, _, _, h1, h2, rfl, -⟩ := reads_append.1 h12
  obtain ⟨X, rfl, -, rfl⟩ := (reads_peaks (p := 0) (A := []) rfl).1 h1
  obtain ⟨U, V, hV, hl, rfl, -, rfl⟩ := reads_kinkCable.1 h2
  obtain ⟨rfl, -, hY, -⟩ := (reads_valleys (p := 0) (A := []) rfl).1 h3
  refine ⟨fun _ => U, fun _ => V, glue_circleLinks_iff.2 ⟨hl, fun q hq => ?_⟩, ?_⟩
  · have := hY q hq
    rw [show n - 1 - (n - 1 - q) = q by omega] at this
    rw [← this, hV _ (by omega)]
  · rw [circleNames, band_congr (fun b hb => hV b hb)]
    simp

theorem map_circleNames {γ : Type*} (f : β → γ) (n : ℕ) (U V : ℕ → ℕ → ℕ → β) :
    (circleNames n U V).map f =
      circleNames n (fun k a b => f (U k a b)) fun k b a => f (V k b a) := by
  simp [circleNames, kinkNames, map_band, map_gridNames]

theorem circleNames_congr {n : ℕ} {U U' V V' : ℕ → ℕ → ℕ → β}
    (hU : ∀ k < 1, ∀ a < n, ∀ b ≤ n, U k a b = U' k a b)
    (hV : ∀ k < 1, ∀ b < n, ∀ a ≤ n, V k b a = V' k b a) :
    circleNames n U V = circleNames n U' V' := by
  rw [circleNames, circleNames, kinkNames, kinkNames,
    band_congr fun b hb => hV 0 one_pos b hb 0 n.zero_le,
    band_congr fun a ha => hU 0 one_pos a ha 0 n.zero_le,
    gridNames_congr (hU 0 one_pos) (hV 0 one_pos)]

/-- Every name is among the new names. -/
theorem lab_mem_circleNames {n : ℕ} {U V : ℕ → ℕ → ℕ → β} {j r s : ℕ} (hj : j < 4) (hr : r < n)
    (hs : s < n) : lab n U V (0, j) r s ∈ circleNames n U V := by
  have hU : ∀ a < n, ∀ b ≤ n, U 0 a b ∈ circleNames n U V := fun a ha b hb => by
    rcases b with _ | b
    · exact List.mem_append_right _ (List.mem_append_left _
        (mem_band (x := fun a => U 0 a 0) ha))
    · exact List.mem_append_right _ (List.mem_append_right _ (mem_gridNames_left ha hb))
  have hV : ∀ b < n, ∀ a ≤ n, V 0 b a ∈ circleNames n U V := fun b hb a ha => by
    rcases a with _ | a
    · exact List.mem_append_left _ (mem_band (x := fun b => V 0 b 0) hb)
    · exact List.mem_append_right _ (List.mem_append_right _ (mem_gridNames_right ha hb))
  interval_cases j
  exacts [hU _ (by omega) _ hs.le, hV _ hr _ (by omega), hU _ hr _ (by omega),
    hV _ (by omega) _ hs.le]

end PlatWord

namespace CableDrawing

open Diagram PlatWord

/-- The sides of the grid of the code with one curl. -/
def circleSides : Sides (Example.kinkCode true) where
  odd _ := true
  topLeft _ := 0
  links := circleLinks
  pos := by decide
  loops_eq := rfl
  isOver_topLeft := by decide
  odd_edge := by decide
  side_edge := by decide
  links_edge := by decide

/-- **The cube of the points is drawn by the word.** -/
theorem draws_circleWord {n : ℕ} (hn : 0 < n) :
    (PermCube.ofPoints (circleSides.points n)).Draws (circleWord n) :=
  circleSides.draws hn (fun U V => circleNames n U V) (fun h => reads_circleWord h)
    (fun h => exists_glue_of_reads_circleWord h) (fun f U V => map_circleNames f n U V)
    (fun hU hV => circleNames_congr hU hV) fun _ k _ _ _ hk hj hr hs => by
      obtain rfl : k = 0 := Nat.lt_one_iff.1 hk
      exact lab_mem_circleNames hj hr hs

end CableDrawing

end KhovanovB
