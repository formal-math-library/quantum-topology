import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.WordMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.BlockElimination
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LevelComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.SymmetricClasses

/-!
# The open cells for the levels of the letters of a coloured diagram

Let all strands of the web of a coloured diagram have the colour one. For given levels of the
letters there is an open substack where the minors for the first columns of the square blocks are
invertible. The elimination of the other entries of these columns gives a map to the web for these
levels.

## Main definitions

* `WebsterWilliamson.Web.levelColumns κ I`: the first columns of square blocks.
* `WebsterWilliamson.levelCut I`: the first columns of the square blocks are cut off.
* `WebsterWilliamson.levelMap I k`: the map from the open substack to the web for given levels.

## Main results

* `WebsterWilliamson.wordWeb_vertex_eq_iff`: the strands of the web for given levels.
-/

noncomputable section

namespace WebsterWilliamson

open QuotientStack Soergel Braid.BraidGroup

namespace Web

variable {N : ℕ} {W : Web N} {ι : Type} {m : ι → ℕ}

/-- The first columns of square blocks, as indices of the vertices. -/
def levelColumns (κ : ∀ t, W.Corner (m t)) (I : ι → ℕ) (a : W.Vertex) : Set (Fin N) :=
  {q | ∃ t, (κ t).vertex = a ∧ ∃ j : Fin (m t), (j : ℕ) < I t ∧ (κ t).col j = q}

instance [Fintype W.Vertex] : Fintype W.flags.Vertex := inferInstanceAs (Fintype W.Vertex)

/-- If all strands have the colour one, then they can be divided into any two sets. -/
theorem isCut_flags (D : W.Vertex → Set (Fin N)) : W.flags.IsCut D where
  left {a _ _} h := iff_of_eq (congrArg (· ∈ D a) h)
  right {a _ _} h := iff_of_eq (congrArg (· ∈ D a) h)

end Web

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The vertices in the middle of different letters are different. -/
theorem injective_letterMiddle : Function.Injective (letterMiddle w) := fun s t h ↦
  Fin.ext (by simpa [letterMiddle] using congrArg Fin.val h)

/-- The first columns of the square block of a letter. -/
theorem mem_levelColumns_letterMiddle {I : Fin w.length → ℕ} (hI : ∀ t, I t ≤ maxLevel μ w t)
    (t : Fin w.length) (q : Fin (∑ r, μ r)) :
    q ∈ Web.levelColumns (letterCorner μ w) I (letterMiddle w t) ↔
      ∑ r ∈ Finset.Iio (lo n w[t].1), Singular.endColours (w.take t) μ r ≤ q ∧
        (q : ℕ) < ∑ r ∈ Finset.Iio (lo n w[t].1), Singular.endColours (w.take t) μ r + I t := by
  let ν := Singular.endColours (w.take t) μ
  let l := w[t].1
  have hs : ∑ r ∈ Finset.Iio (lo n l), (ν ∘ adjSwap n l) r = ∑ r ∈ Finset.Iio (lo n l), ν r :=
    sum_Iio_lo l fun _ hr hr' ↦ congrArg ν (Singular.adjSwap_apply_of_ne l hr hr')
  have hm : I t ≤ ν (hi n l) := (hI t).trans (min_le_right _ _)
  have hc (j : Fin (ν (hi n l))) : ((letterCorner μ w t).col j : ℕ) =
      ∑ r ∈ Finset.Iio (lo n l), ν r + j := congrArg (· + (j : ℕ)) hs
  constructor
  · rintro ⟨s, hs, j, hj, rfl⟩
    obtain rfl := injective_letterMiddle hs
    rw [hc]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩
  · rintro ⟨h₁, h₂⟩
    have h₃ : (q : ℕ) - ∑ r ∈ Finset.Iio (lo n l), ν r < I t := by lia
    exact ⟨t, rfl, ⟨_, h₃.trans_le hm⟩, h₃, Fin.ext ((hc _).trans (Nat.add_sub_cancel' h₁))⟩

/-- In the web for given levels, the first columns of the square blocks are split off. -/
theorem wordWeb_vertex_eq_iff {I : Fin w.length → ℕ} (hI : ∀ t, I t ≤ maxLevel μ w t)
    {a : Fin (2 * w.length + 1)} {i j : Fin (∑ r, μ r)} :
    (wordWeb μ w I).vertex a i = (wordWeb μ w I).vertex a j ↔
      (colouredWeb μ w).vertex a i = (colouredWeb μ w).vertex a j ∧
        (i ∈ Web.levelColumns (letterCorner μ w) I a ↔
          j ∈ Web.levelColumns (letterCorner μ w) I a) := by
  change intervals (colourStarts (wordColours μ w I a)) i =
    intervals (colourStarts (wordColours μ w I a)) j ↔
      intervals (colourStarts (wordColours μ w 0 a)) i =
        intervals (colourStarts (wordColours μ w 0 a)) j ∧ _
  by_cases ha : ∃ t, letterMiddle w t = a
  · obtain ⟨t, rfl⟩ := ha
    let ν := Singular.endColours (w.take t) μ
    let l := w[t].1
    let s := ∑ r ∈ Finset.Iio (lo n l), ν r
    have hs : s ∈ otherStarts ν l := ⟨lo n l, (lo_lt_hi l).ne, rfl⟩
    have key {c : ℕ} (hc : c ≤ ν (lo n l) + ν (hi n l)) :
        intervals (colourStarts (levelColours ν l c)) i =
          intervals (colourStarts (levelColours ν l c)) j ↔
          (s + c ≤ i ↔ s + c ≤ j) ∧ ∀ d ∈ otherStarts ν l, d ≤ (i : ℕ) ↔ d ≤ (j : ℕ) := by
      rw [colourStarts_levelColours hc, intervals_eq_iff, Set.forall_mem_insert]
    have h₀ : ((0 : Fin w.length → ℕ) t) = 0 := rfl
    rw [mem_levelColumns_letterMiddle hI, mem_levelColumns_letterMiddle hI,
      wordColours_letterMiddle, wordColours_letterMiddle, h₀, key (Nat.zero_le _),
      key ((hI t).trans ((min_le_left _ _).trans (Nat.le_add_right _ _)))]
    have := fun h : ∀ d ∈ otherStarts ν l, d ≤ (i : ℕ) ↔ d ≤ (j : ℕ) ↦ h s hs
    grind
  · have h (q : Fin (∑ r, μ r)) : q ∉ Web.levelColumns (letterCorner μ w) I a :=
      fun ⟨t, ht, _⟩ ↦ ha ⟨t, ht⟩
    have h' : wordColours μ w I a = wordColours μ w 0 a := by
      have h₁ : ¬ (a : ℕ) % 2 = 1 := fun h ↦ ha ⟨⟨a / 2, by lia⟩, Fin.ext (by
        simp only [letterMiddle]
        lia)⟩
      rw [wordColours, wordColours, dif_neg h₁, dif_neg h₁]
    rw [h']
    exact (and_iff_left (iff_of_false (h i) (h j))).symm

variable (I : Levels μ w)

/-- All strands have the colour one, and the first columns of the letters are cut off. -/
theorem levelCut : (colouredWeb μ w).flags.IsCut
    (Web.levelColumns (W := colouredWeb μ w) (letterCorner μ w) fun t ↦ (I t : ℕ)) :=
  Web.isCut_flags _

/-- The strands for given levels merge. -/
def toLevelWeb : (levelCut I).web.Hom (LevelWebs.closed.web I) where
  vertex := id
  edge := id
  left_vertex _ := rfl
  right_vertex _ := rfl
  vertex_eq _ _ _ h := (wordWeb_vertex_eq_iff fun t ↦ Nat.lt_succ_iff.1 (I t).2).2
    ((refinedBlocks_eq_iff _ _).1 h)
  edge_eq x _ _ := congrArg ((LevelWebs.closed.web I).edge x)

variable (k : Type) [CommRing k]

theorem isSmooth_toLevelWeb : ((toLevelWeb I).map k).IsSmooth :=
  (toLevelWeb I).isSmooth_map k Function.injective_id fun _ _ _ h ↦
    (refinedBlocks_eq_iff _ _).2 ((wordWeb_vertex_eq_iff fun t ↦ Nat.lt_succ_iff.1 (I t).2).1 h)

/-- The map from the open substack where the minors for given levels are invertible. -/
def levelMap : Map ((levelCut I).cell k) ((LevelWebs.closed.web I).stack k) :=
  ((toLevelWeb I).map k).comp ((levelCut I).elimination k)

theorem isSmooth_levelMap : (levelMap I k).IsSmooth :=
  (isSmooth_toLevelWeb I k).comp (levelCut I).isAffineBundle_elimination.isSmooth

/-- The map to the web in which the first columns are split off the strands on the right. -/
def toKernelWeb : (colouredWeb μ w).flags.Hom
    (Web.kernelWeb (letterCorner μ w) fun t ↦ (I t : ℕ)) :=
  (colouredWeb μ w).fromFlags.toRefined fun _ _ _ h ↦ iff_of_eq (congrArg (· ∈ _) h)

end WebsterWilliamson
