import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.LowerPieces
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.LevelSteps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.RaiseFlags

/-!
# The maps of the letters with supports between the pieces of the weight filtration

For given levels of the letters of a coloured diagram, the maps from the regular sheaf to the
constant sheaf on the closed substack where the first columns of the square blocks vanish are the
classes of the web for the levels. Let one level fall by one. If the product of the inverse image of
a class with the Thom class of the last column is a combination of powers of the Chern class of this
column, with classes for the new levels as coefficients, then the map between the cohomology of the
webs takes it to the last coefficient, up to a sign.

## Main results

* `WebsterWilliamson.LevelWebs.mem_rows_iff`: the rows of the column that is moved.
* `FurtherNotions.WebsterWilliamson.raise_levelEquiv`: the map for a level that falls.
-/

open CategoryTheory WebsterWilliamson QuotientStack _root_.StatementNotions.WebsterWilliamson
open Web Soergel Braid.BraidGroup
open scoped DirectSum

universe w

noncomputable section

namespace WebsterWilliamson.LevelWebs

open Singular

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)} {I J : Levels μ w}
  {t : Fin w.length} (h : I.IsNext t J)

/-- The edge on the left of the index that is moved, in the closed web and in the open one. -/
theorem edge_closed_leftEdge : (closed.web I).edge (closed.move h).leftEdge =
    (opened.web I).edge (opened.move h).leftEdge :=
  closedWeb_edge_eq (a := letterMiddle w t) _ fun h ↦ by
    simpa [letterMiddle] using congrArg Fin.val h

/-- The edge on the right of the index that is moved, in the closed web and in the open one. -/
theorem edge_closed_rightEdge : (closed.web I).edge (closed.move h).rightEdge =
    (opened.web I).edge (opened.move h).rightEdge := by
  have h₁ : (closed.move h).rightEdge = letterStart w t.succ := letterMiddle_add_one t
  rw [h₁]
  exact closedWeb_edge_eq (a := letterStart w t.succ) _ fun h ↦ by
    simpa [letterStart] using congrArg Fin.val h

/-- The size of the strand on the right of the index that is moved. -/
theorem strandSize_closed_right : (closed.move h).leftWeb.strandSize (closed.move h).rightEdge
    (closed.move h).index = endColours (w.take t) μ (hi n w[t].1) - I t := by
  rw [(closed.move h).strandSize_rightEdge, ← strandSize_right h,
    (opened.move h).strandSize_rightEdge]
  exact congrArg Finset.card (Finset.filter_congr fun x _ ↦ iff_of_eq
    (congrArg (fun f : Fin (∑ r, μ r) → Fin (∑ r, μ r) ↦ f x = f (opened.move h).index)
      (edge_closed_rightEdge h)))

/-- The strand on the left of the index that is moved. -/
theorem edge_leftEdge_eq_iff (x : Fin (∑ r, μ r)) : (closed.web I).edge (closed.move h).leftEdge x =
    (closed.web I).edge (closed.move h).leftEdge (closed.move h).index ↔
      ∑ r ∈ Finset.Iio (lo n w[t].1), endColours (w.take t) μ r + I t ≤ x ∧
        (x : ℕ) < ∑ r ∈ Finset.Iio (lo n w[t].1), endColours (w.take t) μ r +
          endColours (w.take t) μ (lo n w[t].1) := by
  rw [edge_closed_leftEdge]
  refine (levelWeb.left_middle_eq_iff rfl I t).trans ?_
  have := (I t).2
  simp only [maxLevel] at this
  have h₁ : (closed.move h).index = (opened.move h).index := rfl
  rw [h₁, cableBlock_index h, cableBlock_level_index h, cableBlock_eq_iff, cableBlock_eq_iff,
    sum_Iio_hi, levelColours_lo, levelColours_hi,
    sum_Iio_lo w[t].1 fun r ↦ levelColours_of_ne _ w[t].1 (I t)]
  omega

/-- The rows of the square block of a letter. -/
theorem mem_range_row_iff (x : Fin (∑ r, μ r)) : x ∈ Set.range (letterCorner μ w t).row ↔
    ∑ r ∈ Finset.Iio (lo n w[t].1), endColours (w.take t) μ r +
        endColours (w.take t) μ (lo n w[t].1) ≤ x ∧
      (x : ℕ) < ∑ r ∈ Finset.Iio (lo n w[t].1), endColours (w.take t) μ r +
          endColours (w.take t) μ (lo n w[t].1) + endColours (w.take t) μ (hi n w[t].1) := by
  have h₁ (i) : ((letterCorner μ w t).row i : ℕ) =
      ∑ r ∈ Finset.Iio (hi n w[t].1), endColours (w.take t) μ r + i := rfl
  have h₂ : letterSize μ w t = endColours (w.take t) μ (hi n w[t].1) := rfl
  rw [← sum_Iio_hi, ← h₂]
  constructor
  · rintro ⟨i, rfl⟩
    rw [h₁]
    omega
  · exact fun hx ↦ ⟨⟨x - ∑ r ∈ Finset.Iio (hi n w[t].1), endColours (w.take t) μ r, by omega⟩,
      Fin.ext ((h₁ _).trans (Nat.add_sub_cancel' hx.1))⟩

/-- The rows of the column that is moved are the rows of the square block and the other indices in
the strand on the left. -/
theorem mem_rows_iff (x : Fin (∑ r, μ r)) : x ∈ (closed.move h).flagPivot.rows ↔
    x ∈ Set.range (letterCorner μ w t).row ∨ x ≠ (closed.move h).index ∧
      (closed.web I).edge (closed.move h).leftEdge x =
        (closed.web I).edge (closed.move h).leftEdge (closed.move h).index := by
  have h₁ : ((closed.move h).index : ℕ) =
    ∑ r ∈ Finset.Iio (lo n w[t].1), endColours (w.take t) μ r + I t := rfl
  have h₂ : x ∈ (closed.move h).flagPivot.rows ↔ x ≠ (closed.move h).index ∧ _ :=
    (Finset.mem_filter_univ _).trans (and_congr_right' (vertex_eq_index_iff h x))
  have h₃ := lt_maxLevel h
  rw [h₂, edge_leftEdge_eq_iff, mem_range_row_iff, indexRange, Finset.mem_filter_univ, Ne,
    Fin.ext_iff, h₁]
  simp only [maxLevel] at h₃
  omega

/-- The number of the other indices in the strand on the left. -/
theorem card_leftEdge {S : Finset (Fin (∑ r, μ r))} (hS : ∀ i, i ∈ S ↔ i ≠ (closed.move h).index ∧
    (closed.web I).edge (closed.move h).leftEdge i =
      (closed.web I).edge (closed.move h).leftEdge (closed.move h).index) :
    S.card = endColours (w.take t) μ (lo n w[t].1) - J t := by
  have e : S = (Finset.univ.filter fun i ↦ (opened.web I).edge (opened.move h).leftEdge i =
      (opened.web I).edge (opened.move h).leftEdge (opened.move h).index).erase
        (closed.move h).index := Finset.ext fun i ↦ by
    rw [hS, Finset.mem_erase, Finset.mem_filter_univ, edge_closed_leftEdge]
    rfl
  rw [h.1, ← Nat.sub_sub, ← strandSize_left h]
  exact (congrArg Finset.card e).trans (Finset.card_erase_of_mem ((Finset.mem_filter_univ _).2 rfl))

end WebsterWilliamson.LevelWebs

namespace FurtherNotions.WebsterWilliamson

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)}
  {I J : Levels μ w} {t : Fin w.length} (h : I.IsNext t J)
  {hI : ((flagsToKernel (letterCorner μ w) fun t ↦ (I t : ℕ)).map k).IsSmooth}
  {hJ : ((flagsToKernel (letterCorner μ w) fun t ↦ (J t : ℕ)).map k).IsSmooth}
  {hU : ((flagsToKernel (letterCorner μ w) fun t ↦ (I t : ℕ)).map k).RespectsClosed
    (entryOpen (W := colouredWeb μ w) (kernelEntries (letterCorner μ w) fun t ↦ I t) k)
      (levelOpen k (injective_letterCorner μ w) 1 (fun t ↦ I t) 1)}
  {hU' : ((flagsToKernel (letterCorner μ w) fun t ↦ (J t : ℕ)).map k).RespectsClosed
    (entryOpen (W := colouredWeb μ w) (kernelEntries (letterCorner μ w) fun t ↦ J t) k)
      (levelOpen k (injective_letterCorner μ w) 1 (fun t ↦ J t) 1)}
  {s a b b' : ℤ} {ε : ℕ} (hs : s + ε = 2 * a) (hε : ε ≤ 1)

/-- The classes of the web for given levels on the closed part of the cell. -/
theorem pullClosed_inclusion_levelEquiv
    {hι : ((levelCut I).entry k).openPart.inclusion.RespectsClosed
      ((levelCut I).equations (isBlockUnion_flags (W := colouredWeb μ w)
        (kernelEntries (letterCorner μ w) fun t ↦ I t)) k).openPart
      (entryOpen (W := colouredWeb μ w) (kernelEntries (letterCorner μ w) fun t ↦ I t) k)}
    (z : regularShift F ℓ ((kernelWeb (letterCorner μ w) fun t ↦ (I t : ℕ)).stack k) s ⟶
      (closedPart F ℤ_[ℓ] (levelOpen k (injective_letterCorner μ w) 1 (fun t ↦ I t) 1) false).obj
        (constantTwist F ℓ ((kernelWeb (letterCorner μ w) fun t ↦ (I t : ℕ)).stack k) b)) :
    pullClosed (X := (levelCut I).cell k) F ℓ s b
        ((levelCut I).entry k).openPart.isSmooth_inclusion hι (pullClosed F ℓ s b @hI hU z) =
      classPull (isSmooth_levelMap I k) (twistIso (constantIso F (isSmooth_levelMap I k) ℓ) b).hom
          (levelEquiv c I s b z) ≫ (toClosed F ℤ_[ℓ] ((levelCut I).equations (isBlockUnion_flags
            (W := colouredWeb μ w) (kernelEntries (letterCorner μ w) fun t ↦ I t)) k).openPart).app
              (constantTwist F ℓ ((levelCut I).cell k) b) := by
  have hι' : Map.IsSmooth (S := (levelCut I).cell k) ((levelCut I).entry k).openPart.inclusion :=
    ((levelCut I).entry k).openPart.isSmooth_inclusion
  have hV : (levelToKernel I k).RespectsClosed ((levelCut I).equations (isBlockUnion_flags
      (W := colouredWeb μ w) (kernelEntries (letterCorner μ w) fun t ↦ I t)) k).openPart
        (levelOpen k (injective_letterCorner μ w) 1 (fun t ↦ I t) 1) :=
    fun A _ _ x hx ↦ hι A x (hU A _ hx)
  refine (pullClosed_pullClosed @hI hU hι' (isSmooth_levelToKernel I k) rfl hι hV z).trans ?_
  have e : (levelToKernel I k).comp (.id ((levelCut I).cell k)) = levelToKernel I k := rfl
  refine (pullClosed_eq_of_comp (θ := .id ((levelCut I).cell k)) Map.isSmooth_id
    (isSmooth_levelToKernel I k) (isSmooth_levelMap I k) e rfl (respectsClosed_of_comp e hV) hV
      ((levelEquiv_eq_iff c).1 (Eq.refl (levelEquiv c I s b z)))).trans ?_
  exact (classPull_comp (isSmooth_levelMap I k) _ _).symm

include hs hε in
/-- The classes of the web for the next levels on the closed part of the overlap. -/
theorem pullClosed_ofOverlap_levelEquiv
    {U : OpenPart (Weil.openSubstack ((LevelWebs.closed.move h).overlap (toLevelWeb I) k))}
    {hθ : ((LevelWebs.closed.move h).ofOverlap (toLevelWeb I) k).IsSmooth}
    {hθ' : ((LevelWebs.closed.move h).ofOverlap (toLevelWeb I) k).RespectsClosed U
      (entryOpen (W := colouredWeb μ w) (kernelEntries (letterCorner μ w) fun t ↦ J t) k)}
    (z : regularShift F ℓ ((kernelWeb (letterCorner μ w) fun t ↦ (J t : ℕ)).stack k) s ⟶
      (closedPart F ℤ_[ℓ] (levelOpen k (injective_letterCorner μ w) 1 (fun t ↦ J t) 1) false).obj
        (constantTwist F ℓ ((kernelWeb (letterCorner μ w) fun t ↦ (J t : ℕ)).stack k) b)) :
    pullClosed F ℓ s b @hθ hθ' (pullClosed F ℓ s b @hJ hU' z) =
      classPull ((LevelWebs.closed.move h).isSmooth_toTarget_comp_fromOverlap (isFlag_toLevelWeb I))
        (twistIso (constantIso F ((LevelWebs.closed.move h).isSmooth_toTarget_comp_fromOverlap
          (isFlag_toLevelWeb I)) ℓ) b).hom (levelEquiv c J s b z) ≫ (toClosed F ℤ_[ℓ] U).app
            (constantTwist F ℓ
              (Weil.openSubstack ((LevelWebs.closed.move h).overlap (toLevelWeb I) k)) b) := by
  let θ := (LevelWebs.closed.move h).ofOverlap (toLevelWeb I) k
  have hν : (toNextLevelCell h k).IsSmooth := isSmooth_toNextLevelCell h k
  have hρ : ((levelMap J k).comp (toNextLevelCell h k)).IsSmooth :=
    Map.IsSmooth.comp (isSmooth_levelMap J k) @hν
  have hπ : (((flagsToKernel (letterCorner μ w) fun t ↦ (J t : ℕ)).map k).comp θ).IsSmooth :=
    Map.IsSmooth.comp @hJ @hθ
  have e : (levelToKernel J k).comp (toNextLevelCell h k) =
      ((flagsToKernel (letterCorner μ w) fun t ↦ (J t : ℕ)).map k).comp θ :=
    comp_toNextCell (LevelWebs.closed.move h) (toLevelWeb I) ((toKernelWeb J).map k)
      (index_notMem_levelColumns h) (mem_levelColumns_iff h)
  have hV := hU'.comp hθ' rfl
  refine (pullClosed_pullClosed @hJ hU' @hθ @hπ rfl hθ' hV z).trans ?_
  refine (pullClosed_eq_of_comp @hν @hπ @hρ e rfl (respectsClosed_of_comp e hV) hV
    ((levelEquiv_eq_iff c).1 (Eq.refl (levelEquiv c J s b z)))).trans ?_
  refine (classPull_comp @hρ _ _).symm.trans (congrArg (· ≫ _) (injective_sumClass hs hε ?_))
  have hv (a : Fin (2 * w.length + 1)) : (LevelWebs.closed.move h).vertex a = a := rfl
  have he (x : Fin (2 * w.length + 1)) : (LevelWebs.closed.move h).edge x = x := rfl
  refine (pullSum_sumClass hs @hρ _).symm.trans (Eq.trans ?_ (pullSum_sumClass hs _ _))
  exact LinearMap.congr_fun ((LevelWebs.closed.move h).pullSum_toNextCell_eq (F := F) (ℓ := ℓ)
    (toLevelWeb J) (index_notMem_levelColumns h) (mem_levelColumns_iff h) (isFlag_toLevelWeb I) hv
      he @hρ a ε) _

section Raise

variable {q d : ℕ} {hb : b + q = b'} {τ : Fin (d + 1) → ℤ} {hτ : ∀ i, τ i + (i : ℕ) = b'}
  {z : regularShift F ℓ ((kernelWeb (letterCorner μ w) fun t ↦ (J t : ℕ)).stack k) s ⟶
    (closedPart F ℤ_[ℓ] (levelOpen k (injective_letterCorner μ w) 1 (fun t ↦ J t) 1) false).obj
      (constantTwist F ℓ ((kernelWeb (letterCorner μ w) fun t ↦ (J t : ℕ)).stack k) b)}
  {z' : ∀ i, regularShift F ℓ ((kernelWeb (letterCorner μ w) fun t ↦ (I t : ℕ)).stack k) s ⟶
    (closedPart F ℤ_[ℓ] (levelOpen k (injective_letterCorner μ w) 1 (fun t ↦ I t) 1) false).obj
      (constantTwist F ℓ ((kernelWeb (letterCorner μ w) fun t ↦ (I t : ℕ)).stack k) (τ i))}

/-- The map for a level that falls, from an enumeration of the entries of the last column. -/
theorem raise_levelEquiv_of_entries (hd : d + 1 + I t = letterSize μ w t)
    {e : Fin q → (colouredWeb μ w).flags.Vertex × Fin (∑ r, μ r) × Fin (∑ r, μ r)}
    (he : IsEntryFamily (V := (colouredWeb μ w).flags) e) {ρ : Fin q → Fin (∑ r, μ r)}
    (hρ : e = fun j ↦ (((LevelWebs.closed.move h).cutPivot (toLevelWeb I)).vertex, ρ j,
      (LevelWebs.closed.move h).index))
    (hρ' : Set.range ρ = Set.range (letterCorner μ w t).row)
    {U V : OpenPart ((colouredWeb μ w).flags.stack k)}
    {hU₀ : ∀ (L : Type) [Field L] [Algebra k L] (x : ((colouredWeb μ w).flags.stack k).Points L),
      (∀ t, ((colouredWeb μ w).flags.points L x (e t).1).1.1 (e t).2.1 (e t).2.2 = 0) → x ∈ U.1 L}
    (hV : (he.coordinates k hU₀).IsOff V) (hu : IsUnion
      (entryOpen (W := colouredWeb μ w) (kernelEntries (letterCorner μ w) fun t ↦ J t) k)
      (entryOpen (W := colouredWeb μ w) (kernelEntries (letterCorner μ w) fun t ↦ I t) k) V)
    (H : pullClosed F ℓ s b @hJ hU' z ≫ hu.closedPair F ℤ_[ℓ]
          (constantTwist F ℓ ((colouredWeb μ w).flags.stack k) b) ≫
        (closedPart F ℤ_[ℓ] (entryOpen (W := colouredWeb μ w)
          (kernelEntries (letterCorner μ w) fun t ↦ I t) k) false).map
            (thomMap c (he.coordinates k hU₀) hV.mem_iff hb) =
      ∑ i, pullClosed F ℓ s (τ i) @hI hU (z' i) ≫ (closedPart F ℤ_[ℓ] (entryOpen
        (W := colouredWeb μ w) (kernelEntries (letterCorner μ w) fun t ↦ I t) k) false).map
          (chernPow c ((colouredWeb μ w).flags.strandCharacter k ((colouredWeb μ w).right
            ((LevelWebs.closed.move h).cutPivot (toLevelWeb I)).vertex)
              (LevelWebs.closed.move h).index fun _ ↦ id) i (hτ i))) :
    (LevelWebs.closed.move h).raise (c.coordinateImage a hε).pivotImage
        (sumClass hs b (levelEquiv c J s b z)) =
      (-1 : ℤ_[ℓ]) ^ (Singular.endColours (w.take t) μ (lo n w[t].1) - J t) •
        sumClass hs (τ (Fin.last d)) (levelEquiv c I s (τ (Fin.last d)) (z' (Fin.last d))) := by
  subst hρ
  have : Finite (LevelWebs.closed.web I).Vertex := inferInstanceAs (Finite (Fin _))
  have : Finite (LevelWebs.closed.web I).Edge := inferInstanceAs (Finite (Fin _))
  let S : Finset (Fin (∑ r, μ r)) := Finset.univ.filter fun i ↦
    i ≠ (LevelWebs.closed.move h).index ∧
      (LevelWebs.closed.web I).edge (LevelWebs.closed.move h).leftEdge i =
        (LevelWebs.closed.web I).edge (LevelWebs.closed.move h).leftEdge
          (LevelWebs.closed.move h).index
  have hS : ∀ i, i ∈ S ↔ _ := fun i ↦ Finset.mem_filter_univ i
  have hn : (LevelWebs.closed.move h).leftWeb.strandSize (LevelWebs.closed.move h).rightEdge
      (LevelWebs.closed.move h).index = d + 1 :=
    (LevelWebs.strandSize_closed_right h).trans (Nat.sub_eq_of_eq_add hd.symm)
  rw [← LevelWebs.card_leftEdge h hS]
  have hθ : ((LevelWebs.closed.move h).ofOverlap (toLevelWeb I) k).IsSmooth :=
    Map.IsSmooth.comp (OpenPart.isSmooth_inclusion _) (OpenPart.isSmooth_inclusion _)
  refine (LevelWebs.closed.move h).raise_sumClass_eq_of_flags (V := colouredWeb μ w)
    (h := levelCut I) (g := toLevelWeb I) (k := k) (F := F) (ℓ := ℓ)
    (isBlockUnion_flags (W := colouredWeb μ w) (kernelEntries (letterCorner μ w) fun t ↦ I t))
    (disjoint_levelColumns injective_letterMiddle (col_notMem_range_row I))
    (fun _ _ _ ↦ mem_kernelEntries_iff injective_letterMiddle) (isFlag_toLevelWeb I) c hε hs hS he
    (fun i ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_) (index_notMem_levelColumns h) hU₀ hV hu
    (isSmooth_levelMap I k) hb hn hτ (x := pullClosed F ℓ s b @hJ hU' z)
    (x' := fun i ↦ pullClosed F ℓ s (τ i) @hI hU (z' i)) (y := levelEquiv c J s b z)
    (z := fun i ↦ levelEquiv c I s (τ i) (z' i)) (hθ := hθ) (hθ' := fun _ _ _ _ hx ↦ hx)
    (hι := fun _ _ _ _ hx ↦ hx) (pullClosed_ofOverlap_levelEquiv c h hs hε z)
    (fun i ↦ pullClosed_inclusion_levelEquiv c (z' i)) H
  · rw [hS]
    exact (LevelWebs.mem_rows_iff h i).trans (or_congr_left (iff_of_eq (congrArg (i ∈ ·) hρ'.symm)))
  · have h₁ := (LevelWebs.mem_range_row_iff _).1 (hρ'.le (Set.mem_range_self j))
    rw [hS, LevelWebs.edge_leftEdge_eq_iff]
    exact fun h ↦ h.2.2.not_ge h₁.1
  · exact ⟨t, rfl, hρ'.le (Set.mem_range_self j)⟩

/-- **The map for a level that falls.** Let the product of the inverse image of a class and the Thom
class of the last column be a combination of powers of the Chern class of this column. Then the map
between the classes of the webs takes it to the last coefficient, up to a sign. -/
theorem raise_levelEquiv {m : Fin (letterSize μ w t)} (hm : (m : ℕ) = I t)
    (hd : d + 1 + I t = letterSize μ w t) {hu : IsUnion
      (entryOpen (W := colouredWeb μ w) (kernelEntries (letterCorner μ w) fun t ↦ J t) k)
      (entryOpen (W := colouredWeb μ w) (kernelEntries (letterCorner μ w) fun t ↦ I t) k)
      (entryOpen (columnEntries (letterCorner μ w) m) k)}
    {hq : Nat.card (EntriesIn (columnEntries (letterCorner μ w) m)) = q}
    (H : pullClosed F ℓ s b @hJ hU' z ≫ hu.closedPair F ℤ_[ℓ]
          (constantTwist F ℓ ((colouredWeb μ w).flags.stack k) b) ≫
        (closedPart F ℤ_[ℓ] (entryOpen (W := colouredWeb μ w)
          (kernelEntries (letterCorner μ w) fun t ↦ I t) k) false).map
            (entryThom vertex_eq_of_mem_columnEntries c hq hb) =
      ∑ i, pullClosed F ℓ s (τ i) @hI hU (z' i) ≫ (closedPart F ℤ_[ℓ] (entryOpen
        (W := colouredWeb μ w) (kernelEntries (letterCorner μ w) fun t ↦ I t) k) false).map
          (chernPow c (columnCharacter (letterCorner μ w) m k) i (hτ i))) :
    (LevelWebs.closed.move h).raise (c.coordinateImage a hε).pivotImage
        (sumClass hs b (levelEquiv c J s b z)) =
      (-1 : ℤ_[ℓ]) ^ (Singular.endColours (w.take t) μ (lo n w[t].1) - J t) •
        sumClass hs (τ (Fin.last d)) (levelEquiv c I s (τ (Fin.last d)) (z' (Fin.last d))) := by
  let e := (Finite.equivFinOfCardEq hq).symm
  have hc := col_eq_index h hm
  refine raise_levelEquiv_of_entries c h (hI := hI) (hJ := hJ) (hU := hU) (hU' := hU') (hb := hb)
    (hτ := hτ) hs hε (z' := z') hd
    (isEntryFamily vertex_eq_of_mem_columnEntries e) (ρ := fun j ↦ (e j).1.2.1)
    (funext fun j ↦ Prod.ext (e j).2.1 (Prod.ext rfl ((e j).2.2.2.trans hc)))
    (Set.ext fun i ↦ ⟨?_, fun hi ↦ ?_⟩) (isOff_entryOpen vertex_eq_of_mem_columnEntries e) hu ?_
  · rintro ⟨j, rfl⟩
    exact (e j).2.2.1
  · exact ⟨e.symm ⟨((letterCorner μ w t).vertex, i, (letterCorner μ w t).col m), rfl, hi, rfl⟩,
      congrArg (fun p : EntriesIn (columnEntries (letterCorner μ w) m) ↦ p.1.2.1)
        (e.apply_symm_apply _)⟩
  · rw [← hc]
    exact H

end Raise

end FurtherNotions.WebsterWilliamson
