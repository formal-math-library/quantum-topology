/-
Pieces of walls stay in one half of a drawn sphere.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.PieceOrder

/-!
# The halves of a drawn sphere

The circle through the two rows of a drawn sphere separates its two halves.  Pieces of walls do not
cross it.

## Main results

* `FurtherNotions.RTDefect.behind_eq_of_isPiece`: both ends of a piece of wall are in the same half of
  the sphere.
-/

open CategoryTheory MonoidalCategory Finset DefectTQFT DefectTQFT.StratifiedComplex
open DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v

namespace FurtherNotions.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  (d : EquatorialSphere P E)

/-- The edges of the circle through the two rows. -/
def circleEdges (e : Finset ℕ) : ZMod 2 :=
  ∑ b, pathEdges (d.left :: d.marks b ++ [d.right]) e

/-- They form a cycle. -/
theorem sum_circleEdges {v : Finset ℕ} (hv : v ∈ facesOf d.sphere 1) :
    ∑ e ∈ (facesOf d.sphere 2).filter (v ⊆ ·), circleEdges d e = 0 := by
  obtain ⟨v, rfl⟩ := card_eq_one.1 (mem_facesOf.1 hv).2
  simp only [circleEdges]
  rw [sum_comm]
  refine (sum_congr rfl fun b _ => sum_pathEdges v _ (isChain_row d b)).trans ?_
  simp [show (2 : ZMod 2) = 0 from rfl]

/-- At a mark they are in the row. -/
theorem circleEdges_mark {b : Bool} {i : Fin (d.marks b).length} {m : ℕ}
    (hl : m ≠ (d.left :: d.marks b)[i.1]) (hr : m ≠ (d.marks b ++ [d.right])[i.1 + 1]'(by simp)) :
    circleEdges d {(d.marks b)[i], m} = 0 :=
  sum_eq_zero fun c _ => pathEdges_of_isInfix d (c := c) List.infix_rfl hl hr

/-- The first edge of a row. -/
theorem circleEdges_left {b : Bool} (h : 0 < (d.marks b).length) :
    circleEdges d {(d.marks b)[0], d.left} = 1 := by
  refine (Fintype.sum_eq_single b fun c hc => ?_).trans ?_
  · by_contra h'
    obtain ⟨x, y, hxy, he⟩ := exists_infix_of_pathEdges h'
    have hm : (d.marks b)[0] ∈ ({x, y} : Finset ℕ) := he ▸ mem_insert_self _ _
    exact hc (eq_of_mem_row d (i := ⟨0, h⟩) (hxy.subset (by simpa using hm))).symm
  · rw [pair_comm]
    exact pathEdges_eq_one (nodup_row d b)
      ((List.IsPrefix.isInfix ⟨[_], rfl⟩).trans (infix_row d b ⟨0, h⟩))

/-- A piece of wall does not cross the circle of the rows, so its ends are in one half of the
sphere. -/
theorem behind_eq_of_isPiece {l : List ℕ}
    (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) {b c : Bool} {i : Fin (d.marks b).length}
    {j : Fin (d.marks c).length} {u t : ℕ} {behind behind' : Bool}
    (hi : [(d.marks b)[i], u] <+: l) (hj : [(d.marks c)[j], t] <+: l.reverse)
    (hu : u ∈ d.next b i behind) (ht : t ∈ d.next c j behind') : behind = behind' := by
  by_contra h
  have hS := isDefectSphere_sphere d
  obtain ⟨g, hg⟩ := exists_colouring hS fun v hv => sum_circleEdges d hv
  have hz {b : Bool} {i : Fin (d.marks b).length} {M : List ℕ} (hn : ((d.marks b)[i] ::
      (d.left :: d.marks b)[i.1] :: (M ++ [(d.marks b ++ [d.right])[i.1 + 1]'(by simp)])).Nodup)
      {m : ℕ} (hm : m ∈ M) : circleEdges d {(d.marks b)[i], m} = 0 := by
    have hn := List.nodup_cons.1 (List.nodup_cons.1 hn).2
    exact circleEdges_mark d (fun e => hn.1 (by simp [← e, hm]))
      fun e => (List.nodup_append.1 hn.2).2.2 m hm _ (by simp) e
  have hmark {b behind : Bool} {i : Fin (d.marks b).length} {u t₀ : ℕ} (hu : u ∈ d.next b i behind)
      (ht₀ : IsTri d.sphere (if b = behind then -1 else 1) ((d.marks b)[0]'i.pos) d.left t₀)
      {s : Finset ℕ} (hs : s ∈ facesOf d.sphere 3) (hs' : {(d.marks b)[i], u} ⊆ s) :
      g s = g {(d.marks b)[0]'i.pos, d.left, t₀} := by
    obtain ⟨M, hn, -, hM⟩ := exists_sector d b i behind
    obtain ⟨M₁, M₂, hn, -, h⟩ := colour_mark hg (κ := fun _ => 0) rfl (fun i M hn _ =>
      (List.sum_eq_zero (List.forall_mem_map.2 fun m => hz hn)).trans (add_zero 0).symm) i.pos ht₀
      hu (hz hn (hM.subset (mem_nextRight.2 hu))) hs hs'
    rw [h, add_zero, List.sum_eq_zero (List.forall_mem_map.2 fun m hm => hz hn (by simp [hm])),
      add_zero]
  obtain ⟨t₀, ht₀⟩ := exists_isTri_left d i.pos behind
  obtain ⟨t₁, ht₁⟩ := exists_isTri_left d i.pos behind'
  obtain ⟨t₂, ht₂⟩ := exists_isTri_left d j.pos behind'
  have h₁ := colour_first hg (fun h m hm => sum_eq_zero fun b _ =>
    pathEdges_left_of_isInfix d (h b) List.infix_rfl (hm b)) i.pos j.pos ht₁ ht₂
  have hj₁ : [t, (d.marks c)[j]] <:+ l := by simpa using List.reverse_suffix.2 hj
  obtain ⟨s, hs, hs'⟩ :=
    exists_triangle_of_isWallEdge (List.isChain_pair.1 (hl.1.infix hi.isInfix))
  obtain ⟨s₁, hs₁, hs₁'⟩ :=
    exists_triangle_of_isWallEdge (List.isChain_pair.1 (hl.1.infix hj₁.isInfix))
  have h₃ : g s = g s₁ := by
    obtain ⟨r, rfl⟩ := hi
    refine eq_along_path hg (fun v hv => nonempty_cyclicOrder hS hv) r
      (hl.1.imp fun u w h => ⟨h.1, ?_⟩) hj₁ (fun w hw m _ => ?_) ?_ hs hs₁ hs' hs₁'
    · obtain ⟨-, w, hw⟩ := h
      exact mem_faces.2 (by rw [hw]; rfl)
    · exact sum_eq_zero fun b _ => pathEdges_of_notMem (notMem_row hl (by simp) (by
        simp [List.mem_of_mem_dropLast hw]) fun b hb => notMem_of_isPiece hl hw ⟨b, hb⟩) m
    · obtain ⟨M, hn, -, hM⟩ := exists_sector d b i behind
      exact hz hn (hM.subset (mem_nextRight.2 hu))
  have ht' {t : ℕ} {δ : ℤˣ} (h : IsTri d.sphere δ ((d.marks b)[0]'i.pos) d.left t) :
      {(d.marks b)[0]'i.pos, d.left, t} ∈ facesOf d.sphere 3 :=
    mem_facesOf.2 ⟨h.2.1, by simpa using List.toFinset_card_of_nodup h.1⟩
  obtain ⟨C⟩ := nonempty_cyclicOrder hS (mem_vertices_of_mem ht₀.2.1 (mem_insert_self _ _))
  have h₄ := add_eq_of_triangles hg C (m := d.left) (fun e => by simpa [e] using ht₀.1) (ht' ht₀)
    (ht' ht₁) (fun e => h ?_) (by intro; simp; tauto) (by intro; simp; tauto)
  · rw [circleEdges_left d i.pos, ← hmark hu ht₀ hs hs', h₁,
      ← hmark ht ht₂ hs₁ (pair_comm t _ ▸ hs₁'), h₃, CharTwo.add_self_eq_zero] at h₄
    exact zero_ne_one h₄
  · have hn := ht₀.1
    have hm : t₀ ∈ ({(d.marks b)[0]'i.pos, d.left, t₁} : Finset ℕ) := e ▸ by simp
    obtain rfl : t₀ = t₁ := by
      simp only [List.nodup_cons, List.mem_cons, mem_insert, mem_singleton, not_or] at hn hm
      tauto
    have := ht₀.2.2.symm.trans ht₁.2.2
    revert this
    cases b <;> cases behind <;> cases behind' <;> decide

end FurtherNotions.RTDefect

end
