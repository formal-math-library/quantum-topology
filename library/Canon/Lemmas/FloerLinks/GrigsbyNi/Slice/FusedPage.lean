/-
The resolution of the fused grid over the top algebra of the code of the word.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.CubeSystem
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.FusedSystem
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.FusedTotal
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.FusedValues
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.CodeMergeSplit
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.SliceTheorem
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.CodeMirror
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.WordOrder
import Canon.Lemmas.Grid.SpinSign

/-!
# The gathered marks and the top dimension of the code

Order the blocks of the fused grid so that the letter of lowest position, first in time, is last.
The resolution of the fused grid at all blocks lies over the states of the code of the word with
its crossings in this order and all smoothings exchanged; its edges are an edge system of that
code and it retracts onto the gathered marks of the designed grid.  So these have homology of at
most the top dimension of the code.

## Main results

* `FloerLinks.GrigsbyNi.Braided.finrank_fusedMarks_le_topDim`.
* `FloerLinks.GrigsbyNi.Braided.hasOneMarkClass_of_topDim_eq_one`.
-/

open Function Matrix MvPolynomial Dowlin Grid Grid.BraidGrid
open FloerLinks.GrigsbyNi.Seam

attribute [local instance] MvPolynomial.invertibleTwo

noncomputable section

namespace FloerLinks.GrigsbyNi.Braided

open Seam.StrandCode

variable {m n : ℕ} {w : List (Fin (m - 1) × Bool)} {hn : n ≤ m} {S : StrandCode n w.length}

/-- The gauge property, passed to the code with all smoothings exchanged. -/
theorem isTopState_mirror_update {P : StrandCode n w.length}
    (hP : ∀ s c, P.IsTopState s → s c = !P.oriented c → (∀ j, c < j → s j = P.oriented j) →
      P.IsTopState (update s c (P.oriented c)))
    {s : Fin w.length → Bool} {c : Fin w.length} (hs : P.mirror.IsTopState s)
    (hc : s c = !P.mirror.oriented c) (hup : ∀ j, c < j → s j = P.mirror.oriented j) :
    P.mirror.IsTopState (update s c (P.mirror.oriented c)) := by
  rw [isTopState_mirror] at hs ⊢
  convert hP _ c hs (by simp [hc, mirror]) (fun j hj => by simp [hup j hj, mirror]) using 1
  funext d
  rcases eq_or_ne d c with rfl | hd <;> simp [mirror, *]

/-- Merges and splits of the code with all smoothings exchanged. -/
theorem isMergeOrSplit_permute_mirror (h : IsWordCode w hn S) (o : Equiv.Perm (Fin w.length))
    {s : Fin w.length → Bool} {c : Fin w.length} (hc : s c = false) :
    (S.permute o).mirror.IsMergeOrSplit s c :=
  isMergeOrSplit_mirror _ hc
    (isMergeOrSplit_permute S o (fun _ _ hc => h.isMergeOrSplit hc) (by simp))

/-- Every segment has a cut variable. -/
theorem cutSegmentHom_surjective (h : IsWordCode w hn S) : Surjective (cutSegmentHom h) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨C r, by simp [cutSegmentHom]⟩
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ a b⟩
  | mul_X p q hp =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨c, hc, hq⟩ : ∃ c : Col w, (∀ k, c ≠ .left k) ∧
        colPoint w (colIdx w c) = outPoint w hn q := by
      generalize outPoint w hn q = x
      obtain ⟨t, k⟩ := x
      induction t using Fin.lastCases with
      | last => exact ⟨.right k, fun _ e => by simp at e,
          by simp [colPoint, height, position, Fin.ext_iff]⟩
      | cast t => exact ⟨.step t k, fun _ e => by simp at e,
          by simp [colPoint, height, position, Fin.ext_iff]⟩
    refine ⟨a * (C ((-1 : ℚ) ^ (position w c : ℕ)) * cutHom w n (X (colIdx w c))), ?_⟩
    rw [map_mul, map_mul, cutSegmentHom_cutHom_X h hc, hq, segmentOf_outPoint,
      show cutSegmentHom h (C ((-1 : ℚ) ^ (position w c : ℕ))) =
        C ((-1 : ℚ) ^ (position w c : ℕ)) by simp [cutSegmentHom],
      ← mul_assoc (C ((-1 : ℚ) ^ (position w c : ℕ))), ← C_mul, ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow, C_1, one_mul]

/-- Every segment of the ordered code has a cut variable. -/
theorem blockSegmentHom_surjective (h : IsWordCode w hn S) (o : Equiv.Perm (Fin w.length)) :
    Surjective (blockSegmentHom o h) := by
  rw [blockSegmentHom, AlgHom.coe_comp]
  exact (rename_surjective _ (StrandCode.permuteNode (n := n) o).surjective).comp
    (cutSegmentHom_surjective h)

/-- **The gathered marks have homology of at most the top dimension of the code.** -/
theorem finrank_fusedMarks_le_topDim (h : IsWordCode w hn S) (hS : S.IsBounded) (hn0 : 0 < n)
    (T : SignAssignment (size w - n + 1)) :
    let D := (weightedMatrix T (foldWeight (fusedCol w (n := n)) (fusedRow w)
      (cutHom w n ∘ (diagram w (crossings w)).markWeight ℚ))).vecMulLinear.restrictScalars ℚ
    Module.Finite ℚ (↥(LinearMap.ker D) ⧸ (LinearMap.range D).comap (LinearMap.ker D).subtype) ∧
      Module.finrank ℚ (↥(LinearMap.ker D) ⧸
        (LinearMap.range D).comap (LinearMap.ker D).subtype) ≤ S.topDim ℚ := by
  classical
  obtain ⟨o, hlast⟩ := h.exists_order
  set P := S.permute o
  have hor : ∀ i, P.mirror.oriented i = (sgn w ∘ o) i := fun i => by
    show (!S.oriented (o i)) = _
    rw [h.oriented, Bool.not_not]; rfl
  have hPbd : P.IsBounded := S.isBounded_permute o hS
  set F := (fusedGrid w hn0 hn o).family T
  have hω : F.totalOmega ⅟2 = 0 := totalOmega_fusedGrid w hn0 hn o T
  have hcyc : ∀ v, ∃ z, LinearMap.IsCyclicHomology
      (Cube.block (Family.cubeVertex (sgn w ∘ o) w.length le_rfl)
        (F.total ⅟2 (sgn w ∘ o)) v v).vecMulLinear ⊥
      (Cube.topAnnihilator P.mirror (blockSegmentHom o h) v) z := fun v => by
    obtain ⟨z, hz⟩ := exists_cyclic_block_fused w hn0 hn o T v
    refine ⟨z, ?_⟩
    convert hz using 1
    unfold Cube.topAnnihilator
    refine if_congr ?_ ?_ rfl
    · rw [P.isTopState_mirror, isTopState_permute_iff o v h]
    · rw [P.topIdeal_mirror, comap_blockSegmentHom o v h hn0]
  choose z hz using hcyc
  obtain ⟨hfin, hle⟩ := Cube.finrank_homology_le_topDim (S := P.mirror)
    (φ := blockSegmentHom o h) (M := F.total ⅟2 (sgn w ∘ o)) (isBounded_mirror P hPbd)
    (fun x y hxy => by
      by_contra hne
      exact hxy (F.total_eq_zero_of_not_le _ _ x y hne))
    (by rw [Family.total_mul_self, hω, zero_smul]) (blockSegmentHom_surjective h o) z hz
    (fun s c hc => isMergeOrSplit_permute_mirror h o hc)
    (fun s c => isTopState_mirror_update hlast)
    (fun i => (fusedGrid w hn0 hn o).slope i ((sgn w ∘ o) i))
    (fun i => -2 * (-1) ^ (lo w (o i) : ℕ))
    (fun i => mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
    (fun v i _ => by
      rw [P.topIdeal_mirror]
      exact blockSegmentHom_slope o v h hn0 i)
    (fun j => by
      simp only [hor]
      obtain ⟨H, h1, h2⟩ := exists_nullHomotopy_fused w hn0 hn o T j
      exact ⟨H, h1, fun x y hx hy => (h2 x y hx hy).trans (by congr)⟩)
  rw [P.topDim_mirror ℚ hPbd fun s c hc _ _ =>
      isMergeOrSplit_permute S o (fun _ _ hc => h.isMergeOrSplit hc) hc,
    S.topDim_permute o] at hle
  have := finrank_homology_le_of_retraction ℚ (Family.exists_retraction_total hω (sgn w ∘ o))
  rw [value_fusedGrid_crossings] at this
  exact ⟨this.1, this.2.trans hle⟩

/-- **A code of top dimension one gives one class of marks.** -/
theorem hasOneMarkClass_of_topDim_eq_one (h : IsWordCode w hn S) (hS : S.IsBounded) (hn0 : 0 < n)
    (htop : S.topDim ℚ = 1) : HasOneMarkClass w n := by
  obtain ⟨T⟩ := nonempty_signAssignment (size w - n + 1)
  obtain ⟨hfin, hle⟩ := finrank_fusedMarks_le_topDim h hS hn0 T
  exact ⟨T, hfin, hle.trans_eq htop⟩

end FloerLinks.GrigsbyNi.Braided

end
