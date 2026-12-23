/-
Lemmas only: the sheet of a square complex, its connectedness and its Euler characteristic.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.Proofs.Presentation
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.Proofs.SheetCover
import Canon.Bridge.Proofs.Topology.GraphCoverEuler

/-!
# The sheet of a square complex

The places where the map of a square complex to the plane is real and at least a small `r` are
covered by one contractible piece for each square, meeting in one contractible band for each inner
side, and every piece reaches the places where the map is `r`.  So this sheet is connected if
these places are, and twice its Euler characteristic is the number of vertices of the curve less
twice the number of squares.

## Main results

* `FloerLinks.Detection.isConnected_sheet`
-/

noncomputable section

open Set Grid.Cubical

namespace FloerLinks.Detection

open Classical in
/-- **The sheet of a square complex with connected edge** is connected, and twice its Euler
characteristic is the number of vertices of the curve less twice the number of squares. -/
theorem isConnected_sheet {κ : Type} [Fintype κ] (C : GrigsbyNi.SquareComplex κ) {δ r : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (hr : 0 < r) (hr' : r ≤ 1 / 16)
    (hedge : IsConnected {x | C.planeMap δ x = (r : ℂ)}) :
    IsConnected {x | (C.planeMap δ x).im = 0 ∧ r ≤ (C.planeMap δ x).re} ∧
      ∃ χ, Canon.HasEulerChar
          ↥{x | (C.planeMap δ x).im = 0 ∧ r ≤ (C.planeMap δ x).re} χ ∧
        2 * χ = (C.S.card : ℤ) - 2 * Fintype.card κ := by
  set E := {x | C.planeMap δ x = (r : ℂ)}
  obtain ⟨I, _, O, M, u, v, hOX, hcov, hOc, hMX, hdisj, hMc, huv, hsub, hmeet, hI, hpt⟩ :=
    C.exists_sheetCover hδ hδ' hr hr'
  rw [show {x | ∃ t, x ∈ C.box t ∧ C.height δ t x = 0 ∧ r ≤ C.level δ t x} =
    {x | (C.planeMap δ x).im = 0 ∧ r ≤ (C.planeMap δ x).re} from
      Set.ext fun x => (C.planeMap_real_iff hδ hδ' hr).symm] at hOX hcov hMX
  set X := {x | (C.planeMap δ x).im = 0 ∧ r ≤ (C.planeMap δ x).re}
  have hOsub : ∀ t, O t ⊆ X := fun t => by
    obtain ⟨W, -, hW⟩ := hOX t
    exact hW.trans_subset inter_subset_left
  have hEsub : E ⊆ X := fun x (hx : C.planeMap δ x = r) => by simp [X, hx]
  have hreach : ∀ t, ∃ x ∈ O t, x ∈ E := fun t => by
    obtain ⟨x, hx, hbox, hl⟩ := hpt t
    obtain ⟨hi, hre⟩ := hOsub t hx
    rw [C.planeMap_eq hδ hδ' hbox] at hi hre
    refine ⟨x, hx, ?_⟩
    have h0 : C.height δ t x = 0 :=
      (GrigsbyNi.planePoint_im_zero.1 ⟨hi, hr.le.trans hre⟩).1
    show C.planeMap δ x = r
    rw [C.planeMap_eq hδ hδ' hbox, GrigsbyNi.SquareComplex.localMap, h0, hl,
      GrigsbyNi.planePoint_eq (by norm_num) (by linarith)]
    rfl
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp⟩ := hedge.nonempty
    refine ⟨⟨p, hEsub hp⟩, isPreconnected_of_forall p fun x hx => ?_⟩
    obtain ⟨t, ht⟩ := hcov x hx
    obtain ⟨y, hy, hyE⟩ := hreach t
    have := hOc t
    exact ⟨O t ∪ E, union_subset (hOsub t) hEsub, .inr hp, .inl ht,
      (isPreconnected_iff_preconnectedSpace.2 inferInstance).union y hy hyE
        hedge.isPreconnected⟩
  · have hopen : ∀ {A : Set PolyLink.R3}, (∃ W, IsOpen W ∧ A = X ∩ W) →
        IsOpen (Subtype.val ⁻¹' A : Set X) := fun {A} ⟨W, hW, hA⟩ => by
      convert hW.preimage continuous_subtype_val using 1
      ext x
      simp [hA]
    refine ⟨_, Canon.HasEulerChar.of_contractibleGraphCover (X := X)
      (piece := fun t => Subtype.val ⁻¹' O t) (gate := fun e => Subtype.val ⁻¹' M e)
      (fun t => hopen (hOX t)) (fun e => hopen (hMX e)) (fun t => ?_) (fun e => ?_)
      (fun x => hcov x.1 x.2) huv (fun e x hx => hsub e hx)
      (fun e e' hne => (hdisj hne).preimage _) (fun i j x hij => hmeet i j x.1 hij), ?_⟩
    · have := hOc t
      exact (Canon.preimageSubsetHomeomorph (hOsub t)).contractibleSpace
    · have := hMc e
      exact (Canon.preimageSubsetHomeomorph fun x hx => hOsub _ (hsub e hx).1).contractibleSpace
    · have h := C.card_inner_add
      omega

end FloerLinks.Detection

end
