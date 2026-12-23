/-
The structure of a nice diagram with torus boundary is extendable.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Admissible
import Canon.Lemmas.BorderedFloer.CodeGluing.NiceGluing
import Canon.Lemmas.BorderedFloer.CodeGluing.Squares
import Canon.Lemmas.BorderedFloer.CurvePairing.Peripheral.Extendable
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Winding
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Extend.Proofs.ClosedReading
import Canon.Lemmas.FloerTheory.BorderedUniqueness.ReadCode
import Canon.Lemmas.FloerAnalysis.HAT.CodeTransfer
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Extend.ClosedKills
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Extend.CodeHomology

/-!
# The structure of a nice diagram is extendable

The code closed by the peripheral circle is read off the closed diagram, which has no hat
homology.  So the glued complex of the structure of a nice diagram and the peripheral structure is
acyclic, which says that the structure is extendable.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Extend.Proofs.Extendable`, over
fewer files.

## Main results

* `FloerTheory.BorderedUniqueness.Extend.isAdmissibleCode_of_isClosing`: the closed code is
  admissible.
* `FloerTheory.BorderedUniqueness.Extend.isExtendable_of_hasNiceStructure`: the structures of nice
  diagrams are extendable.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
  BorderedFloer.CodeGluing BorderedFloer.CurvePairing FloerTheory.BorderedUniqueness.CodeSquare
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.BorderedUniqueness.Nice (cap)
open FloerTheory.BorderedUniqueness FloerTheory.BorderedUniqueness.Extend

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness.Extend

/-- The peripheral structure on the generators of the peripheral code. -/
theorem exists_peripheral_typeD :
    ∃ X : TypeD (BorderedGenerators (0 : Fin 5) Peripheral.low Peripheral.up),
      (∀ x, X.idem x = generatorIdem Peripheral.low x.1) ∧
        X.δ = typeDMatrix 0 Peripheral.edge Peripheral.low Peripheral.up Peripheral.marked ∧
        X.IsHomotopyEquivalent Peripheral.structureD := by
  let e := Equiv.ofBijective _ Peripheral.side_bijective
  have hi : ∀ x, generatorIdem Peripheral.low x.1 = Peripheral.structureD.idem (e.symm x) :=
    fun x => by
      conv_lhs => rw [← e.apply_symm_apply x]
      exact Peripheral.generatorIdem_side _
  have hδ : ∀ x y, typeDMatrix 0 Peripheral.edge Peripheral.low Peripheral.up Peripheral.marked
      x y = Peripheral.structureD.δ (e.symm x) (e.symm y) := fun x y => by
    conv_lhs => rw [← e.apply_symm_apply x, ← e.apply_symm_apply y]
    exact Peripheral.typeDMatrix_eq _ _
  have hsub : typeDMatrix 0 Peripheral.edge Peripheral.low Peripheral.up Peripheral.marked =
      Peripheral.structureD.δ.submatrix e.symm e.symm := Matrix.ext hδ
  refine ⟨{ idem := fun x => generatorIdem Peripheral.low x.1
            δ := typeDMatrix 0 Peripheral.edge Peripheral.low Peripheral.up Peripheral.marked
            idem_mul_δ_mul_idem := fun x y => by
              rw [hi, hi, hδ]
              exact Peripheral.structureD.idem_mul_δ_mul_idem _ _
            δ_mul_δ := by
              rw [hsub, Matrix.submatrix_mul_equiv, Peripheral.structureD.δ_mul_δ,
                Matrix.submatrix_zero]
              rfl },
    fun _ => rfl, rfl, CurveUniqueness.isHomotopyEquivalent_of_renaming e.symm
      (fun x => (hi x).symm) fun x y => (hδ x y).symm⟩

variable {H : AnalyticBorderedDiagram torusCircle} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y] [ConnectedSpace Y]
  {ι : OpenPartialHomeomorph (GluedSurface cap H) Y} {ε : ℝ} {w : Y}
  (h : IsClosing H ε ι w) {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {circ : Fin m × Bool → Fin (closedDiagram h).d} {B : Finset (Fin m × ZMod 4)}
  {σ : Fin m × ZMod 4 ≃ (FarFloer.Based.Cells.cellPair (closedDiagram h)).Dart}
include h

/-- **A nice code of the closed diagram is admissible**: each family's complement is connected. -/
theorem isAdmissibleCode_of_isClosing
    (hr : CodeCells.IsReading (FarFloer.Based.Cells.cellPair (closedDiagram h)) w edge circ B σ)
    (hbs : HasBigonSquareFaces edge B) (hedge : ∀ d, edge (edge d) = d)
    (hB : ∀ d, faceNext edge d ∈ B ↔ d ∈ B) : IsAdmissibleCode edge B := by
  classical
  have hcol : ∀ d, CodeDarts.endColour (edge d) = CodeDarts.endColour d := fun d => by
    rw [← hr.family, ← hr.family, hr.flip]
    exact ((FarFloer.Based.Cells.cellPair (closedDiagram h)).flipDart_spec (σ d)).1
  obtain ⟨hoff, hcomp⟩ := basepoint_props (range_w_closedDiagram h)
  -- a set of corners closed under faces and steps across one family is everything
  have key : ∀ (s : Bool) (Q : Fin m × ZMod 4 → Prop), (∀ d ∈ B, Q d) →
      (∀ d, Q d → Q (faceNext edge d)) →
      (∀ d, CodeDarts.endColour d = s → (Q (d.1, d.2 - 1) ↔ Q d)) → ∀ d, Q d := by
    intro s Q hQB hQ hQs
    have hiff : ∀ d, Q (faceNext edge d) ↔ Q d := fun d => by
      refine ⟨fun hd => ?_, hQ d⟩
      have hd' : faceNext edge d ∈ faceOf edge d := (mem_faceOf_iff hedge).2 ⟨1, rfl⟩
      obtain ⟨n, hn⟩ := (mem_faceOf_iff hedge).1 ((mem_faceOf_comm hedge).1 hd')
      rw [← hn]
      clear hn
      induction n with
      | zero => exact hd
      | succ n ih =>
        rw [iterate_succ_apply']
        exact hQ _ ih
    have h0 := hr.eq_zero_of_no_jump hbs hoff hcomp s (fun d => if Q d then 0 else 1)
      (fun d => if_congr (hiff d) rfl rfl) (fun d hd => if_pos (hQB d hd)) fun d hd => by
        refine if_congr ?_ rfl rfl
        rw [← hQs d hd, ← hiff (edge d)]
        simp only [faceNext, hedge]
    intro d
    by_contra hd
    simpa [hd] using congrFun h0 d
  refine isAdmissibleCode_of_connected hedge (fun d => ?_) hB hbs ?_ ?_
  · exact (by decide : ∀ a b : ZMod 4, decide (a = 1 ∨ a = 3) = decide (b = 1 ∨ b = 3) →
      ((a = 0 ∨ a = 2) ↔ (b = 0 ∨ b = 2))) _ _ (hcol d)
  · refine fun Q hQB hQ hacr => key true Q hQB hQ fun ⟨p, k⟩ hk => ?_
    obtain ⟨h1, h2⟩ := (by decide : ∀ k : ZMod 4, decide (k = 1 ∨ k = 3) = true →
      (k - 1 = 0 ∨ k - 1 = 2) ∧ ¬(k = 0 ∨ k = 2)) k hk
    exact ⟨fun hq => by simpa [acrossUpper, h1] using hacr (p, k - 1) hq,
      fun hq => by simpa [acrossUpper, h2] using hacr (p, k) hq⟩
  · refine fun Q hQB hQ hacr => key false Q hQB hQ fun ⟨p, k⟩ hk => ?_
    obtain ⟨h1, h2⟩ := (by decide : ∀ k : ZMod 4, decide (k = 1 ∨ k = 3) = false →
      ¬(k - 1 = 0 ∨ k - 1 = 2) ∧ (k = 0 ∨ k = 2)) k hk
    exact ⟨fun hq => by simpa [acrossLower, h1] using hacr (p, k - 1) hq,
      fun hq => by simpa [acrossLower, h2] using hacr (p, k) hq⟩

omit h

/-- **The structure of a nice diagram with torus boundary is extendable.** -/
theorem isExtendable_of_hasNiceStructure {G : Type*} [Fintype G] [DecidableEq G]
    {H : AnalyticBorderedDiagram torusCircle} {N : TypeD G} (hN : HasNiceStructure H N) :
    N.IsExtendable := by
  obtain ⟨γ, m, p₀, edge, low, up, P, X, hR, hXi, hXδ, hNX⟩ := hN
  obtain ⟨pt, c, v, hcode⟩ := hR.code
  obtain ⟨ε, Y, _, _, _, _, _, ι, w, h⟩ := exists_closing H
  obtain ⟨edge', circ, P', σ, hG, hread⟩ :=
    h.exists_closedReading hR.loops hcode hR.loopCode hR.nice
  have hbs := hG.hasBigonSquareFaces hR.loopCode Peripheral.isLoopCode
  have hadm : IsAdmissibleCode edge' P' := isAdmissibleCode_of_isClosing h hread hbs hG.edge_edge
    (hG.faceNext_mem hR.loopCode Peripheral.isLoopCode)
  have hD := isAdmissible_of_isReading (range_w_closedDiagram h) hread hadm
  have : Subsingleton (hatHomology edge' circ P') :=
    subsingleton_hatHomology_of_isReading (range_w_closedDiagram h)
      (Nat.le_add_left 2 H.alphaCount) hread hbs hadm
      (hasHatRank_closedDiagram h hD)
  obtain ⟨X₂, hX₂i, hX₂δ, hX₂⟩ := exists_peripheral_typeD
  have hrank := hG.finrank_hatHomology_eq_glue hR.loopCode Peripheral.isLoopCode hR.up_edge hXδ
    hX₂δ hXi hX₂i hX₂
  refine CurveExistence.isExtendable_of_isHomotopyEquivalent
    (CurveExistence.isHomotopyEquivalent_symm hNX)
    ((Peripheral.isExtendable_iff_finrank_glueHomology
      (isNice_of_isLoopCode hR.loopCode hR.up_edge hXδ)).2 (hrank ▸ ?_))
  exact Module.finrank_zero_of_subsingleton

end FloerTheory.BorderedUniqueness.Extend

end FurtherProofs.ImmersedCurves
