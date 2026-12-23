/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.PatternSigns
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Exists

/-!
# The signs of two triangles with a common side

A system of tetrahedra in a regular region leaves the triangles of the region with signs.  Two
triangles with a common side have the same orientation.

## Main results

* `FurtherTheorems.GraphHQFT.Region.System.outgoing_of_side_eq`
-/

open Function Set DefectTQFT DefectTQFT.SurgeryHQFT FieldTheoryResults.DeltaSurface FieldTheoryResults.RimSystem
open FieldTheoryResults.Orbifold (faceMapping)

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- **The signs of two triangles with a common side**, opposite to the vertices `m` and `m'`. -/
theorem System.outgoing_of_side_eq (S : P.System φ) (hP : P.IsRegular) {i i' : P.Index}
    (hi : i ≠ i') {m m' : Fin 3} (h : ∀ q : stdSimplex ℝ (Fin 2),
      P.face i (stdSimplex.map m.succAbove q) = P.face i' (stdSimplex.map m'.succAbove q))
    {a a' : Fin S.system.card × Fin 4} (ha : S.system.mate a = none) (ha' : S.system.mate a' = none)
    (hq : ∀ q, S.place (faceMapping S.system a q) = P.face i q)
    (hq' : ∀ q, S.place (faceMapping S.system a' q) = P.face i' q) :
    (S.system.outgoing a == decide (m = 1)) = !(S.system.outgoing a' == decide (m' = 1)) := by
  obtain ⟨n, e, positive, mate, hc⟩ := hP.isClosedPattern
  choose slot hfree hslot using fun i => S.exists_faceMapping_eq hP.isProper (e i)
  have hr : ∀ y : P.rim, ∃ z, S.place z = y := fun y => by
    have := hP.rim_subset y.2
    rwa [← S.range_place] at this
  choose j hj using hr
  have hjc : Continuous j := S.isEmbedding.continuous_iff.2 (by
    rw [show S.place ∘ j = Subtype.val from funext hj]
    exact continuous_subtype_val)
  have hc' := isClosedPattern_freeSigns hc S.system (j := ⟨j, hjc⟩)
    (fun y y' hy => Subtype.ext ((hj y).symm.trans ((congrArg S.place hy).trans (hj y')))) slot
    hfree (fun i => ContinuousMap.ext fun q =>
      S.isEmbedding.injective ((hslot i q).trans (hj (P.rimFace (e i) q)).symm)) fun b hb => by
        obtain ⟨i, hi⟩ := (S.mem_freeFaces _).1 ⟨b, hb, rfl⟩
        refine ⟨e.symm i, (eq_of_faceMapping_eq hb (S.isEmbedding.injective ?_)).symm⟩
        rw [hi, hslot, Equiv.apply_symm_apply]
  have hs : ∀ {a i}, S.system.mate a = none →
      (∀ q, S.place (faceMapping S.system a q) = P.face i q) → slot (e.symm i) = a := fun ha hq =>
    (eq_of_faceMapping_eq ha (S.isEmbedding.injective
      ((hq _).trans (by rw [hslot, Equiv.apply_symm_apply])))).symm
  have hd := hc'.direction (e.symm i, m)
  have hm := (eq_or_eq_mate_of_side_eq hc (a := (e.symm i, m)) (b := (e.symm i', m'))
    (ContinuousMap.ext fun q => Subtype.ext (by simpa [rimFace] using (h q).symm))).resolve_left
      fun h' => hi (e.symm.injective (congrArg Prod.fst h')).symm
  rw [← hm] at hd
  dsimp only at hd
  rw [hs ha hq, hs ha' hq'] at hd
  revert hd
  cases S.system.outgoing a <;> cases S.system.outgoing a' <;> cases decide (m = 1) <;>
    cases decide (m' = 1) <;> decide

end FurtherTheorems.GraphHQFT.Region

end
