import Canon.Lemmas.FurtherTheory.TrivialRT.InvariantStates
import Canon.Lemmas.FurtherNotions.OrbifoldDatum.Cells

/-!
# Connected surfaces

A surface in a bordism whose points are connected consists of triangles that are joined across its
edges.  In a mapping cylinder this holds for each surface that is connected in the end.

## Main results

* `FurtherTheory.EulerRT.surfaceJoined_of_isPreconnected`: the triangles of a connected surface.
* `FurtherTheory.EulerRT.surfaceJoined_of_isShell`: surfaces in mapping cylinders.
-/

universe u

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Ribbonisation

noncomputable section

namespace FurtherTheory.EulerRT

section Prism

variable {D : DefectTQFT.DefectData.{u} 3} {M : StratifiedComplex D.Label 1} {x : Σ i, D.Label i}

/-- In a cylinder a stratum is connected if it is in the base. -/
theorem isPreconnected_labelAt_prism (h : IsPreconnected {y : M.Space | M.labelAt y = some x}) :
    IsPreconnected {y : (Prebordism.prism M).Space |
      (Prebordism.prism M).labelAt y = some x} := by
  have hM := isProduct_prism (M := M) (zero_lt_one (α := ℝ))
  let g := evalAt (Prebordism.prism M) (prismPlace 0 1)
  have hg : Continuous g := continuous_finsetSum _ fun p _ =>
    ((continuous_apply p).comp continuous_subtype_val).smul continuous_const
  have he : Topology.IsClosedEmbedding g :=
    hg.isClosedEmbedding hM.injective
  refine he.isInducing.isPreconnected_image.1 ?_
  have key : g '' {y | (Prebordism.prism M).labelAt y = some x} =
      (Subtype.val '' {y : M.Space | M.labelAt y = some x}) ×ˢ Set.Icc 0 1 := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hy := hM.range_eq.subset (Set.mem_range_self w)
      exact ⟨⟨⟨_, hy.1⟩, (hM.labelAt_eq w ⟨_, hy.1⟩ rfl).symm.trans hw, rfl⟩, hy.2⟩
    · rintro ⟨⟨z, hz, hzy⟩, hy⟩
      obtain ⟨w, rfl⟩ := hM.range_eq.ge (show y ∈ M.points ×ˢ Set.Icc 0 1 from ⟨hzy ▸ z.2, hy⟩)
      exact ⟨w, (hM.labelAt_eq w z hzy.symm).trans hz, rfl⟩
  rw [key]
  exact (h.image _ continuous_subtype_val.continuousOn).prod isPreconnected_Icc

/-- An isomorphism keeps connected strata. -/
theorem isPreconnected_labelAt_of_iso {c : ℕ} {P Q : StratifiedComplex D.Label c} (Φ : Iso P Q)
    (h : IsPreconnected {y : Q.Space | Q.labelAt y = some x}) :
    IsPreconnected {y : P.Space | P.labelAt y = some x} := by
  have h := Φ.toHomeomorph.isPreconnected_preimage.2 h
  rw [Set.preimage_ofPred_eq] at h
  simpa only [Φ.labelAt_eq] using h

end Prism

variable {k : Type u} [Field k] {X Y : DefectObj (eulerRTData k)} {W : DefectBordism X Y}
  {σ : SurfaceLabel k} {s s' : Finset ℕ}

/-- Triangles over linked simplices of a surface are joined. -/
theorem surfaceJoined_of_reflTransGen (hs : W.complex.label s = some ⟨2, σ⟩)
    (h : Relation.ReflTransGen (IsStratumStep W.complex ⟨2, σ⟩) s s')
    {t t' : SurfaceCell W.complex} (ht : s ⊆ t.cell) (ht' : s' ⊆ t'.cell) :
    SurfaceJoined W.complex ∅ t t' := by
  let hf := fixesStrata_higherLabel (k := k)
  have hW := ((TrivialRT.toPointed k).bordism W).isDecorated
  have hj {s : Finset ℕ} (hs : W.complex.label s = some ⟨2, σ⟩) {t t' : SurfaceCell W.complex}
      (ht : s ⊆ t.cell) (ht' : s ⊆ t'.cell) : SurfaceJoined W.complex ∅ t t' :=
    (surfaceJoined_surfaceCell hf).1 (FurtherNotions.OrbifoldDatum.surfaceJoined_of_subset hW
      ((label_two hf).2 hs) (t := surfaceCell hf _ t) (t' := surfaceCell hf _ t') ht ht')
  have he {s : Finset ℕ} (hs : W.complex.label s = some ⟨2, σ⟩) :
      ∃ t : SurfaceCell W.complex, s ⊆ t.cell := by
    obtain ⟨t, ht⟩ := FurtherNotions.OrbifoldDatum.exists_surfaceCell hW ((label_two hf).2 hs)
    exact ⟨(surfaceCell hf _).symm t, ht⟩
  suffices key : W.complex.label s' = some ⟨2, σ⟩ ∧
      ∀ t' : SurfaceCell W.complex, s' ⊆ t'.cell → SurfaceJoined W.complex ∅ t t' from
    key.2 t' ht'
  clear ht' t'
  induction h with
  | refl => exact ⟨hs, fun t' ht' => hj hs ht ht'⟩
  | @tail u w _ hstep ih =>
    refine ⟨hstep.1, fun t' ht' => hstep.2.elim (fun h => ih.2 t' (h.trans ht')) fun h => ?_⟩
    obtain ⟨t'', ht''⟩ := he ih.1
    exact (ih.2 t'' ht'').trans (hj hstep.1 (h.trans ht'') ht')

/-- The triangles of a connected surface are joined. -/
theorem surfaceJoined_of_isPreconnected
    (h : IsPreconnected {y : W.complex.Space | W.complex.labelAt y = some ⟨2, σ⟩})
    {t t' : SurfaceCell W.complex} (ht : t.label = σ) (ht' : t'.label = σ) :
    SurfaceJoined W.complex ∅ t t' := by
  have hl {t : SurfaceCell W.complex} (ht : t.label = σ) :
      W.complex.label t.cell = some ⟨2, σ⟩ := ht ▸ t.label_eq
  obtain ⟨y, hy⟩ := exists_support_eq (mem_faces.2 (Option.isSome_of_eq_some (hl ht)))
  obtain ⟨z, hz⟩ := exists_support_eq (mem_faces.2 (Option.isSome_of_eq_some (hl ht')))
  refine surfaceJoined_of_reflTransGen (hl ht) (hy ▸ hz ▸ reflTransGen_support h (fun _ h => h)
    ?_ ?_) subset_rfl subset_rfl
  · exact (congrArg _ hy).trans (hl ht)
  · exact (congrArg _ hz).trans (hl ht')

/-- In a shell around a connected surface this surface is connected. -/
theorem surfaceJoined_of_isShell (hW : IsShell W)
    (h : IsPreconnected {y : Y.complex.Space | Y.complex.labelAt y = some ⟨2, σ⟩})
    {t t' : SurfaceCell W.complex} (ht : t.label = σ) (ht' : t'.label = σ) :
    SurfaceJoined W.complex ∅ t t' := by
  obtain ⟨-, Φ, -⟩ := hW
  refine surfaceJoined_of_isPreconnected ?_ ht ht'
  exact isPreconnected_labelAt_of_iso Φ (isPreconnected_labelAt_prism h)

end FurtherTheory.EulerRT
