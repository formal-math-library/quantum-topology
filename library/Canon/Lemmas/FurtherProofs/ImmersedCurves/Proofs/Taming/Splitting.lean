/-
A topological splitting from a tame diagram carried from a coded diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.Splitting
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SplittingCrossing
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SplittingLoop
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SplittingUpper
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Taming.SplittingBody

/-!
# A topological splitting from a tame diagram

In a tame diagram a tube runs from the middle square of the boundary torus to the crossing of the
loops.  The handlebody with the tube and the compression body without it are the pieces of a
topological splitting, and the surface, its end spread along the wall of the tube, is what they
share.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.Splitting`, over
fewer files.

## Main results

* `FloerTheory.BorderedUniqueness.exists_isTopologicalSplitting`: **a coded diagram carried onto a
  tame one gives a topological splitting**.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Function Topology BorderedFloer BorderedFloer.PointedMatchedCircle
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FurtherProofs.ImmersedCurves FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {φ : ℝ × ℝ → M} {g m : ℕ} {C U C' U' : Set M} {a a' : Fin g → Circle → M}
  {b b' : Fin (g + 1) → Circle → M} {l l' : Fin 2 → Circle → M}

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The image of a set of the surface under a map fixing what it is carried onto. -/
private theorem image_comp_eq {S S' : Set M} (k : S ≃ₜ S') {f : M → M} {R R' : Set M}
    (hR : R' ⊆ S') (hiff : ∀ x : S, (k x : M) ∈ R' ↔ (x : M) ∈ R) :
    (fun x : S => f (k x)) '' {x : S | (x : M) ∈ R} = f '' R' := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨k x, (hiff x).2 hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨k.symm ⟨z, hR hz⟩, (hiff _).1 ?_, ?_⟩ <;> simp [hz]

/-- **A coded diagram carried onto a tame one gives a topological splitting.** -/
theorem exists_isTopologicalSplitting (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ)
    (hd : IsTameDiagram ((𝓡∂ 3).boundary M) φ g C' U' a' b' l')
    {h : ↥(C ∩ U) ≃ₜ ↥(C' ∩ U')} (ha : IsCarried h a a') (hb : IsCarried h b b')
    (hl : IsCarried h l l') {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
    {pt : Fin m → M} {c : Fin m → OpenPartialHomeomorph ↥(C ∩ U) ℂ} {w : M}
    (hcode : IsBorderedCodeAt (C ∩ U) a b l p₀ edge low up P pt c w) :
    ∃ e Hα Hβ, IsTopologicalSplitting φ (C ∩ U) a b l (c p₀) e Hα Hβ := by
  obtain ⟨⟨-, hp0, -, -⟩, -, hchart, hdir, -⟩ := hcode
  obtain ⟨hct, hc0, hax⟩ := hchart p₀
  have hc01 : (((c p₀).symm 0 : ↥(C ∩ U)) : M) = l 0 1 := hc0.trans hp0
  obtain ⟨d, k, hT, hk, hka, hkb, hkl⟩ := exists_splittingSetup hφ hd ha hb hl hct hc01
    (fun z hz => by simpa only [if_pos, forall_const] using hax z hz) hdir
  have hcross : ∀ x : ↥(C ∩ U), (x : M) = l 0 1 ↔ (k x : M) = d.point 0 1 := fun x => by
    rw [d.point_one (z := 0) (by simpa using d.σ_pos), hk, Subtype.coe_inj, k.injective.eq_iff,
      ← hc01, Subtype.coe_inj]
  have hsub : ∀ {ι : Type} {a₁ : ι → Circle → M} {a₂ : ι → Circle → M},
      IsCarried h a₁ a₂ → ∀ i, range (a₂ i) ⊆ C' ∩ U' := fun hc i => by
    rintro _ ⟨u, rfl⟩
    obtain ⟨x, -, hx⟩ := hc i u
    exact hx ▸ (h x).2
  have hfix : ∀ R ⊆ C' ∩ U', (∀ z : ℂ, ‖z‖ < d.σ → d.point z 1 ∉ R) → d.endMap '' R = R :=
    fun R hR hoff => by
      refine EqOn.image_eq_self fun x hx => d.endMap_of_notMem fun hT' => ?_
      obtain ⟨z, hz, rfl⟩ := d.exists_of_mem_openTube (hR hx) hT'
      exact hoff z hz hx
  obtain ⟨hhand, hdisc, hloop⟩ := d.exists_lowerBody
  refine ⟨fun x => d.endMap (k x), d.lowerPiece, d.upperPiece, {
    isInteriorPoint := fun x hx => ?_
    isEmbedding := ?_
    continuousOn_end := ?_
    union_eq_univ := d.union_pieces
    inter_eq := ?_
    inter_boundary := ⟨d.lowerPiece_inter_boundary, d.upperPiece_inter_boundary⟩
    upper_handlebody := d.exists_upperHandlebody
    lower_handlebody := hhand
    upper_disc := fun j => ?_
    lower_disc := fun i => ?_
    loop_disc := fun s => ?_
    lower_connected := ?_ }⟩
  · refine ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hbd => ?_
    refine d.endMap_notMem_boundary (k x).2 (mt (hcross x).2 hx) ?_
    rw [d.boundary_eq]
    exact hbd
  · exact d.isEmbedding_endMap.comp
      (k.subtype (p := fun x : ↥(C ∩ U) => (x : M) ≠ l 0 1)
        (q := fun y : ↥(C' ∩ U') => (y : M) ≠ d.point 0 1)
        fun x => not_congr (hcross x)).isEmbedding
  · refine (d.continuousOn_endMap_polar hT).congr fun v _ => ?_
    simp only [hk]
  · rw [d.range_markedCircle, ← sdiff_union_of_subset d.discRim_subset, ← d.image_endMap]
    congr 1
    rw [← image_comp_eq k (R := {l 0 1}ᶜ) sdiff_subset fun x => ?_]
    · rfl
    · simp [hcross x, (k x).2]
  · obtain ⟨F, h1, h2, h3, h4⟩ := d.exists_upperDisc j
    refine ⟨F, h1, h2, h3, h4.trans ?_⟩
    rw [image_comp_eq k (hsub hb j) (hkb j), hfix _ (hsub hb j) fun z hz hm => ?_]
    exact d.beta_off j z (mem_ball_zero_iff.2 (by linarith [d.σ_pos])) hm
  · obtain ⟨F, h1, h2, h3, h4⟩ := hdisc i
    refine ⟨F, h1, h2, h3, h4.trans ?_⟩
    rw [image_comp_eq k (hsub ha i) (hka i), hfix _ (hsub ha i) fun z hz hm => ?_]
    rw [← d.isCompressionBody.slab_rim i] at hm
    exact d.point_notMem_slab ⟨zero_le_one, le_rfl⟩ (by linarith [d.σ_le, d.σ_pos]) i
      (image_subset_range _ _ hm)
  · obtain ⟨F, h1, h2, h3, h4⟩ := hloop s
    refine ⟨F, h1, h2, h3, h4.trans ?_⟩
    rw [← d.endMap_loop_union_core, image_comp_eq k (sdiff_subset.trans (hsub hl s)) fun x => ?_]
    simp only [mem_sdiff, mem_singleton_iff, hkl s x, hcross x, d.point_zero_one]
  · have hA : ∀ x : ↥(C ∩ U), (k x : M) ∈ (⋃ i, range (a' i)) ∪ ⋃ s, range (l' s) ↔
        (x : M) ∈ (⋃ i, range (a i)) ∪ ⋃ s, range (l s) := fun x => by
      simp only [mem_union, mem_iUnion, hka, hkl]
    set T : Set ↥(C' ∩ U') := {y | (y : M) ∉ (⋃ i, range (a' i)) ∪ ⋃ s, range (l' s)}
    have hTc : IsConnected T := by
      have himg : Subtype.val '' T =
          (C' ∩ U') \ ((⋃ i, range (a' i)) ∪ ⋃ s, range (l' s)) := by
        ext y
        exact ⟨fun ⟨z, hz, e⟩ => e ▸ ⟨z.2, hz⟩, fun hy => ⟨⟨y, hy.1⟩, hy.2, rfl⟩⟩
      have hc := d.isConnected_sdiff
      rw [← himg] at hc
      exact ⟨hc.nonempty.of_image, IsInducing.subtypeVal.isPreconnected_image.1 hc.isPreconnected⟩
    convert hTc.image (fun y => (k.symm y : M))
      (continuous_subtype_val.comp k.symm.continuous).continuousOn using 1
    ext x
    refine ⟨fun hx => ⟨k ⟨x, hx.1⟩, mt (hA _).1 hx.2, by simp⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact ⟨(k.symm y).2, fun hm => hy (by simpa using (hA _).2 hm)⟩

end FloerTheory.BorderedUniqueness

end FurtherProofs.ImmersedCurves
