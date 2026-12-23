/-
Surgery on graph claspers: that of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Clasper.Assemble.For
import Canon.Bridge.Proofs.Clasper.Models
import Canon.Lemmas.Clasper.SurgeryIndependence
import Canon.Lemmas.Links2.Proofs.FramedSurgery.Result

/-!
# Surgery on graph claspers in the two forms

Surgery on a graph clasper is surgery on its framed link, a relation between oriented 3-manifolds in
both parts of the library: `Canon.GraphClasper.IsSurgery` for the claspers of the proofs, given by charts of a
regular neighbourhood, and `Clasper.GraphClasper.IsSurgeryResult` for the official ones, given by an
atlas of star charts.  This file shows that the results agree.

## Main results

* `Published2.Links.GraphClasper.isSurgery_toOtherClasper_iff`: for an official clasper and the
  clasper of the proofs that any of its atlases gives.
* `Published2.Links.GraphClasper.exists_isSurgery_iff`: every clasper of the proofs has the results
  of an official one with the same constituents.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Published2.Links.GraphClasper

universe u

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type u} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N} {γ : Set M}

/-- Solid tori with a result of surgery are open tubes on the circle, read on `ℝ × ℂ`. -/
theorem exists_solidTorusCover_eq {ι : Type*} {κ : ι → ℝ × ℂ → M}
    (h : Clasper.IsTubeSurgery o κ oN) : ∃ τ : ι → Circle × ℂ → M,
      Canon.IsFramedLinkTubes o.toOther τ ∧ ∀ i, Canon.solidTorusCover (τ i) = κ i := by
  obtain ⟨c, e, L, T, hT, hS⟩ := h
  have hl := T.isFramedLinkTubes_circleTube hS.2.1
  refine ⟨fun i => T.circleTube (e.symm i), ⟨fun i => hl.tube _, fun i j hij =>
    hl.disjoint (e.symm.injective.ne hij), .of_equiv _ e⟩, fun i => funext fun q => ?_⟩
  rw [← congrFun (congrArg κ (e.apply_symm_apply i)) q, ← hT]
  exact T.circleTube_exp _ q.1 q.2

omit [T2Space M] in
/-- Whether a diffeomorphism carries a framed link onto the link of a clasper depends only on the
tubes near their cores. -/
theorem isCarriedLink_congr {o : Canon.ManifoldOrientation (𝓡 3) M} {P : Canon.GraphClasper o}
    {κ : Type*} {Φ : M → M} {e : κ ≃ Fin P.numEdges × Bool} {τ τ' : κ → Circle × ℂ → M}
    (h : P.IsCarriedLink Φ e τ) (hl : Canon.IsFramedLinkTubes o τ')
    (he : ∀ i z w, ‖w‖ ≤ 1 → τ' i (z, w) = τ i (z, w)) : P.IsCarriedLink Φ e τ' where
  link := hl
  core i := by
    rw [← h.core i]
    exact congrArg range (funext fun z => congrArg Φ (he i z 0 (by simp)))
  plane i z := by
    filter_upwards [h.plane i z, Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht h1
    rwa [he i z t (by simpa using h1)]

/-- If a diffeomorphism carries the framed link of an official clasper onto that of a clasper of the
proofs, the two claspers have the same results of surgery. -/
theorem isSurgery_iff_of_isCarriedLink {G : Clasper.GraphClasper o γ}
    {P : Canon.GraphClasper o.toOther} {U : Set M} {τ : Fin G.numEdges × Bool → Circle × ℂ → M}
    (hG : G.IsSurgeryTube U fun i => Canon.solidTorusCover (τ i)) {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hΦ : Canon.IsOrientationPreserving o.toOther o.toOther Φ)
    {e : Fin G.numEdges × Bool ≃ Fin P.numEdges × Bool} (hc : P.IsCarriedLink Φ e τ) :
    P.IsSurgery oN.toOther ↔ G.IsSurgeryResult oN := by
  constructor
  · rintro ⟨ρ, hρ, hs⟩
    exact ⟨U, _, hG, (FramedSurgery.isFramedSurgery_iff_isTubeSurgery hc.link).1
      ((hc.isFramedSurgery_iff hΦ hρ).2 hs)⟩
  · intro hs
    obtain ⟨κ, -, heq, hκ⟩ := hs.exists_isTubeSurgery hG
    obtain ⟨τ', hl, hτ'⟩ := exists_solidTorusCover_eq hκ
    obtain ⟨ρ, hρ, -⟩ := P.exists_canonicalLink
    have hc' : P.IsCarriedLink Φ e τ' := isCarriedLink_congr hc hl fun i z w hw => by
      have h1 := heq i (Complex.arg (z : ℂ)) w hw
      rw [← hτ'] at h1
      simpa only [Canon.solidTorusCover, Circle.exp_arg] using h1
    refine ⟨ρ, hρ, (hc'.isFramedSurgery_iff hΦ hρ).1 ?_⟩
    exact (FramedSurgery.isFramedSurgery_iff_isTubeSurgery hl).2 (by simpa only [hτ'] using hκ)

/-- The standard solid tori of an atlas of star charts are open tubes of a framed link. -/
theorem exists_isFramedLinkTubes {nl nd nn ne : ℕ} {leaf : Fin nl → Set M}
    {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
    {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
    {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
    (h : Clasper.IsAtlas o γ leaf diskLeaf node edge ends twist χ) :
    ∃ τ : Fin ne × Bool → Circle × ℂ → M, Canon.IsFramedLinkTubes o.toOther τ ∧
      ∀ x t w, ‖w‖ ≤ 1 → τ (ends x) (Circle.exp t, w) = χ (Clasper.endConstituent x)
        (Clasper.slotRot (Clasper.endSlot x) (Clasper.stdTube (t, w))) := by
  obtain ⟨c, e, L, T, hT, hTo⟩ := h.exists_tube Clasper.isDiscCompression_discCompress
  have hl := T.isFramedLinkTubes_circleTube (o := o) hTo
  refine ⟨fun i => T.circleTube (e.symm i), ⟨fun i => hl.tube _, fun i j hij =>
    hl.disjoint (e.symm.injective.ne hij), inferInstance⟩, fun x t w hw => ?_⟩
  refine (T.circleTube_exp _ t w).trans ?_
  rw [hT, e.apply_symm_apply, ends.symm_apply_apply]
  exact Clasper.placeTube_of_norm_le_one χ Clasper.isDiscCompression_discCompress x t hw

/-- **The results of surgery on a graph clasper agree.**  Let `G` be an official graph clasper in an
oriented 3-manifold, and `h` any atlas of star charts for it.  An oriented 3-manifold is a result of
surgery on the clasper of the proofs given by `h` exactly when it is one of surgery on `G`. -/
theorem isSurgery_toOtherClasper_iff {G : Clasper.GraphClasper o γ}
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (h : Clasper.IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ) :
    (h.toOtherClasper Clasper.ModelBridge.forthModel).IsSurgery oN.toOther ↔
      G.IsSurgeryResult oN := by
  obtain ⟨τ, hl, hτ⟩ := exists_isFramedLinkTubes h
  obtain ⟨Φ, hΦ, -, -, -, hc⟩ :=
    h.exists_isCarriedLink_toOtherClasper Clasper.ModelBridge.forthModel hl hτ
  exact isSurgery_iff_of_isCarriedLink ⟨ends, twist, χ, h, rfl, hτ⟩ hΦ hc

/-- Every graph clasper of the proofs has the results of surgery of an official one with the same
constituents and the same number of edges. -/
theorem exists_isSurgery_iff (P : Canon.GraphClasper o.toOther) :
    ∃ (G : Clasper.GraphClasper o (∅ : Set M))
      (f : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes ≃ Fin P.numConstituents),
      (∀ c, P.kind (f c) = Clasper.kindOf c) ∧ G.numEdges = P.numEdges ∧
      ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
        [IsManifold (𝓡 3) ∞ N] (oN : Manifold.Orientation (𝓡 3) N),
        P.IsSurgery oN.toOther ↔ G.IsSurgeryResult oN := by
  obtain ⟨ψ, hψ⟩ := Clasper.ModelBridge.exists_backModel_isCarrying
  obtain ⟨nl, nd, nn, f, hf⟩ := Clasper.exists_kindEquiv P.kind
  obtain ⟨τ, D, hD, -, -, hτ, -, hc⟩ := Clasper.ModelBridge.backModel.exists_carriedLink hψ f hf
  exact ⟨Clasper.ModelBridge.backModel.clasper P f hf, f, hf, rfl, fun N _ _ _ oN =>
    isSurgery_iff_of_isCarriedLink
      ⟨_, _, _, Clasper.ModelBridge.backModel.isAtlas_starChart P f hf, rfl, hτ⟩ hD hc⟩

end Published2.Links.GraphClasper
