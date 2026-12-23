/-
The triple of a tube frame is placed at a side of the surgered manifold.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StronglyAdmissibleInvariant
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingKnot
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.Basic
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.DualFilling
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Proofs.ParallelFilling
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Triple

/-!
# The placed triple of a frame

A tube frame on a mirrored tube that is wider than the given one has its surface off the knot, so
the surface lies in the surgered manifold as well.  There the lower circles and the wound family are
a diagram, and in the manifold of the knot the lower circles and the cores are one, both for the
opposite orientations.  So the triple of the frame is placed at the exterior of the tube with
tunnels.

## Main result

* `FurtherProofs.ContactClass.isTurnedTriple_wound`
-/

open Set Filter Function Topology HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
open Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T T' : Knot.Tube K}
  {t : ℕ} {φ : Fin t → E3 → X.carrier}

/-- A narrower tube is off the exterior of a wider one with tunnels. -/
theorem disjoint_closedTube_tunnelExterior {v : ℂ} (hv : 1 < ‖v‖)
    (hT : ∀ s w, T' 0 (s, w) = T 0 (s, v * starRingEnd ℂ w)) :
    Disjoint T.closedTube (tunnelExterior T' φ) := by
  refine disjoint_left.2 fun y hy hy' => ?_
  have hv0 : v ≠ 0 := norm_pos_iff.1 (one_pos.trans hv)
  obtain ⟨⟨s, w⟩, hw, rfl⟩ := T.mem_closedTube_iff_one.1 hy
  have h1 : T 0 (s, w) = T' 0 (s, starRingEnd ℂ (w / v)) := by
    rw [hT, Complex.conj_conj, mul_div_cancel₀ _ hv0]
  have h2 : T 0 (s, w) ∈ T'.openTube := by
    rw [h1, T'.apply_mem_openTube_iff, RCLike.norm_conj, norm_div, div_lt_one (one_pos.trans hv)]
    exact hw.trans_lt hv
  obtain ⟨x, hx, hx'⟩ := mem_closure_iff.1 hy' _ T'.isOpen_openTube h2
  exact hx' (Or.inl (T'.closedTube_eq ▸ Or.inl hx))

variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Z] [IsManifold (𝓡 2) ∞ Z]
  {oZ : Manifold.Orientation (𝓡 2) Z} {C : Z × ℝ → X.carrier}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ Z} {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ δ : ℝ} {σ : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {w : S}

/-- **The diagram of the surgered manifold** on the surface of a tube frame: the lower circles and
the wound family, with any basepoint off them. -/
theorem isComplexHeegaardDiagram_wound (E : DualTube X X₀ T) {v : ℂ} (hv : v ≠ 0)
    (hT : ∀ s w, T' 0 (s, w) = T 0 (s, v * starRingEnd ℂ w))
    (W : IsTubeFrame T' φ (level C ∘ Φ) F a₀ δ₀ σ)
    (h : SurfaceCollar (-X.orientation) T' φ oZ C) (hφ : IsTunnelCharts T'.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T' φ))
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oZ Φ) (hf : F.IsWoundProfile δ f) (hf0 : ∀ x, δ ≤ |x| → f x = 0)
    (hw : w ∉ circleSet F.lower ∪ circleSet (F.wound f)) :
    IsComplexHeegaardDiagram (-X₀.orientation) (t + 1) 1 (E.toBase ⁻¹' tunnelExterior T' φ)
      (E.toBase ⁻¹' tunnelBody T' φ) (fun i => (E.toBase.symm ∘ level C ∘ Φ) ∘ F.lower i)
      (fun j => (E.toBase.symm ∘ level C ∘ Φ) ∘ F.wound f j)
      (fun _ => (E.toBase.symm ∘ level C ∘ Φ) w) (E.toBase.symm ∘ level C ∘ Φ) := by
  obtain ⟨Fl, hFl⟩ := exists_dualFilling E hv hT
  have h1 := (W.isSmoothDiagram_wound h hφ hH Fl hf hf0 hw).isComplexHeegaardDiagram hoS hΦ
  have hC : Fl.extend ∘ C = E.toBase.symm ∘ C := funext fun z => hFl _ (h.mem_complement z)
  have hlow : Fl.lowerBody φ = E.toBase ⁻¹' tunnelExterior T' φ :=
    (image_congr fun y hy => hFl y (tunnelExterior_subset_complement hy)).trans
      (E.toBase.image_symm_eq_preimage _)
  have hup : Fl.upperBody φ = E.toBase ⁻¹' tunnelBody T' φ := by
    rw [← compl_inj_iff, Fl.compl_upperBody hφ, ← preimage_compl, ← E.toBase.image_symm_eq_preimage]
    exact image_congr fun y hy => hFl y (tunnelExterior_subset_complement (subset_closure hy))
  have hb : level (E.toBase.symm ∘ C) ∘ ![Φ w] = fun _ => (E.toBase.symm ∘ level C ∘ Φ) w :=
    funext fun m => by rw [Subsingleton.elim m 0]; rfl
  rw [hC, hlow, hup, hb] at h1
  exact h1

/-- **The triple of a tube frame is placed** at the exterior of the tube with tunnels, and this is
a side of both manifolds. -/
theorem isTurnedTriple_wound [Nonempty S] (E : DualTube X X₀ T) {v : ℂ} (hv : 1 < ‖v‖)
    (hT : ∀ s w, T' 0 (s, w) = T 0 (s, v * starRingEnd ℂ w))
    (W : IsTubeFrame T' φ (level C ∘ Φ) F a₀ δ₀ σ)
    (h : SurfaceCollar (-X.orientation) T' φ oZ C)
    (ho : T'.PreservesOrientation (-X.orientation)) (hφ : IsTunnelCharts T'.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T' φ))
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oZ Φ) (hf : F.IsWoundProfile δ f) (hf0 : ∀ x, δ ≤ |x| → f x = 0)
    (hw : w ∉ circleSet F.lower ∪ circleSet (F.wound f) ∪ circleSet F.core)
    (hadm : (hf.triple hw).IsAdmissible) :
    IsTurnedTriple E (hf.triple hw) (E.toBase ⁻¹' (tunnelBody T' φ)ᶜ)
        (E.toBase.symm ∘ level C ∘ Φ) ∧
      MOV.IsSide (M := (reversed X₀).toClosed) (E.toBase ⁻¹' (tunnelBody T' φ)ᶜ) ∧
      MOV.IsSide (M := (reversed X).toClosed) (tunnelBody T' φ)ᶜ := by
  have hw' := hw
  simp only [mem_union, not_or] at hw'
  have h1 := isComplexHeegaardDiagram_wound E (norm_pos_iff.1 (one_pos.trans hv)) hT W h hφ hH hoS
    hΦ hf hf0 (w := w) fun hm => hm.elim hw'.1.1 hw'.1.2
  have h2 : IsComplexHeegaardDiagram (-X.orientation) (t + 1) 1 (tunnelExterior T' φ)
      (tunnelBody T' φ) (fun i => (level C ∘ Φ) ∘ F.lower i) (fun j => (level C ∘ Φ) ∘ F.core j)
      (fun _ => (level C ∘ Φ) w) (level C ∘ Φ) := by
    have hb : level C ∘ ![Φ w] = fun _ => (level C ∘ Φ) w :=
      funext fun m => by rw [Subsingleton.elim m 0]; rfl
    exact hb ▸ (W.isSmoothDiagram_core h ho hφ hH (p := w)
      fun hm => hm.elim hw'.1.1 hw'.2).isComplexHeegaardDiagram hoS hΦ
  have e1 := MOV.interior_fst_eq h1.complexStructure.isHeegaardSplitting
  have e2 := MOV.interior_fst_eq h2.complexStructure.isHeegaardSplitting
  have c1 := (MOV.closure_interior_fst (M := (reversed X₀).toClosed)
    h1.complexStructure.isHeegaardSplitting).1
  rw [e1] at c1
  rw [← preimage_compl] at e1 c1
  have p1 := (MOV.Stage.ofDiagram (M := (reversed X₀).toClosed)
    (D := (hf.triple hw).pair 0 1 (by decide)) rfl h1).placed
  have p2 : ∀ (V : Set X.carrier) (ι : S → X.carrier), V = interior (tunnelExterior T' φ) →
      ι = level C ∘ Φ → MOV.IsPlaced (M := (reversed X).toClosed)
        ((hf.triple hw).pair 0 2 (by decide)) ∅ V ι := by
    rintro _ _ rfl rfl
    exact (MOV.Stage.ofDiagram (M := (reversed X).toClosed)
      (D := (hf.triple hw).pair 0 2 (by decide)) rfl h2).placed
  have s1 := MOV.Stage.isSide_ofDiagram (M := (reversed X₀).toClosed)
    (D := (hf.triple hw).pair 0 1 (by decide)) rfl h1
  have s2 := MOV.Stage.isSide_ofDiagram (M := (reversed X).toClosed)
    (D := (hf.triple hw).pair 0 2 (by decide)) rfl h2
  refine ⟨⟨rfl, hadm, ?_, e1 ▸ p1, ?_⟩, e1 ▸ s1, e2 ▸ s2⟩
  · rw [c1]
    exact disjoint_left.2 fun y hy hy' => disjoint_left.1 (disjoint_closedTube_tunnelExterior hv hT)
      ((E.toBase_mem_closedTube_iff y).2 hy) hy'
  · exact p2 _ _ ((image_preimage_eq _ E.toBase.surjective).trans e2.symm)
      (funext fun x => E.toBase.apply_symm_apply _)

end FurtherProofs.ContactClass

end
