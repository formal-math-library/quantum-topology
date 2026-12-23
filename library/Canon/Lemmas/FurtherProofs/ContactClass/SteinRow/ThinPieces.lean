/-
Embedded discs and surfaces of a three-manifold have no interior.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FloerAnalysis.MOV.DiscTransfer

/-!
# Thin pieces of a three-manifold

By invariance of domain an embedded piece of the plane and an embedded surface have no interior in a
three-manifold.

## Main results

* `FurtherProofs.ContactClass.interior_range_of_isEmbedding`: pieces of the plane.
* `FurtherProofs.ContactClass.interior_range_of_surface`: surfaces.
* `FurtherProofs.ContactClass.exists_disc_of_closedBall`: a disc as a map of the plane.
-/

open Set Function Topology Metric

noncomputable section

namespace FurtherProofs.ContactClass

section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- An embedded piece of the plane has no interior in a three-manifold. -/
theorem interior_range_of_isEmbedding {A : Set ℂ} {f : A → M} (hf : IsEmbedding f) :
    interior (range f) = ∅ := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [range_eq_empty, interior_empty]
  let g : M → ℂ × ℝ := fun x => (((invFun f x : A) : ℂ), 0)
  have hr : ∀ x ∈ interior (range f), f (invFun f x) = x := fun x hx =>
    invFun_eq (mem_range.1 (interior_subset hx))
  have hg : ContinuousOn g (interior (range f)) := by
    refine (continuous_subtype_val.comp_continuousOn (hf.continuousOn_iff.2 ?_)).prodMk
      continuousOn_const
    exact continuousOn_id.congr hr
  have hi : InjOn g (interior (range f)) := fun x hx y hy h => by
    rw [← hr x hx, ← hr y hy, Subtype.ext (congrArg Prod.fst h)]
  refine eq_empty_of_forall_notMem fun x hx => ?_
  let c := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hopen := Brouwer.isOpen_image_of_injOn_of_finrank_eq (F := ℂ × ℝ) (by simp)
    (c.isOpen_inter_preimage_symm isOpen_interior)
    (hg.comp (c.continuousOn_symm.mono inter_subset_left) fun v hv => hv.2)
    (hi.comp (c.symm.injOn.mono inter_subset_left) fun v hv => hv.2)
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => (((invFun f x : A) : ℂ), t)) ⁻¹'
      ((g ∘ c.symm) '' (c.target ∩ c.symm ⁻¹' interior (range f))) := by
    have hs := mem_chart_source (EuclideanSpace ℝ (Fin 3)) x
    refine ⟨c x, ⟨c.map_source hs, ?_⟩, ?_⟩
    · rwa [mem_preimage, c.left_inv hs]
    · exact congrArg g (c.left_inv hs)
  have h1 : (fun t : ℝ => (((invFun f x : A) : ℂ), t)) ⁻¹'
      ((g ∘ c.symm) '' (c.target ∩ c.symm ⁻¹' interior (range f))) ⊆ {0} := by
    rintro t ⟨v, -, hv⟩
    exact (congrArg Prod.snd hv).symm
  have h2 := (interior_maximal h1 (hopen.preimage (by fun_prop))) h0
  simp at h2

/-- An embedded surface has no interior in a three-manifold. -/
theorem interior_range_of_surface {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {f : S → M}
    (hf : IsEmbedding f) : interior (range f) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨p, rfl⟩ := interior_subset hx
  set c := chartAt ℂ p
  have hg : IsEmbedding fun v : c.target => f (c.toHomeomorphSourceTarget.symm v : c.source) :=
    (hf.comp IsEmbedding.subtypeVal).comp c.toHomeomorphSourceTarget.symm.isEmbedding
  obtain ⟨V, hV, hVc⟩ := hf.isInducing.isOpen_iff.1 c.open_source
  have hsub : interior (range f) ∩ V ⊆
      range fun v : c.target => f (c.toHomeomorphSourceTarget.symm v : c.source) := by
    rintro _ ⟨h1, h2⟩
    obtain ⟨q, rfl⟩ := interior_subset h1
    have hq : q ∈ c.source := hVc ▸ h2
    exact ⟨_, congrArg (fun v : c.source => f v)
      (c.toHomeomorphSourceTarget.symm_apply_apply ⟨q, hq⟩)⟩
  have h := interior_maximal hsub (isOpen_interior.inter hV)
    ⟨hx, show p ∈ f ⁻¹' V from hVc ▸ mem_chart_source ℂ p⟩
  rw [interior_range_of_isEmbedding hg] at h
  exact h

end

/-- A disc as a map of the plane. -/
theorem exists_disc_of_closedBall {M : Type*} [TopologicalSpace M] {A : Set M} {g : Circle → M}
    (h : ∃ D : C(closedBall (0 : ℂ) 1, M), range D ⊆ A ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D z = g u) :
    ∃ d : ℂ → M, ContinuousOn d (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, d z ∈ A) ∧
      ∀ u : Circle, d u = g u := by
  classical
  obtain ⟨D, hD, hDu⟩ := h
  have h0 : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1),
      (if h : z ∈ closedBall (0 : ℂ) 1 then D ⟨z, h⟩ else g 1) = D ⟨z, hz⟩ := fun z hz => dif_pos hz
  refine ⟨fun z => if h : z ∈ closedBall (0 : ℂ) 1 then D ⟨z, h⟩ else g 1, ?_, fun z hz => ?_,
    fun u => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact D.continuous.congr fun z => (h0 z z.2).symm
  · beta_reduce
    rw [h0 z hz]
    exact hD (mem_range_self _)
  · beta_reduce
    rw [h0 u (FloerAnalysis.MOV.circle_mem_closedBall u)]
    exact hDu _ _ rfl

end FurtherProofs.ContactClass

end
