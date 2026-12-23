/-
The discs of a cut ball and parametrisations of their rims.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.SplittingOfCuts

/-!
# Discs along given circles

A face of a cut ball is an embedded disc, and an embedded disc is reparametrised along a given
parametrisation of its rim without changing its image.

## Main results

* `FloerTheory.BorderedUniqueness.exists_faceDisc`: the face as a disc.
* `FloerTheory.BorderedUniqueness.exists_rimChange`: the reparametrisation.
-/

open Set Metric Function Topology BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedUniqueness

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- A face of a cut ball is a disc which meets the surface in its rim. -/
theorem exists_faceDisc {ι : Type*} {U F : Set M} {c : ι → Set M} {G : E3 → M}
    {d : ι × Bool → E2 → E3} (h : IsBallCut U F c G d) (i : ι) :
    ∃ D : closedBall (0 : E2) 1 → M, IsEmbedding D ∧
      range D = G '' (d (i, true) '' closedBall 0 1) ∧ range D ⊆ U ∧
      (∀ z, D z ∈ F ↔ ‖(z : E2)‖ = 1) ∧ D '' {z | ‖(z : E2)‖ = 1} = c i := by
  set D : closedBall (0 : E2) 1 → M := fun z => G (d (i, true) z) with hD
  have hr : range D = G '' (d (i, true) '' closedBall 0 1) := by
    rw [image_image, image_eq_range]
  have hF : ∀ z, D z ∈ F ↔ ‖(z : E2)‖ = 1 := fun z =>
    ⟨fun hz => mem_sphere_zero_iff_norm.1 (h.mem_sphere_of_disc_mem z.2 hz),
      fun hz => (h.apply_rim_mem _ (mem_sphere_zero_iff_norm.2 hz)).1⟩
  have hc : D '' {z | ‖(z : E2)‖ = 1} = c i := by
    rw [← h.rim_eq (i, true), image_image]
    exact Subset.antisymm (image_subset_iff.2 fun z hz =>
        ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩)
      (image_subset_iff.2 fun z hz =>
        ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩)
  refine ⟨D, ?_, hr, ?_, hF, hc⟩
  · refine ((h.continuousOn_map.comp_continuous (h.continuousOn_disc _).domRestrict fun z =>
      h.disc_mem_closedBall _ z.2).isClosedEmbedding fun z w he => ?_).isEmbedding
    have hd : ∀ {v : E2}, v ∈ closedBall (0 : E2) 1 → d (i, true) v ∈ closedBall (0 : E3) 1 :=
      h.disc_mem_closedBall (i, true)
    rcases h.eq_or_of_apply_eq (hd z.2) (hd w.2) he with e | ⟨j, b, v, hv, e1, e2⟩
    · exact Subtype.ext (h.disc_injective z.2 w.2 e).2
    · exact Subtype.ext
        ((h.disc_injective z.2 hv e1).2.trans (h.disc_injective w.2 hv e2).2.symm)
  · rw [hr, ← h.image_eq]
    exact image_mono (image_subset_iff.2 fun z hz => h.disc_mem_closedBall _ hz)

omit [T2Space M] in
/-- **A disc reparametrised along a parametrisation of its rim.** -/
theorem exists_rimChange {D : closedBall (0 : E2) 1 → M} (hD : IsEmbedding D) {γ : Circle → M}
    (hγ : IsEmbedding γ) (hr : D '' {z | ‖(z : E2)‖ = 1} = range γ) :
    ∃ ρ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : E2) 1, (∀ z, ‖(ρ z : E2)‖ = ‖(z : ℂ)‖) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D (ρ z) = γ u := by
  let L := Complex.orthonormalBasisOneI.repr
  have hrim : ∀ v : sphere (0 : ℂ) 1, ∃ p : sphere (0 : ℂ) 1, ∀ hp,
      D ⟨L p, hp⟩ = γ ⟨v, v.2⟩ := fun v => by
    obtain ⟨z, hz, he⟩ := hr.ge (mem_range_self (f := γ) ⟨v, v.2⟩)
    refine ⟨⟨L.symm z, mem_sphere_zero_iff_norm.2 ((L.symm.norm_map _).trans hz)⟩, fun hp => ?_⟩
    rw [← he]
    exact congrArg D (Subtype.ext (L.apply_symm_apply _))
  choose f hf using hrim
  have hmem : ∀ p : sphere (0 : ℂ) 1, L p ∈ closedBall (0 : E2) 1 := fun p =>
    mem_closedBall_zero_iff.2
      ((L.norm_map _).trans (mem_sphere_zero_iff_norm.1 p.2)).le
  have hfi : Injective f := fun v w he => by
    have hv := hf v (hmem _)
    have hw := hf w (hmem _)
    simp only [he] at hv
    exact Subtype.ext (congrArg Subtype.val (hγ.injective (hv.symm.trans hw) : _) :)
  have hfs : Surjective f := fun p => by
    obtain ⟨u, hu⟩ := hr.le ⟨⟨L p, hmem p⟩, (L.norm_map _).trans
      (mem_sphere_zero_iff_norm.1 p.2), rfl⟩
    refine ⟨⟨u, mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)⟩, Subtype.ext (L.injective ?_)⟩
    exact congrArg Subtype.val (hD.injective
      ((hf ⟨u, mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)⟩ (hmem _)).trans hu) :)
  have hfc : Continuous f := by
    have h1 : IsEmbedding fun p : sphere (0 : ℂ) 1 => D ⟨L p, hmem p⟩ :=
      hD.comp ((L.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ hmem)
    rw [h1.continuous_iff]
    exact (hγ.continuous.comp (continuous_subtype_val.subtype_mk _)).congr fun v =>
      (hf v (hmem _)).symm
  let φ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfi, hfs⟩) hfc
  let ρ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : E2) 1 :=
    ((Port.radialHomeomorph φ).trans L.toHomeomorph).subtype fun z => by simp
  have hρ : ∀ z, (ρ z : E2) = L (Port.radialHomeomorph φ (z : ℂ)) := fun z => rfl
  refine ⟨ρ, fun z => ?_, fun z u hzu => ?_⟩
  · rw [hρ, L.norm_map]
    exact Port.norm_radialHomeomorph φ _
  · rw [← show D ⟨L (f ⟨u, mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)⟩), hmem _⟩ = γ u from
      hf _ (hmem _)]
    refine congrArg D (Subtype.ext ?_)
    rw [hρ, hzu]
    exact congrArg L (Port.radialHomeomorph_coe φ ⟨u, mem_sphere_zero_iff_norm.2
      (Circle.norm_coe u)⟩)

end FloerTheory.BorderedUniqueness

end
