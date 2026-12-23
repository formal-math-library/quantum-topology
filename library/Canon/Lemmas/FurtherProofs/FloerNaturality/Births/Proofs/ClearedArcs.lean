/-
Sets without interior, moved off the arc of a dual circle.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ArcTube
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutInduces
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DiffeoLoops

/-!
# Sets moved off the arc of a dual circle

A dual circle is an arc on the surface after surgery. A compact part of a disc is pushed into a
small ball, so a closed set without interior is moved off the arc by a diffeomorphism that is
isotopic to the identity off the basepoint.

## Main results

* `FurtherProofs.FloerNaturality.Cut.Dual.exists_diffeo_disjoint_arc`.
-/

noncomputable section

open Set Function Metric Canon
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface}

/-- A closed set without interior is moved off a bounded part of a disc that misses the
basepoint. -/
theorem BasedSurface.exists_diffeo_disjoint {T : EuclideanSpace ℝ (Fin 2) → F}
    (hT : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ T) (hi : Injective T) (hw : F.point ∉ range T)
    {C : Set F} (hC : IsClosed C) (hd : Dense Cᶜ) (R : ℝ) :
    ∃ k : Diffeo F F, k.loops = MonoidHom.id _ ∧ Disjoint (k '' C) (T '' closedBall 0 R) := by
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hd.inter_open_nonempty _ hT.isOpen_range (range_nonempty T)
  let T' : EuclideanSpace ℝ (Fin 2) → F := fun u => T (v + u)
  let τ : EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) :=
    { toEquiv := Equiv.addLeft v
      contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
  have hT' : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ T' := hT.comp τ.isLocalDiffeomorph
  have hi' : Injective T' := fun u u' h => add_left_cancel (hi h)
  obtain ⟨ε, hε, hεC⟩ := Metric.isOpen_iff.1 (hC.isOpen_compl.preimage hT'.contMDiff.continuous) 0
    (show T (v + 0) ∉ C by rwa [add_zero])
  set R' : ℝ := |R| + ‖v‖ + 1
  have hR' : 0 < R' := by positivity
  let δ : ℝ := ε / (2 * R')
  have hδ : 0 < δ := by positivity
  obtain ⟨G, hG, hGR⟩ := LocalDiffeotopy.mem_extendableMaps_of_det_pos
    (A := δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (by
      simp [hδ]) R'
  obtain ⟨k, hk, hkt⟩ := BasedSurface.exists_diffeo_of_isIsotopicToIdIn
    (isIsotopicToIdIn_extendById_of_supported hT' hi' subset_rfl hG) fun ⟨u, hu⟩ => hw ⟨_, hu⟩
  refine ⟨k.symm, ?_, disjoint_left.2 ?_⟩
  · have h := k.loops_symm_comp
    rwa [Diffeo.loops_of_isTrivial hkt, MonoidHom.comp_id] at h
  · rintro _ ⟨x, hx, rfl⟩ ⟨u, hu, hux⟩
    have h1 : k (T u) = x := by
      rw [hux]
      exact k.toDiffeomorph.apply_symm_apply x
    have h2 : k (T' (u - v)) = T' (G (u - v)) := by
      rw [hk, extendById_apply hi']
    have h3 : u - v ∈ closedBall 0 R' := by
      rw [mem_closedBall_zero_iff] at hu ⊢
      calc ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le _ _
        _ ≤ R' := by linarith [le_abs_self R]
    have h4 : T' (G (u - v)) = x := by
      rw [← h2, ← h1]
      simp [T']
    refine hεC (a := G (u - v)) ?_ (h4 ▸ hx)
    rw [hGR _ h3]
    rw [mem_closedBall_zero_iff] at h3
    rw [mem_ball_zero_iff, smul_apply, norm_smul, Real.norm_of_nonneg hδ.le]
    calc δ * ‖u - v‖ ≤ δ * R' := by gcongr
      _ = ε / 2 := by
        simp only [δ]
        field_simp
      _ < ε := half_lt_self hε

/-- **A closed set without interior is moved off the arc of a dual circle** by a diffeomorphism that
does nothing on loops. -/
theorem Cut.Dual.exists_diffeo_disjoint_arc {K : Cut F} (e : K.Dual) {C : Set K.base}
    (hC : IsClosed C) (hd : Dense Cᶜ) :
    ∃ k : Diffeo K.base K.base, k.loops = MonoidHom.id _ ∧ Disjoint (k '' C) e.arc := by
  obtain ⟨g, h, e', hK, -, hh, hge, he'⟩ := e.exists_isStraight
  have hhw : h.IsTrivial := by
    obtain ⟨A, B, hA, hB, hBA, hAB, hP, h0, h1⟩ := hh
    exact ⟨A, B, hA, hB, hBA, hAB, fun t p hp => hP t p (.inl hp), h0, h1⟩
  have hhc : ∀ x ∈ K.cap.centres, h x = x := by
    obtain ⟨A, B, hA, hB, hBA, hAB, hP, h0, h1⟩ := hh
    exact fun x hx => (h1 x).symm.trans (hP 1 x (.inr hx))
  have harc : ∀ x ∈ e.arc, h x ∈ e'.arc := by
    rintro x (hx | ⟨y, ⟨hy, hyK⟩, rfl⟩)
    · rw [hhc x hx]
      exact .inl hx
    · rw [hK.apply_toFun y hyK]
      refine .inr (mem_image_of_mem _ ⟨hge ▸ mem_image_of_mem g hy, fun h => hyK ?_⟩)
      rw [← hK.image_curve] at h
      obtain ⟨z, hz, hzy⟩ := h
      exact g.toDiffeomorph.injective hzy ▸ hz
  have hwe : K.base.point ∉ e'.arc := by
    rintro (h | ⟨x, ⟨hx, hxK⟩, h⟩)
    · exact K.cap.mapsTo_toFun K.notMem h
    · exact e'.notMem (K.cap.leftInvOn.injOn hxK K.notMem h ▸ hx)
  obtain ⟨T, hT, hTi, hTO, hTe, -⟩ := Cut.Dual.exists_tube he' isOpen_compl_singleton
    (O := {K.base.point}ᶜ) fun x hx h => hwe (mem_singleton_iff.1 h ▸ hx)
  let H := h.toDiffeomorph.toHomeomorph
  obtain ⟨k, hk, hkC⟩ := BasedSurface.exists_diffeo_disjoint hT hTi (fun h => hTO h rfl)
    (C := h '' C) (H.isClosedMap _ hC) (by
      have h1 : (h '' C)ᶜ = h '' Cᶜ := (image_compl_eq h.toDiffeomorph.bijective).symm
      rw [h1]
      exact H.surjective.denseRange.dense_image H.continuous hd) 1
  refine ⟨h.trans (k.trans h.symm), ?_, disjoint_left.2 ?_⟩
  · have h1 := h.loops_symm_comp
    rw [Diffeo.loops_of_isTrivial hhw, MonoidHom.comp_id] at h1
    rw [Diffeo.loops_trans, Diffeo.loops_trans, h1, hk, Diffeo.loops_of_isTrivial hhw]
    rfl
  · rintro _ ⟨x, hx, rfl⟩ hxe
    have h1 : h ((h.trans (k.trans h.symm)) x) = k (h x) := h.toDiffeomorph.apply_symm_apply _
    refine disjoint_left.1 hkC (mem_image_of_mem k (mem_image_of_mem h hx)) ?_
    have h2 := harc _ hxe
    rw [h1, ← hTe] at h2
    refine image_mono ?_ h2
    rintro v ⟨⟨hv, hv'⟩, hv1⟩
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, hv1]
    simpa [Real.sqrt_sq_eq_abs] using abs_le.2 ⟨hv, hv'⟩

end FurtherProofs.FloerNaturality

end
