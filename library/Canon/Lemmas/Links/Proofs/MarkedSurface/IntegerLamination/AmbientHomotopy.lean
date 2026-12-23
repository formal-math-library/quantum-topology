import Canon.Bridge.Proofs.MullerSkein.Bracelet.Homotopic.Isotopy
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Links.Proofs.MarkedSurface.IntegerLamination.InnerHomotopy
import Canon.Lemmas.Links.Proofs.MarkedSurface.IntegerLamination.Reverse

/-!
# The homotopy of an isotopic arc

An isotopy of a marked surface which fixes the marked points and carries one simple arc to another
moves the first through simple arcs to a parametrisation of the second. The parameters are changed
on the way, so that the second arc is reached with its own parametrisation, or run backwards.

## Main statements

* `Published.Links.IntegerLamination.exists_isInnerHomotopy`
-/

open Set Topology
open scoped Manifold ContDiff

namespace Published.Links.IntegerLamination

open Canon Canon.MarkedSurface

variable {M : Canon.MarkedSurface}

/-- An isotopy which carries a simple arc to another gives a homotopy through simple arcs to a
diagram which consists of the second, perhaps run backwards. -/
theorem exists_isInnerHomotopy {D D' : CurveDiagram M} {i : Fin D.numCurves}
    {i' : Fin D'.numCurves} (hDi : IsSingleArc D i) (hDi' : IsSingleArc D' i')
    (h : _root_.MarkedSurface.AmbientIsotopic (M.marked : Set M.carrier) D.image D'.image) :
    ∃ (E : CurveDiagram M) (k : Fin E.numCurves) (H : ℝ × ℝ → M.carrier), IsSingleArc E k ∧
      E.image = D'.image ∧ (∃ a, ∀ t, E.curve k t = D'.curve i' (orient a t)) ∧
      IsInnerHomotopy (D.curve i) (E.curve k) H ∧
      ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun t ↦ H (s, t)) (Ioo 0 1) := by
  have hi := hDi.isArc
  have hi' := hDi'.isArc
  have hD := hDi.isIrreducible.1
  have hD' := hDi'.isIrreducible
  obtain ⟨g, hg, hg0, hgM, himg⟩ := h
  have hgm : ∀ l x, g l x ∈ M.marked ↔ x ∈ M.marked := fun l x ↦ by
    refine ⟨fun hx ↦ ?_, fun hx ↦ by rwa [hgM l x hx]⟩
    rwa [← (g l).injective (hgM l _ hx)]
  rw [hDi.image_eq, hDi'.image_eq] at himg
  have hfree : ∀ l, ∀ x ∈ M.freePoints, g l x ∈ M.freePoints := fun l x hx ↦
    ⟨(Brouwer.isInteriorPoint_iff_of_isOpenEmbedding (𝓡∂ 2) (𝓡∂ 2) (g l).isOpenEmbedding x).2 hx.1,
      fun h ↦ hx.2 ((hgm l x).1 h)⟩
  obtain ⟨hinj, himgI⟩ := hD.injOn_and_image_diff hi
  obtain ⟨hinj', himgI'⟩ := hD'.1.injOn_and_image_diff hi'
  have hdom : ∀ {E : CurveDiagram M} {j : Fin E.numCurves}, E.isArc j = true →
      ContinuousOn (E.curve j) (Icc 0 1) := fun {E j} hj ↦ by
    have h := E.isTransverse.continuousOn j
    rwa [hj] at h
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, D.curve i t ∈ M.freePoints := fun t ht ↦
    D.isTransverse.mem_freePoints (by rwa [hi])
  have hend : ∀ b, D.curve i (endParam b) ∈ M.marked := D.isTransverse.end_mem_marked hi
  have hdiff : g 1 '' (D.component i \ (M.marked : Set M.carrier)) =
      D'.component i' \ (M.marked : Set M.carrier) := by
    rw [← himg, image_sdiff (g 1).injective]
    congr 1
    exact Subset.antisymm (image_subset_iff.2 fun x hx ↦ (hgm 1 x).2 hx)
      fun x hx ↦ ⟨x, hx, hgM 1 x hx⟩
  obtain ⟨r, hr, hrm, hrI, hri, hre, hrσ⟩ := IdealArc.exists_reparam
    (M := (M.marked : Set M.carrier)) (p := fun u ↦ g 1 (D.curve i u)) (q := D'.curve i')
    ((g 1).continuous.comp_continuousOn (hdom hi)) ((g 1).injective.comp_injOn hinj)
    ((hgm 1 _).2 (hend false)) ((hgm 1 _).2 (hend true)) (hdom hi') hinj'
    (fun u hu hm ↦ (hpt u hu).2 ((hgm 1 _).1 hm))
    (by rw [← himgI', ← hdiff, himgI, image_image])
  -- the direction of the second arc
  obtain ⟨a, hmI, hmI', hm0, hm1, E, k, hE, hEi, hEc⟩ : ∃ a,
      BijOn (orient a) (Icc 0 1) (Icc 0 1) ∧ BijOn (orient a) (Ioo 0 1) (Ioo 0 1) ∧
      r (orient a 0) = 0 ∧ r (orient a 1) = 1 ∧
      ∃ (E : CurveDiagram M) (k : Fin E.numCurves), IsSingleArc E k ∧ E.image = D'.image ∧
        ∀ t, E.curve k t = D'.curve i' (orient a t) := by
    rcases hre with ⟨h0, h0'⟩ | ⟨h0, h0'⟩
    · exact ⟨true, bijOn_id _, bijOn_id _, h0, h0', D', i', hDi', rfl, fun _ ↦ rfl⟩
    · have hs : IsTransverseMulticurve M (fun _ : Fin 1 ↦ true) fun _ ↦ D'.curve i' := by
        have h := (D'.single i').isTransverse
        simp only [CurveDiagram.single, hi'] at h
        exact h
      have hmI : BijOn (fun t : ℝ ↦ 1 - t) (Icc 0 1) (Icc 0 1) := by
        refine ⟨fun t ht ↦ ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩, fun _ _ _ _ h ↦
          sub_right_injective h, fun t ht ↦ ⟨1 - t, ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩, ?_⟩⟩
        exact sub_sub_cancel 1 t
      have hmI' : BijOn (fun t : ℝ ↦ 1 - t) (Ioo 0 1) (Ioo 0 1) := by
        refine ⟨fun t ht ↦ ⟨sub_pos.2 ht.2, sub_lt_self _ ht.1⟩, fun _ _ _ _ h ↦
          sub_right_injective h, fun t ht ↦ ⟨1 - t, ⟨sub_pos.2 ht.2, sub_lt_self _ ht.1⟩, ?_⟩⟩
        exact sub_sub_cancel 1 t
      let E : CurveDiagram M := ⟨1, fun _ ↦ true, _, isTransverseMulticurve_reverse hs⟩
      have hEc : ∀ k, E.component k = D'.component i' := fun k ↦ by
        rw [CurveDiagram.component, CurveDiagram.component, hi']
        exact (image_image (D'.curve i') (fun t : ℝ ↦ 1 - t) (Icc 0 1)).symm.trans
          (congrArg _ hmI.image_eq)
      have hE1 : ∀ j : Fin E.numCurves, j = 0 := fun j ↦ Subsingleton.elim (α := Fin 1) j 0
      refine ⟨false, hmI, hmI', ?_, ?_, E, 0, ⟨hE1, rfl, fun p q s hs t ht e ↦ ?_, fun k hk ↦ ?_⟩,
        ?_, fun _ ↦ rfl⟩
      · simpa using h0'
      · simpa using h0
      · obtain ⟨-, k, hk⟩ := hD'.1 i' i' (1 - s) (by rw [hi']; exact hmI'.mapsTo hs) (1 - t)
          (by rw [hi']; exact hmI'.mapsTo ht) e
        exact ⟨Subsingleton.elim (α := Fin 1) p q, -k, by push_cast; linarith⟩
      · rw [hEc k] at hk
        refine hD'.2 i' ?_
        rw [hi']
        exact hk
      · rw [hDi'.image_eq, ← hEc 0]
        exact Subset.antisymm (iUnion_subset fun j ↦ by rw [hE1 j]) (subset_iUnion E.component 0)
  -- the change of parameters
  let ρ : ℝ → ℝ := r ∘ orient a
  have hρ : ContinuousOn ρ (Icc 0 1) :=
    hr.comp (contDiff_orient a).continuous.continuousOn hmI.mapsTo
  have hρI : MapsTo ρ (Ioo 0 1) (Ioo 0 1) := fun t ht ↦ hrI ▸ mem_image_of_mem r (hmI'.mapsTo ht)
  have hρm : StrictMonoOn ρ (Icc 0 1) := by
    refine hρ.strictMonoOn_of_injOn_Icc zero_le_one (by simp [ρ, hm0, hm1]) fun s hs t ht e ↦ ?_
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs' <;>
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · rfl
    · exact absurd e (by simp [ρ, hm0, hm1])
    · exact absurd ((hm0.symm.trans e).symm) (hρI ht').1.ne'
    · exact absurd e (by simp [ρ, hm0, hm1])
    · rfl
    · exact absurd ((hm1.symm.trans e).symm) (hρI ht').2.ne
    · exact absurd (e.trans hm0) (hρI hs').1.ne'
    · exact absurd (e.trans hm1) (hρI hs').2.ne
    · exact hmI.injOn hs ht (hri (hmI'.mapsTo hs') (hmI'.mapsTo ht') e)
  -- the homotopy
  let w : ℝ × ℝ → ℝ := fun q ↦ (1 - q.1) * q.2 + q.1 * ρ q.2
  have hw : ∀ s ∈ Icc (0 : ℝ) 1, StrictMonoOn (fun t ↦ w (s, t)) (Icc 0 1) := by
    intro s hs t ht u hu h
    have h2 := hρm ht hu h
    rcases hs.1.eq_or_lt with rfl | h0
    · simpa [w] using h
    · have := mul_lt_mul_of_pos_left h2 h0
      have := mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 hs.2)
      simp only [w]
      linarith
  have hwI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, w (s, t) ∈ Ioo (0 : ℝ) 1 := fun s hs t ht ↦
    (convex_Ioo (0 : ℝ) 1) ht (hρI ht) (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
  have hwc : ContinuousOn w (Icc 0 1 ×ˢ Icc 0 1) :=
    ((continuous_const.sub continuous_fst).mul continuous_snd).continuousOn.add
      (continuousOn_fst.mul (hρ.comp continuousOn_snd fun q hq ↦ hq.2))
  have hρI' : MapsTo ρ (Icc 0 1) (Icc 0 1) := fun t ht ↦ hrm (hmI.mapsTo ht)
  have hwI' : MapsTo w (Icc 0 1 ×ˢ Icc 0 1) (Icc 0 1) := fun q hq ↦
    (convex_Icc (0 : ℝ) 1) hq.2 (hρI' hq.2) (sub_nonneg.2 hq.1.2) hq.1.1 (sub_add_cancel 1 q.1)
  refine ⟨E, k, fun q ↦ g (projIcc 0 1 zero_le_one q.1) (D.curve i (w q)), hE, hEi, ⟨a, hEc⟩,
    ⟨?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun s hs b ↦ ?_, fun s hs t ht ↦ ?_⟩,
    fun s hs t ht u hu e ↦ ?_⟩
  · exact hg.comp_continuousOn (((continuous_projIcc (h := zero_le_one' ℝ)).comp
      continuous_fst).continuousOn.prodMk ((hdom hi).comp hwc hwI'))
  · have : w (0, t) = t := by simp [w]
    simp only [this, projIcc_left]
    exact congrArg (fun e : M.carrier ≃ₜ M.carrier ↦ e (D.curve i t)) hg0
  · have : w (1, t) = r (orient a t) := by simp [w, ρ]
    simp only [this, projIcc_right]
    exact (hrσ _ (hmI.mapsTo ht)).trans (hEc t).symm
  · have : w (s, endParam b) = endParam b := by
      cases b
      · simp [w, endParam, ρ, hm0]
      · simp [w, endParam, ρ, hm1]
    simp only [this]
    exact hgM _ _ (hend b)
  · exact hfree _ _ (hpt _ (hwI s hs t ht))
  · exact (hw s hs).injOn (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hu)
      (hinj (hwI s hs t ht) (hwI s hs u hu) ((g _).injective e))

end Published.Links.IntegerLamination
