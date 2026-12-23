/-
Topological curves of a smooth marked surface are isotopic to smooth ones.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.MarkedSkein.SmoothModel.Parametrisation
import Canon.Bridge.Proofs.MarkedSkein.SmoothModel.StraightModel
import Canon.Lemmas.Links2.Proofs.MarkedSurface.SmoothPoints
import Canon.Lemmas.MarkedSurface.IrreducibleDiagrams

/-!
# Topological curves are isotopic to smooth curves

On a marked surface with a smooth structure every connected irreducible curve, given by topological
charts only, is ambient isotopic to the image of a smooth curve without crossings.

## Main results

* `Published2.Links.SmoothPoints.exists_curveDiagram_ambientIsotopic`.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff unitInterval

namespace Published2.Links.SmoothPoints

open Canon (IsIsotopicToIdRel)

/-- The end of an isotopy which fixes a set carries any set to an ambient isotopic one, also after a
homeomorphism. -/
theorem ambientIsotopic_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    {A : Set X} {e : X ≃ₜ X} (he : IsIsotopicToIdRel A e) (K : Set X) :
    _root_.MarkedSurface.AmbientIsotopic (h '' A) (h '' K) (h '' (e '' K)) := by
  obtain ⟨F, hF, hF0, hF1, hFA⟩ := he
  have hFs : ∀ p, (F.symm p).1 = p.1 := fun p => by conv_rhs => rw [← F.apply_symm_apply p, hF]
  let G : I → X ≃ₜ X := fun t =>
    { toFun := fun x => (F (t, x)).2
      invFun := fun x => (F.symm (t, x)).2
      left_inv := fun x => by
        show (F.symm (t, (F (t, x)).2)).2 = x
        rw [show (t, (F (t, x)).2) = F (t, x) from Prod.ext (hF (t, x)).symm rfl,
          F.symm_apply_apply]
      right_inv := fun x => by
        show (F (t, (F.symm (t, x)).2)).2 = x
        rw [show (t, (F.symm (t, x)).2) = F.symm (t, x) from Prod.ext (hFs (t, x)).symm rfl,
          F.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨fun t => h.symm.trans ((G t).trans h), ?_, Homeomorph.ext fun y => ?_, fun t => ?_, ?_⟩
  · show Continuous fun x : I × Y => h (F (x.1, h.symm x.2)).2
    fun_prop
  · show h (F (0, h.symm y)).2 = y
    rw [hF0, h.apply_symm_apply]
  · rintro _ ⟨x, hx, rfl⟩
    show h (F (t, h.symm (h x))).2 = h x
    rw [h.symm_apply_apply, hFA t x hx]
  · rw [image_image, image_image]
    refine image_congr fun x _ => ?_
    show h (F (1, h.symm (h x))).2 = h (e x)
    rw [h.symm_apply_apply, hF1]

variable {W W' : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]
  [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 2) W'] [IsManifold (𝓡∂ 2) ∞ W']

/-- A homeomorphism carries the charts at a point where it is a local diffeomorphism to charts. -/
theorem exists_chart_of_isLocalDiffeomorphAt {f : W ≃ₜ W'} {p : W}
    (hf : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ f p)
    {c : OpenPartialHomeomorph W (EuclideanHalfSpace 2)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ W) (hp : p ∈ c.source) :
    ∃ c' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ W', f p ∈ c'.source ∧
      ∀ y ∈ c'.source, f.symm y ∈ c.source ∧ c' y = c (f.symm y) := by
  obtain ⟨Φ, hpΦ, hΦ⟩ := hf
  have hsymm : ∀ y ∈ Φ.target, Φ.symm y = f.symm y := fun y hy => by
    rw [Homeomorph.eq_symm_apply]
    exact (hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)
  refine ⟨Φ.toOpenPartialHomeomorph.symm.trans c,
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
      ((contMDiffOn_of_mem_maximalAtlas hc).comp (Φ.contMDiffOn_invFun.mono inter_subset_left)
        fun y hy => hy.2)
      (Φ.contMDiffOn.comp ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono inter_subset_left)
        fun y hy => hy.2), ?_, fun y hy => ?_⟩
  · have hfp : f p = Φ p := hΦ hpΦ
    refine ⟨hfp ▸ Φ.map_source hpΦ, ?_⟩
    show Φ.symm (f p) ∈ c.source
    rwa [hsymm _ (hfp ▸ Φ.map_source hpΦ), f.symm_apply_apply]
  · have h : Φ.symm y ∈ c.source := hy.2
    exact ⟨hsymm y hy.1 ▸ h, congrArg c (hsymm y hy.1)⟩

/-- **Topological curves are isotopic to smooth curves.**  A connected irreducible curve of a smooth
marked surface, given by topological charts, is ambient isotopic to the points of a smooth diagram
of one curve without crossings. -/
theorem exists_curveDiagram_ambientIsotopic (T : Canon.MarkedSurface) {K : Set T.carrier}
    (hK : _root_.MarkedSurface.IsIrreducible (T.marked : Set T.carrier) K)
    (hconn : IsConnected (K \ (T.marked : Set T.carrier))) :
    ∃ D : Canon.MarkedSurface.CurveDiagram T, D.numCurves = 1 ∧ D.IsCrossingless ∧
      _root_.MarkedSurface.AmbientIsotopic (T.marked : Set T.carrier) K D.image := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have : SecondCountableTopology T.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) T.carrier
  obtain ⟨T', h, hmark, hT'⟩ := Canon.exists_straightModel (n := 1) (C := fun _ => K)
    (Manifold.Orientation.ofOther T.orientation) ⟨finrank_euclideanSpace_fin, T.marked.finite_toSet⟩
    (fun _ => hK) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (by rw [iUnion_const]; exact hK.1)
  obtain ⟨hirr, hline, hstar⟩ := hT' 0
  set K' := h.symm '' K
  have hKK' : h '' K' = K := by rw [← image_comp, h.self_comp_symm, image_id]
  obtain ⟨e, he, heK⟩ := exists_isotopic_forall_isLocalDiffeomorphAt_of_isClosed h
    T'.marked.finite_toSet hirr.1.isCompact.isClosed fun x hx hxb => by
      by_contra hm
      exact ((𝓡∂ 2).disjoint_interior_boundary (M := T'.carrier)).le_bot ⟨(hline x hx hm).1, hxb⟩
  set f := e.trans h
  have hfm : f '' (T'.marked : Set T'.carrier) = T.marked := by
    rw [← hmark]
    exact image_congr fun x hx => congrArg h (apply_eq_of_isIsotopicToIdRel he hx)
  have hfK : h '' (e '' K') = f '' K' := image_image _ _ _
  have hiso := ambientIsotopic_image h he K'
  rw [hmark, hKK', hfK] at hiso
  have hmem : ∀ {x}, f x ∈ T.marked ↔ x ∈ T'.marked := fun {x} => by
    rw [← Finset.mem_coe, ← hfm, f.injective.mem_set_image, Finset.mem_coe]
  have hint : ∀ {x}, (𝓡∂ 2).IsInteriorPoint (f x) ↔ (𝓡∂ 2).IsInteriorPoint x := fun {x} =>
    Brouwer.isInteriorPoint_iff_of_isOpenEmbedding _ _ f.isOpenEmbedding x
  obtain ⟨D, hD1, hD2, hD⟩ := Canon.MarkedSurface.exists_curveDiagram_image_eq
    (C := f '' K') (hfm ▸ hirr.image f) (by
      rw [← hfm, ← image_sdiff f.injective]
      refine IsConnected.image ?_ f f.continuous.continuousOn
      have hm' : (T'.marked : Set T'.carrier) = h.symm '' T.marked := by
        rw [← hmark, ← image_comp, h.symm_comp_self, image_id]
      rw [hm', ← image_sdiff h.symm.injective]
      exact hconn.image h.symm h.symm.continuous.continuousOn)
    (by
      rintro _ ⟨p, hp, rfl⟩ hpm
      obtain ⟨hpi, c, hc, w, hw, hpc, hcw⟩ := hline p hp fun h => hpm (hmem.2 h)
      obtain ⟨c', hc', hpc', hcc'⟩ :=
        exists_chart_of_isLocalDiffeomorphAt (f := f) (heK p hp) hc hpc
      refine ⟨hint.2 hpi, c', hc', w, hw, hpc', fun y hy => ?_⟩
      rw [f.image_eq_preimage_symm, mem_preimage, hcw _ (hcc' y hy).1, (hcc' y hy).2,
        (hcc' _ hpc').2, f.symm_apply_apply])
    (by
      rintro _ ⟨p, hp, rfl⟩ hpm
      obtain ⟨c, hc, D, hpc, hD0, hDb, hcD⟩ := hstar p hp (hmem.1 hpm)
      obtain ⟨c', hc', hpc', hcc'⟩ :=
        exists_chart_of_isLocalDiffeomorphAt (f := f) (heK p hp) hc hpc
      refine ⟨c', hc', D, hpc', hD0, fun hb => hDb ?_, fun y hy hyp => ?_⟩
      · by_contra h
        exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint.2
          (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 h)) hb
      · rw [f.image_eq_preimage_symm, mem_preimage, hcD _ (hcc' y hy).1 fun h => hyp (by
          rw [← h, f.apply_symm_apply]), (hcc' y hy).2, (hcc' _ hpc').2, f.symm_apply_apply])
  exact ⟨D, hD1, hD2, hD ▸ hiso⟩

end Published2.Links.SmoothPoints
