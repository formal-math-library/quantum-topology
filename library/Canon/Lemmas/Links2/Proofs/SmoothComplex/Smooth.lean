/-
Smooth complexes of the proofs and of the library.
-/
import Canon.Bridge.Proofs.StateSum.FourManifold.Existence.Smooth.Basic
import Canon.Lemmas.Checks.SmoothTriangulation
import Canon.Lemmas.Links2.Proofs.SmoothComplex.Mesh
import Canon.Lemmas.Port.Manifold.SmoothComplex.Basic
import Canon.Other.Proofs.Lemmas.Manifold.GermBlend

/-!
# Smooth complexes in a manifold

`Canon.IsSmoothComplex` and its copy `Port.IsSmoothComplex` ask the map of a finite complex to a
3-manifold to be injective and, on each face, the restriction of a smooth map of a neighbourhood
with injective differentials along the face. By Seeley's theorem a map that is smooth within a
closed simplex, up to its faces, extends to a neighbourhood. So the smooth complexes are the finite
complexes whose map is injective and nondegenerate of class `C^∞`,
`Published2.SmoothComplex.IsNondegenerate`.

## Main statements

* `Published2.Links.SmoothComplex.exists_contMDiffOn_eqOn_convexHull`: smooth extension of a map
  from a closed simplex to a manifold without boundary.
* `Published2.Links.SmoothComplex.isSmoothComplexIn_iff`,
  `Published2.Links.SmoothComplex.isSmoothComplex_iff`,
  `Published2.Links.SmoothComplex.portIsSmoothComplex_iff`: the notions agree.
-/

open AbstractSimplicialComplex Filter Geometry Set
open scoped ContDiff Manifold Topology

namespace Published2.Links.SmoothComplex

open Published2.SmoothComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A simplex has barycentric coordinates: the points of the closed simplex are the affine
combinations of its vertices, and the coefficients are continuous affine functions on the space. -/
theorem exists_barycentric {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) :
    ∃ (A : (Fin s.card → ℝ) →L[ℝ] E) (B : E → Fin s.card → ℝ), ContDiff ℝ ∞ B ∧
      A '' stdSimplex ℝ (Fin s.card) = convexHull ℝ (s : Set E) ∧
        ∀ c ∈ stdSimplex ℝ (Fin s.card), B (A c) = c := by
  let e : Fin s.card ≃ s := s.equivFin.symm
  let Λ : (Fin s.card → ℝ) →ₗ[ℝ] E × ℝ := Fintype.linearCombination ℝ fun i => ((e i : E), (1 : ℝ))
  have hΛ : Function.Injective Λ := (injective_iff_map_eq_zero Λ).2 fun w hw => funext fun i => by
    rw [Fintype.linearCombination_apply] at hw
    exact affineIndependent_iff.1 (hs.comp_embedding e.toEmbedding) Finset.univ w
      (by simpa [Prod.snd_sum] using congrArg Prod.snd hw)
      (by simpa [Prod.fst_sum] using congrArg Prod.fst hw) i (Finset.mem_univ i)
  let Λ' := LinearEquiv.ofInjective Λ hΛ
  obtain ⟨R, hR⟩ := ContinuousLinearMap.exist_extension_of_finiteDimensional_range
    (LinearMap.toContinuousLinearMap (Λ'.symm : LinearMap.range Λ →ₗ[ℝ] Fin s.card → ℝ))
  let A : (Fin s.card → ℝ) →ₗ[ℝ] E := LinearMap.fst ℝ E ℝ ∘ₗ Λ
  refine ⟨LinearMap.toContinuousLinearMap A, fun y => R (y, 1),
    R.contDiff.comp (contDiff_id.prodMk contDiff_const), ?_, fun c hc => ?_⟩
  · rw [← convexHull_rangle_single_eq_stdSimplex, LinearMap.coe_toContinuousLinearMap',
      A.image_convexHull, ← range_comp]
    congr 1
    have h (i : Fin s.card) : A (Pi.single i 1) = e i := by
      simp [A, Λ, Fintype.linearCombination_apply_single]
    ext x
    refine ⟨?_, fun hx => ⟨e.symm ⟨x, hx⟩, (h _).trans (by rw [e.apply_symm_apply])⟩⟩
    rintro ⟨i, rfl⟩
    exact mem_of_eq_of_mem (h i) (e i).2
  · have h : Λ c = (A c, 1) := Prod.ext rfl (by
      simpa [Λ, Fintype.linearCombination_apply, Prod.snd_sum] using hc.2)
    show R (A c, 1) = c
    rw [← h]
    exact (DFunLike.congr_fun hR (Λ' c)).symm.trans (Λ'.symm_apply_apply c)

variable {G H M : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
  {I : ModelWithCorners ℝ G H} [TopologicalSpace M] [ChartedSpace H M]

/-- Whether a map is nondegenerate on a simplex depends on its values there only. -/
theorem isNondegenerateOn_congr {r : WithTop ℕ∞} [IsManifold I r M] {f g : E → M} {s : Finset E}
    (h : EqOn f g (convexHull ℝ (s : Set E))) (hf : IsNondegenerateOn I r f s) :
    IsNondegenerateOn I r g s :=
  ⟨hf.1, hf.2.1.congr h.symm, fun x hx L hL => hf.2.2 x hx L (hL.congr_mono h (h hx) subset_rfl)⟩

variable [FiniteDimensional ℝ G] [I.Boundaryless] [IsManifold I ∞ M]

/-- A map that is smooth within a closed simplex, with values in a manifold without boundary, is on
the simplex the restriction of a smooth map of a neighbourhood. -/
theorem exists_contMDiffOn_eqOn_convexHull {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    {f : E → M} (hf : ContMDiffOn 𝓘(ℝ, E) I ∞ f (convexHull ℝ (s : Set E))) :
    ∃ (g : E → M) (O : Set E), IsOpen O ∧ convexHull ℝ (s : Set E) ⊆ O ∧
      ContMDiffOn 𝓘(ℝ, E) I ∞ g O ∧ EqOn f g (convexHull ℝ (s : Set E)) := by
  obtain ⟨A, B, hB, hA, hBA⟩ := exists_barycentric hs
  have hfA : ContMDiffOn 𝓘(ℝ, Fin s.card → ℝ) I ∞ (f ∘ A) (stdSimplex ℝ (Fin s.card)) :=
    hf.comp A.contMDiff.contMDiffOn fun c hc => hA ▸ mem_image_of_mem A hc
  obtain ⟨O, hO, hsub, g, hg, hgf⟩ := Canon.exists_contMDiffOn_extension_of_local
    (I := 𝓘(ℝ, Fin s.card → ℝ)) (J := I) (isCompact_stdSimplex ℝ (Fin s.card)) (f ∘ A)
    (fun _ => univ) (fun _ _ => convex_univ) fun c hc => by
      set φ := extChartAt I (f (A c))
      obtain ⟨U, hU, hUφ⟩ := continuousOn_iff'.1 hfA.continuousOn φ.source
        (isOpen_extChartAt_source _)
      have hcU : c ∈ U := (hUφ.subset ⟨mem_extChartAt_source (I := I) (f (A c)), hc⟩).1
      have hs : closedFace Finset.univ = stdSimplex ℝ (Fin s.card) := by simp [closedFace]
      obtain ⟨k, hk, hkf⟩ := Checks.exists_contDiff_extension_closedFace (hs ▸ hc)
        (hU.mem_nhds hcU) (G := φ ∘ f ∘ A) (contMDiffOn_iff_contDiffOn.1
          (contMDiffOn_extChartAt.comp (hfA.mono (hs ▸ inter_subset_left)) fun y hy =>
            extChartAt_source I (f (A c)) ▸ (hUφ.superset ⟨hy.2, hs ▸ hy.1⟩).1))
      obtain ⟨V, hV, hVo, hcV⟩ := mem_nhds_iff.1 (hkf.and (hU.mem_nhds hcU))
      refine ⟨V ∩ k ⁻¹' φ.target, hVo.inter ((isOpen_extChartAt_target _).preimage hk.continuous),
        ⟨hcV, ?_⟩, φ.symm ∘ k, (contMDiffOn_extChartAt_symm _).comp hk.contMDiff.contMDiffOn
          fun y hy => hy.2, fun y hy => ⟨?_, mem_univ _⟩⟩
      · rw [mem_preimage, (hV hcV).1 (hs ▸ hc)]
        exact mem_extChartAt_target (f (A c))
      · obtain ⟨h1, h2⟩ := hV hy.2.1
        exact (congrArg φ.symm (h1 (hs ▸ hy.1))).trans
          (φ.left_inv (hUφ.superset ⟨h2, hy.1⟩).1)
  refine ⟨g ∘ B, B ⁻¹' O, hO.preimage hB.continuous, fun x hx => ?_,
    hg.comp hB.contMDiff.contMDiffOn fun x hx => hx, fun x hx => ?_⟩ <;>
    obtain ⟨c, hc, rfl⟩ := hA.symm ▸ hx
  · rw [mem_preimage, hBA c hc]
    exact hsub hc
  · exact (hgf c hc).1.symm.trans (congrArg g (hBA c hc).symm)

/-- **A complex in a manifold without boundary is smooth in the sense of the proofs just when it is
finite and mapped injectively and nondegenerately of class `C^∞`.** -/
theorem isSmoothComplexIn_iff {K : SimplicialComplex ℝ E} {h : E → M} :
    Canon.IsSmoothComplexIn I K h ↔
      K.faces.Finite ∧ InjOn h K.space ∧ IsNondegenerate I ∞ K h := by
  refine ⟨fun H => ⟨H.finite, H.injOn, fun s hs => ?_⟩,
    fun ⟨hfin, hinj, H⟩ => ⟨hfin, hinj, fun s hs => ?_⟩⟩
  · obtain ⟨g, O, hO, hsO, hg, hhg, hinj⟩ := H.smooth s hs
    exact isNondegenerateOn_congr hhg.symm ((isNondegenerateOn_iff (by simp) fun x hx =>
      hg.contMDiffAt (hO.mem_nhds (hsO hx))).2 hinj)
  · obtain ⟨g, O, hO, hsO, hg, hhg⟩ := exists_contMDiffOn_eqOn_convexHull (K.indep hs) (H s hs).2.1
    exact ⟨g, O, hO, hsO, hg, hhg, (isNondegenerateOn_iff (by simp) fun x hx =>
      hg.contMDiffAt (hO.mem_nhds (hsO hx))).1 (isNondegenerateOn_congr hhg (H s hs))⟩

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {K : SimplicialComplex ℝ E} {h : E → N}

/-- **The same for 3-manifolds**: the smooth complexes of the proofs are the finite complexes with
an injective and nondegenerate map of class `C^∞`. -/
theorem isSmoothComplex_iff : Canon.IsSmoothComplex K h ↔
    K.faces.Finite ∧ InjOn h K.space ∧ IsNondegenerate (𝓡 3) ∞ K h :=
  Canon.isSmoothComplexIn_iff_isSmoothComplex.symm.trans isSmoothComplexIn_iff

/-- The same for the other copy of the notion of the proofs. -/
theorem portIsSmoothComplex_iff : Port.IsSmoothComplex K h ↔
    K.faces.Finite ∧ InjOn h K.space ∧ IsNondegenerate (𝓡 3) ∞ K h :=
  Iff.trans ⟨fun H => ⟨H.1, H.2, H.3⟩, fun H => ⟨H.1, H.2, H.3⟩⟩ isSmoothComplex_iff

end Published2.Links.SmoothComplex
