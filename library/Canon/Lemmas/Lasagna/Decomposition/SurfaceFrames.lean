/-
Parametrisations of framed surfaces, compared by their frames.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.Lasagna.Decomposition.SurfaceComparison

/-!
# Parametrisations of the surfaces of lasagna diagrams

A parametrisation of a surface whose positive bases go to frames of the surface is an immersion,
carries the boundary to the boundary, and two of them for surfaces which agree off a closed set
give homologous images of fundamental cycles.

## Main results

* `Lasagna.Surface.injective_mfderiv_of_frames`: such a parametrisation is an immersion.
* `Lasagna.Surface.mapsTo_boundary_of_frames`: it carries the boundary to the boundary.
* `Lasagna.Surface.homologousRel_push_of_frames`: comparison of two of them.
-/

open scoped Manifold ContDiff
open Module Function Set AlgebraicTopology

noncomputable section

namespace Lasagna

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W]

omit [FiniteDimensional ℝ E] in
/-- The differential of a parametrisation whose positive bases go to frames of a surface is
injective. -/
theorem Surface.injective_mfderiv_of_frames (T : Surface I W) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {oS : Manifold.Orientation (𝓡∂ 2) S} {j : S → W}
    (hfr : ∀ s, ∀ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s) →
      ((⟨j s, mfderiv (𝓡∂ 2) I j s (b 0)⟩ : TangentBundle I W),
        (⟨j s, mfderiv (𝓡∂ 2) I j s (b 1)⟩ : TangentBundle I W)) ∈ T.frames) (s : S) :
    Injective (mfderiv (𝓡∂ 2) I j s) := by
  obtain ⟨S₀, _, _, _, _, _, o₀, i₀, ν, -, -, hd, -, -, -, -, -, hframes, -⟩ :=
    T.exists_parametrization'
  let b₁ : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s) :=
    (b₁ : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)).adjustToOrientation
      (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s))
  have hb := hfr s b (Basis.orientation_adjustToOrientation _ _)
  rw [hframes] at hb
  obtain ⟨s₀, b₀, -, he⟩ := hb
  have h0 : (mfderiv (𝓡∂ 2) I j s (b 0) : E) = (mfderiv (𝓡∂ 2) I i₀ s₀ (b₀ 0) : E) :=
    congrArg (fun p : TangentBundle I W × TangentBundle I W => (p.1.2 : E)) he
  have h1 : (mfderiv (𝓡∂ 2) I j s (b 1) : E) = (mfderiv (𝓡∂ 2) I i₀ s₀ (b₀ 1) : E) :=
    congrArg (fun p : TangentBundle I W × TangentBundle I W => (p.2.2 : E)) he
  let f : TangentSpace (𝓡∂ 2) s →ₗ[ℝ] E := (mfderiv (𝓡∂ 2) I j s).toLinearMap
  let g : TangentSpace (𝓡∂ 2) s₀ →ₗ[ℝ] E := (mfderiv (𝓡∂ 2) I i₀ s₀).toLinearMap
  have hfg : f = g.comp (b.equiv b₀ (Equiv.refl _)).toLinearMap := b.ext fun k => by
    fin_cases k
    · exact h0.trans (congrArg g (b.equiv_apply 0 b₀ (Equiv.refl _)).symm)
    · exact h1.trans (congrArg g (b.equiv_apply 1 b₀ (Equiv.refl _)).symm)
  intro v w hvw
  have hv : f v = f w := hvw
  rw [hfg] at hv
  exact (b.equiv b₀ (Equiv.refl _)).injective (hd s₀ hv)

/-- A parametrisation of a surface carries the boundary to the boundary of the surface. -/
theorem Surface.mapsTo_boundary_of_frames (T : Surface I W)
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {j : S → W} (hj : ContMDiff (𝓡∂ 2) I ∞ j) (hinj : Injective j)
    (hd : ∀ s, Injective (mfderiv (𝓡∂ 2) I j s)) (hr : range j = T.carrier) :
    MapsTo j ((𝓡∂ 2).boundary S) T.boundary := by
  obtain ⟨S₀, _, _, _, _, _, o₀, i₀, ν, hi₀, hinj₀, hd₀, -, -, -, hcar, hbdy, -, -⟩ :=
    T.exists_parametrization'
  intro s hs
  obtain ⟨s₀, hs₀⟩ := hcar.subset (hr.subset (mem_range_self s))
  have hs₀b : s₀ ∈ (𝓡∂ 2).boundary S₀ := by
    refine ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint s₀).resolve_left fun hint =>
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint s).1 ?_ hs
    exact Manifold.isInteriorPoint_of_range_subset rfl hi₀.continuous hj.continuous hinj
      (hr.trans hcar).symm.subset hs₀ ((hi₀ s₀).mdifferentiableAt (by simp))
      ((hj s).mdifferentiableAt (by simp)) (hd₀ s₀) (hd s) hint
  exact hbdy.symm.subset ⟨s₀, hs₀b, hs₀⟩

/-- Let two surfaces have the same points and frames off a closed set `C` that contains both
boundaries.  The images of fundamental cycles under parametrisations of the two are homologous
relative to each open set around `C`. -/
theorem Surface.homologousRel_push_of_frames (T T' : Surface I W)
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {S' : Type} [TopologicalSpace S'] [T2Space S'] [CompactSpace S']
    [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S']
    {oS : Manifold.Orientation (𝓡∂ 2) S} {oS' : Manifold.Orientation (𝓡∂ 2) S'}
    {j : C(S, W)} {j' : C(S', W)} {z : singularChain S 2} {z' : singularChain S' 2}
    (hz : Manifold.IsFundamentalCycle oS z) (hz' : Manifold.IsFundamentalCycle oS' z')
    (hj : ContMDiff (𝓡∂ 2) I ∞ j) (hj' : ContMDiff (𝓡∂ 2) I ∞ j')
    (hinj : Injective j) (hinj' : Injective j')
    (hr : range j = T.carrier) (hr' : range j' = T'.carrier)
    (hfr : ∀ s, ∀ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s) →
      ((⟨j s, mfderiv (𝓡∂ 2) I j s (b 0)⟩ : TangentBundle I W),
        (⟨j s, mfderiv (𝓡∂ 2) I j s (b 1)⟩ : TangentBundle I W)) ∈ T.frames)
    (hfr' : ∀ s, ∀ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS'.toFun s) →
      ((⟨j' s, mfderiv (𝓡∂ 2) I j' s (b 0)⟩ : TangentBundle I W),
        (⟨j' s, mfderiv (𝓡∂ 2) I j' s (b 1)⟩ : TangentBundle I W)) ∈ T'.frames)
    {C U : Set W} (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hb : T.boundary ⊆ C) (hb' : T'.boundary ⊆ C) (hcar : T.carrier \ C = T'.carrier \ C)
    (hframes : ∀ p ∈ T.frames, p.1.proj ∉ C → p ∈ T'.frames) :
    HomologousRel U (singularChainPush 2 j z) (singularChainPush 2 j' z') := by
  have hd := T.injective_mfderiv_of_frames hfr
  have hd' := T'.injective_mfderiv_of_frames hfr'
  obtain ⟨S₀, _, _, _, _, _, o₀, i₀, ν, hi₀, hinj₀, hd₀, -, -, -, hcar₀, -, hframes₀, -⟩ :=
    T'.exists_parametrization'
  refine Manifold.homologousRel_push_of_agree hz hz' hj hj' hinj hinj' hd' hC hU hCU
    (fun s hs => hb (T.mapsTo_boundary_of_frames hj hinj hd hr hs))
    (fun s hs => hb' (T'.mapsTo_boundary_of_frames hj' hinj' hd' hr' hs))
    (by rw [hr, hr', hcar]) fun s s' hsC hss' => ?_
  let r : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) ≃ Fin 2 :=
    finCongr finrank_euclideanSpace_fin
  let b₁ : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let ba : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s) :=
    (b₁ : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)).adjustToOrientation
      (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s) r (oS.toFun s))
  let bc : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s') :=
    (b₁ : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s')).adjustToOrientation
      (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s') r (oS'.toFun s'))
  have h1 := hframes _ (hfr s ba (Basis.orientation_adjustToOrientation _ _)) hsC
  have h2 := hfr' s' bc (Basis.orientation_adjustToOrientation _ _)
  rw [hframes₀] at h1 h2
  obtain ⟨s₁, ba', hba', he1⟩ := h1
  obtain ⟨s₂, bc', hbc', he2⟩ := h2
  have hs₁ : j s = i₀ s₁ :=
    congrArg (fun p : TangentBundle I W × TangentBundle I W => p.1.proj) he1
  have hs₂ : j' s' = i₀ s₂ :=
    congrArg (fun p : TangentBundle I W × TangentBundle I W => p.1.proj) he2
  obtain rfl : s₁ = s₂ := hinj₀ (hs₁.symm.trans (hss'.trans hs₂))
  have hja : ∀ k, (mfderiv (𝓡∂ 2) I j s (ba k) : E) = mfderiv (𝓡∂ 2) I i₀ s₁ (ba' k) :=
    Fin.forall_fin_two.2
      ⟨congrArg (fun p : TangentBundle I W × TangentBundle I W => (p.1.2 : E)) he1,
        congrArg (fun p : TangentBundle I W × TangentBundle I W => (p.2.2 : E)) he1⟩
  have hjc : ∀ k, (mfderiv (𝓡∂ 2) I j' s' (bc k) : E) = mfderiv (𝓡∂ 2) I i₀ s₁ (bc' k) :=
    Fin.forall_fin_two.2
      ⟨congrArg (fun p : TangentBundle I W × TangentBundle I W => (p.1.2 : E)) he2,
        congrArg (fun p : TangentBundle I W × TangentBundle I W => (p.2.2 : E)) he2⟩
  -- express `ba'` in `bc'` and use the same combinations of `bc`
  let bd : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s') := ba'.map (bc'.equiv bc (Equiv.refl _))
  have hbd : ∀ k, (mfderiv (𝓡∂ 2) I j' s' (bd k) : E) = mfderiv (𝓡∂ 2) I i₀ s₁ (ba' k) := by
    have hlin : (mfderiv (𝓡∂ 2) I j' s').toLinearMap.comp
        (bc'.equiv bc (Equiv.refl _)).toLinearMap = (mfderiv (𝓡∂ 2) I i₀ s₁).toLinearMap :=
      bc'.ext fun k => ((congrArg _ (bc'.equiv_apply k bc (Equiv.refl _))).trans (hjc k) : _)
    exact fun k => (congrArg _ (Basis.map_apply ba' _ k)).trans (LinearMap.congr_fun hlin (ba' k))
  have hbdo : bd.orientation =
      _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s') r (oS'.toFun s') := by
    rw [show bd.orientation = _root_.Orientation.map (Fin 2)
      (bc'.equiv bc (Equiv.refl _)) ba'.orientation from Basis.orientation_map _ _, hba', ← hbc',
      Manifold.orientation_map_eq_of_basis _ bc' bc fun k =>
        bc'.equiv_apply k bc (Equiv.refl _)]
    exact Basis.orientation_adjustToOrientation _ _
  refine ⟨ba.reindex r.symm, bd.reindex r.symm, ?_, ?_, fun k => ?_⟩
  · rw [Basis.orientation_reindex, show ba.orientation = _ from
      Basis.orientation_adjustToOrientation _ _, ← _root_.Orientation.reindex_symm,
      Equiv.symm_apply_apply]
  · rw [Basis.orientation_reindex, hbdo, ← _root_.Orientation.reindex_symm,
      Equiv.symm_apply_apply]
  · rw [Basis.reindex_apply, Basis.reindex_apply, Equiv.symm_symm, hja, hbd]

end Lasagna

end
