import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.FloerAnalysis.MOV.SurfaceBall
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LowerCircles
import Canon.Published2.HeegaardDiagram.Smooth

/-!
# Smooth Heegaard diagrams with a collar

The analysis of Heegaard Floer homology starts from a smooth Heegaard diagram on an abstract surface
`X` with a product neighbourhood `C : X × ℝ → M` of the Heegaard surface. Such data are a smooth
Heegaard diagram exactly when `C` is a product neighbourhood with the two handlebodies on its two
sides and the images of the circles and basepoints at height zero are a smooth Heegaard diagram of
the three-manifold in the sense of `Published2.HeegaardDiagram.IsSmoothDiagram`.

## Main statements

* `Published2.Links.SmoothDiagram.isSmoothDiagram_iff`
-/

open Set Function
open scoped Manifold ContDiff

namespace Published2.Links.SmoothDiagram

open FloerAnalysis

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The map `C` is an oriented product neighbourhood in `(M, o)` of the surface `H₁ ∩ H₂`, a closed
surface of genus `g`, with `H₁` on the non-positive and `H₂` on the non-negative side. -/
structure IsCollar (o : Manifold.Orientation (𝓡 3) M) (g : ℕ) (oX : Manifold.Orientation (𝓡 2) X)
    (C : X × ℝ → M) (H₁ H₂ : Set M) : Prop where
  /-- The surface is closed of genus `g`. -/
  isOfType : Surface.IsOfType X g 0 0
  /-- The neighbourhood is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C
  /-- The neighbourhood is injective. -/
  injective : Injective C
  /-- The neighbourhood preserves orientation. -/
  preserves : (oX.prod Diag.lineOrientation).Preserves o C
  /-- The lower handlebody is on the non-positive side. -/
  mem_fst_iff : ∀ p t, C (p, t) ∈ H₁ ↔ t ≤ 0
  /-- The upper handlebody is on the non-negative side. -/
  mem_snd_iff : ∀ p t, C (p, t) ∈ H₂ ↔ 0 ≤ t
  /-- The surface at height zero is the Heegaard surface. -/
  range_eq : range (Diag.level C) = H₁ ∩ H₂

variable {o : Manifold.Orientation (𝓡 3) M} {g k : ℕ} {oX : Manifold.Orientation (𝓡 2) X}
  {C : X × ℝ → M} {H₁ H₂ : Set M}

omit [IsManifold (𝓡 2) ∞ X] [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of the surface at height zero is injective. -/
theorem injective_mfderiv_level (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C) (x : X) :
    Injective (mfderiv (𝓡 2) (𝓡 3) (Diag.level C) x) := by
  have hd : HasMFDerivAt (𝓡 2) (𝓡 3) (Diag.level C) x
      ((mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (x, 0)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) :=
    (hC.mdifferentiable (by simp) (x, 0)).hasMFDerivAt.comp x
      ((hasMFDerivAt_id (I := 𝓡 2) x).prodMk
        (hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓘(ℝ)) (0 : ℝ) x))
  rw [hd.mfderiv]
  refine Injective.comp (g := mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (x, 0)) ?_
    fun u v e => congrArg Prod.fst e
  rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hC _) (by simp)]
  exact ((hC _).mfderivToContinuousLinearEquiv (by simp)).injective

/-- A circle on the surface is smoothly embedded when its image at height zero is. -/
theorem isSmoothEmbedding_of_level [CompactSpace X] [T2Space X]
    (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C) (hi : Injective C) {c : Circle → X}
    (h : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (Diag.level C ∘ c)) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ c := by
  have hl : ContMDiff (𝓡 2) (𝓡 3) ∞ (Diag.level C) :=
    hC.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have he : Topology.IsEmbedding (Diag.level C) :=
    (hl.continuous.isClosedEmbedding fun _ _ e => congrArg Prod.fst (hi e)).isEmbedding
  obtain ⟨h1, h2, h3⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 h
  have hs : ContMDiff (𝓡 1) (𝓡 2) ∞ c := (ContMDiff.iff_comp_isImmersion
    (Manifold.isImmersion_of_injective_mfderiv (by simp) hl (injective_mfderiv_level hC))).2
      ⟨he.continuous_iff.2 h1.continuous, h1⟩
  refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨hs, h2.of_comp, fun x => ?_⟩
  have h4 := h3 x
  rw [mfderiv_comp x (hl.mdifferentiable (by simp) _) (hs.mdifferentiable (by simp) _)] at h4
  exact Injective.of_comp (f := mfderiv (𝓡 2) (𝓡 3) (Diag.level C) (c x)) h4

/-- A Riemann surface diffeomorphic to the surface of a collar is a complex structure on the
Heegaard surface. -/
theorem isSurfaceComplexStructure {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] (h : IsCollar o g oX C H₁ H₂) (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} (hΦ : oS.Preserves oX Φ) :
    HeegaardFloer.IsSurfaceComplexStructure o g H₁ H₂
      (Diag.level (Diag.IsSmoothDiagram.pullCollar Φ C)) := by
  refine Diag.isSurfaceComplexStructure_of_collar o hoS (oR := Diag.lineOrientation) (fun _ => rfl)
    ((Φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph_comp_diffeomorph_iff.2
      h.isLocalDiffeomorph) (h.injective.comp (Φ.injective.prodMap injective_id))
    (fun p => Manifold.Orientation.PreservesAt.comp (h.preserves _)
      ((hΦ p.1).prodMap (Manifold.Orientation.preservesAt_id _ p.2)
        (Φ.contMDiff.mdifferentiable (by simp) _) mdifferentiableAt_id)
      (h.isLocalDiffeomorph.mdifferentiable (by simp) _)
      ((Φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).contMDiff.mdifferentiable (by simp) p))
    hs (fun p t => h.mem_fst_iff _ t) (fun p t => h.mem_snd_iff _ t) ?_
  rw [← h.range_eq]
  rintro _ ⟨x, rfl⟩
  exact ⟨Φ.symm x, congrArg (fun y => C (y, 0)) (Φ.apply_symm_apply x)⟩

/-- **Smooth Heegaard diagrams with a collar.** Let `C : X × ℝ → M` be a map, `a` and `b` circles
and `w` points on the oriented surface `X`. They are a smooth diagram of `(M, o)` in the sense of
the proofs exactly when `C` is an oriented product neighbourhood of the Heegaard surface with the
two handlebodies on its two sides and the images at height zero of `a`, `b` and `w` are a smooth
Heegaard diagram in the official sense. -/
theorem isSmoothDiagram_iff {a b : Fin (g + k - 1) → Circle → X} {w : Fin k → X} :
    Diag.IsSmoothDiagram o g k oX C H₁ H₂ a b w ↔ IsCollar o g oX C H₁ H₂ ∧
      HeegaardDiagram.IsSmoothDiagram o g k H₁ H₂ (fun i => Diag.level C ∘ a i)
        (fun j => Diag.level C ∘ b j) (Diag.level C ∘ w) := by
  constructor
  · intro h
    have := h.isOfType.compactSpace
    have := h.isOfType.t2Space
    obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, hoS, -, hΦ, -⟩ :=
      Diag.exists_generic_complexStructure h.isOfType oX finite_empty
    have hc := h.isComplexHeegaardDiagram hoS hΦ
    refine ⟨⟨h.isOfType, h.isLocalDiffeomorph, h.injective, h.preserves, h.mem_fst_iff,
      h.mem_snd_iff, h.range_eq⟩, h.isPointed, fun p hp => ?_, hc.lower_isSmoothEmbedding,
      hc.upper_isSmoothEmbedding, hc.exists_crossing⟩
    rw [← hc.complexStructure.range_eq] at hp
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨ψ, hψ, hinj, -, h0, -, h1, h2⟩ :=
      exists_ball_at_surface hc.complexStructure x Filter.univ_mem
    exact ⟨ψ, hψ, hinj, h0, h1, h2⟩
  · rintro ⟨hC, h⟩
    have := hC.isOfType.compactSpace
    have := hC.isOfType.t2Space
    have ha i := isSmoothEmbedding_of_level hC.isLocalDiffeomorph hC.injective
      (h.lower_isSmoothEmbedding i)
    have hb j := isSmoothEmbedding_of_level hC.isLocalDiffeomorph hC.injective
      (h.upper_isSmoothEmbedding j)
    refine ⟨hC.isOfType, hC.isLocalDiffeomorph, hC.injective, hC.preserves, hC.mem_fst_iff,
      hC.mem_snd_iff, hC.range_eq, ha, hb, fun i j s t e => ?_, h.isPointed⟩
    obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, hoS, -, hΦ, -⟩ :=
      Diag.exists_generic_complexStructure hC.isOfType oX finite_empty
    have hcx := isSurfaceComplexStructure hC h.isPointed.isHeegaardSplitting hoS hΦ
    have hcomp (c : Circle → X) : Diag.level C ∘ c =
        Diag.level (Diag.IsSmoothDiagram.pullCollar Φ C) ∘ Φ.symm ∘ c :=
      funext fun u => congrArg (fun y => C (y, 0)) (Φ.apply_symm_apply (c u)).symm
    have hv {c : Circle → X} (hc : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (Diag.level C ∘ c)) :=
      (HeegaardFloer.SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
        hcx.isEmbedding hcx.contMDiff hcx.injective_mfderiv
        (fun u => (congrFun (hcomp c) u).symm) hc).2
    obtain ⟨ε, hε⟩ := h.exists_crossing i j s t (congrArg (Diag.level C) e)
    rw [hcomp, hcomp] at hε
    refine Surgery.exists_axesChart_of_velocity Φ (ha i) (hb j) e fun h0 => ?_
    exact absurd (hcx.frame _ _ s t ε (hv (h.lower_isSmoothEmbedding i) s)
      (hv (h.upper_isSmoothEmbedding j) t) hε) (by simp [h0])

end Published2.Links.SmoothDiagram
