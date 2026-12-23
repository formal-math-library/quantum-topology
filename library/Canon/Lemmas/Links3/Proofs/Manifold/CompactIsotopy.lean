/-
Isotopies of a manifold can be given compact support without changing them on a compact subset.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension
import Canon.Lemmas.Skein.ChebyshevFrobenius.InteriorGenerators
import Canon.Lemmas.Surface.IntersectionOpens
import Canon.Manifold.ModelChangeEuclidean

/-!
# Compact support for isotopies of compact subsets

A smooth isotopy of a manifold, with or without boundary, carries a compact subset of the interior
to a second one.  By isotopy extension, applied in the interior, some isotopy with compact support
does the same.
-/

open Set Surface Topology
open scoped Manifold ContDiff

namespace Published3

variable {n : ℕ} [NeZero n] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace n) S] [IsManifold (𝓡∂ n) ∞ S] [T2Space S]
  [SecondCountableTopology S]

/-- A smooth isotopy of a manifold carries each compact subset of the interior to one that is
isotopic to it with compact support. -/
theorem isotopicWithCompactSupport_image {Φ : ℝ → S ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ S}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞ fun q : ℝ × S => Φ q.1 q.2)
    (h0 : ∀ x, Φ 0 x = x) {K : Set S} (hK : IsCompact K) (hKi : K ⊆ (𝓡∂ n).interior S) :
    IsotopicWithCompactSupport K (Φ 1 '' K) := by
  let U := Skein.interiorSubset (𝓡∂ n) S
  have : BoundarylessManifold (𝓡∂ n) U := Skein.boundarylessManifold_interiorSubset
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ n)
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let e := Manifold.OverEuclidean.diffeomorph n U ∞
  have : SigmaCompactSpace (Manifold.OverEuclidean n U) :=
    e.symm.toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  -- the isotopy of the interior
  have hint : ∀ t x, x ∈ U ↔ Φ t x ∈ U := fun t x =>
    ((Φ t).isLocalDiffeomorph x).isInteriorPoint_iff (by simp)
  let φ : ℝ → U ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ U := fun t =>
    { toFun := fun x => ⟨Φ t x, (hint t x).1 x.2⟩
      invFun := fun x => ⟨(Φ t).symm x, (hint t _).2 (by rw [(Φ t).apply_symm_apply]; exact x.2)⟩
      left_inv := fun x => Subtype.ext ((Φ t).symm_apply_apply _)
      right_inv := fun x => Subtype.ext ((Φ t).apply_symm_apply _)
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff U _).1
        ((Φ t).contMDiff.comp contMDiff_subtype_val)
      contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff U _).1
        ((Φ t).symm.contMDiff.comp contMDiff_subtype_val) }
  let ψ : ℝ → Manifold.OverEuclidean n U ≃ₘ⟮𝓡 n, 𝓡 n⟯ Manifold.OverEuclidean n U := fun t =>
    (e.symm.trans (φ t)).trans e
  have hψ : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞
      fun p : ℝ × Manifold.OverEuclidean n U => ψ p.1 p.2 :=
    e.contMDiff.comp ((ContMDiff.subtypeVal_comp_iff U _).1 (hΦ.comp (contMDiff_fst.prodMk
      (contMDiff_subtype_val.comp (e.symm.contMDiff.comp contMDiff_snd)))))
  let C : Set U := Subtype.val ⁻¹' K
  have hCK : Subtype.val '' C = K := image_preimage_eq_of_subset (Subtype.range_coe.symm ▸ hKi)
  have hC : IsCompact C := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, hCK]
    exact hK
  -- it is followed on the compact subset by one with compact support
  obtain ⟨Ψ, σ, h₁, -, h₃, ⟨A, hA, -, hfix⟩, -, -, hσ1, -, hΨ⟩ :=
    HandleCalculus.Isotopy.exists_isotopy_of_family
      (F := fun p : ℝ × Manifold.OverEuclidean n U => ψ p.1 p.2) isOpen_univ hψ.contMDiffOn
      (hC.image e.continuous) (subset_univ _) (fun t _ => (ψ t).injective.injOn)
      (fun t _ x _ => ((ψ t).mfderivToContinuousLinearEquiv (by simp) x).injective)
      isOpen_univ fun _ _ _ _ => mem_univ _
  have key : IsotopicWithCompactSupport C (φ 1 '' C) := by
    refine ⟨fun t => (e.toHomeomorph.trans (Ψ t).toHomeomorph).trans e.symm.toHomeomorph, ?_,
      Homeomorph.ext fun x => ?_, ⟨e.symm '' A, hA.image e.symm.continuous, fun t x hx => ?_⟩,
      image_congr fun x hx => ?_⟩
    · exact e.symm.continuous.comp (h₁.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (e.continuous.comp continuous_snd)))
    · show e.symm (Ψ ((0 : unitInterval) : ℝ) (e x)) = x
      rw [Set.Icc.coe_zero, h₃, e.symm_apply_apply]
    · show e.symm (Ψ t (e x)) = x
      rw [hfix t (e x) fun h => hx ⟨e x, h, e.symm_apply_apply x⟩, e.symm_apply_apply]
    · show e.symm (Ψ ((1 : unitInterval) : ℝ) (e x)) = φ 1 x
      have hψe : ∀ t y, ψ t (e y) = e (φ t y) := fun t y =>
        congrArg (fun z => e (φ t z)) (e.symm_apply_apply y)
      have h2 := hΨ 1 (e x) ⟨x, hx, rfl⟩
      simp only [hψe, hσ1] at h2
      rw [show φ 0 x = x from Subtype.ext (h0 x)] at h2
      rw [Set.Icc.coe_one, h2, e.symm_apply_apply]
  -- and this one is extended by the identity
  have h := key.image_opens_union (disjoint_bot_left (a := (U : Set S)))
  have hφ : Subtype.val '' (φ 1 '' C) = Φ 1 '' K := by
    rw [← hCK, image_image, image_image]
    rfl
  rw [hCK, hφ] at h
  simpa using h

end Published3
