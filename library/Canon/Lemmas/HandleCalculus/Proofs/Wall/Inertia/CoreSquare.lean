/-
The core of a sphere tube has square zero.
-/
import Canon.Lemmas.Bordism.SphereProductSum
import Canon.Lemmas.HandleCalculus.Proofs.Wall.CharacteristicSphere
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyCollapse
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Inertia.Transfer

/-!
# The square of the core

In `S² × S²` the dual class of the tube about a factor is a non-zero class of the tube with
square zero.  Its cocycle is supported in the tube, so any other tube carries it with the same
intersection numbers: the core of every sphere tube has square zero.

## Main results

* `HandleCalculus.Wall.IsSphereTube.form_core_eq_zero`: the core has square zero.
-/

open Set Function Topology Metric CategoryTheory AlgebraicTopology SingularHomology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {M M' : ClosedFour} {F : SphereModel → M.carrier} {F' : SphereModel → M'.carrier}

/-- The map of the range of one sphere tube by another is positive. -/
private theorem IsSphereTube.preservesAt_range (hF : IsSphereTube M F) (hF' : IsSphereTube M' F')
    {V : TopologicalSpace.Opens M'.carrier} {f : C(V, M.carrier)}
    (hf : ∀ (p : V) q, (p : M'.carrier) = F' q → f p = F q) (hV : (V : Set M'.carrier) = range F')
    (p : V) :
    MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) f p ∧
      (M'.orientation.restrictOpens V).PreservesAt M.orientation f p := by
  obtain ⟨q, hq⟩ : (p : M'.carrier) ∈ range F' := hV ▸ p.2
  have hd := hF'.isLocalDiffeomorph q
  let g : M'.carrier → M.carrier := F ∘ hd.localInverse
  have hg : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ g (F' q) :=
    ContMDiffAt.comp _ (hF.isLocalDiffeomorph.contMDiff _) hd.localInverse_contMDiffAt
  have hgd : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) g (F' q) := hg.mdifferentiableAt (by simp)
  have hev : F =ᶠ[𝓝 q] g ∘ F' := hd.localInverse_eventuallyEq_left.mono
    fun x hx => (congrArg F hx).symm
  have hgo : M'.orientation.PreservesAt M.orientation g (F' q) :=
    Orientation.PreservesAt.of_comp_right (hF'.preserves q)
      (Orientation.PreservesAt.congr_of_eventuallyEq (hF.preserves q) hev) hgd
      (hd.contMDiffAt.mdifferentiableAt (by simp))
  have hfe : f =ᶠ[𝓝 p] g ∘ (Subtype.val : V → M'.carrier) := by
    have hc : ContinuousAt (Subtype.val : V → M'.carrier) p := continuous_subtype_val.continuousAt
    have h1 : ∀ᶠ y in 𝓝 (F' q), F' (hd.localInverse y) = y := hd.localInverse_eventuallyEq_right
    exact (hc.eventually (hq ▸ h1)).mono fun x hx => hf x _ hx.symm
  have hval : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : V → M'.carrier) p :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  rw [hq] at hgd hgo
  exact ⟨(hgd.comp p hval).congr_of_eventuallyEq hfe,
    Orientation.PreservesAt.congr_of_eventuallyEq (Orientation.PreservesAt.comp hgo
      (M'.orientation.restrictOpens_preserves V p) hgd hval) hfe.symm⟩

/-- Some manifold has a sphere tube whose dual functional is onto. -/
private theorem exists_modelTube : ∃ (M' : ClosedFour) (F' : SphereModel → M'.carrier),
    IsSphereTube M' F' ∧ Subsingleton (integralH1 ↥(sphereCore F')ᶜ) := by
  have : SimplyConnectedSpace (BordismB.sphere 3).carrier :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 4) (by norm_num)
  obtain ⟨M', hs⟩ := BordismB.exists_isSphereProductSum_sphere
  obtain ⟨T, F', h, e⟩ := exists_exchange_of_sphereProductSum hs
  exact ⟨M', F', e.sphereTube, e.subsingleton_homologyOne_compl⟩

/-- **The core of a sphere tube has square zero.** -/
theorem IsSphereTube.form_core_eq_zero (hF : IsSphereTube M F)
    {P : LinearMap.BilinForm ℤ (H₂ M.carrier)}
    (hP : IsHomologyIntersectionForm M.orientation P) (γ γ' : H₂ S2) :
    P (push₂ hF.coreMap γ) (push₂ hF.coreMap γ') = 0 := by
  obtain ⟨M', F', hF', hH⟩ := exists_modelTube
  obtain ⟨Q, hQ, -⟩ := existsUnique_form M'.orientation
  obtain ⟨μ, α, a, hμ, hα, ha, -, -, hoff, hsurj⟩ := hF'.exists_dualCocycle hQ
  let V : TopologicalSpace.Opens M'.carrier := ⟨range F', hF'.isOpenEmbedding.isOpen_range⟩
  let eB : SphereModel ≃ₜ V := hF'.isOpenEmbedding.isEmbedding.toHomeomorph
  let f : C(V, M.carrier) := ⟨fun p => F (eB.symm p),
    hF.isOpenEmbedding.continuous.comp eB.symm.continuous⟩
  have hd := fun p => (hF.preservesAt_range hF' (f := f) (fun x y hxy => congrArg F <|
    eB.symm_apply_eq.2 (Subtype.ext hxy)) rfl p)
  let K : Set V := eB '' {q | q.2 = 0}
  have hK : IsCompact K := by
    have : {q : SphereModel | q.2 = 0} = univ ×ˢ {0} := by ext q; simp
    exact (this ▸ isCompact_univ.prod isCompact_singleton).image eB.continuous
  have hKc : (Subtype.val : V → M'.carrier) '' K = sphereCore F' := by
    rw [← image_comp]
    rfl
  obtain ⟨u, hu, huP⟩ := exists_transfer (hF.isOpenEmbedding.comp eB.symm.isOpenEmbedding : _)
    (fun p => (hd p).1) (fun p => (hd p).2) hK hQ hP hμ (hKc.symm ▸ hα) ha
  let s : C(S2, V) := ⟨fun x => eB (x, 0), by fun_prop⟩
  -- the tube has the homology of its core
  obtain ⟨δ, rfl⟩ : ∃ δ, push₂ s δ = u := by
    refine ⟨push₂ ⟨fun p => (eB.symm p).1, by fun_prop⟩ u, ?_⟩
    rw [push₂_comp]
    refine (LinearMap.congr_fun (push₂_congr (g := ContinuousMap.id V)
      ⟨⟨⟨fun q : unitInterval × V => eB ((eB.symm q.2).1, (q.1 : ℝ) • (eB.symm q.2).2),
        by fun_prop⟩, fun p => ?_, fun p => ?_⟩⟩) u).trans
          (push₂_id u)
    · simp [s]
    · simp
  obtain ⟨g, hg⟩ := exists_sphereGenerator
  have hι : ∀ z, push₂ (⟨Subtype.val, continuous_subtype_val⟩ : C(V, M'.carrier)) (push₂ s z) =
      push₂ hF'.coreMap z := fun z => push₂_comp _ _ z
  have hfs : ∀ z, push₂ f (push₂ s z) = push₂ hF.coreMap z := fun z => by
    rw [push₂_comp, show f.comp s = hF.coreMap from
      ContinuousMap.ext fun x => congrArg F (eB.symm_apply_apply _)]
  obtain ⟨n, rfl⟩ := hg δ
  have hn : n ≠ 0 := fun hn => by
    obtain ⟨y, hy⟩ := hsurj hH 1
    rw [← hu, hn] at hy
    simp at hy
  have hzero : Q a (push₂ hF'.coreMap g) = 0 := by
    refine (hoff _).1 ?_
    rw [← hι g]
    exact hF'.push₂_range_mem _
  have h := huP (push₂ s g)
  rw [hι g, hzero, hfs, hfs] at h
  obtain ⟨k, rfl⟩ := hg γ
  obtain ⟨l, rfl⟩ := hg γ'
  simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul] at h ⊢
  simp [(mul_eq_zero.1 h).resolve_left hn]

end HandleCalculus.Wall
