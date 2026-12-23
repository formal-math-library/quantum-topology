import Canon.Lemmas.HandleCalculus.Proofs.Extension.Transplant
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Criterion.Supported
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs

/-!
# The criterion on closed 3-manifolds made of space and a point

If every orientation-preserving diffeomorphism of space which keeps the unit ball is equivalent to
the identity as a marking, then every orientation-preserving diffeomorphism of a closed connected
3-manifold made of an embedded space and one further point, such as the 3-sphere, is isotopic to
the identity: the disc theorem makes it the identity near the point, and the criterion in space
removes what is left.

## Main results

* `HandleCalculus.Gamma4.isIsotopicToIdIn_of_supported_space`;
* `HandleCalculus.Gamma4.isIsotopicToIdIn_of_space_add_point`.
-/

noncomputable section

open Set Function Filter Module Topology
open scoped Manifold ContDiff

namespace HandleCalculus.Gamma4

open Canon (ManifoldOrientation IsOrientationPreserving PreservesOrientationAt IsIsotopicToIdIn)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace E3 F] [T2Space F]

/-- A diffeomorphism of a 3-manifold which moves no point outside a compact part of an embedded
space is isotopic to the identity inside that space, if the criterion holds. -/
theorem isIsotopicToIdIn_of_supported_space
    (H : ∀ k : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsPositive k → k '' unitBall = unitBall →
      MarkingEquiv k (Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞))
    {e : E3 → F} (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e) (hinj : Injective e) {C : Set E3}
    (hC : IsCompact C) (h : F ≃ₘ⟮𝓡 3, 𝓡 3⟯ F) (hh : ∀ x ∉ e '' C, h x = x) :
    IsIsotopicToIdIn (𝓡 3) (range e) h := by
  obtain ⟨ψ, K, hK, -, hKC, hψK, hψ⟩ := exists_transplant_symm (a := e) isOpen_univ hinj.injOn
    (fun x _ => he x) (hC.image he.contMDiff.continuous) (image_mono (subset_univ C)) h hh
  convert Canon.isIsotopicToIdIn_extendById_of_supported he hinj subset_rfl
    (isSupportedDiffeotopic_of_markingEquiv_refl H ψ hK hψK) using 1
  funext x
  by_cases hx : x ∈ range e
  · obtain ⟨q, rfl⟩ := hx
    rw [Canon.extendById_apply hinj, hψ q (mem_univ q)]
  · rw [show Canon.extendById e (⇑ψ) x = x from extend_apply' _ _ _ hx]
    exact hh x fun h' => hx (image_subset_range e C h')

variable [IsManifold (𝓡 3) ∞ F] [CompactSpace F] [ConnectedSpace F]

/-- **The criterion.** On a closed 3-manifold made of an embedded space and one further point
every orientation-preserving diffeomorphism is isotopic to the identity, if every
orientation-preserving diffeomorphism of space which keeps the unit ball is equivalent to the
identity as a marking. -/
theorem isIsotopicToIdIn_of_space_add_point
    (H : ∀ k : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsPositive k → k '' unitBall = unitBall →
      MarkingEquiv k (Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞))
    (o : ManifoldOrientation (𝓡 3) F) {e : E3 → F} (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e)
    (hinj : Injective e) {P : F} (hr : range e = {P}ᶜ) (φ : F ≃ₘ⟮𝓡 3, 𝓡 3⟯ F)
    (hφ : IsOrientationPreserving o o φ) : IsIsotopicToIdIn (𝓡 3) univ φ := by
  obtain ⟨c, hc, hemb, -, hc0⟩ :=
    Canon.exists_modelSpace_embedding_subset (E := E3) isOpen_univ (mem_univ P)
  let p : Orientation ℝ E3 (Fin (finrank ℝ E3)) := (Module.finBasis ℝ _).orientation
  obtain ⟨o', ho', hco⟩ : ∃ o' : ManifoldOrientation (𝓡 3) F,
      IsOrientationPreserving o' o' φ ∧
      PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) o' c 0 := by
    rcases Canon.preservesOrientationAt_or_neg (o := ManifoldOrientation.ofVectorSpace p) (o' := o)
      (Canon.bijective_differential (hc 0) (by simp)) with h | h
    · exact ⟨o, hφ, h⟩
    · exact ⟨-o, fun y => Canon.preservesOrientationAt_neg_neg_iff.2 (hφ y), h⟩
  have hφc : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ ∘ c) 0 :=
    (hc 0).comp (g := φ) (hg := φ.isLocalDiffeomorph _)
  obtain ⟨g, hg, hgerm⟩ := Canon.exists_isCompactlyIsotopicToId_germs (n := 3) (by norm_num)
    (ι := Unit) (j := fun _ => φ ∘ c) (j' := fun _ => c) (fun _ => hφc) (fun _ => hc 0)
    (fun _ => PreservesOrientationAt.comp (ho' (c 0)) hco
      (φ.contMDiff.mdifferentiableAt (by simp)) (hc.contMDiff.mdifferentiableAt (by simp)))
    (fun _ => hco) (fun _ _ _ => rfl) fun _ _ _ => rfl
  obtain ⟨gd, hgd⟩ := hg.isIsotopicToIdIn_univ.exists_diffeomorph
  -- near the extra point nothing moves, so the support is a compact part of the space
  obtain ⟨W, hWsub, hWo, hW⟩ := mem_nhds_iff.1 (hgerm ())
  have hcW : IsOpen (c '' W) := hemb.isOpenMap W hWo
  have hPW : P ∈ c '' W := ⟨0, hW, hc0⟩
  have hfix : ∀ y ∈ c '' W, g (φ y) = y := by
    rintro y ⟨q, hq, rfl⟩
    exact hWsub hq
  have hC : IsCompact (e ⁻¹' (c '' W)ᶜ) := by
    refine (IsOpenEmbedding.of_continuous_injective_isOpenMap he.contMDiff.continuous hinj
      he.isOpenMap).isInducing.isCompact_preimage' hcW.isClosed_compl.isCompact ?_
    rw [hr]
    exact fun y hy h => hy (mem_singleton_iff.1 h ▸ hPW)
  have hk := isIsotopicToIdIn_of_supported_space H he hinj hC (φ.trans gd) fun y hy => by
    show gd (φ y) = y
    rw [hgd]
    refine hfix y (not_not.1 fun hn => hy ?_)
    obtain ⟨q, rfl⟩ : y ∈ range e := by
      rw [hr]
      exact fun h => hn (mem_singleton_iff.1 h ▸ hPW)
    exact ⟨q, hn, rfl⟩
  obtain ⟨g', hg', hg'g, -⟩ := hg.isIsotopicToIdIn_univ.exists_inverse
  have hf := hg'.comp (hk.mono (subset_univ _))
  rwa [show g' ∘ ⇑(φ.trans gd) = φ from funext fun y => by
    show g' (gd (φ y)) = _
    rw [hgd, hg'g]] at hf

end HandleCalculus.Gamma4

end
