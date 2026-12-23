/-
Tubes of isotopic framed links correspond under an orientation-preserving map of the ball.
-/
import Canon.Lemmas.Kirby.TraceUnique
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Topology.SphereSmoothOrientation

/-!
# Tubes of isotopic framed links

* `HandleCalculus.exists_diffeomorph_tubes`: tubes of isotopic framed links with the framings as
  linking numbers correspond, up to reflections of their coordinates, under an
  orientation-preserving diffeomorphism of the sphere.
* `HandleCalculus.preservesAt_radialExtension`: the radial extension of such a diffeomorphism
  preserves the orientation of `ℝ⁴` away from the origin.
-/

open Metric Set Module Filter
open scoped Manifold ContDiff Topology

namespace HandleCalculus

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Tubes of isotopic framed links, with the framings as linking numbers of their parallels,
correspond under an orientation-preserving diffeomorphism of the sphere, up to a renumbering and
reflections of the coordinates of the tubes. -/
theorem exists_diffeomorph_tubes {m n : ℕ} {L : Knot.IntFramedLink (𝓡 3) S3 n}
    {L' : Knot.IntFramedLink (𝓡 3) S3 m} (T : Knot.Tube L.toLink) (T' : Knot.Tube L'.toLink)
    (hT : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i)
    (hT' : ∀ i, (T'.corePair i).sphereLinkingNumber 0 1 = L'.framing i) (h : L.IsotopicB L') :
    ∃ (e : Fin m ≃ Fin n) (Ξ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (a b : Fin m → Bool),
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ ∧
        ∀ k (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
          T' k (t, w) = Ξ (T (e k) (if a k then -t else t,
            if b k then (starRingEnd ℂ) w else w)) := by
  obtain ⟨e, ε, hiso, hfr⟩ := h
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hiso.exists_diffeomorph_family_sphere
  have hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) (ψ 1) x) := fun x =>
    (((ψ 1).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
  let T₁ : Knot.Tube L'.toLink :=
    ((T.relabel e.toEmbedding ε).map (ψ 1) (ψ 1).contMDiff (ψ 1).injective hd).copy L'.toLink
      (fun i t => (hψ1 i t).symm)
  have hlk : ∀ k, (T₁.corePair k).sphereLinkingNumber 0 1 =
      (T'.corePair k).sphereLinkingNumber 0 1 := fun k => by
    have h1 : ((T.relabel e.toEmbedding ε).corePair k).IsotopicB (T₁.corePair k) :=
      Knot.Link.isotopic_of_smoothAmbientIsotopic ⟨inferInstance, inferInstance, ψ, hψ, hψ0, rfl⟩
    rw [← h1.sphereLinkingNumber_eq 0 1, Knot.Tube.sphereLinkingNumber_corePair_relabel, hT, hT',
      hfr]
    rfl
  obtain ⟨c₁, hc₁⟩ := T₁.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  obtain ⟨c', hc'⟩ := T'.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  obtain ⟨Ξ, hΞo, hΞ⟩ := (T₁.conjOn c₁).exists_diffeomorph_of_sphereLinkingNumber_eq
    (T'.conjOn c') hc₁ hc' fun i => by
      rw [Knot.Tube.corePair_conjOn, Knot.Tube.corePair_conjOn, hlk i]
  refine ⟨e, (ψ 1).trans Ξ, ε, fun k => xor (ε k) (xor (c₁ k) (c' k)),
    hΞo.comp (Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ hψ0 1)
      (Ξ.mdifferentiable (by simp)) ((ψ 1).mdifferentiable (by simp)), fun k t w hw => ?_⟩
  have h1 : ∀ (c : Bool) (p : ℝ × ℂ), (Knot.Tube.discConjIf c) p =
      (p.1, if c then (starRingEnd ℂ) p.2 else p.2) := by
    intro c p; cases c <;> rfl
  have h2 : ∀ p : ℝ × ℂ, T₁ k p = ψ 1 (T (e k) (Knot.Tube.flipCLE (ε k) p)) := fun p => rfl
  have h3 := hΞ k t (if c' k then (starRingEnd ℂ) w else w) (by
    split_ifs
    · rwa [Complex.norm_conj]
    · exact hw)
  rw [Knot.Tube.conjOn_apply, Knot.Tube.conjOn_apply, h1, h1, h2] at h3
  simp only [Diffeomorph.coe_trans, Function.comp_apply]
  rcases Bool.eq_false_or_eq_true (c' k) with hb | hb <;>
    rcases Bool.eq_false_or_eq_true (c₁ k) with hc | hc <;>
    rcases Bool.eq_false_or_eq_true (ε k) with he | he <;>
    simp [hb, hc, he] at h3 ⊢ <;> exact h3.symm

/-- The radial extension of an orientation-preserving diffeomorphism of the sphere is
differentiable and preserves the orientation of `ℝ⁴` at the points of half the length of unit
vectors. -/
theorem preservesAt_radialExtension (Ξ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hΞ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ) (x : S3) :
    MDifferentiableAt (𝓡 4) (𝓡 4) (Homeomorph.radialExtension Ξ.toHomeomorph)
        ((1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin 4))) ∧
      (Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4)
        (Homeomorph.radialExtension Ξ.toHomeomorph)
        ((1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin 4))) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  have hΞd : MDifferentiableAt (𝓡 3) (𝓡 3) Ξ x := Ξ.mdifferentiable (by simp) x
  set F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun y =>
    ‖y‖ • (Ξ (Manifold.SphereCone.radial x y) : EuclideanSpace ℝ (Fin 4))
  have hFR : ∀ y, F y = Homeomorph.radialExtension Ξ.toHomeomorph y := fun y => by
    by_cases hy : y = 0
    · subst hy
      simp [F, Homeomorph.radialExtension, Homeomorph.radialFun_zero]
    · obtain ⟨s, p, hs, rfl⟩ : ∃ (s : ℝ) (p : S3), 0 < s ∧ y = s • (p : EuclideanSpace ℝ (Fin 4)) :=
        ⟨‖y‖, ⟨‖y‖⁻¹ • y, by simp [norm_smul, hy]⟩, norm_pos_iff.2 hy, by
          simp [smul_smul, hy]⟩
      show F _ = Homeomorph.radialFun Ξ _
      rw [Homeomorph.radialFun, dif_neg hy]
      show ‖s • (p : EuclideanSpace ℝ (Fin 4))‖ • _ = _
      congr 3
      rw [Manifold.SphereCone.radial_smul x hs]
      apply Subtype.ext
      simp [Homeomorph.unitDir, norm_smul, abs_of_pos hs, smul_smul, hs.ne']
  have hF := (Sphere.differentiableAt_norm_smul_comp_radial x hΞd).hasFDerivAt
  set L := fderiv ℝ F (x : EuclideanSpace ℝ (Fin 4))
  have hpos : 0 < LinearMap.det (L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
    obtain ⟨A, hA, hmap⟩ := hΞ x
    exact (Manifold.map_sphereOrientation_eq_iff 3 x (Ξ x) A _
      (Sphere.fderiv_norm_smul_comp_radial_self x hΞd)
      fun u => by rw [hA]; exact (Sphere.fderiv_norm_smul_comp_radial_mvfderiv_coe x hΞd u).symm).1
        ((Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hmap)
  have hhalf : HasFDerivAt (Homeomorph.radialExtension Ξ.toHomeomorph) L
      ((1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin 4))) := by
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => (1 / 2 : ℝ) • F ((2 : ℝ) • y))
        ((1 / 2 : ℝ) • L.comp ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))))
        ((1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin 4))) := by
      have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => (2 : ℝ) • y)
          ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)))
          ((1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin 4))) :=
        (hasFDerivAt_id (𝕜 := ℝ) ((1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin 4)))).const_smul (2 : ℝ)
      have h1 : HasFDerivAt F L ((2 : ℝ) • (1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin 4))) := by
        rw [show (2 : ℝ) • (1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin 4)) = x by simp [smul_smul]]
        exact hF
      exact (h1.comp _ h0).const_smul (1 / 2 : ℝ)
    convert h2.congr_of_eventuallyEq
      (f₁ := Homeomorph.radialExtension Ξ.toHomeomorph) (.of_forall fun y => ?_) using 1
    · ext1 v; simp
    · show _ = (1 / 2 : ℝ) • F ((2 : ℝ) • y)
      rw [← hFR, show F ((2 : ℝ) • y) = (2 : ℝ) • F y from ?_, smul_smul]
      · norm_num
      · rw [hFR, hFR]
        by_cases hy : y = 0
        · simp [hy, Homeomorph.radialExtension, Homeomorph.radialFun_zero]
        · show Homeomorph.radialFun Ξ _ = _ • Homeomorph.radialFun Ξ _
          rw [Homeomorph.radialFun, Homeomorph.radialFun, dif_neg hy,
            dif_neg (smul_ne_zero two_ne_zero hy), norm_smul, smul_smul, Real.norm_two]
          congr 3
          apply Subtype.ext
          simp [Homeomorph.unitDir, norm_smul, smul_smul]
  refine ⟨hhalf.differentiableAt.mdifferentiableAt, ?_⟩
  exact Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
    (by rw [mfderiv_eq_fderiv, hhalf.fderiv]) hpos

end HandleCalculus
