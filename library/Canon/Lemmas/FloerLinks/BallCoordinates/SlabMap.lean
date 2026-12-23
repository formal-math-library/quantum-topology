/-
Product coordinates and a chart of the sphere as a map of the slab into four-space.
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.PolarChart
import Canon.Lemmas.FloerLinks.BallCoordinates.ShellCoordinates

/-!
# The slab in four-space

Product coordinates of a morphism of linked balls, taken after a chart of the sphere minus a
point, extend to a diffeomorphism of an open set around the slab `ℝ³ × [0, 1]` onto an open set of
four-space, read in coordinates of the outer ball.

## Main results

* `FloerLinks.Ball.exists_slabMap`: that diffeomorphism.
-/

open Set Function Metric Module Manifold FoamCat
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- **The slab in four-space.** -/
theorem exists_slabMap {X Y : BallLink} {f : BallCobordism X Y}
    {Θ : sphere (0 : E₄) 1 × ℝ → Y.space} (hΘ : f.IsAnnulusChart Θ) {q : sphere (0 : E₄) 1}
    {τ : E₃ → sphere (0 : E₄) 1} (hτ : IsSphereChart q τ) :
    ∃ (P : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space) (M : OpenPartialHomeomorph (E₃ × ℝ) E₄),
      (∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
        (x, t) ∈ M.source ∧ M (x, t) = UnitBall.val (P.symm (Θ (τ x, t)))) ∧
      ContDiffOn ℝ ∞ M M.source ∧ ContDiffOn ℝ ∞ M.symm M.target ∧
      ∀ w ∈ M.source, Bijective (fderiv ℝ M w) := by
  have : Fact (finrank ℝ E₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨P, -, K, -, -, -, hK, -, hKs, -, hKd, -, hKE⟩ := exists_shellCoordinates hΘ
  let σ : (E₃ × ℝ) ≃L[ℝ] ℝ × E₃ := ContinuousLinearEquiv.prodComm ℝ E₃ ℝ
  set G : E₃ × ℝ → E₄ := polarPoint τ ∘ σ
  set U : Set (E₃ × ℝ) := {v | -1 < v.2} ∩ G ⁻¹' K.source
  have hG : ContDiff ℝ ∞ G := (contDiff_polarPoint hτ.1).comp σ.contDiff
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_snd).inter (K.open_source.preimage hG.continuous)
  have hinj : InjOn (K ∘ G) U := fun v hv v' hv' e => σ.injective (by
    rw [← polarChart_polarPoint hτ (p := σ v) hv.1, ← polarChart_polarPoint hτ (p := σ v') hv'.1]
    exact congrArg (polarChart τ) (K.injOn hv.2 hv'.2 e))
  have hs : ContDiffOn ℝ ∞ (K ∘ G) U := hKs.comp hG.contDiffOn fun v hv => hv.2
  have hd : ∀ v ∈ U, Bijective (fderiv ℝ (K ∘ G) v) := fun v hv => by
    rw [fderiv_comp v ((hKs.contDiffAt (K.open_source.mem_nhds hv.2)).differentiableAt (by simp))
      (hG.differentiable (by simp) v), fderiv_comp v
      ((contDiff_polarPoint hτ.1).differentiable (by simp) _) σ.differentiableAt, σ.fderiv]
    exact (hKd _ hv.2).comp ((bijective_fderiv_polarPoint hτ (p := σ v) hv.1).comp σ.bijective)
  let A : ∀ v ∈ U, (E₃ × ℝ) ≃L[ℝ] E₄ := fun v hv =>
    (LinearEquiv.ofBijective (fderiv ℝ (K ∘ G) v).toLinearMap (hd v hv)).toContinuousLinearEquiv
  have hA : ∀ v (hv : v ∈ U), HasFDerivAt (K ∘ G) (A v hv : (E₃ × ℝ) →L[ℝ] E₄) v := fun v hv =>
    ((hs.contDiffAt (hU.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt.congr_fderiv
      (by ext u <;> rfl)
  have hopen : IsOpenMap (U.domRestrict (K ∘ G)) := by
    refine IsOpenMap.of_nhds_le fun ⟨v, hv⟩ => ?_
    rw [show U.domRestrict (K ∘ G) = (K ∘ G) ∘ Subtype.val from rfl, ← Filter.map_map,
      map_nhds_subtype_coe_eq_nhds hv (hU.mem_nhds hv),
      ((hs.contDiffAt (hU.mem_nhds hv)).hasStrictFDerivAt' (hA v hv)
        (by simp)).map_nhds_eq_of_equiv]
    exact le_rfl
  let M : OpenPartialHomeomorph (E₃ × ℝ) E₄ :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv (K ∘ G) U)
      hs.continuousOn hopen hU
  refine ⟨P, M, fun x t ht => ?_, hs, fun z hz => ?_, hd⟩
  · exact ⟨⟨show -1 < t by linarith [ht.1], hK (shellAt_mem_roundShell (τ x) ht)⟩,
      hKE (τ x) t ht⟩
  · have hv : M.symm z ∈ U := M.map_target hz
    exact (M.contDiffAt_symm hz (hA _ hv) (hs.contDiffAt (hU.mem_nhds hv))).contDiffWithinAt

end FloerLinks.Ball

end
