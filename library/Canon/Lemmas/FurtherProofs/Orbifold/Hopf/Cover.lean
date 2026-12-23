/-
The square roots of two complex functions on a manifold, as a manifold.
-/
import Canon.Lemmas.Manifold.Orientation.NormalCoordinates
import Canon.Lemmas.Manifold.RegularLevelTube.LevelSet
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Part
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Basic

/-!
# The cover of a Hopf map

Let two complex functions on a manifold have no common zeros, and let their zeros be simple.  The
points of the manifold, each with a square root of both functions, form a manifold, which lies in
the product of the first one with the plane `ℂ × ℂ` as a closed submanifold.

## Main result

* `FurtherProofs.Orbifold.IsHopfMap.exists_isClosedEmbedding`: the manifold of the square roots.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Topology

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ψ : M → ℂ × ℂ}

/-- The real and imaginary parts of two complex numbers. -/
private def parts : (ℂ × ℂ) ≃L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- The equations of the square roots. -/
private def rootDefect (ψ : M → ℂ × ℂ) (l : Fin 4) (p : M × ℂ × ℂ) : ℝ :=
  parts ((p.2.1 ^ 2, p.2.2 ^ 2) - ψ p.1) l

omit [TopologicalSpace M] in
private theorem mem_zeroSet_rootDefect {p : M × ℂ × ℂ} :
    p ∈ Manifold.zeroSet (rootDefect ψ) ↔ (p.2.1 ^ 2, p.2.2 ^ 2) = ψ p.1 := by
  rw [← sub_eq_zero, ← parts.map_eq_zero_iff, funext_iff]
  rfl

/-- The square roots are cut out regularly. -/
private theorem IsHopfMap.isRegularZeroSet (hψ : IsHopfMap I ψ) :
    Manifold.IsRegularZeroSet (I.prod 𝓘(ℝ, ℂ × ℂ)) (finrank ℝ E) (rootDefect ψ) := by
  let sq : ℂ × ℂ → ℂ × ℂ := fun u => (u.1 ^ 2, u.2 ^ 2)
  have hsq : ContDiff ℝ ∞ sq := (contDiff_fst.pow 2).prodMk (contDiff_snd.pow 2)
  refine ⟨fun l => ?_, fun _ _ => BoundarylessManifold.isInteriorPoint, by simp, ?_⟩
  · exact (((ContinuousLinearMap.proj l).contDiff.comp parts.contDiff).contMDiff).comp
      ((hsq.contMDiff.comp contMDiff_snd).sub (hψ.contMDiff.comp contMDiff_fst))
  rintro ⟨x, u⟩ hp w
  rw [mem_zeroSet_rootDefect] at hp
  let L : E →L[ℝ] ℂ × ℂ := mfderiv I 𝓘(ℝ, ℂ × ℂ) ψ x
  have hL := (hψ.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  have h1 : HasFDerivAt sq (((2 * u.1) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod
      ((2 * u.2) • ContinuousLinearMap.snd ℝ ℂ ℂ)) u :=
    HasFDerivAt.prodMk (by simpa using (hasFDerivAt_fst (𝕜 := ℝ) (p := u)).pow 2)
      (by simpa using (hasFDerivAt_snd (𝕜 := ℝ) (p := u)).pow 2)
  have h2 (l : Fin 4) (v : E) (z : ℂ × ℂ) :
      mfderiv (I.prod 𝓘(ℝ, ℂ × ℂ)) 𝓘(ℝ, ℝ) (rootDefect ψ l) (x, u) (v, z) =
        parts ((2 * u.1 * z.1, 2 * u.2 * z.2) - L v) l := by
    have h3 : HasMFDerivAt (I.prod 𝓘(ℝ, ℂ × ℂ)) 𝓘(ℝ, ℂ × ℂ) (fun p : M × ℂ × ℂ => sq p.2 - ψ p.1)
        (x, u) _ := (h1.hasMFDerivAt.comp (x, u) (hasMFDerivAt_snd (x, u))).sub
          (hL.comp (x, u) (hasMFDerivAt_fst (x, u)))
    have h4 : HasMFDerivAt (I.prod 𝓘(ℝ, ℂ × ℂ)) 𝓘(ℝ, ℝ) (rootDefect ψ l) (x, u) _ :=
      ((ContinuousLinearMap.proj l).comp
        (parts : (ℂ × ℂ) →L[ℝ] (Fin 4 → ℝ))).hasFDerivAt.hasMFDerivAt.comp (x, u) h3
    rw [h4.mfderiv]
    rfl
  have h3 (v : E) : (mfderiv I 𝓘(ℝ, ℂ) (fun y => (ψ y).1) x v : ℂ) = (L v).1 := by
    have h4 : HasMFDerivAt I 𝓘(ℝ, ℂ) (fun y => (ψ y).1) x _ :=
      (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.hasMFDerivAt.comp x hL
    rw [h4.mfderiv]
    rfl
  have h4 (v : E) : (mfderiv I 𝓘(ℝ, ℂ) (fun y => (ψ y).2) x v : ℂ) = (L v).2 := by
    have h4 : HasMFDerivAt I 𝓘(ℝ, ℂ) (fun y => (ψ y).2) x _ :=
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.hasMFDerivAt.comp x hL
    rw [h4.mfderiv]
    rfl
  obtain ⟨z, rfl⟩ := parts.surjective w
  suffices ∃ (v : E) (c : ℂ × ℂ), (2 * u.1 * c.1, 2 * u.2 * c.2) - L v = z by
    obtain ⟨v, c, h5⟩ := this
    exact ⟨(v, c), fun l => (h2 l v c).trans (by rw [h5])⟩
  have h5 : u.1 ^ 2 = (ψ x).1 := congrArg Prod.fst hp
  have h6 : u.2 ^ 2 = (ψ x).2 := congrArg Prod.snd hp
  by_cases h1 : u.1 = 0
  · have h7 : (ψ x).1 = 0 := by rw [← h5, h1, zero_pow two_ne_zero]
    have h8 : u.2 ≠ 0 := fun h => hψ.ne_zero x
      (Prod.ext h7 (h6.symm.trans (by rw [h, zero_pow two_ne_zero]; rfl)))
    obtain ⟨v, hv⟩ : ∃ v : E, (L v).1 = -z.1 :=
      (hψ.surjective_fst h7 (-z.1)).imp fun v hv => (h3 v).symm.trans hv
    refine ⟨v, (0, (z.2 + (L v).2) / (2 * u.2)), Prod.ext ?_ ?_⟩
    · show 2 * u.1 * 0 - (L v).1 = z.1
      rw [hv]
      simp
    · show 2 * u.2 * ((z.2 + (L v).2) / (2 * u.2)) - (L v).2 = z.2
      field_simp
      ring
  by_cases h2 : u.2 = 0
  · obtain ⟨v, hv⟩ : ∃ v : E, (L v).2 = -z.2 :=
      (hψ.surjective_snd (by rw [← h6, h2, zero_pow two_ne_zero]) (-z.2)).imp fun v hv =>
        (h4 v).symm.trans hv
    refine ⟨v, ((z.1 + (L v).1) / (2 * u.1), 0), Prod.ext ?_ ?_⟩
    · show 2 * u.1 * ((z.1 + (L v).1) / (2 * u.1)) - (L v).1 = z.1
      field_simp
      ring
    · show 2 * u.2 * 0 - (L v).2 = z.2
      rw [hv]
      simp
  · refine ⟨0, (z.1 / (2 * u.1), z.2 / (2 * u.2)), ?_⟩
    rw [map_zero, sub_zero]
    exact Prod.ext (by field_simp) (by field_simp)

/-- **The square roots of the two functions are a manifold**, closed in the product of the first one
with the plane. -/
theorem IsHopfMap.exists_isClosedEmbedding {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {ψ : M → ℂ × ℂ} (hψ : IsHopfMap I ψ) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace H N) (_ : IsManifold I ∞ N)
      (q : N → M × ℂ × ℂ), IsClosedEmbedding q ∧ ContMDiff I (I.prod 𝓘(ℝ, ℂ × ℂ)) ∞ q ∧
        (∀ y, Injective (mfderiv I (I.prod 𝓘(ℝ, ℂ × ℂ)) q y)) ∧
          range q = {p | (p.2.1 ^ 2, p.2.2 ^ 2) = ψ p.1} := by
  have h := hψ.isRegularZeroSet
  let _ := h.chartedSpace
  have := h.isManifold
  obtain ⟨N, _, _, hN, ⟨g⟩⟩ := InstantonKnot.exists_diffeomorph_of_equiv (𝓡 (finrank ℝ E)) I
    (.ofFinrankEq (by simp)) (Manifold.zeroSet (rootDefect ψ))
  refine ⟨N, _, _, hN, Subtype.val ∘ g.symm, h.isClosed.isClosedEmbedding_subtypeVal.comp
    g.symm.toHomeomorph.isClosedEmbedding, h.contMDiff_val.comp g.symm.contMDiff, fun y => ?_, ?_⟩
  · rw [mfderiv_comp y (h.contMDiff_val.mdifferentiableAt (by simp))
      (g.symm.contMDiff.mdifferentiableAt (by simp))]
    exact (h.injective_mfderiv_val _).comp
      (g.symm.mfderivToContinuousLinearEquiv (x := y) (by simp)).injective
  · rw [(show Surjective g.symm from g.symm.surjective).range_comp, Subtype.range_coe]
    exact Set.ext fun p => mem_zeroSet_rootDefect

end FurtherProofs.Orbifold
