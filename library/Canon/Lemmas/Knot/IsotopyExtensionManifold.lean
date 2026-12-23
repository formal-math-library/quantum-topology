/-
The smooth isotopy extension theorem for links of a manifold without boundary.
-/
import Canon.Lemmas.Knot.IsotopyVelocityField
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Manifold.TimeFlow

/-!
# Isotopic links of a manifold are ambient isotopic

Let `M` be a finite-dimensional σ-compact manifold without boundary, such as the 3-sphere.  The
velocity of a smooth family of links of `M` extends to a field on `M` that depends on time and
has compact support; the flow of this field carries the first link of the family to the last.  So
two links of `M` are isotopic if and only if they are smoothly ambient isotopic.

## Main results

* `Knot.Link.IsotopicB.exists_compactIsotopy`: isotopic links are carried to each other by a
  compactly supported isotopy of the manifold.
* `Knot.Link.isotopicB_iff_ambient`: isotopic means smoothly ambient isotopic.
* `Knot.Link.equivalent_iff_ambient`: the same for oriented links whose components have no order.
-/

open Set Manifold
open scoped Manifold ContDiff

namespace Knot.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [SigmaCompactSpace M] {n : ℕ}

/-- **Isotopy extension.**  A compactly supported isotopy of the manifold carries a link to any
link that is isotopic to it, parameter by parameter. -/
theorem IsotopicB.exists_compactIsotopy {L L' : Link I M n} (h : L.IsotopicB L') :
    ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M, IsCompactlySupportedIsotopy I ψ ∧ ∀ i t, ψ 1 (L i t) = L' i t := by
  have := L.isManifold
  have := L.t2Space
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨F, hF, rfl, rfl⟩ := h
  -- the family, slowed down so that it stays in a compact set
  let G : ℝ → Link I M n := fun u => F (Real.smoothTransition u)
  have hG : IsSmoothFamily G := IsSmoothFamily.comp hF Real.smoothTransition.contDiff
  let T : Set M := ⋃ i, (fun p : ℝ × ℝ => F p.1 i p.2) '' (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi))
  have hT : IsCompact T := isCompact_iUnion fun i =>
    (isCompact_Icc.prod isCompact_Icc).image (hF i).continuous
  obtain ⟨K, hK, hTK⟩ := exists_compact_superset hT
  have hGK : ∀ u i t, G u i t ∈ interior K := fun u i t => hTK <| mem_iUnion.2
    ⟨i, (Real.smoothTransition u, toIcoMod Real.two_pi_pos 0 t),
      ⟨⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩,
        Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 t)⟩,
      IsotopyExtension.apply_toIcoMod _ i 0 t⟩
  obtain ⟨W, hW, hW1, hWG, hW0⟩ :=
    IsotopyExtension.exists_velocity_section hG isOpen_interior hGK
  obtain ⟨ψ, hψ, hψW, -⟩ := exists_isotopy_of_timeField hW hW1 hK
    fun p hp => hW0 p.1 p.2 fun h => hp (interior_subset h)
  refine ⟨ψ, hψ, fun i t => ?_⟩
  -- the points of the family and their images under the isotopy move along the same field
  have hγ : IsMIntegralCurve (fun u => (u, G u i t)) W := fun u => by
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun u' => G u' i t) u :=
      ((hG i).comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    have e : (ContinuousLinearMap.id ℝ ℝ).prod
        (mfderiv 𝓘(ℝ, ℝ) I (fun u' => G u' i t) u : ℝ →L[ℝ] E) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (W (u, G u i t) : ℝ × E) :=
      IsotopyFlow.id_prod_eq_smulRight (E := E) (hW1 _) (hWG u i t)
    exact e ▸ (hasMFDerivAt_id u).prodMk hd.hasMFDerivAt
  have h := isMIntegralCurve_eq_of_contMDiff (t₀ := 0)
    (fun _ => BoundarylessManifold.isInteriorPoint) (hW.of_le (by simp)) (hψW (G 0 i t)) hγ
    (by simp [hψ.2.1])
  simpa [G] using congrArg Prod.snd (congrFun h 1)

/-- **Isotopic means ambient isotopic.**  Two links of a manifold without boundary, such as the
3-sphere, are isotopic exactly when a smooth family of diffeomorphisms of the manifold, starting
at the identity, carries at the time `1` each component of the first to the component of the
second with the same number. -/
theorem isotopicB_iff_ambient {L L' : Link I M n} : L.IsotopicB L' ↔
    SmoothAmbientIsotopic I (fun p : Fin n × ℝ => L p.1 p.2) fun p => L' p.1 p.2 := by
  have := L.isManifold
  have := L.t2Space
  refine ⟨fun h => ?_, isotopic_of_smoothAmbientIsotopic⟩
  obtain ⟨ψ, hψ, hL⟩ := h.exists_compactIsotopy
  exact ⟨inferInstance, inferInstance, ψ, hψ.1, hψ.2.1, funext fun p => hL p.1 p.2⟩

/-- Two oriented links of a manifold without boundary are equivalent exactly when a smooth family
of diffeomorphisms of the manifold, starting at the identity, carries at the time `1` the
components of the first, in some order, to those of the second. -/
theorem equivalent_iff_ambient {L L' : Link I M n} : L.Equivalent L' ↔ ∃ σ : Equiv.Perm (Fin n),
    SmoothAmbientIsotopic I (fun p : Fin n × ℝ => L (σ p.1) p.2) fun p => L' p.1 p.2 :=
  exists_congr fun _ => isotopicB_iff_ambient

end Knot.Link
