/-
Charts on the basin of a source: the notions of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Morse.BasinChart
import Canon.Lemmas.Links2.Proofs.ManifoldOrientation.PreservesAt
import Canon.Lemmas.Links2.Proofs.Morse.FlowLimits
import Canon.Lemmas.Links2.Proofs.Morse.GradientLike
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SourceBasin
import Canon.Published2.Morse.BasinChart

/-!
# Charts on the basin of a source

The proofs identify Euclidean space with the basin of a source of a vector field so that the
dilations become the flow.  The inverse map is a linear chart of index zero of the field, with the
whole space as its image.  On the basin of the source of a Heegaard flow, with orientations, these
are the official basin charts.

## Main results

* `Published2.Links.Morse.isBasinMap_iff`: identifications without orientations.
* `Published2.Links.Morse.isBasinChart_iff`: basin charts.
-/

open Set Filter Published2.Morse
open scoped Manifold ContDiff Topology

namespace Published2.Links.Morse

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M} {p : M} {E : EuclideanSpace ℝ (Fin n) → M}

/-- The identifications of Euclidean space with the basin of `p` in the sense of the proofs are the
inverses of the official linear charts of index zero whose image is the whole space. -/
theorem isBasinMap_iff
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hφ : Canon.IsFlowOf φ X) :
    Canon.IsBasinMap φ p E ↔ ∃ χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
      IsLinearChart (𝓡 n) X p 0 χ ∧ χ.target = univ ∧ ⇑χ.symm = E := by
  have hlim {x} := mem_unstableManifold_iff_tendsto (I := 𝓡 n) (hX.of_le (by simp))
    hφ.map_zero hφ.isIntegralCurve (p := p) (x := x)
  constructor
  · intro h
    have : Nonempty M := ⟨p⟩
    let Φ := h.isLocalDiffeomorph.toPartialDiffeomorphOfInjective h.injective
    refine ⟨Φ.symm.toOpenPartialHomeomorph, ⟨⟨Φ.contMDiffOn_invFun, Φ.contMDiffOn_toFun,
      ⟨0, h.map_zero⟩, ?_⟩, n.zero_le, ?_⟩, rfl, rfl⟩
    · exact h.map_zero ▸ h.invFun_apply 0
    · rintro _ ⟨y, rfl⟩
      have h1 := (h.isLocalDiffeomorphAt_invFun (mem_range_self y)).mdifferentiableAt (by simp)
      rw [← hφ.map_zero (E y)] at h1
      -- both sides are the velocity at time zero of the orbit, read in space
      have h2 := h1.hasMFDerivAt.comp (0 : ℝ) (hφ.isIntegralCurve (E y) 0)
      have h3 : HasDerivAt (fun t => Real.exp t • y) y 0 := by
        simpa using (Real.hasDerivAt_exp 0).smul_const y
      have h4 : (Function.invFun E ∘ fun t => φ t (E y)) = fun t => Real.exp t • y :=
        funext fun t => (h.invFun_flow (mem_range_self y) t).trans (by rw [h.invFun_apply])
      rw [h4] at h2
      have h5 : mfderiv (𝓡 n) (𝓡 n) (Function.invFun E) (φ 0 (E y)) ((1 : ℝ) • X (φ 0 (E y))) =
          (1 : ℝ) • y := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) => L 1)
        (hasMFDerivAt_unique h2 h3.hasFDerivAt.hasMFDerivAt)
      rw [one_smul, one_smul, hφ.map_zero] at h5
      exact h5.trans ((standardField_zero_apply _).trans (h.invFun_apply y)).symm
  · rintro ⟨χ, h, ht, rfl⟩
    have hmem : ∀ y, y ∈ χ.target := fun y => ht ▸ mem_univ y
    refine ⟨fun y => ?_, fun y z e => χ.symm.injOn (hmem y) (hmem z) e, ?_, ?_, fun t y => ?_⟩
    · exact ⟨⟨χ.symm.toPartialEquiv, χ.symm.open_source, χ.symm.open_target, h.contMDiffOn_symm,
        h.contMDiffOn⟩, hmem y, fun _ _ => rfl⟩
    · rw [← h.apply_eq_zero, χ.left_inv h.mem_source]
    · rw [← image_univ, ← ht, χ.symm_image_target_eq_source, h.source_eq_unstableManifold ht]
      exact ext fun x => hlim
    · exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
        (hX.of_le (by simp)) (fun t => h.hasMFDerivAt_exp_smul (hmem _))
        (hφ.isIntegralCurve (χ.symm y)) (by simp [hφ.map_zero])) t

/-- The inverse of a chart that preserves orientations preserves them. -/
private theorem preservesOrientationAt_symm {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) 1 N]
    {o : Canon.ManifoldOrientation (𝓡 n) M} {o' : Canon.ManifoldOrientation (𝓡 n) N}
    {χ : OpenPartialHomeomorph M N} (hχ : χ.MDifferentiable (𝓡 n) (𝓡 n)) {x : M} (hx : x ∈ χ.source)
    (h : Canon.PreservesOrientationAt o o' χ x) :
    Canon.PreservesOrientationAt o' o χ.symm (χ x) :=
  h.of_comp_right ((Canon.preservesOrientationAt_id x).congr
    (eventually_of_mem (χ.open_source.mem_nhds hx) fun _ hz => χ.left_inv hz))
    (hχ.symm.mdifferentiableAt (χ.map_source hx)) (hχ.mdifferentiableAt hx)

/-- The basin charts of the proofs for a Heegaard flow are the inverses of the official basin charts
of its source. -/
theorem isBasinChart_iff {M : Canon.ClosedOrientedManifold 3} {H : Canon.HeegaardFlow M}
    {E : EuclideanSpace ℝ (Fin 3) → M.carrier} :
    H.IsBasinChart E ↔ ∃ χ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3)),
      IsBasinChart (Manifold.Orientation.ofOther M.orientation) H.field H.source χ ∧
        ⇑χ.symm = E := by
  have key : ∀ (χ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))) x,
      (Manifold.Orientation.ofOther M.orientation).PreservesAt (Manifold.Orientation.euclidean 3)
          χ x ↔
        Canon.PreservesOrientationAt M.orientation (Canon.standardOrientation 3) χ x := by
    intro χ x
    rw [← Manifold.Orientation.toOther_euclidean]
    exact Manifold.Orientation.preservesAt_iff_other _ _ χ x
  constructor
  · intro h
    obtain ⟨χ, h1, ht, rfl⟩ := (isBasinMap_iff H.contMDiff_field H.isFlow).1 h.toIsBasinMap
    refine ⟨χ, ⟨h1, h1.source_eq_unstableManifold ht, ht, fun x hx => (key χ x).2 ?_⟩, rfl⟩
    have := preservesOrientationAt_symm h1.mdifferentiable.symm (χ.map_source hx) (h.positive (χ x))
    rwa [χ.left_inv hx] at this
  · rintro ⟨χ, h, rfl⟩
    refine ⟨(isBasinMap_iff H.contMDiff_field H.isFlow).2 ⟨χ, h.toIsLinearChart, h.target_eq, rfl⟩,
      fun y => ?_⟩
    have hy : y ∈ χ.target := h.target_eq ▸ mem_univ y
    have := preservesOrientationAt_symm h.mdifferentiable (χ.map_target hy)
      ((key χ _).1 (h.preservesAt _ (χ.map_target hy)))
    rwa [χ.right_inv hy] at this

end Published2.Links.Morse
