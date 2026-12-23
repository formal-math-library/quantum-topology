/-
Homeomorphisms of surfaces: reflections, boundary circles and isotopy.
-/
import Canon.Lemmas.Manifold.Orientation.FixedPoint
import Canon.Lemmas.Surface.CircleCompletion
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.PlanarSubset
import Canon.Topology.IsotopyClasses

/-!
# Homeomorphisms of surfaces and their boundary circles

## Main results

* `Manifold.Orientation.Preserves.not_conj`: a homeomorphism that preserves orientation is nowhere a
  reflection.
* `Surface.IsCircleCompletion.homeomorph_mem_range_iff`: homeomorphisms of a surface completed by
  circles keep the open piece.
* `Surface.IsOfType.isotopicThrough_of_model`: whether homotopic homeomorphisms are isotopic depends
  on the type of the surface only.
-/

open Set Topology Filter
open scoped Manifold ContDiff NNReal ComplexConjugate

namespace Manifold.Orientation

/-- A map of a surface that preserves orientation is not a reflection near a point. -/
theorem Preserves.not_conj {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) 1 M] {o : Orientation (𝓡 2) M}
    {f : M → M} (h : o.Preserves o f) {e : ℂ → M}
    (he : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ e 0)
    (hf : ∀ᶠ z in 𝓝 (0 : ℂ), f (e z) = e (conj z)) : False := by
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := he.mfderivToContinuousLinearEquiv (by simp)
  have hL : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 2) e 0 (L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    (he.mdifferentiableAt (by simp)).hasMFDerivAt
  have h0 : f (e 0) = e 0 := by simpa using hf.self_of_nhds
  have hfd : MDifferentiableAt (𝓡 2) (𝓡 2) f (e 0) := by
    obtain ⟨B, hB, -⟩ := h (e 0)
    by_contra hn
    let v : TangentSpace (𝓡 2) (e 0) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have h1 : B v = 0 := by rw [hB, mfderiv_zero_of_not_mdifferentiableAt hn]; rfl
    have h2 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0 := B.map_eq_zero_iff.1 h1
    simp at h2
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) f (e 0)
  have hc : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => conj z) 0 (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
    Complex.conjCLE.hasFDerivAt.hasMFDerivAt
  have hL' : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 2) e (conj 0) (L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    rw [map_zero]
    exact hL
  have h1 : A.comp (L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
      (L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
    hasMFDerivAt_unique (hfd.hasMFDerivAt.comp 0 hL)
      ((HasMFDerivAt.comp 0 hL' hc).congr_of_eventuallyEq hf)
  have h2 : (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      (L.toLinearEquiv : ℂ →ₗ[ℝ] _) ∘ₗ (Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) ∘ₗ
        (L.toLinearEquiv.symm : _ →ₗ[ℝ] ℂ) := LinearMap.ext fun v => by
    simpa using DFunLike.congr_fun h1 (L.symm v)
  have h3 := h.det_pos_of_fixed h0 (A := A) fun _ => rfl
  rw [h2, LinearMap.det_conj, Complex.det_conjLIE] at h3
  linarith

end Manifold.Orientation

namespace Surface

open Jordan Metric

/-- The half-open annulus is not planar at its boundary circle. -/
theorem not_isPlanarAt_rim (u : Circle) : ¬ IsPlanarAt ((u, 0) : Circle × ℝ≥0) := by
  have h0 : ∀ z : ↥(ball (0 : ℂ) 1)ᶜ, 1 ≤ ‖(z : ℂ)‖₊ := fun z =>
    NNReal.coe_le_coe.1 (not_lt.1 fun h => z.2 (mem_ball_zero_iff.2 h))
  have h1 : ∀ z : ↥(ball (0 : ℂ) 1)ᶜ, (z : ℂ) ≠ 0 := fun z hz => by simpa [hz] using h0 z
  have hn : ∀ q : Circle × ℝ≥0, ‖rimPoint (q.1, 1 + q.2)‖ = 1 + q.2 := fun q => norm_rimPoint _
  let r : Circle × ℝ≥0 ≃ₜ ↥(ball (0 : ℂ) 1)ᶜ :=
    { toFun := fun q => ⟨rimPoint (q.1, 1 + q.2), by simp [hn]⟩
      invFun := fun z => (dir z, ‖(z : ℂ)‖₊ - 1)
      left_inv := fun q => Prod.ext (dir_rimPoint (by simp)) <| by
        show ‖rimPoint (q.1, 1 + q.2)‖₊ - 1 = q.2
        rw [show ‖rimPoint (q.1, 1 + q.2)‖₊ = 1 + q.2 from NNReal.coe_injective (hn q),
          add_tsub_cancel_left]
      right_inv := fun z => Subtype.ext <| by
        simp only [add_tsub_cancel_of_le (h0 z)]
        exact rimPoint_dir (h1 z)
      continuous_toFun := (continuous_rimPoint.comp (by fun_prop)).subtype_mk
        fun q => by simp [hn]
      continuous_invFun := (continuousOn_dir.comp_continuous continuous_subtype_val h1).prodMk
        ((continuous_nnnorm.comp continuous_subtype_val).sub continuous_const) }
  rw [← isPlanarAt_homeomorph_iff r]
  refine not_isPlanarAt_of_mem_closure_compl _ (isPlanarAt_complex _) ?_
  rw [compl_compl, closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
  exact (hn (u, 0)).le.trans (by simp)

section Completion

variable {U F κ : Type*} [TopologicalSpace U] [TopologicalSpace F] [TopologicalSpace κ]
  [DiscreteTopology κ] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) U] {j : U → F}
  {c : κ × Circle × ℝ≥0 → F}

/-- In a surface completed by circles the planar points are those of the open piece. -/
theorem IsCircleCompletion.isPlanarAt_iff (hF : IsCircleCompletion j c) {x : F} :
    IsPlanarAt x ↔ x ∈ range j := by
  refine ⟨fun hx => (hF.mem_range_iff x).2 fun k u hku => ?_, ?_⟩
  · subst hku
    have hk : IsOpenEmbedding fun q : Circle × ℝ≥0 => (k, q) :=
      .of_continuous_injective_isOpenMap (by fun_prop) (fun _ _ h => (Prod.mk_inj.1 h).2)
        fun V hV => singleton_prod.symm ▸ (isOpen_discrete {k}).prod hV
    exact not_isPlanarAt_rim u (IsPlanarAt.comap (hF.collar.comp hk) hx)
  · rintro ⟨y, rfl⟩
    exact IsPlanarAt.map hF.interior ⟨chartAt _ y, mem_chart_source _ y⟩

/-- A homeomorphism of a surface completed by circles keeps the open piece. -/
theorem IsCircleCompletion.homeomorph_mem_range_iff (hF : IsCircleCompletion j c) (e : F ≃ₜ F)
    {x : F} : e x ∈ range j ↔ x ∈ range j := by
  rw [← hF.isPlanarAt_iff, ← hF.isPlanarAt_iff, isPlanarAt_homeomorph_iff]

end Completion

/-- If the homeomorphisms homotopic to the identity of one surface are isotopic to it, homotopic
homeomorphisms of every surface of the same type are isotopic. -/
theorem IsOfType.isotopicThrough_of_model {F Q : Type*} [TopologicalSpace F] [TopologicalSpace Q]
    {g n : ℕ} (hF : IsOfType F g n 0) (hQ : IsOfType Q g n 0)
    (h : ∀ a : F ≃ₜ F, (a : C(F, F)).Homotopic (ContinuousMap.id F) →
      Homeomorph.IsotopicThrough ⊤ a 1)
    {e e' : Q ≃ₜ Q} (he : (e : C(Q, Q)).Homotopic (e' : C(Q, Q))) :
    Homeomorph.IsotopicThrough ⊤ e e' := by
  obtain ⟨φ⟩ := nonempty_homeomorph_of_isOfType hF hQ
  have h1 : ((φ.trans ((e'⁻¹ * e).trans φ.symm) : F ≃ₜ F) : C(F, F)).Homotopic
      (ContinuousMap.id F) := by
    have h2 := (ContinuousMap.Homotopic.refl ((φ.symm : C(Q, F)).comp (e'.symm : C(Q, Q)))).comp
      (he.comp (.refl (φ : C(F, Q))))
    convert h2 using 1 <;> ext x <;> simp
  obtain ⟨K, hK0, hK1, hK⟩ := Homeomorph.isotopicThrough_iff.1 (h _ h1)
  have h2 : Homeomorph.IsotopicThrough ⊤ (e'⁻¹ * e) 1 := Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun p => φ (K (p.1, φ.symm p.2)), by fun_prop⟩, fun x => by simp [hK0],
      fun x => by simp [hK1], fun t => by
        obtain ⟨k, -, hk⟩ := hK t
        exact ⟨φ.symm.trans (k.trans φ), trivial, fun x => congrArg φ (hk _)⟩⟩
  simpa using (Homeomorph.IsotopicThrough.refl (Subgroup.mem_top e')).mul h2

end Surface
