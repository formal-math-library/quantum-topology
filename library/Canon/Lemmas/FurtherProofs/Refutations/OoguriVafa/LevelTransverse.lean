/-
Surfaces on regular levels of a four-chain.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.FourChain

/-!
# Surfaces on regular levels

Let `t` be a smooth map from a manifold of dimension six to a space of dimension four.  A closed
surface on a level of `t` is transverse to a four-chain when the level is a regular one of the
restriction of `t` to the chain.

## Main results

* `FurtherProofs.OoguriVafa.isTransverse_of_level`: this criterion.
-/

open Function Module Set SkeinCount
open scoped ContDiff Manifold

namespace FurtherProofs.OoguriVafa

/-- If a linear map from a space of dimension six to one of dimension four is onto on the image of
`dc` and vanishes on the plane that is the image of `du`, these two images span. -/
theorem exists_add_eq_of_quotient {U W E V : Type*} [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] [AddCommGroup W] [Module ℝ W] [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup V] [Module ℝ V] {du : U →ₗ[ℝ] E} {dc : W →ₗ[ℝ] E}
    {dt : E →ₗ[ℝ] V} (hE : finrank ℝ E = finrank ℝ U + finrank ℝ V) (hu : Injective du)
    (h0 : ∀ x, dt (du x) = 0) (hc : ∀ y, ∃ b, dt (dc b) = y) (v : E) : ∃ a b, du a + dc b = v := by
  have hker : LinearMap.range du = LinearMap.ker dt := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact h0 x
    · have h := dt.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 fun y => ⟨_, (hc y).choose_spec⟩, finrank_top] at h
      rw [LinearMap.finrank_range_of_inj hu]
      omega
  obtain ⟨b, hb⟩ := hc (dt v)
  have hm : v - dc b ∈ LinearMap.ker dt := by
    rw [LinearMap.mem_ker, map_sub, hb, sub_self]
  rw [← hker] at hm
  obtain ⟨a, ha⟩ := hm
  exact ⟨a, b, by rw [ha, sub_add_cancel]⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X}
  {o : Manifold.Orientation IM M} {v : ∀ m : M, TangentSpace IM m}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A closed surface on a regular level is transverse to the chain.** -/
theorem isTransverse_of_level (C : FourChain J i o v) (hE : finrank ℝ E = 6)
    (hV : finrank ℝ V = 4) {t : X → V} (ht : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ t) {τ : V}
    (hτ : ∀ w, (𝓡∂ 4).IsInteriorPoint w → t (C.toFun w) = τ →
      Surjective (mfderiv (𝓡∂ 4) 𝓘(ℝ, V) (t ∘ C.toFun) w))
    (hL : ∀ m, t (i m) ≠ τ) (hS : (𝓡∂ 2).boundary S = ∅) {u : S → X}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (hd : ∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p))
    (hut : ∀ p, t (u p) = τ) : C.IsTransverse u := by
  have hC := C.isFourChain.contMDiff
  refine ⟨hu, fun p hp => (notMem_empty p (hS ▸ hp)).elim, fun p _ => ?_, fun p _ w hw => ?_⟩
  · rintro ⟨m, hm⟩
    exact hL m (hm ▸ hut p)
  · have hi : (𝓡∂ 4).IsInteriorPoint w := by
      by_contra hb
      obtain ⟨m, rfl⟩ : w ∈ range C.edge := C.isFourChain.isBoundary.2.2.1.ge
        (((𝓡∂ 4).isBoundaryPoint_iff_not_isInteriorPoint w).2 hb)
      exact hL _ ((congrArg t (hw.trans (C.isFourChain.apply_edge m)).symm).trans (hut p))
    have h1 := hτ w hi (hw ▸ hut p)
    have ht' : ∀ x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) t x := ht.mdifferentiable (by simp)
    have h2 := mfderiv_comp w (ht' _) (hC.mdifferentiable (by simp) w)
    have h3 := mfderiv_comp p (ht' (u p)) (hu.mdifferentiable (by simp) p)
    rw [show t ∘ u = fun _ => τ from funext hut, mfderiv_const] at h3
    rw [h2] at h1
    intro a
    obtain ⟨x, y, hxy⟩ := exists_add_eq_of_quotient (E := E) (V := V)
      (du := (show EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E from
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p).toLinearMap))
      (dc := (show EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E from
        (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) C.toFun w).toLinearMap))
      (dt := (show E →ₗ[ℝ] V from (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) t (C.toFun w)).toLinearMap))
      (by rw [hE, hV, finrank_euclideanSpace_fin]) (hd p)
      (fun x => hw ▸ (DFunLike.congr_fun h3 x).symm) h1 a
    exact ⟨(x, y), hxy⟩

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
