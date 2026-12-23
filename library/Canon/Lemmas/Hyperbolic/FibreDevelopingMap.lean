/-
The developing map that belongs to a holonomy representation of the fibre.
-/
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Hyperbolic.FibreBasePoint

/-!
# The developing map of a holonomy representation

* `Hyperbolic.IsFibreHolonomy.exists_developingMap`: a holonomy representation has an equivariant
  developing map on the universal cover of the mapping torus.
-/

open MulOpposite
open scoped Manifold

noncomputable section

universe u

namespace Hyperbolic

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
  {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] {G : Type*} [Group G] [MulAction G E]
  {p : E → S} {o : Manifold.Orientation 𝓘(ℝ, ℂ) S} {φ : S ≃ₜ S}
  {hp : IsQuotientCoveringMap p G} {r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}

/-- A holonomy representation at a base point, read through a point of the cover over it, has a
developing map on the universal cover `E × ℝ` of the mapping torus that is equivariant for it. -/
theorem IsFibreHolonomy.exists_developingMap {x₀ : S} (e : p ⁻¹' {x₀})
    {r₀ : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h₀ : IsFibreHolonomy o φ r₀)
    (he : ∀ γ, r (unop (hp.fundamentalGroupToMulOpposite e γ))⁻¹ = r₀ γ) :
    ∃ (K : CompleteStructure (MappingTorusB φ)) (D : C(E × ℝ, UpperHalfSpace)),
      IsOrientedFor o φ K ∧ (∀ (x : E) (t : ℝ), K.proj (D (x, t)) = MappingTorusB.mk φ (p x, t)) ∧
        ∀ g : G, pslIsometry (r g) ∈ K.Γ ∧
          ∀ (x : E) (t : ℝ), D (g • x, t) = pslIsometry (r g) (D (x, t)) := by
  obtain ⟨K, hK, q₀, hq, hhol⟩ := h₀
  have hcov := hp.isCoveringMap
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have : LocallyPathConnectedSpace E := hcov.locallyPathConnectedSpace
  have : SimplyConnectedSpace (E × ℝ) := SimplyConnectedSpace.prod
  have hK' := K.proj_isQuotientCoveringMap
  let F : C(E × ℝ, MappingTorusB φ) :=
    ⟨fun y => MappingTorusB.mk φ (p y.1, y.2),
      (MappingTorusB.isPresentation_mk (φ := φ)).isCoveringMap.continuous.comp
        ((hp.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have hF : F (e.1, 0) = K.proj q₀ := by
    show MappingTorusB.mk φ (p e.1, 0) = _
    rw [show p e.1 = x₀ from e.2, hq]
  obtain ⟨D, ⟨hD0, hD⟩, -⟩ :=
    hK'.isCoveringMap.existsUnique_continuousMap_lifts F (e.1, 0) q₀ hF.symm
  have hD' : ∀ (x : E) (t : ℝ), K.proj (D (x, t)) = MappingTorusB.mk φ (p x, t) :=
    fun x t => congrFun hD (x, t)
  refine ⟨K, D, hK, hD', fun g => ?_⟩
  obtain ⟨c, hc⟩ := hp.fundamentalGroupToMulOpposite_surjective e (op g)
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep c
  have hval : r₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = (r g)⁻¹ := by
    rw [show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = c from hγ, ← he c, hc,
      unop_op, map_inv]
  have hmem : pslIsometry (r g) ∈ K.Γ := by
    have := K.Γ.inv_mem (hhol γ).1
    rwa [hval, map_inv, inv_inv] at this
  refine ⟨hmem, fun x t => ?_⟩
  have hs : γ.toContinuousMap 0 = p e.1 := γ.source.trans e.2.symm
  let M := hcov.liftPath γ.toContinuousMap e.1 hs
  have hM0 : M 0 = e.1 := hcov.liftPath_zero _ _ hs
  have hM : ∀ t, p (M t) = γ t := fun t => congrFun (hcov.liftPath_lifts _ _ hs) t
  have hM1 : M 1 = g • e.1 := by
    rw [← unop_op g, ← hc, hp.unop_fundamentalGroupToMulOpposite_smul, ← hγ]
    rfl
  have hend := (hhol γ).2 ⟨fun t => D (M t, 0), D.continuous.comp
      (M.continuous.prodMk continuous_const)⟩
    (show D (M 0, 0) = q₀ by rw [hM0, hD0]) fun t => by
      show K.proj (D (M t, 0)) = _
      rw [hD', hM]
  rw [hval, map_inv, inv_inv] at hend
  have hbase : D (g • e.1, 0) = pslIsometry (r g) (D (e.1, 0)) := by
    rw [hD0, ← hM1]
    exact hend
  have := hp.toContinuousConstSMul
  have hfun : (fun y : E × ℝ => D (g • y.1, y.2)) = fun y => pslIsometry (r g) (D y) :=
    hK'.isCoveringMap.eq_of_comp_eq (D.continuous.comp (by fun_prop))
      ((pslIsometry (r g)).continuous.comp D.continuous)
      (funext fun y => by
        show K.proj (D (g • y.1, y.2)) = K.proj ((⟨_, hmem⟩ : K.Γ) • D y)
        rw [hK'.map_smul, hD', hp.map_smul]
        exact (hD' y.1 y.2).symm)
      (e.1, 0) hbase
  exact congrFun hfun (x, t)

end Hyperbolic

end
