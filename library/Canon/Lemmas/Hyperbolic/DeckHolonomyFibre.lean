/-
The holonomy of the fibre on the deck group and the holonomy representations at the base points.
-/
import Canon.Hyperbolic.DeckHolonomy
import Canon.Lemmas.Hyperbolic.FibreDevelopingMap

/-!
# The developing map of the fibre and the holonomy representations

A holonomy on the deck group, given by an equivariant developing map on `E × ℝ`, is the same as a
holonomy representation at some base point, read through a point of the cover over it; the
developing map is the lift of the covering of the mapping torus through the base point.

* `Hyperbolic.isDeckHolonomy_iff_isFibreHolonomy`.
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

/-- A holonomy on the deck group is a holonomy representation at a base point, read through the
deck transformation that a point of the cover over it gives to each loop, the loop whose lift
ends at the image under `g` standing for `g⁻¹`. -/
theorem IsDeckHolonomy.exists_isFibreHolonomy (h : IsDeckHolonomy o φ hp r) {x₀ : S}
    (e : p ⁻¹' {x₀}) :
    ∃ r₀ : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      IsFibreHolonomy o φ r₀ ∧
        ∀ γ, r (unop (hp.fundamentalGroupToMulOpposite e γ))⁻¹ = r₀ γ := by
  obtain ⟨K, D, hK, hD, hr⟩ := h
  let r₀ : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
    r.comp ((MulEquiv.inv' G).symm.toMonoidHom.comp (hp.fundamentalGroupToMulOpposite e))
  have hval : ∀ γ, r (unop (hp.fundamentalGroupToMulOpposite e γ))⁻¹ = r₀ γ := fun γ => rfl
  refine ⟨r₀, ⟨K, hK, D (e.1, 0), ?_, fun γ => ?_⟩, hval⟩
  · rw [hD, show p e.1 = x₀ from e.2]
  set c := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) with hc
  set g := unop (hp.fundamentalGroupToMulOpposite e c) with hg
  rw [← hval c, ← hg, map_inv, map_inv, inv_inv]
  refine ⟨K.Γ.inv_mem (hr g).1, fun L h0 hL => ?_⟩
  have hcov := hp.isCoveringMap
  have hs : γ.toContinuousMap 0 = p e.1 := γ.source.trans e.2.symm
  let M := hcov.liftPath γ.toContinuousMap e.1 hs
  have hM0 : M 0 = e.1 := hcov.liftPath_zero _ _ hs
  have hM : ∀ t, p (M t) = γ t := fun t => congrFun (hcov.liftPath_lifts _ _ hs) t
  have hM1 : M 1 = g • e.1 := by
    rw [hg, hp.unop_fundamentalGroupToMulOpposite_smul]
    rfl
  have key : (L : unitInterval → UpperHalfSpace) = fun t => D (M t, 0) :=
    K.proj_isQuotientCoveringMap.isCoveringMap.eq_of_comp_eq L.continuous
      (D.continuous.comp (M.continuous.prodMk continuous_const))
      (funext fun t => by simp only [Function.comp_apply, hL, hD, hM]) 0 (by
        show L 0 = D (M 0, 0)
        rw [h0, hM0])
  rw [congrFun key 1]
  show D (M 1, 0) = _
  rw [hM1, (hr g).2]

/-- A holonomy representation at a base point, read through a point of the cover over it, is a
holonomy on the deck group. -/
theorem isDeckHolonomy_of_isFibreHolonomy {x₀ : S} (e : p ⁻¹' {x₀})
    {r₀ : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h₀ : IsFibreHolonomy o φ r₀)
    (he : ∀ γ, r (unop (hp.fundamentalGroupToMulOpposite e γ))⁻¹ = r₀ γ) :
    IsDeckHolonomy o φ hp r :=
  h₀.exists_developingMap e he

/-- Through any point of the cover, the holonomies on the deck group are the holonomy
representations at some base point. -/
theorem isDeckHolonomy_iff_isFibreHolonomy :
    IsDeckHolonomy o φ hp r ↔ ∃ (x₀ : S) (e : p ⁻¹' {x₀})
      (r₀ : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      IsFibreHolonomy o φ r₀ ∧
        ∀ γ, r (unop (hp.fundamentalGroupToMulOpposite e γ))⁻¹ = r₀ γ := by
  refine ⟨fun h => ?_, fun ⟨_, e, _, h₀, he⟩ => isDeckHolonomy_of_isFibreHolonomy e h₀ he⟩
  obtain ⟨z⟩ := (inferInstance : Nonempty E)
  obtain ⟨r₀, h₀⟩ := h.exists_isFibreHolonomy (x₀ := p z) ⟨z, rfl⟩
  exact ⟨p z, ⟨z, rfl⟩, r₀, h₀⟩

end Hyperbolic

end
