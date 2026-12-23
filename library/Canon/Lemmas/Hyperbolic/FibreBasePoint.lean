/-
The holonomy along a fibre at another base point.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Hyperbolic.FibreHolonomy

/-!
# Change of base point of the holonomy along a fibre

Along a path between the base points the deck transformation of a loop does not change, and a
holonomy representation gives a holonomy representation at the other base point.

* `IsQuotientCoveringMap.fundamentalGroupToMulOpposite_changeBasePoint`.
* `Hyperbolic.IsFibreHolonomy.changeBasePoint`.
-/

namespace IsQuotientCoveringMap

open MulOpposite

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {p : E → X}

/-- The deck transformation of a loop, read at the ends of a path of the cover, is the same for
the loop and for its transport along the image of the path. -/
theorem fundamentalGroupToMulOpposite_changeBasePoint (hp : IsQuotientCoveringMap p G)
    {x x₁ : X} (e : p ⁻¹' {x}) (e₁ : p ⁻¹' {x₁}) (γ : Path e₁.1 e.1) (δ : Path x₁ x)
    (hδ : ∀ t, δ t = p (γ t)) (c : FundamentalGroup X x₁) :
    hp.fundamentalGroupToMulOpposite e (FundamentalGroup.fundamentalGroupMulEquivOfPath δ c) =
      hp.fundamentalGroupToMulOpposite e₁ c := by
  have hcov := hp.isCoveringMap
  refine hp.fundamentalGroupToMulOpposite_apply_eq_Iff.2 ?_
  set g := unop (hp.fundamentalGroupToMulOpposite e₁ c)
  have hge : g • e₁.1 = (hcov.monodromy c e₁).1 := hp.unop_fundamentalGroupToMulOpposite_smul
  have hgx₁ : p (g • e₁.1) = x₁ := by rw [hp.map_smul]; exact e₁.2
  have hgx : p (g • e.1) = x := by rw [hp.map_smul]; exact e.2
  have h1 : hcov.monodromy (Path.Homotopic.Quotient.mk δ.symm) e = e₁ :=
    hcov.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk γ.symm)
      (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t =>
        (hδ (unitInterval.symm t)).symm)))
  have h2 : hcov.monodromy c e₁ = ⟨g • e₁.1, hgx₁⟩ := Subtype.ext hge.symm
  have h3 : hcov.monodromy (Path.Homotopic.Quotient.mk δ) ⟨g • e₁.1, hgx₁⟩ = ⟨g • e.1, hgx⟩ :=
    hcov.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk
      (γ.map (hp.toContinuousConstSMul.continuous_const_smul g)))
      (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t =>
        (hp.map_smul g).trans (hδ t).symm)))
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
  refine (congrArg Subtype.val (Eq.trans ?_ h3)).symm
  rw [← h2]
  conv_rhs => rw [← h1]
  exact (hcov.monodromy_trans_apply _ _ _).trans (hcov.monodromy_trans_apply _ _ _)

end IsQuotientCoveringMap

noncomputable section

universe u

namespace Hyperbolic

open Topology
open scoped Manifold

variable {S : Type u} [TopologicalSpace S] {φ : S ≃ₜ S}

/-- The holonomy along the fibre, transported along a path of the fibre, is the holonomy at the
end of the lift of the path. -/
theorem IsHolonomyAlong.exists_changeBasePoint {K : CompleteStructure (MappingTorusB φ)}
    {x₀ x₁ : S} {q₀ : UpperHalfSpace}
    {r : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : IsHolonomyAlong K q₀ r) (δ : Path x₁ x₀) :
    ∃ q₁, IsHolonomyAlong K q₁
      (r.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).toMonoidHom) := by
  have hp := K.proj_isQuotientCoveringMap
  have hc := hp.isCoveringMap
  let δ' := δ.map (fibreInclusion φ).continuous
  have hs : δ'.symm.toContinuousMap 0 = K.proj q₀ :=
    (δ'.symm.source).trans h.1.symm
  let M := hc.liftPath δ'.symm.toContinuousMap q₀ hs
  have hM0 : M 0 = q₀ := hc.liftPath_zero _ _ hs
  have hM : ∀ t, K.proj (M t) = δ'.symm t := fun t => congrFun (hc.liftPath_lifts _ _ hs) t
  have hq₁ : K.proj (M 1) = MappingTorusB.mk φ (x₁, 0) := (hM 1).trans δ'.symm.target
  let Γ : Path (M 1) q₀ := (⟨M, hM0, rfl⟩ : Path q₀ (M 1)).symm
  have hΓ : ∀ t, δ' t = K.proj (Γ t) := fun t => by
    show δ' t = K.proj (M (unitInterval.symm t))
    rw [hM]
    show δ' t = δ' (unitInterval.symm (unitInterval.symm t))
    rw [unitInterval.symm_symm]
  refine ⟨M 1, hq₁, fun γ => ?_⟩
  obtain ⟨γ', hγ'⟩ := Quotient.exists_rep (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
  have hr : (r.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).toMonoidHom)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) := congrArg r hγ'.symm
  obtain ⟨hmem, hend⟩ := h.2 γ'
  rw [hr]
  refine ⟨hmem, fun L h0 hL => ?_⟩
  obtain ⟨L', h0', hL'⟩ := exists_fibre_lift K h.1 γ'
  have e₀ := hend L' h0' hL'
  rw [← monodromy_fibre K h.1 γ' L' h0' hL', ← hp.unop_fundamentalGroupToMulOpposite_smul] at e₀
  have hg : MulOpposite.unop (hp.fundamentalGroupToMulOpposite ⟨q₀, h.1⟩
      (FundamentalGroup.map (fibreInclusion φ) x₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')))) =
      (⟨_, hmem⟩ : K.Γ)⁻¹ :=
    hp.isCancelSMul.right_cancel _ _ q₀ e₀
  rw [← monodromy_fibre K hq₁ γ L h0 hL, ← hp.unop_fundamentalGroupToMulOpposite_smul]
  have hmap : FundamentalGroup.map (fibreInclusion φ) x₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath δ'
        (FundamentalGroup.map (fibreInclusion φ) x₁
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) :=
    (congrArg (FundamentalGroup.map (fibreInclusion φ) x₀) hγ').trans
      (FundamentalGroup.map_fundamentalGroupMulEquivOfPath _ δ _)
  rw [hmap] at hg
  have hg₁ := (congrArg MulOpposite.unop (hp.fundamentalGroupToMulOpposite_changeBasePoint
    ⟨q₀, h.1⟩ ⟨M 1, hq₁⟩ Γ δ' hΓ (FundamentalGroup.map (fibreInclusion φ) x₁
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))).symm.trans hg
  exact (congrArg (fun g : K.Γ => g • M 1) hg₁).trans rfl

/-- A holonomy representation, transported along a path of the surface, is a holonomy
representation. -/
theorem IsFibreHolonomy.changeBasePoint [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
    {o : Manifold.Orientation 𝓘(ℝ, ℂ) S} {x₀ x₁ : S}
    {r : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : IsFibreHolonomy o φ r) (δ : Path x₁ x₀) :
    IsFibreHolonomy o φ
      (r.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).toMonoidHom) := by
  obtain ⟨K, hK, q₀, hr⟩ := h
  exact ⟨K, hK, hr.exists_changeBasePoint δ⟩

end Hyperbolic

end
