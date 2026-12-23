/-
Representations of the fundamental group of a homology cylinder in nilpotent groups.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.LagrangianTangle
import Canon.Lemmas.FurtherTheory.HomologyCylinders.MovedTransport
import Canon.Lemmas.FurtherTheory.HomologyCylinders.SecondHomology
import Canon.Lemmas.FundamentalGroup.StallingsMap
import Canon.Lemmas.FusionFieldTheory.Closed.GluedCount

/-!
# Nilpotent representations of homology cylinders

A representation of the fundamental group of the bottom surface of a homology cylinder in a
nilpotent group extends uniquely to the cylinder, by Stallings' theorem.  So the flat bundles over
the boundary that extend to the cylinder are a graph over those of the bottom surface, and if all of
them extend to a second homology cylinder, then both have the same extendable bundles.

## Main results

* `FurtherTheory.HomologyCylinders.existsUnique_hom_bottom`: the unique extension from the bottom.
* `FurtherTheory.HomologyCylinders.extendsTo_iff_of_forall`: one inclusion gives equality.
-/

open AlgebraicTopology CategoryTheory FiniteTypeFoundations Set

noncomputable section

namespace FurtherTheory.HomologyCylinders

variable {g f : ℕ} {H : Type} [Group H]

/-- The second homology of a homology cylinder vanishes. -/
theorem subsingleton_homology_two_cylinder {M : Cobordism g g} (hM : M.IsHomologyCylinder) :
    Subsingleton ((singularChainsOver ℤ M.carrier).homology 2) := by
  have := M.compactSpace
  have := M.connectedSpace
  have hr : range M.param = TopManifold.boundary 3 M.carrier := M.range_param
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_modelSurface g g)
  exact subsingleton_homology_two M.isTopologicalManifold M.orientation
    (hr ▸ isPathConnected_range M.param.continuous) M.bottom (fun w => hr ▸ mem_range_self _)
    hM.2.1.2

/-- **The unique extension from the bottom**: a homomorphism from the free fundamental group of the
bottom surface of a homology cylinder to a nilpotent group is the restriction of exactly one of the
fundamental group of the cylinder. -/
theorem existsUnique_hom_bottom {M : Cobordism g g} (hM : M.IsHomologyCylinder)
    {p : standardSurface g} {α : Type} (e : FreeGroup α ≃* FundamentalGroup (standardSurface g) p)
    {m : ℕ} (hH : (⊤ : Subgroup H).lowerCentralSeries m = ⊥)
    (β : FundamentalGroup (standardSurface g) p →* H) :
    ∃! γ : FundamentalGroup M.carrier (M.bottom p) →* H,
      γ.comp (FundamentalGroup.map M.bottom p) = β := by
  have := M.connectedSpace
  have := M.isTopologicalManifold.locallyPathConnectedSpace
  have := M.isTopologicalManifold.pathConnectedSpace
  have := pathConnectedSpace_standardSurface g
  obtain ⟨h, hb⟩ := FundamentalGroup.bijective_quotient_map_of_isIso M.bottom p e
    ((ConcreteCategory.isIso_iff_bijective _).2 hM.2.1) (subsingleton_homology_two_cylinder hM) m
  have hker : ∀ {P : Type} [Group P] (δ : P →* H),
      (⊤ : Subgroup P).lowerCentralSeries m ≤ δ.ker := fun δ => by
    rw [← Subgroup.map_eq_bot_iff, Subgroup.map_lowerCentralSeries, eq_bot_iff, ← hH]
    exact Subgroup.lowerCentralSeries_mono m le_top
  let E := MulEquiv.ofBijective _ hb
  refine ⟨((QuotientGroup.lift _ β (hker β)).comp E.symm.toMonoidHom).comp (QuotientGroup.mk' _),
    MonoidHom.ext fun w => ?_, fun γ hγ => MonoidHom.ext fun x => ?_⟩
  · exact congrArg (QuotientGroup.lift _ β (hker β)) (E.symm_apply_apply (QuotientGroup.mk w))
  · obtain ⟨a, ha⟩ := E.surjective (QuotientGroup.mk x)
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective a
    have hx : γ (FundamentalGroup.map M.bottom p w) = γ x := by
      rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
      exact hker γ (QuotientGroup.eq.1 ha)
    refine hx.symm.trans ((DFunLike.congr_fun hγ w).trans ?_)
    exact congrArg (QuotientGroup.lift _ β (hker β)) ((E.symm_apply_eq.2 ha.symm).symm)

/-- A transport extends exactly when its holonomy does. -/
theorem extendsTo_iff {θ : PathTransport (modelSurface g f) H} {M : Cobordism g f}
    (q : modelSurface g f) : ExtendsTo θ M ↔
      ∃ γ : FundamentalGroup M.carrier (M.param q) →* H,
        γ.comp (FundamentalGroup.map M.param q) = θ.holonomyHom q := by
  have := M.connectedSpace
  have := M.isTopologicalManifold.locallyPathConnectedSpace
  have := M.isTopologicalManifold.pathConnectedSpace
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_modelSurface g f)
  refine ⟨?_, fun ⟨γ, hγ⟩ => ?_⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨τ.holonomyHom _, (FusionFieldTheory.holonomyHom_comap τ M.param q).symm⟩
  · obtain ⟨ρ, rfl⟩ := PathTransport.exists_holonomyHom_eq (M.param q) γ
    obtain ⟨k, hk⟩ := FiniteGauge.exists_eq_gauge_of_holonomyHom_eq θ (ρ.comap M.param) q
      ((FusionFieldTheory.holonomyHom_comap ρ M.param q).trans hγ)
    refine ⟨ρ.gauge (Function.extend M.param (fun y => (k y)⁻¹) 1), ?_⟩
    rw [PathTransport.comap_gauge, hk, PathTransport.gauge_gauge]
    simp only [Function.comp_apply, M.isEmbedding_param.injective.extend_apply, mul_inv_cancel]
    exact θ.gauge_one

/-- **One inclusion gives equality**: if every transport of the boundary that extends to a homology
cylinder extends to a second one, then the same transports extend to both. -/
theorem extendsTo_iff_of_forall (hg : 1 ≤ g) {M N : Cobordism g g} (hM : M.IsHomologyCylinder)
    (hN : N.IsHomologyCylinder) {m : ℕ} (hH : (⊤ : Subgroup H).lowerCentralSeries m = ⊥)
    (h : ∀ θ : PathTransport (modelSurface g g) H, ExtendsTo θ M → ExtendsTo θ N)
    (θ : PathTransport (modelSurface g g) H) : ExtendsTo θ M ↔ ExtendsTo θ N := by
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_modelSurface g g)
  refine ⟨h θ, fun hθ => ?_⟩
  obtain ⟨p, -, μ, -⟩ := exists_push_standardSurface hg
  let q := modelBottom g g p
  obtain ⟨γ, hγ⟩ := (extendsTo_iff q).1 hθ
  obtain ⟨δ, hδ, -⟩ := existsUnique_hom_bottom hM μ.symm hH
    (γ.comp (FundamentalGroup.map N.bottom p))
  obtain ⟨θ', hθ'⟩ := PathTransport.exists_holonomyHom_eq q
    (δ.comp (FundamentalGroup.map M.param q))
  obtain ⟨γ', hγ'⟩ := (extendsTo_iff q).1 (h θ' ((extendsTo_iff q).2 ⟨δ, hθ'.symm⟩))
  have e : γ' = γ := (existsUnique_hom_bottom hN μ.symm hH _).unique (MonoidHom.ext fun c => by
    have h1 := DFunLike.congr_fun (hγ'.trans hθ') (FundamentalGroup.map (modelBottom g g) p c)
    have h2 := DFunLike.congr_fun hδ c
    induction c using Quotient.inductionOn with
    | _ w => exact h1.trans h2) rfl
  exact (extendsTo_iff q).2 ⟨δ, hθ'.symm.trans (hγ'.symm.trans (e ▸ hγ))⟩

end FurtherTheory.HomologyCylinders

end
