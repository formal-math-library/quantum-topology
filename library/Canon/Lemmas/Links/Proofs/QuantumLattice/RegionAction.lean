import Canon.Lemmas.Quantum.Lattice.EquivariantChain
import Canon.Published.QuantumLattice.RegionAction

/-!
# The on-site action on the algebra of a region

A unitary representation of a group `G` on `ℂ ^ n` acts on a lattice system with `n` levels at
every site.  `Quantum.Lattice.IsQuasiLocalAlgebra.IsOnSiteAction.restrictAut` is the restriction to
the algebra of a region `Γ` of an action `β` on all sites;
`Published.QuantumLattice.IsRegionAction` describes the automorphisms of the algebra of `Γ` by
their values on the finite volumes.  We show that the restriction is the only family of
automorphisms that fits the description.

## Main results

* `Published.Links.RegionAction.isRegionAction_iff_eq_restrictAut`: the two notions agree.
* `Published.Links.RegionAction.isRegionAction_iff_exists`: every family that fits the description
  is the restriction of an action on all sites.
-/

open Quantum.Lattice Published.QuantumLattice

namespace Published.Links.RegionAction

variable {V : Type*} [DecidableEq V] {n : ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => n) ι} {G : Type*} [Group G]
  {U : G →* Matrix.unitaryGroup (Fin n) ℂ} {Γ : Set V}
  {τ : G →* (hι.regionAlgebra Γ ≃⋆ₐ[ℂ] hι.regionAlgebra Γ)} {β : G → A ≃⋆ₐ[ℂ] A}

/-- Two automorphisms of the algebra of a region are equal when they agree on the finite volumes in
the region. -/
theorem regionAut_ext {e f : hι.regionAlgebra Γ ≃⋆ₐ[ℂ] hι.regionAlgebra Γ}
    (h : ∀ (X : Finset V) (a : VolumeOp (fun _ => n) X) (x : hι.regionAlgebra Γ), (X : Set V) ⊆ Γ →
      (x : A) = ι X a → e x = f x) : e = f := by
  have hΓ : IsClosed (hι.regionAlgebra Γ : Set A) := hι.isClosed_regionAlgebra Γ
  let E : StarSubalgebra ℂ (hι.regionAlgebra Γ) :=
    StarAlgHom.equalizer e.toStarAlgHom f.toStarAlgHom
  have hE : IsClosed (E : Set (hι.regionAlgebra Γ)) :=
    isClosed_eq (StarAlgEquiv.isometry e).continuous (StarAlgEquiv.isometry f).continuous
  refine StarAlgEquiv.ext fun x => ?_
  obtain ⟨y, hy, hyx⟩ := hι.regionAlgebra_le (C := E.map (hι.regionAlgebra Γ).subtype)
    (hΓ.isClosedEmbedding_subtypeVal.isClosedMap _ hE)
    (fun X hX a => ⟨⟨ι X a, hι.apply_mem_regionAlgebra hX a⟩, h X a _ hX rfl, rfl⟩) x.2
  obtain rfl : y = x := Subtype.ext hyx
  exact hy

/-- **The on-site action on the algebra of a region.**  When `β` is the on-site action of `G` at all
sites, its restriction `Quantum.Lattice.IsQuasiLocalAlgebra.IsOnSiteAction.restrictAut` to the
algebra of the region `Γ` is the only family of automorphisms that satisfies
`Published.QuantumLattice.IsRegionAction`. -/
theorem isRegionAction_iff_eq_restrictAut (hβ : hι.IsOnSiteAction U Set.univ β) :
    IsRegionAction hι U Γ τ ↔ ⇑τ = hβ.restrictAut Γ := by
  have key (g : G) (X : Finset V) (a : VolumeOp (fun _ => n) X) (x : hι.regionAlgebra Γ)
      (hx : (x : A) = ι X a) : (hβ.restrictAut Γ g x : A) = ι X
        (productOp (fun _ : X => (U g : Matrix (Fin n) (Fin n) ℂ)) * a *
          star (productOp fun _ : X => (U g : Matrix (Fin n) (Fin n) ℂ))) := by
    rw [hβ.coe_restrictAut, hx, hβ.apply_univ]
  refine ⟨fun h => funext fun g => regionAut_ext fun X a x hX hx => Subtype.ext ?_,
    fun h g X a x _ hx => by rw [h, key g X a x hx]⟩
  rw [h g X a x hX hx, key g X a x hx]

/-- The automorphisms that satisfy `Published.QuantumLattice.IsRegionAction` for a region are the
restrictions, as in `Quantum.Lattice.IsQuasiLocalAlgebra.IsOnSiteAction.restrictAut`, of on-site
actions at all sites. -/
theorem isRegionAction_iff_exists :
    IsRegionAction hι U Γ τ ↔
      ∃ (β : G → A ≃⋆ₐ[ℂ] A) (hβ : hι.IsOnSiteAction U Set.univ β), ⇑τ = hβ.restrictAut Γ := by
  obtain ⟨β, hβ, -⟩ := hι.existsUnique_isOnSiteAction U Set.univ
  exact ⟨fun h => ⟨β, hβ, (isRegionAction_iff_eq_restrictAut hβ).1 h⟩,
    fun ⟨_, hβ', h⟩ => (isRegionAction_iff_eq_restrictAut hβ').2 h⟩

end Published.Links.RegionAction
