/-
Group elements at the faces of a triangulation and the fundamental group.
-/
import Canon.Lemmas.KnotResurgence.EdgeLoops
import Canon.Lemmas.KnotResurgence.GluingEquations.Potential

/-!
# Holonomies through the faces

Group elements at the faces of an oriented ideal triangulation multiply to one around every edge
exactly when they come from a homomorphism of the fundamental group.

## Main results

* `Published3.deckHolonomy_eq_one_iff_exists_hom`
* `Published3.DevelopingData.exists_hom`: developing data come from a homomorphism.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra PotentialHolonomy

namespace Published3

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {G : Type*} [Group G] {x₀ : M}

/-- A homomorphism of the fundamental group gives a potential. -/
theorem exists_isPotential_of_hom (ρ : FundamentalGroup M x₀ →* G)
    (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) :
    ∃ D : Point T → G, IsPotential (fun f => (ρ (T.crossingLoop γ f))⁻¹) D := by
  choose D hD using fun c : GluedSpace T.side T.perm T.ideal =>
    EdgeLoops.exists_values ρ γ (Quot.out c)
  refine ⟨fun p => D (cls p) p, fun f p q hs => ?_⟩
  have h := hD (cls p) f p q hs (Quot.out_eq _).symm
  beta_reduce
  rw [← hs.cls_eq, h, mul_inv_rev, inv_inv, mul_inv_cancel_left]

/-- **Group elements at the faces** of an oriented ideal triangulation multiply to one around every
edge if and only if a homomorphism of the fundamental group gives them, for some lifts of the
tetrahedra. -/
theorem deckHolonomy_eq_one_iff_exists_hom [PathConnectedSpace M] (h : T.IsOrientedIdeal) (x₀ : M)
    (deck : T.Face → G) : (∀ x, deckHolonomy deck x = 1) ↔
      ∃ (ρ : FundamentalGroup M x₀ →* G) (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t))
        (k : T.Tet → G), ∀ f, deck f = (k (T.side (f, false)).1)⁻¹ * (ρ (T.crossingLoop γ f))⁻¹ *
          k (T.side (f, true)).1 := by
  constructor
  · intro hd
    obtain ⟨D, hD, hc⟩ := exists_isPotential h hd
    refine ⟨(isLocalCocycle hD).holonomy x₀,
      fun t => Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ (T.centre t)),
      fun t => transport hD (Path.Homotopic.Quotient.mk
        (PathConnectedSpace.somePath x₀ (T.centre t))), fun f => ?_⟩
    rw [holonomy_eq_transport, inv_inv]
    show _ = _ * transport hD ((Path.Homotopic.Quotient.trans _ _).trans _) * _
    rw [transport_trans, transport_trans, transport_symm, transport_crossingPath hD hc]
    group
  · rintro ⟨ρ, γ, k, hk⟩
    obtain ⟨D, hD⟩ := exists_isPotential_of_hom ρ γ
    refine IsPotential.deckHolonomy_eq_one (D := fun p => D p * k p.1) fun f p q hs => ?_
    beta_reduce
    rw [hk, hD f p q hs, hs.1, hs.2.2.1]
    group

/-- **Developing data are equivariant for a homomorphism** of the fundamental group: after a change
of the lifts their group elements are the values at the loops through the faces. -/
theorem DevelopingData.exists_hom [PathConnectedSpace M] {X : Type*} [MulAction G X]
    (D : DevelopingData T G X) (h : T.IsOrientedIdeal) (x₀ : M) :
    ∃ (ρ : FundamentalGroup M x₀ →* G) (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t))
      (k : T.Tet → G), ∀ f, (D.changeLifts k).deck f = (ρ (T.crossingLoop γ f))⁻¹ := by
  obtain ⟨ρ, γ, k, hk⟩ := (deckHolonomy_eq_one_iff_exists_hom h x₀ D.deck).1 D.deckHolonomy_eq_one
  refine ⟨ρ, γ, k, fun f => ?_⟩
  change k _ * D.deck f * (k _)⁻¹ = _
  rw [hk]
  group

end Published3

end
