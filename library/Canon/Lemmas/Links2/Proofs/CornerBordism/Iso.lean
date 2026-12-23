/-
Isomorphisms of bordisms and the identity of a bordism, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.CornerBordism.MappingCylinder
import Canon.Published2.Bordism.Iso

/-!
# Isomorphisms of bordisms and the identity among bordisms with corners

The isomorphisms `Canon.Bordism.Iso W W'` of bordisms of the proofs are the official isomorphisms of
the official bordisms `W` and `W'`, with the same identities and composites. The identity
`Canon.CornerBordism.refl W` of a bordism among bordisms with corners is the official cylinder over
it, up to equivalence.

## Main results

* `Published2.Links.CornerBordism.isoEquiv`: the bijection between the isomorphisms.
* `Published2.Links.CornerBordism.official_refl_equiv`: the identity of a bordism is the official
  cylinder.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Published2.Links.CornerBordism

open Published2.Links.Bordism (officialPoint)

variable {m : ℕ} {X Y : Canon.ClosedOrientedManifold m} {W W' W'' : Canon.Bordism X Y}

/-- **Isomorphisms of bordisms.**  The isomorphisms between two bordisms of the proofs are in
bijection with the official isomorphisms between the official bordisms: the diffeomorphism of the
underlying spaces is the same. -/
def isoEquiv : Canon.Bordism.Iso W W' ≃
    Published2.Bordism.Iso (Bordism.official W) (Bordism.official W') where
  toFun φ := ⟨officialIso φ, preserves_officialIso φ, officialIso_inCollar φ,
    officialIso_outCollar φ⟩
  invFun ψ :=
    { toDiffeomorph := ((Bordism.officialDiffeomorph W).trans ψ.1).trans
        (Bordism.officialDiffeomorph W').symm
      isOrientationPreserving := fun w =>
        (Bordism.preservesAt_officialPoint_iff (W := W) (V := W')
          ((((Bordism.officialDiffeomorph W).trans ψ.1).trans
            (Bordism.officialDiffeomorph W').symm).mdifferentiable (by simp) w)).1
          (ψ.2.1 (officialPoint W w))
      inCollar_eq := fun x => by
        obtain ⟨ε, hε, h⟩ := ψ.2.2.1
        exact (Unoriented.BordismB.eventually_of_strip hε h x).mono fun p hp =>
          (officialPoint W').injective hp
      outCollar_eq := fun y => by
        obtain ⟨ε, hε, h⟩ := ψ.2.2.2
        exact (Unoriented.BordismB.eventually_of_strip hε h y).mono fun p hp =>
          (officialPoint W').injective hp }
  left_inv _ := rfl
  right_inv _ := rfl

/-- An isomorphism of bordisms of the proofs and the official one have the same values. -/
theorem isoEquiv_apply (φ : Canon.Bordism.Iso W W') (w : W.carrier) :
    BordismB.CollarDiffeo.toDiffeomorph (isoEquiv φ) (officialPoint W w) =
      officialPoint W' (φ.toDiffeomorph w) :=
  rfl

/-- The identity of a bordism of the proofs is the identity of the official bordism. -/
theorem isoEquiv_refl (W : Canon.Bordism X Y) :
    isoEquiv (Canon.Bordism.Iso.refl W) = BordismB.CollarDiffeo.refl (Bordism.official W) :=
  rfl

/-- The composite of two isomorphisms of bordisms of the proofs is the official composite. -/
theorem isoEquiv_trans (φ : Canon.Bordism.Iso W W') (ψ : Canon.Bordism.Iso W' W'') :
    isoEquiv (φ.trans ψ) = BordismB.CollarDiffeo.trans (isoEquiv φ) (isoEquiv ψ) :=
  rfl

/-- **The identity of a bordism.**  The identity of a bordism `W` among the bordisms with corners of
the proofs is equivalent to the official cylinder over `W`. -/
theorem official_refl_equiv (W : Canon.Bordism X Y) :
    (official (Canon.CornerBordism.refl W)).Equiv
      (BordismB.TwoBordism.cylinder (Bordism.official W)) :=
  BordismB.TwoBordism.Class.mk_eq_mk_iff.1
    ((BordismB.TwoBordism.Class.mk_eq_mk_iff.2
      (official_mappingCylinder_equiv (Canon.Bordism.Iso.refl W))).trans
        (BordismB.TwoBordism.Class.ofDiffeo_refl (Bordism.official W)))

end Published2.Links.CornerBordism

end
