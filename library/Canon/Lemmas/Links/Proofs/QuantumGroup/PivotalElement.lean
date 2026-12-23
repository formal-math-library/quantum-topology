import Canon.Bridge.Proofs.QuantumGroup.Specialisation
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Proofs.PositiveRoots
import Canon.Other.Proofs.QuantumGroup.PivotalElement
import Canon.Published.QuantumGroup.PivotalElement

/-!
# The pivotal element of Lusztig's quantum group

Lusztig's quantum group at a unit `ζ` of a field of characteristic zero exists twice in the library,
as the restricted quantum group `QuantumGroup.RestrictedUq` of the root lattice and as
`Canon.LusztigSpecialisation`, and `QuantumGroup.RestrictedUq.otherBialgEquiv` is an isomorphism of
the two bialgebras. It maps the pivotal element `K_{2ρ}` of the one to that of the other. Every
Cartan datum `Canon.CartanDatum` is of the form `C.toOther`, so this covers all of them.

`Published.QuantumGroup.pivotalElement` is more general: the coefficients may form any commutative
ring, and the elements `K_μ` may be indexed by a lattice other than the root lattice.

## Main results

* `Published.Links.PivotalElement.otherBialgEquiv_pivotalElement`: the pivotal elements agree.
-/

noncomputable section

open QuantumGroup

namespace Published.Links.PivotalElement

variable {I : Type} [Fintype I] (C : CartanDatum I)

/-- The sums `2ρ` of the positive roots agree, for every Cartan datum. -/
theorem twoRho_toOther : C.toOther.twoRho = C.twoRho := by
  have hbij : C.toOther.positiveRoots.BijOn (fun x : I →₀ ℤ => ⇑x) C.positiveRoots :=
    ⟨fun _ => C.mem_positiveRoots_iff_coe.1, DFunLike.coe_injective.injOn, fun x hx =>
      ⟨Finsupp.equivFunOnFinite.symm x, C.mem_positiveRoots_iff_coe.2 hx, rfl⟩⟩
  have h := finsum_mem_eq_of_bijOn (f := fun x : I →₀ ℤ => ⇑x) (g := id) _ hbij fun _ _ => rfl
  let e : (I →₀ ℤ) ≃+ (I → ℤ) := (Finsupp.linearEquivFunOnFinite ℤ ℤ I).toAddEquiv
  have he : e C.toOther.twoRho = ∑ᶠ x ∈ C.toOther.positiveRoots, ⇑x := by
    simp only [Canon.CartanDatum.twoRho, AddEquiv.map_finsum]
    rfl
  exact e.injective (he.trans h)

variable (k : Type*) [Field k] [CharZero k] [Algebra ℚ k] (ζ : kˣ)

/-- **The pivotal elements agree**: the isomorphism of bialgebras from the restricted quantum group
of the root lattice at `ζ` to the specialised Lusztig form maps
`Published.QuantumGroup.pivotalElement` to `Canon.LusztigSpecialisation.pivotalElement`. -/
theorem otherBialgEquiv_pivotalElement :
    RestrictedUq.otherBialgEquiv C k ζ
        (Published.QuantumGroup.pivotalElement (RootDatum.rootLattice C) k ζ) =
      Canon.LusztigSpecialisation.pivotalElement C.toOther ζ := by
  have h : ∑ i, C.twoRho i • (RootDatum.rootLattice C).root i = C.toOther.twoRho := by
    rw [twoRho_toOther]
    exact Finsupp.ext fun j => by simp [RootDatum.rootLattice]
  rw [Published.QuantumGroup.pivotalElement, h]
  exact RestrictedUq.otherEquiv_K C k ζ _

end Published.Links.PivotalElement
