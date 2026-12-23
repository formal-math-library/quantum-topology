import Canon.Lemmas.Jacobi.Wheeling.FuseSum

/-!
# Grafting at a plain colour, with roots of a plain colour

In a space of Jacobi diagrams on strands and plain colours, let `r` be a plain colour, whose legs
are the *roots*, and `c` another plain colour. The graft of `G` into `Y` at `c` is the sum of the
diagrams in which a root of `G` is merged into a leg of `Y` of colour `c`: the sum of all
mergings of the roots into the legs of colour `c` on the product `G * Y`, less the mergings into
the legs of `G` itself. When the roots are the legs of the added root colour of
`Jacobi.rootKinds`, this is `Jacobi.TangleSpace.graft` before the projection that forgets the
diagrams with a root.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

variable {k : Type*} [CommRing k] {S : Type} (κ : S → SiteKind)
  [hκ : Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)]

/-- The graft of `G`, whose roots are its legs of the plain colour `r`, into the legs of the
plain colour `c` of `Y`: the sum of all mergings of the legs of colour `r` into the legs of
colour `c` on the product `G * Y`, less those into the legs of `G` itself. -/
def graftAt (c r : S) (hc : κ c = SiteKind.asterisk) (hr : κ r = SiteKind.asterisk) :
    TangleSpace k κ →ₗ[k] TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  LinearMap.mk₂ k
    (fun G Y => fuseSum κ c r hc hr (G * Y) - fuseSum κ c r hc hr G * Y)
    (fun G G' h => by rw [add_mul, map_add, map_add, add_mul, add_sub_add_comm])
    (fun a G h => by rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, smul_sub])
    (fun G h h' => by rw [mul_add, map_add, mul_add, add_sub_add_comm])
    (fun a G h => by rw [mul_smul_comm, map_smul, mul_smul_comm, smul_sub])

variable {κ}

/-- The graft is the sum of all mergings on the product, less the mergings inside the first
factor. -/
theorem graftAt_apply (c r : S) (hc : κ c = SiteKind.asterisk) (hr : κ r = SiteKind.asterisk)
    (G Y : TangleSpace k κ) :
    graftAt κ c r hc hr G Y = fuseSum κ c r hc hr (G * Y) - fuseSum κ c r hc hr G * Y :=
  rfl

end TangleSpace

end Jacobi

end
