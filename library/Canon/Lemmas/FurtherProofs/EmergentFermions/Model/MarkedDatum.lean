import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Extension
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.FermionDatum

/-!
# The marked data

The twist of the associator of a fermion 2-category is a cocycle on the group of its simple objects.
The extension by this cocycle is the group of the simple objects with a mark, that is, with a way in
which the fermion passes them. A 1-morphism that absorbs a fermion changes the mark. The data pull
back to this group.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionDatum.pullback`: the pullback of data.
* `FurtherProofs.EmergentFermions.FermionDatum.marked`: the marked data.
-/

namespace FurtherProofs.EmergentFermions.FermionDatum

/-- The pullback of data along a homomorphism of groups. -/
def pullback (d : FermionDatum) {G : Type} [Group G] [Finite G] {c : CentralInvolution G}
    (hc : c.elt ≠ 1) (φ : G →* d.group) (hφ : φ c.elt = d.involution.elt) : FermionDatum where
  group := G
  involution := c
  ne_one := hc
  cochain := d.cochain.pullback φ hφ
  isCocycle k l m p := by
    simp only [AssociatorCochain.pullback, map_mul]
    exact d.isCocycle (φ k) (φ l) (φ m) (φ p)
  scalar k l m p := d.scalar (φ k) (φ l) (φ m) (φ p)
  isPentagonScalar e₁ e₂ e₃ e₄ k l m p := by
    simp only [AssociatorCochain.pullback, map_mul, CentralInvolution.map_shift φ hφ]
    exact d.isPentagonScalar e₁ e₂ e₃ e₄ (φ k) (φ l) (φ m) (φ p)
  isAssociahedronScalar k l m p q := by
    simp only [AssociatorCochain.pullback, map_mul]
    exact d.isAssociahedronScalar (φ k) (φ l) (φ m) (φ p) (φ q)

variable (d : FermionDatum)

/-- The twist of the associator as a cocycle. -/
def twistCocycle : BitCocycle d.group where
  val := d.cochain.twist
  closed := d.isCocycle.twist

/-- The element below a marked element. -/
def markedProj : BitExtension d.twistCocycle →* d.group where
  toFun := BitExtension.elt
  map_one' := rfl
  map_mul' _ _ := rfl

theorem twist_involution_right (k : d.group) :
    d.cochain.twist k d.involution.elt = d.cochain.twist 1 1 := by
  have h := d.cochain.twist_shift 0 1 k 1
  rw [d.involution.shift_zero, d.involution.shift_one, mul_one] at h
  exact h.trans (d.twistCocycle.val_one_right k)

theorem twist_involution_left (k : d.group) :
    d.cochain.twist d.involution.elt k = d.cochain.twist 1 1 := by
  have h := d.cochain.twist_shift 1 0 1 k
  rw [d.involution.shift_zero, d.involution.shift_one, mul_one] at h
  exact h.trans (d.twistCocycle.val_one_left k)

/-- The involution of the marked elements: a 1-morphism that absorbs a fermion changes the mark. -/
def markedInvolution : CentralInvolution (BitExtension d.twistCocycle) where
  elt := ⟨d.involution.elt, d.cochain.twist 1 1 + 1⟩
  mul_self := BitExtension.ext d.involution.mul_self (by
    change d.cochain.twist 1 1 + 1 + (d.cochain.twist 1 1 + 1) +
      d.cochain.twist d.involution.elt d.involution.elt = d.cochain.twist 1 1
    rw [CharTwo.add_self_eq_zero, zero_add, d.twist_involution_right])
  comm k := BitExtension.ext (d.involution.comm k.elt) (by
    change k.bit + (d.cochain.twist 1 1 + 1) + d.cochain.twist k.elt d.involution.elt =
      d.cochain.twist 1 1 + 1 + k.bit + d.cochain.twist d.involution.elt k.elt
    rw [d.twist_involution_right, d.twist_involution_left, add_comm k.bit])

/-- **The marked data.** -/
def marked : FermionDatum :=
  d.pullback (c := d.markedInvolution) (fun h => d.ne_one (congrArg BitExtension.elt h))
    d.markedProj rfl

end FurtherProofs.EmergentFermions.FermionDatum
