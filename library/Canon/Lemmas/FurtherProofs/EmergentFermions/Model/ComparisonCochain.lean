import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Word

/-!
# Cochains that compare two deloopings of a fermion

The associators and pentagonators of a fermion delooping are given by cochains. We write down the
cochains of a monoidal homomorphism between two of them.

## Main definitions

* `FurtherProofs.EmergentFermions.AssociatorCochain.pullback`: the pullback of an associator along
  a homomorphism of groups.
* `FurtherProofs.EmergentFermions.ComparisonCochain`: the charges and twists of an automorphism of
  the tensor product.
* `FurtherProofs.EmergentFermions.ComparisonCochain.Compares`: it compares two associators.
* `FurtherProofs.EmergentFermions.FermionDelooping.IsAssocScalar`: the scalars of its
  associativity cells.
* `FurtherProofs.EmergentFermions.FermionDelooping.IsHomomorphismScalar`: the law of these
  scalars.
-/

universe w w'

namespace FurtherProofs.EmergentFermions

variable {K : Type w} [Group K] {c : CentralInvolution K} {K' : Type w'} [Group K']
  {c' : CentralInvolution K'}

/-- The pullback of the cochains of an associator along a homomorphism of groups. -/
def AssociatorCochain.pullback (x : AssociatorCochain c') (f : K →* K') (h : f c.elt = c'.elt) :
    AssociatorCochain c :=
  have hf (e : ZMod 2) (k : K) : f (c.shift e k) = c'.shift e (f k) := by
    obtain rfl | rfl := bit_cases e <;> simp [h]
  { twist := fun k l => x.twist (f k) (f l)
    charge := fun k l m => x.charge (f k) (f l) (f m)
    twist_shift := fun e e' k l => by rw [hf, hf, x.twist_shift]
    charge_shift := fun e e' e'' k l m => by rw [hf, hf, hf, x.charge_shift] }

/-- The cochains of an automorphism of the tensor product: the charges of its components and the
twists, by which the second variable changes them. -/
structure ComparisonCochain (c : CentralInvolution K) where
  /-- The twist. -/
  twist : K → ZMod 2
  /-- The charge. -/
  charge : K → K → ZMod 2
  twist_shift (e : ZMod 2) (k : K) : twist (c.shift e k) = twist k
  charge_shift (e e' : ZMod 2) (k l : K) :
    charge (c.shift e k) (c.shift e' l) = charge k l + twist k * e'

/-- The automorphism compares the associators of two charges. -/
structure ComparisonCochain.Compares (r : ComparisonCochain c) (x y : AssociatorCochain c) :
    Prop where
  twist (k l : K) : x.twist k l + r.twist (k * l) = y.twist k l + (r.twist l + r.twist k)
  charge (k l m : K) : r.charge k l + (r.charge (k * l) m + x.charge k l m) =
    y.charge k l m + (r.charge l m + r.charge k (l * m))

namespace FermionDelooping

variable (x y : AssociatorCochain c) (r : ComparisonCochain c)

/-- The scalars of associativity cells change by the signs and powers of `-i` that make the cells
natural. -/
def IsAssocScalar (S : K → K → K → ℂˣ) : Prop :=
  ∀ (e₁ e₂ e₃ : ZMod 2) (k l m : K),
    (S (c.shift e₁ k) (c.shift e₂ l) (c.shift e₃ m) : ℂ) *
        (sign (e₃ * (r.charge k l + r.twist k * e₂)) *
          pairScalar e₃ (r.charge (k * l) m) (r.twist (k * l)) (x.twist k l) *
          sign (e₃ * (r.charge k l + r.twist k * e₂) * (r.twist (k * l) + x.twist k l))) =
      S k l m * (sign (e₂ * (y.charge k l m + r.charge l m) * r.twist k) *
        (pairScalar e₃ (r.charge l m) (r.twist l) (r.twist k) *
          pairScalar e₃ (y.charge k l m) (y.twist k l) (r.twist l + r.twist k)))

/-- The law of the scalars of a monoidal homomorphism between the pentagonators of `L` and `L'`. -/
def IsHomomorphismScalar (L L' : K → K → K → K → ℂˣ) (S : K → K → K → ℂˣ) : Prop :=
  ∀ k l m p : K, (L' k l m p * (S k l m * S k (l * m) p * S l m p) : ℂ) =
    sign (x.charge k l m * r.charge (k * l * m) p + r.charge l m * y.charge k (l * m) p +
      x.charge l m p * (r.twist k + r.charge k (l * m * p)) + r.charge k l * y.charge (k * l) m p +
      r.charge k l * r.charge m p + r.charge m p * (y.twist k l + y.charge k l (m * p))) *
        (L k l m p * (S (k * l) m p * S k l (m * p)))

end FermionDelooping

end FurtherProofs.EmergentFermions
