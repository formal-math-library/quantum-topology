import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The Drinfeld double of a finite group: definitions

For a finite group `G` and a commutative ring `k`, the Drinfeld double `D(G)` of the group
algebra is the free module on the symbols `δ_a b`, for `a`, `b` in `G`, realised as the functions
on `G × G`.  This file defines its product, unit, comultiplication, counit and antipode, the
universal R-matrix `R = ∑_g δ_g 1 ⊗ g` and the ribbon element `∑_g δ_g g⁻¹`.
-/

open TensorProduct

namespace HopfAlgebra

/-- The Drinfeld double `D(G) = D(k[G])`: the coefficient of `δ_a b` at `(a, b)`. -/
def GroupDouble (k G : Type*) : Type _ := G × G → k

namespace GroupDouble

variable {k G : Type*} [CommRing k] [Group G] [Fintype G] [DecidableEq G]

/-- The sums of `D(G)` are those of functions on `G × G`. -/
instance : AddCommGroup (GroupDouble k G) := inferInstanceAs (AddCommGroup (G × G → k))
/-- The scalars act on `D(G)` coefficient by coefficient. -/
instance : Module k (GroupDouble k G) := inferInstanceAs (Module k (G × G → k))

variable (k G) in
/-- The basis `δ_a b` of `D(G)`, indexed by `(a, b)`. -/
noncomputable def basis : Module.Basis (G × G) k (GroupDouble k G) := Pi.basisFun k (G × G)

variable (k) in
/-- The basis vector `δ_a b`. -/
noncomputable def single (a b : G) : GroupDouble k G := basis k G (a, b)

/-- The product `(x y)(a, c) = ∑_b x(a, b) y(b⁻¹ a b, b⁻¹ c)`. -/
instance : Mul (GroupDouble k G) :=
  ⟨fun x y p => ∑ b : G, (x : G × G → k) (p.1, b) * (y : G × G → k) (b⁻¹ * p.1 * b, b⁻¹ * p.2)⟩

/-- The unit `1 = ∑_a δ_a 1`. -/
instance : One (GroupDouble k G) := ⟨fun p => if p.2 = 1 then 1 else 0⟩

variable (k) in
/-- The group element `g = ∑_a δ_a g` of `D(G)`. -/
noncomputable def ofGroup (g : G) : GroupDouble k G := ∑ a : G, single k a g

variable (k G) in
/-- The comultiplication `Δ(δ_a b) = ∑_{a₁} δ_{a₁} b ⊗ δ_{a₁⁻¹ a} b`. -/
noncomputable def comulLinearMap : GroupDouble k G →ₗ[k] GroupDouble k G ⊗[k] GroupDouble k G :=
  (basis k G).constr k fun p => ∑ a₁ : G, single k a₁ p.2 ⊗ₜ single k (a₁⁻¹ * p.1) p.2

variable (k G) in
/-- The counit `ε(δ_a b) = [a = 1]`. -/
noncomputable def counitLinearMap : GroupDouble k G →ₗ[k] k :=
  (basis k G).constr k fun p => if p.1 = 1 then 1 else 0

variable (k G) in
/-- The antipode `S(δ_a b) = δ_{b⁻¹ a⁻¹ b} b⁻¹`. -/
noncomputable def antipodeLinearMap : GroupDouble k G →ₗ[k] GroupDouble k G :=
  (basis k G).constr k fun p => single k (p.2⁻¹ * p.1⁻¹ * p.2) p.2⁻¹

variable (k G) in
/-- The universal R-matrix `R = ∑_g δ_g 1 ⊗ g`. -/
noncomputable def rMatrix : GroupDouble k G ⊗[k] GroupDouble k G :=
  ∑ g : G, single k g 1 ⊗ₜ ofGroup k g

variable (k G) in
/-- The inverse `R⁻¹ = ∑_g δ_g 1 ⊗ g⁻¹` of `R`. -/
noncomputable def rMatrixInv : GroupDouble k G ⊗[k] GroupDouble k G :=
  ∑ g : G, single k g 1 ⊗ₜ ofGroup k g⁻¹

variable (k G) in
/-- The ribbon element `v = ∑_g δ_g g⁻¹`; it is the Drinfeld element `u` of `R`. -/
noncomputable def ribbonElement : GroupDouble k G := ∑ g : G, single k g g⁻¹

variable (k G) in
/-- The inverse `v⁻¹ = ∑_g δ_g g` of the ribbon element. -/
noncomputable def ribbonElementInv : GroupDouble k G := ∑ g : G, single k g g

end GroupDouble

end HopfAlgebra
