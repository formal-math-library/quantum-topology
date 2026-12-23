/-
The projective representations of centralizers on the components of a module over `D^ω G`.
-/
import Canon.Lemmas.FurtherTheory.TwistedDoubleTheta
import Canon.Published.TwistedDouble.StabilizerCocycle
import Canon.RepresentationTheory.FiniteGroup.TwistedFDRep
import Canon.RingTheory.HopfAlgebra.YetterDrinfeld.DoubleRep

/-!
# Homogeneous components of modules over the twisted quantum double

Let `G` be a finite group and `ω` a normalized 3-cocycle of `G` with values in the units of a
field `k`. A module `X` over the twisted quantum double `D^ω G` is the direct sum of its homogeneous
components `X_g` (`Published.TwistedDouble.component`), for `g` in `G`, and the centralizer of `g`
acts on `X_g` by an `α_g`-projective representation (`Published.TwistedDouble.stabilizerRep`).
-/

universe u v

open FurtherTheory.TwistedDouble groupCohomology RepresentationTheory TwistedQuantumDouble

noncomputable section

namespace Published.TwistedDouble

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]
  {ω : G × G × G → kˣ} {hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)}

omit [Fintype G] [DecidableEq G] in
/-- An element of the centralizer of `g` fixes `g` under conjugation. -/
theorem conj_eq {g : G} (x : Subgroup.centralizer {g}) : (x : G) * g * (x : G)⁻¹ = g := by
  rw [Subgroup.mem_centralizer_singleton_iff.1 x.2, mul_inv_cancel_right]

omit [Fintype G] [DecidableEq G] in
/-- The cocycle `α_g` is the scalar `θ_g` of the product of `D^ω G`, on the centralizer of `g`. -/
theorem theta_eq_stabilizerCocycle (ω : G × G × G → kˣ) {g : G} (x y : Subgroup.centralizer {g}) :
    theta ω g x y = stabilizerCocycle ω g x y := by
  rw [theta_centralizer (Subgroup.mem_centralizer_singleton_iff.1 x.2)
    (Subgroup.mem_centralizer_singleton_iff.1 y.2), stabilizerCocycle, mul_right_comm]

/-- The homogeneous component `X_g` of degree `g` of a module `X` over the twisted quantum double
`D^ω G`: the image of the idempotent `e (g, 1)`. -/
def component (X : RepObj ω hω) (g : G) : Submodule k X :=
  LinearMap.range (X.proj g)

/-- A vector lies in the component of degree `g` when the idempotent `e (g, 1)` fixes it. -/
theorem mem_component {X : RepObj ω hω} {g : G} {v : X} : v ∈ component X g ↔ X.proj g v = v := by
  refine ⟨?_, fun h => ⟨v, h⟩⟩
  rintro ⟨w, rfl⟩
  rw [RepObj.proj_proj, if_pos rfl]

/-- The action of an element of the centralizer of `g` on the component of degree `g`. -/
def stabilizerMap (X : RepObj ω hω) (g : G) (x : G) : component X g →ₗ[k] component X g :=
  (X.op g x).restrict fun _ _ => mem_component.2 (X.proj_op g x _)

@[simp]
theorem coe_stabilizerMap (X : RepObj ω hω) (g x : G) (v : component X g) :
    (stabilizerMap X g x v : X) = X.op g x v :=
  rfl

/-- On the component of degree `g` the operators of two elements of the centralizer compose up to
the scalar `α_g`. -/
theorem stabilizerMap_comp (X : RepObj ω hω) {g : G} (x y : Subgroup.centralizer {g}) :
    stabilizerMap X g x ∘ₗ stabilizerMap X g y =
      ((stabilizerCocycle ω g x y : kˣ) : k) • stabilizerMap X g ↑(x * y) := by
  ext v
  change X.op g x (X.op g y v) = ((stabilizerCocycle ω g x y : kˣ) : k) • X.op g (x * y) v
  rw [RepObj.op_op, if_pos (conj_eq x).symm, theta_eq_stabilizerCocycle]

/-- The identity of the group acts on a component as the identity. -/
theorem stabilizerMap_one (X : RepObj ω hω) (g : G) : stabilizerMap X g 1 = LinearMap.id := by
  ext v
  exact mem_component.1 v.2

/-- For a module `X` over the twisted quantum double `D^ω G` and an element `g` of `G`, the
`α_g`-projective representation of the centralizer of `g` on the component `X_g`: the element `x`
acts as `e (g, x)`. -/
def stabilizerRep (X : RepObj ω hω) (g : G) :
    TwistedFDRep.Obj k (Subgroup.centralizer {g}) (stabilizerCocycle ω g) :=
  .mk (component X g)
    (fun x =>
      { val := stabilizerMap X g x
        inv := (((stabilizerCocycle ω g x x⁻¹)⁻¹ : kˣ) : k) • stabilizerMap X g ↑x⁻¹
        val_inv := by
          rw [mul_smul_comm, Module.End.mul_eq_comp, stabilizerMap_comp, mul_inv_cancel, smul_smul,
            Units.inv_mul, one_smul]
          exact stabilizerMap_one X g
        inv_val := by
          have h : stabilizerCocycle ω g x⁻¹ x = stabilizerCocycle ω g x x⁻¹ := by
            have := theta_inv_comm hω g x
            rw [← theta_eq_stabilizerCocycle, ← theta_eq_stabilizerCocycle, Subgroup.coe_inv, ← this]
            congr 1
            have := conj_eq x⁻¹
            rwa [Subgroup.coe_inv, inv_inv, eq_comm] at this
          rw [smul_mul_assoc, Module.End.mul_eq_comp, stabilizerMap_comp, inv_mul_cancel, smul_smul,
            h, Units.inv_mul, one_smul]
          exact stabilizerMap_one X g })
    (stabilizerMap_comp X)

end Published.TwistedDouble
