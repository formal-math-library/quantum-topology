/-
The instanton complex of a link with an arc from orientations of the paths of connections.
-/
import Canon.Lemmas.InstantonFloer.PathComplex.Orientations

/-!
# The instanton complex from orientations of paths

The chain group of the instanton complex is the sum of the infinite cyclic groups `ℤΛ(β)` over the
gauge classes `β` of critical points, where `Λ(β) = Λ(θ, β)` is the set of the two orientations of
the paths from the base point `θ` to `β`.  A trajectory of index one from `β₁` to `β₀` is oriented
by the translations of time, so it carries the orientations in `Λ(β₁)` to those in `Λ(β₀)`, and the
differential is the sum over the trajectories.

## Main definitions

* `SingularInstanton.AuxData.ClassOrientation`: **the two-element set `Λ(β)`.**
* `SingularInstanton.AuxData.PathChain`: **the chain group.**
* `SingularInstanton.AuxData.CarriesClass`: the isomorphism `Λ(β₁) → Λ(β₀)` of a trajectory.
-/

open scoped Quaternion
open Metric (sphere)

noncomputable section

namespace SingularInstanton.AuxData

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}

/-- The gauge classes of the critical points. -/
def criticalClasses (a : AuxData Γ M) : Set (Set Form) :=
  a.gaugeClass '' criticalSet Γ.complement a.metric M a.perturbation

/-- **The two-element set `Λ(β) = Λ(θ, β)`** of a gauge class `β` of critical points, for the base
point `θ`: an orientation of the paths from `θ` to each connection `B` in the class, so of the paths
of every homotopy class from `θ` to `β`.  The orientations for two connections belong together by
the almost complex structure of the vector field `J`: a gauge transformation `g` carries the
orientation of `B` which they give to that of `g(B)`. -/
structure ClassOrientation (a : AuxData Γ M) (J : TangentField Γ.link) (β : Set Form) where
  /-- The orientation of the paths from the base point to a connection of the class. -/
  path (B : β) : a.PathOrientation a.basepoint B
  hasEnds (B B' : β) {g : ℍ[ℝ] → ℍ[ℝ]} : g ∈ gaugeGroup Γ.complement →
    (∀ k, ∀ x ∈ Γ.complement, B'.1 k x = gaugeTransform g B.1 k x) →
    ∀ {p q : Border PairPath PairPath} {σ : ℤ}, (path B).HasEnds J p q σ →
      (path B').HasEnds J p (q.transport (gaugeConj g) (gaugeConj g⁻¹)) σ

/-- The oriented classes of critical points: a gauge class `β` with an element of `Λ(β)`. -/
abbrev OrientedClass (a : AuxData Γ M) (J : TangentField Γ.link) : Type :=
  Σ β : a.criticalClasses, a.ClassOrientation J β

/-- **The chain group `⨁ ℤΛ(β)`**: the free abelian group on the oriented classes of critical
points, in which the two orientations of one class are opposite. -/
abbrev PathChain (a : AuxData Γ M) (J : TangentField Γ.link) : Type :=
  (a.OrientedClass J →₀ ℤ) ⧸ AddSubgroup.closure {x | ∃ (β : a.criticalClasses)
    (κ κ' : a.ClassOrientation J β), κ ≠ κ' ∧
      x = Finsupp.single ⟨β, κ⟩ 1 + Finsupp.single ⟨β, κ'⟩ 1}

/-- The isomorphism `[Ă]` of a trajectory `A` of index one from `β₁` to `β₀` carries the element
`κ₁` of `Λ(β₁)` to the element `κ₀` of `Λ(β₀)`: here `x = (β₁, κ₁)` and `y = (β₀, κ₀)`, and `O` is
the orbit of `A` under gauge transformations and translations.  The path `A` is oriented by the
translations, and `κ₀` is the product of this orientation and `κ₁`. -/
def CarriesClass {a : AuxData Γ M} {J : TangentField Γ.link} (O : Set (ℝ → Form))
    (x y : a.OrientedClass J) : Prop :=
  ∃ (B₁ : x.1.1) (B₀ : y.1.1) (A : a.paths B₁ B₀) (κ : a.PathOrientation B₁ B₀),
    O = trajectoryOrbit Γ.complement A ∧
      IsFlowLine Γ.complement a.metric M a.perturbation B₁ B₀ A ∧ κ.IsTranslation A ∧
      κ.IsProduct (x.2.path B₁) (y.2.path B₀) 1

end SingularInstanton.AuxData
