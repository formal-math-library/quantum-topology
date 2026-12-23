/-
Signs of the framings of an operator, and of the connections between the base points of a cobordism.
-/
import Canon.InstantonFloer.CobordismSign
import Canon.Lemmas.InstantonFloer.SobolevSections.Framings

/-!
# Signs of framings

The framings of an operator fall into two classes, its orientations.  Signs of the framings tell
these classes apart: the relative sign of two framings is the product of their signs.  Over a
cobordism, transport compares the signs of the framings of a connection with those of its limits.

## Main definitions

* `SingularInstanton.SobolevData.HasFramingSigns`: signs of the framings of an operator.
* `SingularInstanton.HasProductSigns`: signs of solutions for an almost complex structure.
* `SingularInstanton.HasBaseSigns`: signs of the framings of the connection between the base points.
-/

open scoped Quaternion

noncomputable section

namespace SingularInstanton

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link}
  {J₀ : TangentField Γ₀.link} {S : Set (ℝ × ℍ[ℝ])}

/-- The framings of the operator `D` have the signs `σ`. -/
structure SobolevData.HasFramingSigns (X : SobolevData) (D : PairPath → PairPath)
    (σ : Border PairPath PairPath → ℤ) : Prop where
  isUnit {b} : X.IsFraming D b → IsUnit (σ b)
  hasRelSign {b b'} : X.IsFraming D b → X.IsFraming D b' → X.HasRelSign D b b' (σ b * σ b')

/-- The sign of a solution over a cobordism, for an I-orientation `μ`, is the product of the signs
of the solution and of the connection between the base points for the almost complex structure
`j`. -/
def HasProductSigns (c : CobordismData S a₁ a₀) (j : AlmostComplexStructure S J₁ J₀) : Prop :=
  ∀ {μ β₁ β₀ o₁ o₀ A σ}, IsCobordismSign c (J₁, J₀) μ β₁ β₀ o₁ o₀ A σ ↔
    (β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation ∧
      β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation) ∧
    (c.IsInstanton β₁ β₀ A ∧
      IsIsolatedInstanton c.complement c.metric c.perturbation c.model M₁ M₀ β₁ β₀ A) ∧
    μ ∈ c.orientations ∧ o₁ ∈ endOrientations a₁ J₁ a₁.basepoint ×ˢ endOrientations a₁ J₁ β₁ ∧
    o₀ ∈ endOrientations a₀ J₀ a₀.basepoint ×ˢ endOrientations a₀ J₀ β₀ ∧
    ∃ s s', σ = s * s' ∧ c.HasProductSign j A {b | b.m = 0 ∧ b.n = 0} o₁.2 o₀.2 s ∧
      c.HasProductSign j c.baseConnection μ o₁.1 o₀.1 s'

/-- The framings of the connection between the base points have the signs `ρ`, which compare the
signs `σ₁` and `σ₀` of the framings of the base points.  They give the signs of solutions. -/
structure HasBaseSigns (c : CobordismData S a₁ a₀)
    (j : AlmostComplexStructure S J₁ J₀)
    (σ₁ σ₀ ρ : Border PairPath PairPath → ℤ) : Prop extends
    (cobordismSpaces c.complement c.metric).HasFramingSigns
      (cobordismOperator c.complement c.metric c.perturbation c.baseConnection) ρ where
  exists_isFraming {s : ℤ} : IsUnit s → ∃ b, (cobordismSpaces c.complement c.metric).IsFraming
    (cobordismOperator c.complement c.metric c.perturbation c.baseConnection) b ∧ ρ b = s
  hasTransportSign_iff {b b₁ b₀ τ} : (cobordismSpaces c.complement c.metric).IsFraming
    (cobordismOperator c.complement c.metric c.perturbation c.baseConnection) b →
    (cylinderData Γ₁.complement a₁.metric).IsFraming (endOperator Γ₁.complement a₁.metric
      a₁.perturbation (unitField a₁.metric J₁.toFun) a₁.basepoint) b₁ →
    (cylinderData Γ₀.complement a₀.metric).IsFraming (endOperator Γ₀.complement a₀.metric
      a₀.perturbation (unitField a₀.metric J₀.toFun) a₀.basepoint) b₀ →
    (HasTransportSign c.complement c.metric c.perturbation (j.orthogonal c.metric)
      (fun T => b.append (b₁.transport (shift (-T)) (shift T))) b₀ c.baseConnection τ ↔
        τ = b.productSign b₁ * (σ₁ b₁ * σ₀ b₀ * ρ b))
  hasProductSigns : HasProductSigns c j

/-- An orientation of an operator is the class of a framing, on which the signs of framings are
constant. -/
theorem SobolevData.HasFramingSigns.exists_mem_orientations {X : SobolevData}
    {D : PairPath → PairPath} {σ : Border PairPath PairPath → ℤ} (h : X.HasFramingSigns D σ)
    {b : Border PairPath PairPath} (hb : X.IsFraming D b) :
    ∃ o ∈ X.orientations D, b ∈ o := by
  refine ⟨_, ⟨b, hb, rfl⟩, hb, ?_⟩
  have h1 := h.hasRelSign hb hb
  rwa [Int.isUnit_mul_self (h.isUnit hb)] at h1

/-- Framings of one orientation have one sign. -/
theorem SobolevData.HasFramingSigns.eq_of_mem {X : SobolevData}
    {D : PairPath → PairPath} {σ : Border PairPath PairPath → ℤ} (h : X.HasFramingSigns D σ)
    {o : Set (Border PairPath PairPath)} (ho : o ∈ X.orientations D)
    {b b' : Border PairPath PairPath} (hb : b ∈ o) (hb' : b' ∈ o) :
    X.IsFraming D b ∧ σ b = σ b' := by
  obtain ⟨u, hu, rfl⟩ := ho
  have key {b : Border PairPath PairPath} (hb : X.IsFraming D b ∧ X.HasRelSign D u b 1) :
      σ u = σ b := by
    linear_combination σ b * (h.hasRelSign hu hb.1).unique hb.2 -
      σ u * Int.isUnit_mul_self (h.isUnit hb.1)
  exact ⟨hb.1, (key hb).symm.trans (key hb')⟩

end SingularInstanton
