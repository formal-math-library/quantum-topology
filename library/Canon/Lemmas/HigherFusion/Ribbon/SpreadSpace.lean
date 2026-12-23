/-
Simplices of spread tubes and of tangles over the parameters of a cell.
-/
import Canon.HigherFusion.Ribbon.OrientedTangle
import Canon.Lemmas.HigherFusion.Ribbon.AlignedNormals
import Canon.Lemmas.HigherFusion.Ribbon.SpreadRestriction

/-!
# Simplices of spread tubes and of tangles over a cell

For a cell `J` the spread tubes in its restrictions along operators on the parameters restrict
along operators, and so do the oriented framed tangles in their boxes.  Between them are the
spread tubes together with a tangle on their centre whose trivialisation is aligned with their
derivative.

## Main definitions

* `HigherFusion.SpreadSimplex`, `HigherFusion.TangleSimplex`, `HigherFusion.AlignedSimplex`: the
  three kinds of simplices, with their restrictions.
-/

open CategoryTheory Simplicial Opposite HigherBord

noncomputable section

namespace HigherFusion

variable {J : Cell} {p q r : ℕ}

/-- A spread tube in a restriction of the cell `J`. -/
structure SpreadSimplex (J : Cell) (p : ℕ) where
  /-- The operator on the parameters. -/
  param : Fin (p + 1) →o Fin (J.dim + 1)
  /-- The set. -/
  W : Set (SpacePoint p)
  /-- The normal coordinates. -/
  φ : SpacePoint p → Fin 2 → ℝ
  /-- The logarithm of the radius. -/
  δ : SpacePoint p → ℝ
  isSpreadTube : IsSpreadTube (J.restrictParam param) W φ δ

/-- An oriented framed tangle in a restriction of the boxes of the cell `J`. -/
structure TangleSimplex (J : Cell) (p : ℕ) where
  /-- The operator on the parameters. -/
  param : Fin (p + 1) →o Fin (J.dim + 1)
  /-- The tangle. -/
  tangle : OrientedTangSimplex J.len p
  tangle_I : tangle.I = fun i => (J.I i).spatial param

/-- A spread tube with an oriented framed tangle on its centre whose trivialisation is aligned
with the derivative of the normal coordinates. -/
structure AlignedSimplex (J : Cell) (p : ℕ) extends SpreadSimplex J p where
  /-- The tangle. -/
  tangle : OrientedTangSimplex J.len p
  tangle_I : tangle.I = fun i => (J.I i).spatial param
  mem_iff : ∀ x, x ∈ tangle.M ↔ x.2 ∈ W ∧ φ x.2 = 0
  aligned : ∀ x ∈ tangle.M, AreAligned (sliceDeriv φ x.2) (tangle.normal x)

/-- Spread tubes with the same operator, set and functions are equal. -/
@[ext]
theorem SpreadSimplex.ext' {a b : SpreadSimplex J p} (h₀ : a.param = b.param) (h₁ : a.W = b.W)
    (h₂ : a.φ = b.φ) (h₃ : a.δ = b.δ) : a = b := by
  cases a
  cases b
  subst h₀ h₁ h₂ h₃
  rfl

/-- Tangles with the same operator and the same curves are equal. -/
@[ext]
theorem TangleSimplex.ext' {a b : TangleSimplex J p} (h₀ : a.param = b.param)
    (h₁ : a.tangle = b.tangle) : a = b := by
  cases a
  cases b
  subst h₀ h₁
  rfl

/-- Spread tubes with tangles are determined by both. -/
@[ext]
theorem AlignedSimplex.ext' {a b : AlignedSimplex J p}
    (h₀ : a.toSpreadSimplex = b.toSpreadSimplex) (h₁ : a.tangle = b.tangle) : a = b := by
  cases a
  cases b
  subst h₀ h₁
  rfl

/-- The restriction of a spread tube along an operator. -/
def SpreadSimplex.restrict (α : Fin (q + 1) →o Fin (p + 1)) (a : SpreadSimplex J p) :
    SpreadSimplex J q where
  param := a.param.comp α
  W := overParam α ⁻¹' a.W
  φ x := a.φ (overParam α x)
  δ x := a.δ (overParam α x)
  isSpreadTube := a.isSpreadTube.restrict α

/-- The restriction of a tangle along an operator. -/
def TangleSimplex.restrict (α : Fin (q + 1) →o Fin (p + 1)) (a : TangleSimplex J p) :
    TangleSimplex J q where
  param := a.param.comp α
  tangle := a.tangle.spatial α
  tangle_I := funext fun i => by
    change (a.tangle.I i).spatial α = _
    rw [a.tangle_I]
    exact (IntSimplex.spatial_comp α a.param (J.I i)).symm

/-- The tangle under a spread tube with a tangle. -/
def AlignedSimplex.toTangle (a : AlignedSimplex J p) : TangleSimplex J p :=
  ⟨a.param, a.tangle, a.tangle_I⟩

/-- The restriction of a spread tube with a tangle along an operator. -/
def AlignedSimplex.restrict (α : Fin (q + 1) →o Fin (p + 1)) (a : AlignedSimplex J p) :
    AlignedSimplex J q where
  toSpreadSimplex := a.toSpreadSimplex.restrict α
  tangle := a.tangle.spatial α
  tangle_I := (a.toTangle.restrict α).tangle_I
  mem_iff x := a.mem_iff (Total.map α x)
  aligned x hx := by
    rw [OrientedTangSimplex.spatial_normal _ _ hx]
    exact a.aligned _ hx

/-- Restriction along the identity changes nothing. -/
theorem SpreadSimplex.restrict_id (a : SpreadSimplex J p) : a.restrict OrderHom.id = a := by
  refine SpreadSimplex.ext' rfl (Set.ext fun x => ?_) (funext fun x => ?_) (funext fun x => ?_) <;>
    simp only [SpreadSimplex.restrict, OrderHom.id_coe, Set.mem_preimage, overParam_id]

/-- Restriction in two steps is restriction along the composite. -/
theorem SpreadSimplex.restrict_comp (α : Fin (q + 1) →o Fin (p + 1))
    (β : Fin (r + 1) →o Fin (q + 1)) (a : SpreadSimplex J p) :
    a.restrict (α.comp β) = (a.restrict α).restrict β := by
  refine SpreadSimplex.ext' rfl (Set.ext fun x => ?_) (funext fun x => ?_) (funext fun x => ?_) <;>
    simp only [SpreadSimplex.restrict, OrderHom.comp_coe, Set.mem_preimage, overParam_comp]

/-- Restriction of tangles along the identity changes nothing. -/
theorem TangleSimplex.restrict_id (a : TangleSimplex J p) : a.restrict OrderHom.id = a :=
  TangleSimplex.ext' rfl (OrientedTangSimplex.spatial_id a.tangle)

/-- Restriction of tangles in two steps is restriction along the composite. -/
theorem TangleSimplex.restrict_comp (α : Fin (q + 1) →o Fin (p + 1))
    (β : Fin (r + 1) →o Fin (q + 1)) (a : TangleSimplex J p) :
    a.restrict (α.comp β) = (a.restrict α).restrict β :=
  TangleSimplex.ext' rfl (OrientedTangSimplex.spatial_comp β α a.tangle)

variable (J)

/-- A simplex over the simplex of parameters. -/
def paramSimplex {L : SimplexCategoryᵒᵖ} (θ : Fin (L.unop.len + 1) →o Fin (J.dim + 1)) :
    (Δ[J.dim] : SSet.{0}).obj L :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk θ)

end HigherFusion
