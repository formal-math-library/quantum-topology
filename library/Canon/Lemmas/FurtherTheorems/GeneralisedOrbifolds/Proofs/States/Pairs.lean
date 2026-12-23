/-
The pairs of linear maps of a glued system with strands.
-/
import Canon.DefectTQFT.Proofs.RT.Recolour.MapColours
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.OneFour
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.Weights
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedExchange

/-!
# Pairs of linear maps of a system with strands

A glued system of tetrahedra with colours in `C_A` has a map in every theory of `C_A`.  It also
gives a system with colours in `C`: the line of a face with the colour `X` becomes `X ⊗ T`, a line
`T` with the strand `X` on its left, and the coupon of a tetrahedron the label of a point with
strands, with powers of `ψ` at its edges.  The pairs of both maps are the pairs of the system.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.strandLine`, `strandSurface`: lines with strands and surfaces
  with such points.
* `FurtherTheorems.GeneralisedOrbifolds.strandData`: the coloured system of `C`.
* `FurtherTheorems.GeneralisedOrbifolds.strandPairs`: the pairs of a system.
* `FurtherTheorems.GeneralisedOrbifolds.HasStrandBall`, `HasStrandPillow`: exchanges that keep them.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
  DefectTQFT.SpecialOrbifoldDatum.CrossingObject FieldTheoryResults.Orbifold DGGPR
open scoped Manifold

section Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A strand of `C_A` on the left of the line `T`. -/
def strandLine (D : SpecialOrbifoldDatum k θ) : D.CrossingObject ⥤ C :=
  CrossingObject.forget D ⋙ tensorRight D.T

/-- A surface with marked points of `C_A`, read as points where lines with strands end. -/
abbrev strandSurface (D : SpecialOrbifoldDatum k θ) (S : DecoratedSurface D.CrossingObject) :
    DecoratedSurface C :=
  RT.Recolour.surface (strandLine D) S

variable {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory

variable {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B}

/-- **The coloured system of `C`** of one of `C_A`: lines with strands and labels of points, with
the powers `w` of `ψ`. -/
def strandData (d : T.DualData D.CrossingObject) (w : Fin T.card → Fin 4 → Fin 4 → ℕ) :
    T.DualData C where
  obj a := (strandLine D).obj (d.obj a)
  obj_mate a b h := by rw [d.obj_mate a b h]
  coupon t := strandPoint (d.coupon t) (T.positive t) fun x y => w t x y

/-- `b` is the label with strands of a tetrahedron of sign `p` with the colours `X` and the coupon
`g`, with the powers `m` of `ψ`. -/
def IsStrandArrow (p : Bool) (m : Fin 4 → Fin 4 → ℕ) (X : Fin 4 → D.CrossingObject)
    (g : Arrow D.CrossingObject) (b : Arrow C) : Prop :=
  ∃ f : X (cellPort p false 0) ⊗ X (cellPort p false 1) ⟶
      X (cellPort p true 0) ⊗ X (cellPort p true 1),
    g = Arrow.mk f ∧ b = Arrow.mk (strandPoint f p fun x y => m x y)

theorem isStrandArrow_strandData (d : T.DualData D.CrossingObject)
    (w : Fin T.card → Fin 4 → Fin 4 → ℕ) (t : Fin T.card) :
    IsStrandArrow (T.positive t) (w t) (fun j => d.obj (t, j)) (Arrow.mk (d.coupon t))
      (Arrow.mk ((strandData d w).coupon t)) :=
  ⟨d.coupon t, rfl, rfl⟩

end Data

section Pairs

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory

/-- **The pairs of a glued system**: for all colours in `C_A` that fit the ends and all weightings,
the map of the system with strands in the theory `Z` of `C`, times the weights of the vertices, and
that of the system in the theory `Z'` of `C_A`. -/
def strandPairs (Z : RTTheory k θ r) (Z' : RTTheory k (orbifoldTwist D) r')
    {S S' : DecoratedSurface D.CrossingObject} {V : BordismB S.surface S'.surface} (n : ℤ)
    (T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)) :
    Set ((Z.obj (strandSurface D S) ⟶ Z.obj (strandSurface D S')) × (Z'.obj S ⟶ Z'.obj S')) :=
  {p | ∃ (d : T.DualData D.CrossingObject) (w : Fin T.card → Fin 4 → Fin 4 → ℕ),
    IsCentreWeighting T w ∧ HasSmoothEnds (S := S) (S' := S') (V := V) d ∧
      d.IsGraphMap (S := S) (S' := S') Z'.map n p.2 ∧
      ∃ g, (strandData d w).IsGraphMap (S := strandSurface D S) (S' := strandSurface D S') Z.map n
        g ∧ p.1 = systemFactor D T • g}

end Pairs

/-! ### Exchanges -/

section Exchange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The cells of a pattern that miss the places in `R` fit together: common triangles have one
colour, and the coupons have the colours of the triangles. -/
structure IsSide (σ : Bool) (P R : Finset (Fin 5)) (X : Fin 5 → Fin 4 → C) (g : Fin 5 → Arrow C) :
    Prop where
  matching : ∀ l ∈ R, ∀ m ∈ R, l ≠ m → X l (TetraSystem.place l m) = X m (TetraSystem.place m l)
  ends : ∀ l ∈ R, HasEnds (cellPositive σ P l) (X l) (g l)

variable [BraidedCategory C] [RightRigidCategory C] [Preadditive C] {k : Type w} [Semiring k]
  [Linear k C]

/-- **A pillow on a face**: a tetrahedron of sign `σ` with the coupon `g` and the colour `Y` of its
face `1`, and on this face two tetrahedra with the coupons `l` and `u` that have the faces `a`, `b`,
`c` in common and end in a face of the colour `X 1`.  Closed up along `b` they are `r` times the
tetrahedron with the colours `X` and the coupon `g₀`. -/
def IsPillowValue (θ : 𝟭 C ≅ 𝟭 C) (σ : Bool) (X : Fin 4 → C) (Y a b c : C) (g l u g₀ : Arrow C)
    (r : k) : Prop :=
  if σ then
    ∃ (g' : X 2 ⊗ X 0 ⟶ Y ⊗ X 3) (n : b ⊗ Y ⟶ c ⊗ a) (p : c ⊗ a ⟶ b ⊗ X 1)
      (g₀' : X 2 ⊗ X 0 ⟶ X 1 ⊗ X 3), g = Arrow.mk g' ∧ l = Arrow.mk n ∧ u = Arrow.mk p ∧
        g₀ = Arrow.mk g₀' ∧ g' ≫ (loopLeft θ (n ≫ p) ▷ X 3) = r • g₀'
  else
    ∃ (g' : Y ⊗ X 3 ⟶ X 2 ⊗ X 0) (p : c ⊗ a ⟶ b ⊗ Y) (n : b ⊗ X 1 ⟶ c ⊗ a)
      (g₀' : X 1 ⊗ X 3 ⟶ X 2 ⊗ X 0), g = Arrow.mk g' ∧ l = Arrow.mk p ∧ u = Arrow.mk n ∧
        g₀ = Arrow.mk g₀' ∧ (loopLeft θ (n ≫ p) ▷ X 3) ≫ g' = r • g₀'

end Exchange

section StrandExchange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C}
  (D : SpecialOrbifoldDatum k θ)

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive

variable {D} in
/-- **Colours of a pattern with one value**, in `C_A` and with strands: the exponents on the cells
that miss the places in `E` are arbitrary. -/
structure IsStrandValue (hθ : TensorCat.IsRibbon θ) (hθ' : TensorCat.IsRibbon (orbifoldTwist D))
    (E : Finset (Fin 5)) {σ : Bool} {P : Finset (Fin 5)} (Q : PatternBall σ P)
    (X : Fin 5 → Fin 4 → D.CrossingObject) (g : Fin 5 → Arrow D.CrossingObject) : Prop where
  matching : IsMatching X
  value : Q.HasValue hθ' X g (1 : k) 1
  strands : ∀ m₀ : Fin 5 → Fin 4 → Fin 4 → ℕ, ∃ (m : Fin 5 → Fin 4 → Fin 4 → ℕ)
    (b : Fin 5 → Arrow C), (∀ l ∈ E, m l = m₀ l) ∧ IsBalanced P m ∧
      (∀ l, IsStrandArrow (cellPositive σ P l) (m l) (X l) (g l) (b l)) ∧
        Q.HasValue hθ (fun l j => (strandLine D).obj (X l j)) b (1 : k) 1

variable {D} in
/-- **A ball with strands**: the colours and coupons on either side extend to colours of the pattern
with one value. -/
def IsStrandBall (hθ : TensorCat.IsRibbon θ) (hθ' : TensorCat.IsRibbon (orbifoldTwist D))
    (E : Finset (Fin 5)) {σ : Bool} {P : Finset (Fin 5)} (Q : PatternBall σ P) : Prop :=
  ∀ R, R = P ∨ R = Pᶜ → ∀ (X : Fin 5 → Fin 4 → D.CrossingObject)
    (g : Fin 5 → Arrow D.CrossingObject), IsSide σ P R X g →
      ∃ X' g', (∀ l ∈ R, X' l = X l ∧ g' l = g l) ∧ IsStrandValue hθ hθ' E Q X' g'

/-- **A pattern has balls with strands**, for all exponents on the first side. -/
def HasStrandBall (hθ : TensorCat.IsRibbon θ) (hθ' : TensorCat.IsRibbon (orbifoldTwist D))
    (σ : Bool) (P : Finset (Fin 5)) : Prop :=
  ∃ Q : PatternBall σ P, IsStrandBall hθ hθ' P Q

/-- **Pillows with strands**: a value in `C_A` is one of the labels with strands, with `ψ²` in all
on each of the three edges at the new vertex and the factor `φ⁻²`. -/
def HasStrandPillow (σ : Bool) : Prop :=
  ∀ (X : Fin 4 → D.CrossingObject) (Y a b c : D.CrossingObject) (g l u g₀ : Arrow D.CrossingObject),
    IsPillowValue (orbifoldTwist D) σ X Y a b c g l u g₀ (1 : k) → ∀ m : Fin 4 → Fin 4 → ℕ,
      ∃ (m₁ m₂ : Fin 4 → Fin 4 → ℕ) (gs ls us gs₀ : Arrow C),
        (∀ x y, x < y → m₁ x y + m₂ x y = if y = 3 then 2 else 0) ∧
        IsStrandArrow σ m ![X 0, Y, X 2, X 3] g gs ∧ IsStrandArrow (!σ) m₁ ![a, b, c, Y] l ls ∧
        IsStrandArrow σ m₂ ![a, b, c, X 1] u us ∧ IsStrandArrow σ m X g₀ gs₀ ∧
        IsPillowValue θ σ (fun j => (strandLine D).obj (X j)) ((strandLine D).obj Y)
          ((strandLine D).obj a) ((strandLine D).obj b) ((strandLine D).obj c) gs ls us gs₀
          (((D.phi ^ 2)⁻¹ : kˣ) : k)

end StrandExchange

end FurtherTheorems.GeneralisedOrbifolds

end
