/-
Maps of towers made from essential maps of three stages.
-/
import Canon.FoamCategories.Kirby.LocalMove

/-!
# Stage moves

The maps of an annulus change three consecutive stages of a tower at a time.  They are compared
through what they have in common: each comes from a chain map of three stages that is not
null-homotopic, stacked with identities, and such a map is often unique up to a scalar.

## Main definitions

* `FoamCat.IsStageMove`: a map which is the extension of an essential map of three stages.
* `FoamCat.IsMoveSequence`: a composite of such maps along a movie of towers.
* `FoamCat.IsSpanningMovie`: a composite of which all others are multiples.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k]

/-- Three stacked complexes below a fourth, moved into one bracket. -/
def StackRebracketing.regroup (α : StackRebracketing k) {a b c d e : ℕ} (P : TangleKom k (d + e))
    (Z : TangleKom k (c + d)) (Y : TangleKom k (b + c)) (X : TangleKom k (a + b)) :
    (((P.stack Z).stack Y).stack X).1 ⟶ (P.stack ((Z.stack Y).stack X)).1 :=
  stackHom (α b c d e P Z Y).hom (𝟙 _) ≫ (α a b d e P (Z.stack Y) X).hom

/-- Three stacked complexes, moved out of one bracket below a fourth. -/
def StackRebracketing.ungroup (α : StackRebracketing k) {a b c d e : ℕ} (P : TangleKom k (d + e))
    (Z : TangleKom k (c + d)) (Y : TangleKom k (b + c)) (X : TangleKom k (a + b)) :
    (P.stack ((Z.stack Y).stack X)).1 ⟶ (((P.stack Z).stack Y).stack X).1 :=
  (α a b d e P (Z.stack Y) X).inv ≫ stackHom (α b c d e P Z Y).inv (𝟙 _)

/-- A map of complexes with their numbers of points on top renamed alike. -/
def castTopHom {a b b' : ℕ} (h : b = b') {X X' : TangleKom k (a + b)} (f : X.1 ⟶ X'.1) :
    (castTop h X).1 ⟶ (castTop h X').1 := by
  subst h
  exact f

/-- A map of three stages, extended by identities on the stages above them. -/
def StackRebracketing.whiskerThree (α : StackRebracketing k) {n : ℕ}
    {x y z x' y' z' : TowerStage} (h : towerAfter n [x', y', z'] = towerAfter n [x, y, z])
    (g : (towerComplex k n [x, y, z]).1 ⟶ (castTop h (towerComplex k n [x', y', z'])).1) :
    ∀ (post : List TowerStage)
      (p : towerAfter n (x' :: y' :: z' :: post) = towerAfter n (x :: y :: z :: post)),
      (towerComplex k n (x :: y :: z :: post)).1 ⟶
        (castTop p (towerComplex k n (x' :: y' :: z' :: post))).1
  | [], _ => g
  | w :: R, p => α.regroup _ _ _ _ ≫
      stackBelowHom (c := fun b => towerAfter b (w :: R)) (fun b => towerComplex k b (w :: R)) h g ≫
        castTopHom p (α.ungroup _ _ _ _)

/-- The towers `S` and `S'` differ only in the three stages from the place `pos` on, and the map of
their complexes is a chain map of these three stages that is not null-homotopic, stacked with
identities. -/
def IsStageMove {n b : ℕ} (pos : ℕ) (S S' : List TowerStage) (hS : towerAfter n S = b)
    (hS' : towerAfter n S' = b) (f : towerObj k n S hS ⟶ towerObj k n S' hS') : Prop :=
  ∃ (pre post : List TowerStage) (x y z x' y' z' : TowerStage)
    (eS : S = pre ++ x :: y :: z :: post) (eS' : S' = pre ++ x' :: y' :: z' :: post)
    (hB : towerAfter (towerAfter n pre) [x', y', z'] = towerAfter (towerAfter n pre) [x, y, z])
    (h : towerAfter (towerAfter n pre) (x' :: y' :: z' :: post) =
      towerAfter (towerAfter n pre) (x :: y :: z :: post))
    (h' : towerAfter n (pre ++ x' :: y' :: z' :: post) =
      towerAfter n (pre ++ x :: y :: z :: post))
    (α : StackRebracketing k)
    (g : (towerComplex k (towerAfter n pre) [x, y, z]).1 ⟶
      (castTop hB (towerComplex k (towerAfter n pre) [x', y', z'])).1),
    pre.length = pos ∧ α.IsNatural ∧ α.IsPlanar ∧ IsEmpty (Homotopy g 0) ∧
      f = eqToHom (towerObj_congr eS hS (eS ▸ hS)) ≫
        (tangleClass k _).map (castTopMap (eS ▸ hS) (eS' ▸ hS') h'
          (whiskerBelow pre (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) h h'
            (α.whiskerThree hB g post h))) ≫
        eqToHom (towerObj_congr eS'.symm (eS' ▸ hS') hS')

/-- A composite of stage moves through the towers `S 0, S 1, …`, the `t`-th one at the place
`pos t`. -/
def IsMoveSequence {n b : ℕ} (pos : ℕ → ℕ) (S : ℕ → List TowerStage) :
    ∀ (t : ℕ) (h₀ : towerAfter n (S 0) = b) (h : towerAfter n (S t) = b),
      (towerObj k n (S 0) h₀ ⟶ towerObj k n (S t) h) → Prop
  | 0, _, _, f => f = 𝟙 _
  | t + 1, h₀, h', f => ∃ (h : towerAfter n (S t) = b) (f₁ : towerObj k n (S 0) h₀ ⟶
      towerObj k n (S t) h) (g : towerObj k n (S t) h ⟶ towerObj k n (S (t + 1)) h'),
      IsMoveSequence pos S t h₀ h f₁ ∧
        IsStageMove (pos t) (S t) (S (t + 1)) h h' g ∧ f = f₁ ≫ g

/-- A composite of stage moves along a movie of towers that spans all such composites: each is a
scalar multiple of it. -/
def IsSpanningMovie {n b : ℕ} (pos : ℕ → ℕ) (S : ℕ → List TowerStage) (t : ℕ)
    (h₀ : towerAfter n (S 0) = b) (h : towerAfter n (S t) = b)
    (f : towerObj k n (S 0) h₀ ⟶ towerObj k n (S t) h) : Prop :=
  IsMoveSequence pos S t h₀ h f ∧
    ∀ g, IsMoveSequence pos S t h₀ h g → ∃ c : k, g = c • f

end FoamCat

end
