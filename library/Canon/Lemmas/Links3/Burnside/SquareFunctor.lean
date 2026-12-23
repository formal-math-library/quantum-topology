/-
Functors on the cube of dimension two with one element at each vertex and two on each edge.
-/
import Canon.Lemmas.Burnside.LaxIso
import Canon.Lemmas.Burnside.PointFunctor
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Functors on the square with two elements on each edge

A functor from the cube category `2^2` to the Burnside category with one element at each vertex, two
elements on each edge and four on the diagonal consists of two bijections from the pairs of elements
of two edges to the elements of the diagonal, one for each way around the square.

The bijections matter: the functors of two pairs of bijections need not be isomorphic.

## Main definition

* `Published3.BurnsideFunctor.squareFunctor θ`: the functor with the bijections `θ true` and
  `θ false`.

## Main results

* `Published3.BurnsideFunctor.squareFunctor_mapComp`: two elements of two edges are composed by the
  bijections.
* `Published3.BurnsideFunctor.isEmpty_laxIso_squareFunctor`: two functors that are not isomorphic.
-/

open CategoryTheory Bicategory Burnside

namespace Published3.BurnsideFunctor

/-- The correspondence of the set with one element with itself that has the elements of `S`. -/
def onePointSpan (S : Type) [Finite S] : onePoint.{0} ⟶ onePoint.{0} :=
  (⟨S, inferInstance, fun _ => PUnit.unit, fun _ => PUnit.unit⟩ :
    Correspondence onePoint.{0} onePoint.{0})

/-- The elements on a morphism of the square: four on the diagonal, two on an edge. -/
def SquareElements (a b : Bool × Bool) : Type :=
  match a, b with
  | (true, true), (false, false) => Bool × Bool
  | _, _ => Bool

instance (a b : Bool × Bool) : Finite (SquareElements a b) := by
  obtain ⟨_ | _, _ | _⟩ := a <;> obtain ⟨_ | _, _ | _⟩ := b <;>
    first
    | exact (inferInstance : Finite (Bool × Bool))
    | exact (inferInstance : Finite Bool)

/-- The composition of elements of two edges, for a bijection `s` from the pairs to the elements of
the diagonal. -/
def squareComp (s : Bool × Bool ≃ Bool × Bool) {a b c : Bool × Bool} (h₁ : b < a) (h₂ : c < b) :
    SquareElements b c × SquareElements a b ≃ SquareElements a c := by
  obtain ⟨_ | _, _ | _⟩ := a <;> obtain ⟨_ | _, _ | _⟩ := b <;> obtain ⟨_ | _, _ | _⟩ := c <;>
    first
    | exact s
    | exact absurd h₁ (by rw [lt_iff_le_not_ge]; decide)
    | exact absurd h₂ (by rw [lt_iff_le_not_ge]; decide)

/-- The square has no chains of four vertices. -/
theorem square_chain {a b c d : Bool × Bool} (h₁ : b < a) (h₂ : c < b) (h₃ : d < c) : False := by
  obtain ⟨_ | _, _ | _⟩ := b <;> obtain ⟨_ | _, _ | _⟩ := c <;>
    first
    | exact absurd h₂ (by rw [lt_iff_le_not_ge]; decide)
    | exact absurd h₃ not_lt_bot
    | exact absurd h₁ not_top_lt

/-- The coordinates of a vertex of the square. -/
def coords (v : Cube 2) : Bool × Bool :=
  (v.vertex 0, v.vertex 1)

attribute [local instance] Cube.homOrder

/-- In the order of the cube category the coordinates decrease. -/
theorem coords_lt {a b : Cube 2} (h : a < b) : coords b < coords a :=
  lt_of_le_not_ge ⟨h.le 0, h.le 1⟩ fun h' => h.not_ge (Fin.forall_fin_two.2 h')

/-- A vertex with smaller coordinates is larger in the order of the cube category. -/
theorem lt_of_coords_lt {a b : Cube 2} (h : coords b < coords a) : a < b :=
  lt_of_le_not_ge (Fin.forall_fin_two.2 h.le) fun h' => h.not_ge ⟨h' 0, h' 1⟩

/-- The data of the functor with the bijections `θ true` and `θ false`. -/
def squareData (θ : Bool → (Bool × Bool ≃ Bool × Bool)) :
    PosetLax.Data (Cube 2) FiniteSet.{0} where
  obj _ := onePoint
  map {a b} _ := onePointSpan (SquareElements (coords a) (coords b))
  mapComp {_ b _} h₁ h₂ :=
    (⟨(Equiv.subtypeUnivEquiv fun _ => rfl).trans
      (squareComp (θ (b.vertex 0)) (coords_lt h₁) (coords_lt h₂)), fun _ => rfl,
        fun _ => rfl⟩ : Correspondence.Hom _ _)
  assoc h₁ h₂ h₃ :=
    (square_chain (coords_lt h₁) (coords_lt h₂) (coords_lt h₃)).elim

/-- The functor from the cube category `2^2` to the Burnside category with one element at each
vertex, two elements on each edge and four on the diagonal, for which `θ true` and `θ false` are the
bijections from the pairs of elements of two edges to the elements of the diagonal. -/
noncomputable def squareFunctor (θ : Bool → (Bool × Bool ≃ Bool × Bool)) :
    StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 2)) FiniteSet.{0} :=
  (squareData θ).toFunctor

variable (θ : Bool → (Bool × Bool ≃ Bool × Bool)) {u v w : Cube 2}

/-- The elements of the functor on a morphism of the square that is not an identity. -/
noncomputable def squareElementsEquiv (f : u ⟶ v) (h : coords v < coords u) :
    ((squareFunctor θ).map f.toLoc).carrier ≃ SquareElements (coords u) (coords v) :=
  Equiv.cast (congrArg Correspondence.carrier
    ((squareData θ).toFunctor_map_of_lt f.toLoc (lt_of_coords_lt h)))

/-- Two elements of two edges are composed by the given bijections. -/
theorem squareFunctor_mapComp (f : u ⟶ v) (g : v ⟶ w) (h₁ : coords v < coords u)
    (h₂ : coords w < coords v) (b : ((squareFunctor θ).map g.toLoc).carrier)
    (a : ((squareFunctor θ).map f.toLoc).carrier) :
    squareElementsEquiv θ (f ≫ g) (h₂.trans h₁)
        (((squareFunctor θ).mapComp f.toLoc g.toLoc).toEquiv ⟨(b, a), rfl⟩) =
      squareComp (θ (v.vertex 0)) h₁ h₂
        (squareElementsEquiv θ g h₂ b, squareElementsEquiv θ f h₁ a) := by
  have key : ∀ {A A₁ B B₁ P P₁ : onePoint.{0} ⟶ onePoint.{0}} (hA : A = A₁) (hB : B = B₁)
      (hP : P = P₁) {m : A ≫ B ⟶ P} {m₁ : A₁ ≫ B₁ ⟶ P₁} (_ : HEq m m₁) (b : B.carrier)
      (a : A.carrier), cast (congrArg Correspondence.carrier hP) (m.toEquiv ⟨(b, a), rfl⟩) =
        m₁.toEquiv ⟨(cast (congrArg Correspondence.carrier hB) b,
          cast (congrArg Correspondence.carrier hA) a), rfl⟩ := by
    rintro A _ B _ P _ rfl rfl rfl m _ hm b a
    cases hm
    rfl
  have h₁' := lt_of_coords_lt h₁
  have h₂' := lt_of_coords_lt h₂
  exact key ((squareData θ).toFunctor_map_of_lt f.toLoc h₁')
    ((squareData θ).toFunctor_map_of_lt g.toLoc h₂')
    ((squareData θ).toFunctor_map_of_lt (f.toLoc ≫ g.toLoc) (h₁'.trans h₂'))
    ((squareData θ).toFunctor_mapComp_heq f.toLoc g.toLoc h₁' h₂') b a

/-- The functors of different bijections have correspondences with the same numbers of elements. -/
theorem card_squareFunctor (θ' : Bool → (Bool × Bool ≃ Bool × Bool)) (f : v ⟶ w) :
    Nat.card ((squareFunctor θ).map f.toLoc).carrier =
      Nat.card ((squareFunctor θ').map f.toLoc).carrier := by
  have key : ∀ {a b : Cube 2} (s : PosetLax.Witness a b),
      Nat.card ((squareData θ).mapW s).carrier = Nat.card ((squareData θ').mapW s).carrier := by
    intro a b s
    cases s <;> rfl
  exact key _

section LaxIso

variable {θ θ' : Bool → (Bool × Bool ≃ Bool × Bool)}
  (T : LaxIso (squareFunctor θ) (squareFunctor θ')) {u v w : Cube 2}

/-- The bijection of the elements on a morphism that is not an identity. -/
noncomputable def squareEquiv (f : u ⟶ v) (h : coords v < coords u) :
    SquareElements (coords u) (coords v) ≃ SquareElements (coords u) (coords v) :=
  (squareElementsEquiv θ f h).symm.trans ((T.map f).trans (squareElementsEquiv θ' f h))

/-- An isomorphism respects the composition of the elements of two edges. -/
theorem squareEquiv_squareComp (f : u ⟶ v) (g : v ⟶ w) (h₁ : coords v < coords u)
    (h₂ : coords w < coords v) (b : SquareElements (coords v) (coords w))
    (a : SquareElements (coords u) (coords v)) :
    squareEquiv T (f ≫ g) (h₂.trans h₁) (squareComp (θ (v.vertex 0)) h₁ h₂ (b, a)) =
      squareComp (θ' (v.vertex 0)) h₁ h₂ (squareEquiv T g h₂ b, squareEquiv T f h₁ a) := by
  obtain ⟨b, rfl⟩ := (squareElementsEquiv θ g h₂).surjective b
  obtain ⟨a, rfl⟩ := (squareElementsEquiv θ f h₁).surjective a
  rw [← squareFunctor_mapComp θ f g h₁ h₂ b a]
  simp only [squareEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact (congrArg (squareElementsEquiv θ' (f ≫ g) (h₂.trans h₁))
    (T.map_comp f g ⟨(b, a), rfl⟩)).trans (squareFunctor_mapComp θ' f g h₁ h₂ _ _)

/-- If the elements of the diagonal are pairs for one way around the square, and pairs after the
exchange of two of them for the other, then the functor is not isomorphic to the one without the
exchange: two of its elements that agree on an edge of one way differ on the edge of the other. -/
theorem isEmpty_laxIso_squareFunctor :
    IsEmpty (LaxIso (squareFunctor fun _ => Equiv.refl _) (squareFunctor fun b =>
      bif b then Equiv.refl _ else Equiv.swap (false, false) (false, true))) := by
  constructor
  intro T
  have lt : ∀ {v w : Cube 2}, (coords w ≤ coords v ∧ ¬ coords v ≤ coords w) →
    coords w < coords v := lt_iff_le_not_ge.2
  let f : (⟨![true, true]⟩ : Cube 2) ⟶ ⟨![true, false]⟩ := ⟨⟨by decide⟩⟩
  let g : (⟨![true, false]⟩ : Cube 2) ⟶ ⟨![false, false]⟩ := ⟨⟨by decide⟩⟩
  let f' : (⟨![true, true]⟩ : Cube 2) ⟶ ⟨![false, true]⟩ := ⟨⟨by decide⟩⟩
  let g' : (⟨![false, true]⟩ : Cube 2) ⟶ ⟨![false, false]⟩ := ⟨⟨by decide⟩⟩
  have hf := lt (v := ⟨![true, true]⟩) (w := ⟨![true, false]⟩) (by decide)
  have hg := lt (v := ⟨![true, false]⟩) (w := ⟨![false, false]⟩) (by decide)
  have hf' := lt (v := ⟨![true, true]⟩) (w := ⟨![false, true]⟩) (by decide)
  have hg' := lt (v := ⟨![false, true]⟩) (w := ⟨![false, false]⟩) (by decide)
  have key : ∀ b a : Bool, Equiv.swap (false, false) (false, true)
      (squareEquiv T g' hg' b, squareEquiv T f' hf' a) =
        (squareEquiv T g hg b, squareEquiv T f hf a) := fun b a =>
    (squareEquiv_squareComp T f' g' hf' hg' b a).symm.trans
      (squareEquiv_squareComp T f g hf hg b a)
  obtain ⟨b, hb⟩ := (squareEquiv T g' hg').surjective false
  obtain ⟨b', hb'⟩ := (squareEquiv T g' hg').surjective true
  obtain ⟨a, ha⟩ := (squareEquiv T f' hf').surjective false
  have h1 := congrArg Prod.snd (key b a)
  have h2 := congrArg Prod.snd (key b' a)
  rw [hb, ha] at h1
  rw [hb', ha] at h2
  exact Bool.noConfusion (h1.trans h2.symm)

end LaxIso

end Published3.BurnsideFunctor
