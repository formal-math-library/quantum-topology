import Canon.Lemmas.LanglandsStatement.GlobalTupleSheaves
import Canon.Lemmas.SimplicialPresheaf.DiscreteDelta

/-!
# Points over the positions of a tuple

Every scalar of a tuple has a point over it with a given algebra, and so has every colour of base
kind with one cluster when the curve has a point over the reduced quotient of the algebra.  So the
restrictions of a sheaf on the global spaces distinguish the positions.

## Main results

* `LanglandsStatement.exists_point_scalar`: the points over a scalar.
* `LanglandsStatement.exists_point_baseColour`: the points over a colour of base kind.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement.HeckeActionOperad
  LanglandsStatement.GrassmannianValueFixtures
open CategoryTheory.DiscretePresheaf (exists_pullback_vertex)
open LanglandsSpectral (partAt localOperations localAlgebras)

noncomputable section

namespace LanglandsStatement

section Parts

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  (ω : W ⟶ nerve (InfinityCat.Operation π)) (σ : ComposableArrows O 0)

/-- The part of a position of a tuple. -/
abbrev vertexPart (a : Fin (π.obj (σ.obj 0)).card) : SubOperation π σ :=
  ⟨0, 0, 0, le_rfl, le_rfl, a⟩

/-- A point over the identity of a position is a point over its part. -/
theorem exists_point_vertexPart (a : Fin (π.obj (σ.obj 0)).card) (v : W _⦋0⦌)
    (h : (ω.app _ v : ComposableArrows _ 0).obj 0 =
      (SubOperation.toOperation σ).obj (vertexPart σ a)) :
    ∃ w : (partPoints ω σ) _⦋0⦌, partAt ω σ w 0 = vertexPart σ a ∧
      (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ w = v := by
  obtain ⟨w, h₁, h₂⟩ := exists_pullback_vertex (nerveMap (SubOperation.toOperation σ)) ω
    (ComposableArrows.mk₀ (vertexPart σ a)) v (ComposableArrows.ext₀ h.symm)
  exact ⟨w, congrArg (fun z : ComposableArrows (SubOperation π σ) 0 => z.obj 0) h₁, h₂⟩

end Parts

variable {k : Type u} [Field k]

/-- Over every scalar there is a point with a given algebra. -/
theorem exists_point_scalar (σ : ComposableArrows FinPtd.{u + 1} 0)
    (a : Fin ((𝟭 FinPtd.{u + 1}).obj (σ.obj 0)).card) (R : (DGAlgebra k) _⦋0⦌) :
    ∃ w : (partPoints (scalarOperations k) σ) _⦋0⦌,
      partAt (scalarOperations k) σ w 0 = vertexPart σ a ∧
        (pullback.snd _ _ ≫ scalarAlgebras k).app _ w = R := by
  obtain ⟨v, h₁, h₂⟩ := exists_pullback_vertex
    (snd (nerve (InfinityCat.Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k)) (toAnimated k)
    (ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj (vertexPart σ a)),
      (toAnimated k).app _ R) R rfl
  obtain ⟨w, h₃, h₄⟩ := exists_point_vertexPart (scalarOperations k) σ a v
    (congrArg (fun z => (z.1 : ComposableArrows _ 0).obj 0) h₁)
  exact ⟨w, h₃, (congrArg ((scalarAlgebras k).app _) h₄).trans h₂⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

omit [Algebra.FiniteType k H] in
/-- Some bundles at the absent nodes of a disjoint tuple form a chain. -/
theorem exists_chainPoint_of_isEmpty {ρ : FactorisationOperation.{u + 1}}
    (hm : ChainNode ρ → False) {R : CommAlgCat.{u} k} (x : ρ.Label → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X ρ.colour x)
    (T : ∀ m : ChainNode ρ, SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc x)))) :
    ∃ A : ChainPoint.{u, u + 1} X (hopfGroup k H), A.operation = ρ ∧ A.algebra = R :=
  ⟨{ operation := ρ
     algebra := R
     points := x
     disjoint := hx
     torsor := T
     restrict := fun {m} _ _ => (hm m).elim
     restrict_refl := fun m => (hm m).elim
     restrict_trans := fun {m} _ _ _ _ => (hm m).elim }, rfl, rfl⟩

/-- A chain without runs has roots. -/
theorem exists_rootedChainPoint_of_isEmpty (A : ChainPoint.{u, u + 1} X (hopfGroup k H))
    (hD : RootSet A.operation → False) :
    ∃ B : RootedChainPoint.{u, u + 1} k H X, B.chain = A :=
  ⟨{ chain := A
     root := fun D => (hD D).elim
     invertible := fun D => (hD D).elim
     square := fun D => (hD D).elim
     square_bijective := fun D => (hD D).elim
     mul := fun {D} _ _ _ => (hD D).elim
     mul_bijective := fun {D} _ _ _ => (hD D).elim
     square_mul := fun {D} _ _ _ => (hD D).elim
     mul_mul := fun {D} _ _ _ _ _ _ _ _ _ => (hD D).elim
     mul_swap := fun {D} _ _ _ _ => (hD D).elim }, rfl⟩

/-- A tuple of points over an operation whose output is of base kind with one cluster is a chain
with roots: there is no bundle and no root. -/
theorem exists_rootedChainPoint_of_base {ρ : FactorisationOperation.{u + 1}}
    (hρ : ρ.colour.isHecke = false) (hc : ∀ i j, ρ.colour.cluster i j) {R : CommAlgCat.{u} k}
    (x : ρ.Label → (testScheme R ⟶ X)) :
    ∃ A : RootedChainPoint.{u, u + 1} k H X, A.chain.operation = ρ ∧ A.chain.algebra = R := by
  have hm : ChainNode ρ → False := fun m => Bool.false_ne_true (hρ.symm.trans m.isHecke)
  obtain ⟨A, rfl, h₂⟩ := exists_chainPoint_of_isEmpty (H := H) hm x
    (fun i j h => absurd (hc i j) h) fun m => (hm m).elim
  obtain ⟨B, rfl⟩ := exists_rootedChainPoint_of_isEmpty A fun D =>
    Bool.false_ne_true (hρ.symm.trans D.isHecke)
  exact ⟨B, rfl, h₂⟩

/-- Over every colour of base kind with one cluster there is a point with a given algebra, when
the curve has a point over the reduced quotient of the algebra. -/
theorem exists_point_baseColour (σ : ComposableArrows FactorisationOperad.{u + 1} 0)
    (a : Fin (σ.obj 0).index.card) (hσ : ((σ.obj 0).colour a).isHecke = false)
    (hc : ∀ i j, ((σ.obj 0).colour a).cluster i j) (R : (DGAlgebra k) _⦋0⦌)
    (x : testScheme ((animatedAlgebras.reducedPiZero k).app _ ((toAnimated k).app _ R) :
      ComposableArrows _ 0).left ⟶ X) :
    ∃ w : (partPoints (localOperations k H X) σ) _⦋0⦌,
      partAt (localOperations k H X) σ w 0 = vertexPart σ a ∧
        (pullback.snd _ _ ≫ localAlgebras k H X).app _ w = R := by
  obtain ⟨A, h₁, h₂⟩ := exists_rootedChainPoint_of_base (H := H) (X := X)
    (ρ := (SubOperation.toOperation σ).obj (vertexPart σ a)) hσ hc fun _ => x
  obtain ⟨z, h₃, h₄⟩ := exists_pullback_vertex (reducedChains (k := k))
    (nerveMap (RootedChainPoint.toBase k H X))
    (ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj (vertexPart σ a)),
      (toAnimated k).app _ R) (ComposableArrows.mk₀ A)
    (ComposableArrows.ext₀ (Prod.ext h₁.symm h₂.symm))
  obtain ⟨v, h₅, h₆⟩ := exists_pullback_vertex (automorphicPoints.toAlgebras k H X) (toAnimated k)
    z R (congrArg Prod.snd h₃)
  obtain ⟨w, h₇, h₈⟩ := exists_point_vertexPart (localOperations k H X) σ a v
    ((congrArg (fun z => ((automorphicPoints.toOperation k H X).app _ z).obj 0) h₅).trans
      (congrArg (fun z => (z.1 : ComposableArrows _ 0).obj 0) h₃))
  exact ⟨w, h₇, (congrArg ((localAlgebras k H X).app _) h₈).trans h₆⟩

end LanglandsStatement

end
