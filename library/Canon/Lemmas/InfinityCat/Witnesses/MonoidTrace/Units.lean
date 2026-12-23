import Canon.InfinityCat.Models.TypeProducts
import Canon.InfinityCat.NDelta
import Canon.Lemmas.InfinityCat.MonoidTrace.NerveCones

/-!
# Cones of one-element sets

In sets with the cartesian product a cone on the intervals is a colimit cone if the members of its
families that are not forgotten have one element.  Such cones satisfy conditions on a trace that do
not compare them with the algebra.

## Main definitions and results

* `InfinityCat.MonoidTrace.unitSets`: the families of one-element sets.
* `InfinityCat.MonoidTrace.isColimitConeOver_of_unique`
* `InfinityCat.MonoidTrace.toUnitSets`: the transformation to one-element sets.
-/

open CategoryTheory Simplicial Opposite

namespace InfinityCat.MonoidTrace

/-- The object `[n]` of the opposite of `Δ¹`. -/
abbrev interval (n : ℕ) : (DeltaN.{1} 1)ᵒᵖ :=
  op (DeltaN.of fun _ ↦ ⦋n⦌)

/-- The map of intervals given by a vertex. -/
abbrev vertexMap (X : (DeltaN.{1} 1)ᵒᵖ) (l : Fin ((X.unop.shape 0).len + 1)) : X ⟶ interval 0 :=
  Quiver.Hom.op (X := DeltaN.of fun _ : Fin 1 ↦ ⦋0⦌) fun k ↦ by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact SimplexCategory.const ⦋0⦌ (X.unop.shape 0) l

/-- **A cone of one-element sets on the intervals is a colimit cone.**  Members that are forgotten
do not matter. -/
theorem isColimitConeOver_of_unique {γ : Join (DeltaN.{1} 1)ᵒᵖ (Fin 1) ⥤ TypeProd}
    (hγ : ∀ X i, TypeProd.Hom.index (γ.map (Join.edge X 0)) i ≠ none →
      Nonempty (Unique ((γ.obj (.left X)).mem i)))
    (h₁ : ∀ i, Nonempty (Unique ((γ.obj (.right 0)).mem i))) :
    NerveCone.IsColimitConeOver TypeProd.index γ := by
  intro Z g u hg hu
  have hkeep {X : (DeltaN.{1} 1)ᵒᵖ} {k : Fin Z.card} {i} (hi : (g X).index i = some k) :
      Nonempty (Unique ((γ.obj (.left X)).mem i)) := hγ X i fun hn ↦ by
    have e : (TypeProd.Hom.index (γ.map (Join.edge X 0)) i).bind u = some k :=
      (congrFun (hu X) i).trans hi
    rw [hn] at e
    exact nomatch e
  let x (X : (DeltaN.{1} 1)ᵒᵖ) (k : Fin Z.card) (i) (hi : (g X).index i = some k) :
      (γ.obj (.left X)).mem i := (hkeep hi).some.default
  have hx {X : (DeltaN.{1} 1)ᵒᵖ} (k : Fin Z.card) (y) : (g X).map k y = (g X).map k (x X k) :=
    congrArg ((g X).map k) (funext fun i ↦ funext fun hi ↦ (hkeep hi).some.eq_default _)
  have hc {A : TypeProd} {f f' : A ⟶ Z} (h : f = f') (k : Fin Z.card)
      (x : ∀ i, f'.index i = some k → A.mem i) : f'.map k x = f.map k fun i hi ↦ x i (h ▸ hi) := by
    subst h
    rfl
  have hX (X : (DeltaN.{1} 1)ᵒᵖ) (k : Fin Z.card) :
      (g X).map k (x X k) = (g (interval 0)).map k (x _ k) :=
    (hc (hg (vertexMap X 0)) k (x X k)).trans (hx k _)
  refine ⟨⟨u, fun k _ ↦ (g (interval 0)).map k (x _ k)⟩, ⟨rfl, fun X ↦ ?_⟩, fun b hb ↦ ?_⟩
  · exact TypeProd.hom_ext (hu X) fun k y ↦ (hX X k).symm.trans (hx k _).symm
  · refine TypeProd.hom_ext hb.1 fun k y ↦ ?_
    refine Eq.trans (congrArg (b.map k) (funext fun i ↦ funext fun hi ↦ ?_))
      (hc (hb.2 (interval 0)) k (x _ k)).symm
    exact ((h₁ i).some.eq_default _).trans ((h₁ i).some.eq_default _).symm

/-- The families of one-element sets, with all pointed maps. -/
def unitSets : FinPtd.{1} ⥤ TypeProd where
  obj n := ⟨n.card, fun _ ↦ PUnit⟩
  map f := ⟨f, fun _ _ ↦ ⟨⟩⟩

/-- A morphism to one-element sets is given by its map of pointed sets. -/
theorem hom_ext_unitSets {X : TypeProd} {n : FinPtd.{1}} {f g : X ⟶ unitSets.obj n}
    (h : f.index = g.index) : f = g :=
  TypeProd.hom_ext h fun _ _ ↦ rfl

/-- The transformation to families of one-element sets over a transformation of pointed sets. -/
def toUnitSets {J : Type 1} [Category.{0} J] (A : J ⥤ TypeProd) {G : J ⥤ FinPtd.{1}}
    (π : A ⋙ TypeProd.index ⟶ G) : A ⟶ G ⋙ unitSets where
  app X := ⟨π.app X, fun _ _ ↦ ⟨⟩⟩
  naturality _ _ f := hom_ext_unitSets (π.naturality f)

end InfinityCat.MonoidTrace
