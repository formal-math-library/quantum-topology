/-
The restriction of a Khovanov functor to the generators over a face, pulled back to the face.
-/
import Canon.Lemmas.Burnside.CubeLaxIso
import Canon.Lemmas.Burnside.Pullback
import Canon.Lemmas.Burnside.Restrict
import Canon.Lemmas.Khovanov.BurnsideFace

/-!
# Khovanov functors on a face, as pullbacks of restrictions

Let the cube of circles of a diagram code `D` be a face of the cube of circles of a code `D'`
(`KhovanovB.CubeFace.IsFace`), the states of the face being the values of a functor `G` between
the cube categories, and let `F'` be a Khovanov functor of `D'`.  The elements of `F'` that lie
over the generators of `D`, lifted to the face with a fixed label on the spectator circle, form
a family `S` of subsets of the values of `F'`.  If this family is convex, the restriction of
`F'` to it, pulled back along `G`, is a Khovanov functor of `D`.

This is `KhovanovB.BurnsideFace.isBurnsideFunctor_of_isFace` for the functor
`Burnside.pullback G (Burnside.restrict F' S hS)`, whose values and correspondences are subtypes
of those of `F'`.

## Main result

* `KhovanovB.BurnsideFace.isBurnsideFunctor_pullback_restrict`.
-/

namespace Burnside

open CategoryTheory

variable {C : Type*} [Category C]
  (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{0})

/-- The 2-morphism of an equality of a morphism with itself does not move the elements. -/
theorem castHom_toEquiv_self {x y : C} {f : x ⟶ y} (h : f = f) (a : (F.map f.toLoc).carrier) :
    (castHom F h).toEquiv a = a :=
  rfl

/-- The 2-morphisms of two equalities of morphisms compose to the 2-morphism of the composite
equality. -/
theorem castHom_toEquiv_castHom_toEquiv {x y : C} {f f' f'' : x ⟶ y} (h : f = f')
    (h' : f' = f'') (a : (F.map f.toLoc).carrier) :
    (castHom F h').toEquiv ((castHom F h).toEquiv a) = (castHom F (h.trans h')).toEquiv a := by
  subst h
  subst h'
  rfl

end Burnside

namespace KhovanovB

namespace BurnsideFace

open CategoryTheory Diagram Function ReidemeisterII CubeCommutes

variable {D D' : PD} {o : D.Orientation} {o' : D'.Orientation} {J J' : Set ℤ}
  {j : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4} {φE : D.Edge → D'.Edge}
  {O : Set D'.Edge}
  {F' : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D'.numCrossings))
    Burnside.FiniteSet.{0}}

/-- **A Khovanov functor restricted to a face and pulled back to it is a Khovanov functor.**
Let `G` be a functor from the cube category of the oriented code `(D, o)` to that of `(D', o')`
such that the cube of circles of `D` is a face of the cube of circles of `D'` with the state
`G s` at `s`, given on the darts by a relabelling, with spectator circle `O`, and suppose that
lifting a generator of `D` to the face, with the label `ℓ` on the spectator circle, carries the
quantum gradings in `J` to those in `J'`.  Let `F'` have the values of a Khovanov functor of
`(D', o')` for `J'`, through the bijections `e'`, and let `S` be a convex family of subsets of
the values of `F'` which, over the states of the face, consists of the elements lying over the
generators of `D` with the label `ℓ` on the spectator circle.  Then the restriction of `F'` to
`S`, pulled back along `G`, is a Khovanov functor of `(D, o)` for `J`. -/
theorem isBurnsideFunctor_pullback_restrict
    (G : Burnside.Cube D.numCrossings ⥤ Burnside.Cube D'.numCrossings)
    (hF : CubeFace.IsFace D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) j
      (fun s => (G.obj ⟨s⟩).vertex) φE O)
    (hdart : ∀ (t : D.State) (x : D.Dart),
      D'.circleOf (G.obj ⟨t⟩).vertex (φE (D.edgeOf x)) =
        D'.dartCircle (G.obj ⟨t⟩).vertex (PD.relabelDart j r x))
    (hover : ∀ x i, D'.isOver (j x, i + r x) = D.isOver (x, i))
    (ℓ : Bool)
    (hdeg : ∀ (s : D.State) (l : D.Circle s → Bool)
      (l' : D'.Circle (G.obj ⟨s⟩).vertex → Bool),
      CubeFace.Lift D.circleOf D'.circleOf (fun s => (G.obj ⟨s⟩).vertex) φE O ℓ ⟨s, l⟩
          ⟨(G.obj ⟨s⟩).vertex, l'⟩ →
        ((EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
            2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J ↔
          (EnhancedState.mk (G.obj ⟨s⟩).vertex l').qDegree +
              (Finset.univ.filter fun c => D'.sign o' c = 1).card -
            2 * (Finset.univ.filter fun c => D'.sign o' c = -1).card ∈ J'))
    (e' : ∀ s : D'.State, (F'.obj ⟨⟨s⟩⟩).carrier ≃
      {l : D'.Circle s → Bool //
        (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D'.sign o' c = 1).card -
          2 * (Finset.univ.filter fun c => D'.sign o' c = -1).card ∈ J'})
    (hedge' : ∀ (s : D'.State) (c : D'.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶
          ⟨⟨s⟩⟩)
        (x : (F'.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F'.obj ⟨⟨s⟩⟩).carrier),
        Nat.card {t : (F'.map f).carrier // (F'.map f).source t = x ∧ (F'.map f).target t = y} =
          if differentialCoeff D' ⟨Function.update s c true, (e' _ x).1⟩ ⟨s, (e' s y).1⟩ = 0
          then 0 else 1)
    (hlady' : ∀ (s : D'.State) (a b : D'.Crossing), IsLadybug D' s a b →
      ∀ (f₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨Function.update s a true⟩⟩)
        (f₂ : (⟨⟨Function.update s a true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨s⟩⟩)
        (g₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨Function.update s b true⟩⟩)
        (g₂ : (⟨⟨Function.update s b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨s⟩⟩)
        (p : (F'.map f₁ ≫ F'.map f₂).carrier) (q : (F'.map g₁ ≫ F'.map g₂).carrier),
        (F'.mapComp f₁ f₂).toEquiv p = (F'.mapComp g₁ g₂).toEquiv q →
        ∀ Z₁ Z₂, LadybugMatched D' s a b Z₁ Z₂ →
          (e' _ ((F'.map f₁).target p.1.2)).1 Z₁ = (e' _ ((F'.map g₁).target q.1.2)).1 Z₂)
    {S : ∀ v : Burnside.Cube D'.numCrossings, Set (F'.obj ⟨v⟩).carrier}
    (hS : Burnside.IsConvexFamily F' S)
    (hSl : ∀ (s : D.State) (x' : (F'.obj ⟨G.obj ⟨s⟩⟩).carrier), x' ∈ S (G.obj ⟨s⟩) ↔
      ∃ l, CubeFace.Lift D.circleOf D'.circleOf (fun s => (G.obj ⟨s⟩).vertex) φE O ℓ ⟨s, l⟩
        ⟨(G.obj ⟨s⟩).vertex, (e' (G.obj ⟨s⟩).vertex x').1⟩) :
    IsBurnsideFunctor D o J (Burnside.pullback G (Burnside.restrict F' S hS)) := by
  refine isBurnsideFunctor_of_isFace
    (F := Burnside.pullback G (Burnside.restrict F' S hS)) hF hdart hover ℓ hdeg e' hedge' hlady'
    (fun s x => x.1) (fun s => Subtype.val_injective) (fun s x' => ?_)
    (fun {s t} f f' a =>
      (Burnside.castHom F' (Subsingleton.elim (G.map f.as) f'.as)).toEquiv a.1)
    ?_ ?_ ?_ ?_ ?_
  · exact ⟨fun ⟨x, hx⟩ => (hSl s x').1 (hx ▸ x.2), fun h => ⟨⟨x', (hSl s x').2 h⟩, rfl⟩⟩
  · intro s t f f' a b hab
    exact Subtype.ext ((Burnside.castHom F' _).toEquiv.injective hab)
  · intro s t f f' a
    exact (Burnside.castHom F' _).source_comm a.1
  · intro s t f f' a
    exact (Burnside.castHom F' _).target_comm a.1
  · rintro s t f f' a' ⟨x, hx⟩ ⟨y, hy⟩
    have hs := (Burnside.Correspondence.Hom.symm
      (Burnside.castHom F' (Subsingleton.elim (G.map f.as) f'.as))).source_comm a'
    have ht := (Burnside.Correspondence.Hom.symm
      (Burnside.castHom F' (Subsingleton.elim (G.map f.as) f'.as))).target_comm a'
    exact ⟨⟨(Burnside.castHom F' (Subsingleton.elim (G.map f.as) f'.as)).toEquiv.symm a',
      hs ▸ hx ▸ x.2, ht ▸ hy ▸ y.2⟩, Equiv.apply_symm_apply _ _⟩
  · intro s t u f g f' g' p p' h1 h2
    obtain ⟨f'⟩ := f'
    obtain ⟨g'⟩ := g'
    obtain rfl : f' = G.map f.as := Subsingleton.elim _ _
    obtain rfl : g' = G.map g.as := Subsingleton.elim _ _
    have hpb : ((Burnside.pullback G (Burnside.restrict F' S hS)).mapComp f g).toEquiv p =
        (Burnside.compHom (Burnside.restrict F' S hS) (G.map f.as) (G.map g.as)
          (G.map (f.as ≫ g.as)) (G.map_comp f.as g.as).symm).toEquiv p :=
      congrArg (fun η => Burnside.Correspondence.Hom.toEquiv η p)
        (Burnside.pullback_mapComp G (Burnside.restrict F' S hS) f.as g.as)
    have hp' : p' = ⟨(p.1.1.1, p.1.2.1), congrArg Subtype.val p.2⟩ :=
      Subtype.ext (Prod.ext h1 h2)
    have key : (((Burnside.pullback G (Burnside.restrict F' S hS)).mapComp f g).toEquiv p).1 =
        (Burnside.compHom F' (G.map f.as) (G.map g.as) (G.map (f.as ≫ g.as))
          (G.map_comp f.as g.as).symm).toEquiv ⟨(p.1.1.1, p.1.2.1), congrArg Subtype.val p.2⟩ :=
      (congrArg Subtype.val hpb).trans (Burnside.restrict_compHom_val hS (G.map f.as)
        (G.map g.as) (G.map (f.as ≫ g.as)) (G.map_comp f.as g.as).symm p)
    refine (congrArg (Burnside.castHom F' _).toEquiv key).trans ?_
    rw [hp']
    exact (Burnside.castHom_toEquiv_castHom_toEquiv F' (G.map_comp f.as g.as).symm _
      ((F'.mapComp (G.map f.as).toLoc (G.map g.as).toLoc).toEquiv
        ⟨(p.1.1.1, p.1.2.1), congrArg Subtype.val p.2⟩)).trans
      (Burnside.castHom_toEquiv_self F' _ _)

end BurnsideFace

end KhovanovB
