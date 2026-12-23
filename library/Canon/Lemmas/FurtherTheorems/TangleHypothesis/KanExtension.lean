import Canon.Lemmas.FurtherTheorems.TangleHypothesis.CoherentAdjunction

/-!
# The unit and the restriction of the coherent right Kan extension

For a functor `p` a diagram maps to the coherent right Kan extension of its restriction along `p`,
and the restriction of the coherent right Kan extension of a diagram maps to the cobar resolution of
that diagram.  Both maps are sections or factors of evaluation at the identities.

## Main definitions

* `FurtherTheorems.TangleHypothesis.ranFunctor p`: the coherent right Kan extension as a functor.
* `FurtherTheorems.TangleHypothesis.ranUnit p Y`, `FurtherTheorems.TangleHypothesis.ranRestrict p`: the
  two maps.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat

namespace FurtherTheorems.TangleHypothesis

variable {C D : Type} [SmallCategory C] [SmallCategory D] (p : D ⥤ C)

/-- The coherent right Kan extension along `p`, as a functor. -/
def ranFunctor : (D ⥤ SSet.{u}) ⥤ C ⥤ SSet.{u} where
  obj H := coherentRan p H
  map β :=
    { app := fun _ => coherentNat.postcomp _ β
      naturality := fun _ _ _ => (coherentNat.precomp_postcomp _ β).symm }
  map_id H := NatTrans.ext (funext fun _ => coherentNat.postcomp_id _ H)
  map_comp β γ := NatTrans.ext (funext fun _ => coherentNat.postcomp_comp _ β γ)

/-- The cobar resolution, as a functor. -/
def cobarFunctor : (D ⥤ SSet.{u}) ⥤ D ⥤ SSet.{u} where
  obj := cobar
  map := cobar.map
  map_id := cobar.map_id
  map_comp := cobar.map_comp

/-- The unit of the cobar resolution is natural. -/
def toCobar : 𝟭 (D ⥤ SSet.{u}) ⟶ cobarFunctor where
  app := cobar.unit
  naturality _ _ β := (cobar.unit_map β).symm

/-- The unit of the coherent right Kan extension: a simplex goes to the strict family of its
images. -/
def ranUnit (Y : C ⥤ SSet.{u}) : Y ⟶ coherentRan p (p ⋙ Y) :=
  lift (𝟙 Y) { app := fun _ => SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) } ≫
    ((representsRan p (p ⋙ Y)).equiv Y Δ[0]).symm ⟨_, CoherentFamily.ofNatTrans_isCoherent (𝟙 _) _⟩

/-- The unit is a section of evaluation at the identity. -/
theorem ranUnit_evalAt (Y : C ⥤ SSet.{u}) (d : D) : (ranUnit p Y).app (p.obj d) ≫
    coherentNat.evalAt (F := p ⋙ corepresented.{u} (p.obj d) ⋙ discrete) d (ULift.up (𝟙 _)) =
      𝟙 _ := by
  ext Δ y
  change (Y.map (p.map (𝟙 d))).app Δ ((Y.map (𝟙 (p.obj d))).app Δ
    ((Y.obj (p.obj d)).map (𝟙 Δ) y)) = y
  rw [p.map_id, Y.map_id, (Y.obj (p.obj d)).map_id]
  rfl

/-- A functor maps corepresented diagrams to the restrictions of corepresented diagrams. -/
def toCorepresented (d : D) : corepresented.{u} d ⟶ p ⋙ corepresented.{u} (p.obj d) where
  app e := ↾fun f => ULift.up (p.map f.down)
  naturality e e' g := by
    refine ConcreteCategory.hom_ext _ _ fun f => ?_
    exact ULift.ext _ _ (p.map_comp f.down g)

/-- The restriction of the coherent right Kan extension maps to the cobar resolution. -/
def ranRestrict : ranFunctor p ⋙ (Functor.whiskeringLeft D C SSet.{u}).obj p ⟶ cobarFunctor where
  app H :=
    { app := fun d => coherentNat.precomp (Functor.whiskerRight (toCorepresented p d) discrete) H
      naturality := fun d d' g => by
        refine (coherentNat.precomp_comp _ _ _).symm.trans
          ((congrArg (coherentNat.precomp · H) ?_).trans (coherentNat.precomp_comp _ _ _))
        ext e Δ f
        exact ULift.ext _ _ (p.map_comp g f.down).symm }
  naturality H H' β := NatTrans.ext (funext fun d => (coherentNat.precomp_postcomp _ β).symm)

/-- It commutes with evaluation at the identities. -/
theorem ranRestrict_eval (H : D ⥤ SSet.{u}) (d : D) :
    ((ranRestrict p).app H).app d ≫ cobar.eval H d =
      coherentNat.evalAt (F := p ⋙ corepresented.{u} (p.obj d) ⋙ discrete) d (ULift.up (𝟙 _)) := by
  refine (coherentNat.precomp_evalAt _ _ _).trans (congrArg (coherentNat.evalAt d) ?_)
  exact ULift.ext _ _ (p.map_id d)

end FurtherTheorems.TangleHypothesis
