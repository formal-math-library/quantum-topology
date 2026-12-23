import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanSpread

/-!
# A prestack over the Ran space restricted

The prestack `W_Ran` has as points the finite subsets of points of a curve with a map to `W` from
the de Rham stack of the formal neighbourhood.  Over a prestack with a map to the Ran space there is
its restriction, and a map over the Ran space changes the base.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*,
4.1.2 and 4.2.

## Main definitions and results

* `FurtherNotions.spreadOver X W t`: the restricted prestack, with `FurtherNotions.spreadOver.lift`.
* `FurtherNotions.spreadOver.map`, `FurtherNotions.spreadOver.isPullback_map`: the change of the base.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat DerivedGeometry LanglandsStatement
  LanglandsSpectral

noncomputable section

namespace FurtherNotions

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The prestack `W_Ran` over a prestack with a map to the Ran space. -/
def spreadOver {T : Prestack k} (t : T ⟶ Prestack.ranSpace X) : Prestack k :=
  ⟨Over.mk (pullback.snd (Prestack.Hom.points (ranSpreadProj X W)) (Prestack.Hom.points t) ≫
      T.proj),
    MorphismProperty.comp_mem (W := SSet.leftHornInclusions.rlp) _ _
      (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _
        (mappingFibration.leftFibrations_hom (S := (Prestack.ranSpace X).points)
          (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ W.property)))
      T.property⟩

namespace spreadOver

variable {T T' T'' Y : Prestack k} (t : T ⟶ Prestack.ranSpace X) (t' : T' ⟶ Prestack.ranSpace X)
  (t'' : T'' ⟶ Prestack.ranSpace X)

/-- Forgetting the point of the base. -/
def toRan : spreadOver X W t ⟶ ranSpread X W :=
  ObjectProperty.homMk (Over.homMk (pullback.fst (Prestack.Hom.points (ranSpreadProj X W))
    (Prestack.Hom.points t)) (by
      refine (congrArg (_ ≫ ·) (Prestack.Hom.points_proj (ranSpreadProj X W)).symm).trans ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) pullback.condition).trans ?_)
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Prestack.Hom.points_proj t))))

/-- The point of the base. -/
def toBase : spreadOver X W t ⟶ T :=
  ObjectProperty.homMk (Over.homMk (pullback.snd _ _) rfl)

/-- The prestack is the one over the Ran space, restricted. -/
theorem isPullback :
    IsPullback (Prestack.Hom.points (toRan X W t)) (Prestack.Hom.points (toBase X W t))
      (Prestack.Hom.points (ranSpreadProj X W)) (Prestack.Hom.points t) :=
  IsPullback.of_hasPullback _ _

/-- Its points have the finite subset of their point of the base. -/
theorem toRan_proj : toRan X W t ≫ ranSpreadProj X W = toBase X W t ≫ t :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (isPullback X W t).w)

variable {X W t} in
/-- A map to the prestack from its two parts. -/
def lift (f : Y ⟶ ranSpread X W) (g : Y ⟶ T) (h : f ≫ ranSpreadProj X W = g ≫ t) :
    Y ⟶ spreadOver X W t :=
  ObjectProperty.homMk (Over.homMk (pullback.lift (Prestack.Hom.points f) (Prestack.Hom.points g)
    (congrArg Prestack.Hom.points h)) ((pullback.lift_snd_assoc _ _ _ _).trans
      (Prestack.Hom.points_proj g)))

variable {X W t} in
/-- The first part of the map given by two parts. -/
theorem lift_toRan (f : Y ⟶ ranSpread X W) (g : Y ⟶ T) (h : f ≫ ranSpreadProj X W = g ≫ t) :
    lift f g h ≫ toRan X W t = f :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))

variable {X W t} in
/-- The second part of the map given by two parts. -/
theorem lift_toBase (f : Y ⟶ ranSpread X W) (g : Y ⟶ T) (h : f ≫ ranSpreadProj X W = g ≫ t) :
    lift f g h ≫ toBase X W t = g :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _))

variable {X W t} in
/-- A map to the restricted prestack is determined by its two parts. -/
theorem hom_ext {a b : Y ⟶ spreadOver X W t} (h₁ : a ≫ toRan X W t = b ≫ toRan X W t)
    (h₂ : a ≫ toBase X W t = b ≫ toBase X W t) : a = b :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext
    (congrArg Prestack.Hom.points h₁) (congrArg Prestack.Hom.points h₂)))

variable {X} {t t' t''}

/-- The change of the base. -/
def map (f : T ⟶ T') (h : f ≫ t' = t) : spreadOver X W t ⟶ spreadOver X W t' :=
  lift (toRan X W t) (toBase X W t ≫ f) (by rw [toRan_proj, Category.assoc, h])

/-- A change of the base keeps the point of `W_Ran`. -/
theorem map_toRan (f : T ⟶ T') (h : f ≫ t' = t) : map W f h ≫ toRan X W t' = toRan X W t :=
  lift_toRan _ _ _

/-- A change of the base by `f` applies `f` to the point of the base. -/
theorem map_toBase (f : T ⟶ T') (h : f ≫ t' = t) :
    map W f h ≫ toBase X W t' = toBase X W t ≫ f :=
  lift_toBase _ _ _

/-- The change of the base by the identity is the identity. -/
theorem map_id {f : T ⟶ T} (hf : f = 𝟙 T) (h : f ≫ t = t) :
    map W f h = 𝟙 (spreadOver X W t) :=
  hom_ext ((map_toRan _ _ _).trans (Category.id_comp _).symm)
    ((map_toBase _ _ _).trans ((congrArg (_ ≫ ·) hf).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)))

/-- The change of the base by a composite is the composite of the changes of the base. -/
theorem map_comp {f : T ⟶ T'} {f' : T' ⟶ T''} {g : T ⟶ T''} (hg : f ≫ f' = g) (h : f ≫ t' = t)
    (h' : f' ≫ t'' = t') (h'' : g ≫ t'' = t) : map W f h ≫ map W f' h' = map W g h'' := by
  refine hom_ext ?_ ?_
  · rw [Category.assoc, map_toRan, map_toRan, map_toRan]
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (map_toBase W f' h')).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f') (map_toBase W f h)).trans
        (Category.assoc _ _ _))))).trans ?_
    exact (congrArg (_ ≫ ·) hg).trans (map_toBase W g h'').symm

/-- **A change of the base is a restriction.** -/
theorem isPullback_map (f : T ⟶ T') (h : f ≫ t' = t) :
    IsPullback (Prestack.Hom.points (map W f h)) (Prestack.Hom.points (toBase X W t))
      (Prestack.Hom.points (toBase X W t')) (Prestack.Hom.points f) := by
  refine IsPullback.of_right ?_ (congrArg Prestack.Hom.points (map_toBase W f h))
    (isPullback X W t')
  have h₁ := congrArg Prestack.Hom.points h
  have h₂ := congrArg Prestack.Hom.points (map_toRan W f h)
  rw [show Prestack.Hom.points f ≫ Prestack.Hom.points t' = Prestack.Hom.points t from h₁,
    show Prestack.Hom.points (map W f h) ≫ Prestack.Hom.points (toRan X W t') =
      Prestack.Hom.points (toRan X W t) from h₂]
  exact isPullback X W t

end spreadOver

end FurtherNotions

end
