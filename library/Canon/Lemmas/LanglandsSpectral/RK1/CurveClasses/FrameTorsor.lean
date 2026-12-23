import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.Frames

/-!
# The torsor of frames of a point of a prestack in groupoids

Let `G` be a point of a prestack in groupoids `X` whose automorphisms over algebras are the values
of a functor `A` of sets.  The frames with an element of `A` are the pairs of frames at one point,
through the action `(φ, a) ↦ a ≫ φ`, and they retract on `A`.

## Main definitions

* `LanglandsSpectral.FrameTorsor.toTarget`: forgetting the frame;
* `framePairs`, with `pairFst`, `pairSnd`, `pairElement` and `pairSection`;
* `frameLift`, `pairLift`: maps from frames at the values of a morphism.

## Main results

* `isPullback_pointsMap_pairs`: the pairs are the square of the bundle of frames.
* `pairSection_comp_pairElement`: the pair at the frame of identities;
* `pairLift_comp_pairFst`, `pairLift_comp_pairSnd`: the frames of a lifted pair.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite
open DerivedGeometry DerivedGeometry.ClassicalPrestack

noncomputable section

namespace LanglandsSpectral.FrameTorsor

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}
  (G : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ X.toBasedCategory)
  {A : CommAlgCat.{u} k ⥤ Type u}
  (e : ∀ R : (ClassicalPrestack.base k).obj, {g : G.obj R ⟶ G.obj R // X.p.map g = 𝟙 _} ≃
    A.obj ((ClassicalPrestack.base k).p.obj R))
  (he : ∀ {R R' : (ClassicalPrestack.base k).obj} (m : R ⟶ R') (g : G.obj R ⟶ G.obj R)
    (hg : X.p.map g = 𝟙 _) (g' : G.obj R' ⟶ G.obj R') (hg' : X.p.map g' = 𝟙 _),
    G.map m ≫ g' = g ≫ G.map m →
      e R' ⟨g', hg'⟩ = A.map ((ClassicalPrestack.base k).p.map m) (e R ⟨g, hg⟩))

omit [CommRing k] in
/-- Conjugation by equalities cancels on one side. -/
theorem eqToHom_comp_eqToHom_comp {C : Type*} [Category* C] {a a' b b' : C} (h : a = a')
    (h' : a' = a) (m : a ⟶ b) (g : b = b') :
    eqToHom h ≫ eqToHom h' ≫ m ≫ eqToHom g = m ≫ eqToHom g := by
  subst h; simp

omit [CommRing k] in
/-- An element moved by an isomorphism and back. -/
theorem elementsMk_congr {C : Type*} [Category* C] {F : C ⥤ Type u}
    {c : C} {S : Type u} (η : S ≅ F.obj c) (y : F.obj c) :
    (⟨c, η.hom (η.inv y)⟩ : F.Elements) = ⟨c, y⟩ :=
  Sigma.ext rfl (heq_of_eq (ConcreteCategory.congr_hom η.inv_hom_id y))

/-- The bundle of frames of the point. -/
abbrev bundle : ClassicalPrestack k :=
  frameBundle G X.toFinal

/-- Forgetting the frame, to the prestack itself. -/
def toTarget : (bundle G).toBasedCategory ⥤ᵇ X.toBasedCategory :=
  (frameProj G X.toFinal).comp (restrictPointsι X (framedProperty G X.toFinal)
    fun {_ _} m ⟨φ⟩ => ⟨(frames G X.toFinal).map m φ⟩)

/-- The frames with an element of `A`. -/
abbrev framePairs (A : CommAlgCat.{u} k ⥤ Type u) : ClassicalPrestack k :=
  elementsPrestack (bundle G) ((bundle G).p ⋙ A)

/-- The first frame of a pair. -/
abbrev pairFst : (framePairs G A).toBasedCategory ⥤ᵇ (bundle G).toBasedCategory :=
  elementsProj _ _

/-- The automorphisms of the values of the point, as the values of `A`. -/
def autFramesIso : G.toFunctor ⋙ frames G X.toFinal ≅ (ClassicalPrestack.base k).p ⋙ A :=
  NatIso.ofComponents (fun z => Equiv.toIso ((autFramesEquiv (V := X.toFinal) G.w z).trans (e z)))
    fun {z w} m => ConcreteCategory.hom_ext _ _ fun φ =>
      he m _ (autFramesEquiv (V := X.toFinal) G.w z φ).2 _
        (autFramesEquiv (V := X.toFinal) G.w w _).2
        (autFramesEquiv_fac (V := X.toFinal) G.w m φ)

/-- The frames at the point of a frame, as the values of `A`. -/
def actionIso : (bundle G).p ⋙ A ≅
    (frameProj G X.toFinal).toFunctor ⋙ (framedProperty G X.toFinal).ι ⋙ frames G X.toFinal :=
  Functor.isoWhiskerRight (eqToIso (frameBase G X.toFinal).w.symm) A ≪≫
    Functor.isoWhiskerLeft (frameBase G X.toFinal).toFunctor (autFramesIso G e he).symm ≪≫
      Functor.isoWhiskerRight (frameTautological G X.toFinal) (frames G X.toFinal)

/-- The second frame of a pair: the first one moved by the automorphism. -/
def pairSnd : (framePairs G A).toBasedCategory ⥤ᵇ (bundle G).toBasedCategory where
  toFunctor := CategoryOfElements.map (actionIso G e he).hom ⋙ InfinityCat.elementsBaseMap _ _
  w := rfl

/-- The element of a pair. -/
def pairElement : (framePairs G A).toBasedCategory ⥤ᵇ (ofFunctor A).toBasedCategory where
  toFunctor := CategoryOfElements.map (𝟙 _) ⋙ InfinityCat.elementsBaseMap _ _
  w := rfl

/-- The pairs with the frame of identities. -/
def pairSection : (ofFunctor A).toBasedCategory ⥤ᵇ (framePairs G A).toBasedCategory where
  toFunctor :=
    { obj a := ⟨(frameSection (V := X.toFinal) G.w).obj a.1,
        A.map (eqToHom ((frameSection (V := X.toFinal) G.w).w_obj a.1).symm) a.2⟩
      map {a b} m := CategoryOfElements.homMk _ _ ((frameSection (V := X.toFinal) G.w).map m.1) (by
        change A.map ((bundle G).p.map ((frameSection (V := X.toFinal) G.w).map m.1))
            (A.map (eqToHom _) a.2) = A.map (eqToHom _) b.2
        refine ((Functor.map_comp_apply A _ _ a.2).symm.trans ?_).trans
          ((Functor.map_comp_apply A m.1 _ a.2).trans (congrArg _ m.2))
        exact congrArg (fun f => A.map f a.2) ((congrArg (_ ≫ ·)
          (Functor.congr_hom (frameSection (V := X.toFinal) G.w).w m.1)).trans
          (eqToHom_comp_eqToHom_comp _ _ _ _)))
      map_id a := CategoryOfElements.ext _ _ _ ((frameSection (V := X.toFinal) G.w).map_id a.1)
      map_comp m n := CategoryOfElements.ext _ _ _
        ((frameSection (V := X.toFinal) G.w).map_comp m.1 n.1) }
  w := congrArg (CategoryOfElements.π A ⋙ ·) G.w

/-- The element of a pair with the frame of identities. -/
theorem pairSection_comp_pairElement :
    (pairSection G).toFunctor ⋙ (pairElement G (A := A)).toFunctor = 𝟭 _ := by
  have hobj : ∀ a : A.Elements, Functor.elementsMk A (X.p.obj (G.obj a.1))
      (A.map (eqToHom (G.w_obj a.1).symm) a.2) = a := fun a => Functor.Elements.ext _ _
    (G.w_obj a.1) ((Functor.map_comp_apply A _ _ a.2).symm.trans
      ((congrArg (fun f => A.map f a.2) ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans
        (ConcreteCategory.congr_hom (A.map_id a.1) a.2)))
  refine CategoryTheory.Functor.ext hobj fun a b m => CategoryOfElements.ext _ _ _ ?_
  change X.p.map (G.map m.1) = (CategoryOfElements.π A).map (eqToHom (hobj a)) ≫ m.1 ≫
    (CategoryOfElements.π A).map (eqToHom (hobj b).symm)
  exact (Functor.congr_hom G.w m.1).trans (congrArg₂ (fun f g => f ≫ m.1 ≫ g)
    (eqToHom_map (CategoryOfElements.π A) (hobj a)).symm
    (eqToHom_map (CategoryOfElements.π A) (hobj b).symm).symm)

/-- **The two frames of a pair lie at one point.** -/
theorem pairSnd_comp_frameProj :
    (pairSnd G e he).toFunctor ⋙ (frameProj G X.toFinal).toFunctor =
      (pairFst G (A := A)).toFunctor ⋙ (frameProj G X.toFinal).toFunctor :=
  rfl

/-- **The pairs are the square of the bundle of frames.** -/
theorem isPullback_pointsMap_pairs :
    IsPullback (pointsMap (pairSnd G e he)) (pointsMap (pairFst G (A := A)))
      (pointsMap (frameProj G X.toFinal)) (pointsMap (frameProj G X.toFinal)) :=
  isPullback_nerveMap_elementsMap (actionIso G e he)

/-- The second frame of a pair. -/
theorem actionIso_hom_val (x : (bundle G).obj) (a : A.obj ((bundle G).p.obj x)) :
    ((actionIso G e he).hom.app x a).1 =
      ((e ((frameBase G X.toFinal).obj x)).symm
        (A.map (eqToHom ((frameBase G X.toFinal).w_obj x).symm) a)).1 ≫ x.2.1 := by
  let z := (frameBase G X.toFinal).obj x
  let g := (e z).symm (A.map (eqToHom ((frameBase G X.toFinal).w_obj x).symm) a)
  let φ : G.obj z ⟶ x.1.obj := x.2.1
  let ψ := (frames G X.toFinal).map φ ((autFramesEquiv (V := X.toFinal) G.w z).symm g)
  change ψ.1 = g.1 ≫ φ
  have h := frames_fac G X.toFinal φ ((autFramesEquiv (V := X.toFinal) G.w z).symm g)
  have hV : X.toFinal.map φ =
      eqToHom (retraction_obj (V := X.toFinal) G.w z) :=
    x.2.2
  rw [hV] at h
  have := (G.toFunctor.mapIso (eqToIso (retraction_obj (V := X.toFinal) G.w z))).isIso_hom
  exact (cancel_epi (G.map (eqToHom (retraction_obj (V := X.toFinal) G.w z)))).1
    (h.trans (Category.assoc _ _ _))

/-- A frame is a map from the frame of identities. -/
def fromSection (x : (bundle G).obj) :
    (frameSection (V := X.toFinal) G.w).obj ((frameBase G X.toFinal).obj x) ⟶ x :=
  CategoryOfElements.homMk _ _ ((framedProperty G X.toFinal).homMk x.2.1) (by
    refine frames_map_eq G X.toFinal x.2.1 _ _ ?_
    change G.map (X.toFinal.map x.2.1) ≫ x.2.1 = (G.map (eqToHom _) ≫ 𝟙 _) ≫ x.2.1
    rw [Category.comp_id]
    exact congrArg (fun f => G.map f ≫ x.2.1) x.2.2)

/-- The frames are natural. -/
theorem fromSection_naturality {x y : (bundle G).obj} (m : x ⟶ y) :
    (frameSection (V := X.toFinal) G.w).map ((frameBase G X.toFinal).map m) ≫ fromSection G y =
      fromSection G x ≫ m :=
  CategoryOfElements.ext _ _ _ ((framedProperty G X.toFinal).hom_ext
    ((congrArg (fun t : Frame G X.toFinal y.1.obj => G.map (X.toFinal.map m.1.hom) ≫ t.1)
      m.2.symm).trans (frames_fac G X.toFinal m.1.hom x.2)))

/-- **The pairs retract on the elements**, up to a transformation over the algebras. -/
def pairRetraction :
    (pairElement G (A := A)).comp (pairSection G) ⟶ BasedFunctor.id _ where
  app x := CategoryOfElements.homMk _ _ (fromSection G x.1) (by
    refine (Functor.map_comp_apply A _ _ x.2).symm.trans
      ((congrArg (fun f => A.map f x.2) ?_).trans (ConcreteCategory.congr_hom (A.map_id _) x.2))
    exact (congrArg (eqToHom _ ≫ ·) x.1.2.2).trans ((eqToHom_trans _ _).trans (eqToHom_refl _ _)))
  naturality x y m := CategoryOfElements.ext _ _ _ (fromSection_naturality G m.1)
  isHomLift' x := IsHomLift.of_fac' _ _ _ (G.w_obj _) rfl (by
    refine x.1.2.2.trans ?_
    exact ((congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm)

section Lift

variable {P : ClassicalPrestack k} (f : P.toBasedCategory ⥤ᵇ X.toBasedCategory)
  (φ : ∀ u : P.obj, Frame G X.toFinal (f.obj u))
  (hφ : ∀ {u v : P.obj} (m : u ⟶ v), (frames G X.toFinal).map (f.map m) (φ u) = φ v)

/-- The map to the frames given by natural frames at the values. -/
def frameLift : P.toBasedCategory ⥤ᵇ (bundle G).toBasedCategory where
  toFunctor :=
    { obj u := ⟨⟨f.obj u, ⟨φ u⟩⟩, φ u⟩
      map m := CategoryOfElements.homMk _ _ ((framedProperty G X.toFinal).homMk (f.map m)) (hφ m)
      map_id u := CategoryOfElements.ext _ _ _ ((framedProperty G X.toFinal).hom_ext (f.map_id u))
      map_comp m n := CategoryOfElements.ext _ _ _
        ((framedProperty G X.toFinal).hom_ext (f.map_comp m n)) }
  w := f.w

/-- Forgetting the frames gives the map back. -/
theorem frameLift_comp_toTarget :
    (frameLift G f φ hφ).toFunctor ⋙ (toTarget G).toFunctor = f.toFunctor :=
  rfl

variable (ψ : ∀ u : P.obj, Frame G X.toFinal (f.obj u))
  (hψ : ∀ {u v : P.obj} (m : u ⟶ v), (frames G X.toFinal).map (f.map m) (ψ u) = ψ v)

include hψ in
/-- The elements moving the first frames to the second are natural. -/
theorem action_natural {u v : P.obj} (m : u ⟶ v) :
    A.map ((bundle G).p.map ((frameLift G f φ hφ).map m))
        ((actionIso G e he).inv.app ((frameLift G f φ hφ).obj u) (ψ u)) =
      (actionIso G e he).inv.app ((frameLift G f φ hφ).obj v) (ψ v) := by
  rw [← hψ m]
  exact (NatTrans.naturality_apply (actionIso G e he).inv ((frameLift G f φ hφ).map m) (ψ u)).symm

/-- The pairs given by two natural families of frames. -/
def pairLift : P.toBasedCategory ⥤ᵇ (framePairs G A).toBasedCategory where
  toFunctor :=
    { obj u := ⟨(frameLift G f φ hφ).obj u,
        (actionIso G e he).inv.app ((frameLift G f φ hφ).obj u) (ψ u)⟩
      map m := CategoryOfElements.homMk _ _ ((frameLift G f φ hφ).map m)
        (action_natural G e he f φ hφ ψ hψ m)
      map_id u := CategoryOfElements.ext _ _ _ ((frameLift G f φ hφ).map_id u)
      map_comp m n := CategoryOfElements.ext _ _ _ ((frameLift G f φ hφ).map_comp m n) }
  w := f.w

/-- The first frames of the pairs. -/
theorem pairLift_comp_pairFst :
    (pairLift G e he f φ hφ ψ hψ).toFunctor ⋙ (pairFst G).toFunctor =
      (frameLift G f φ hφ).toFunctor :=
  rfl

/-- The second frames of the pairs. -/
theorem pairLift_comp_pairSnd :
    (pairLift G e he f φ hφ ψ hψ).toFunctor ⋙ (pairSnd G e he).toFunctor =
      (frameLift G f ψ hψ).toFunctor := by
  have hobj : ∀ u, (pairSnd G e he).obj ((pairLift G e he f φ hφ ψ hψ).obj u) =
      (frameLift G f ψ hψ).obj u := fun u =>
    congrArg (InfinityCat.elementsBaseMap (frameProj G X.toFinal).toFunctor
        ((framedProperty G X.toFinal).ι ⋙ frames G X.toFinal)).obj
      (elementsMk_congr ((actionIso G e he).app ((frameLift G f φ hφ).obj u)) (ψ u))
  refine CategoryTheory.Functor.ext hobj fun u v m => CategoryOfElements.ext _ _ _
    ((framedProperty G X.toFinal).hom_ext ?_)
  let π := CategoryOfElements.π ((framedProperty G X.toFinal).ι ⋙ frames G X.toFinal) ⋙
    (framedProperty G X.toFinal).ι
  change f.map m = π.map (eqToHom (hobj u)) ≫ f.map m ≫ π.map (eqToHom (hobj v).symm)
  refine Eq.trans ?_ (congrArg₂ (fun g h => g ≫ f.map m ≫ h) (eqToHom_map π (hobj u)).symm
    (eqToHom_map π (hobj v).symm).symm)
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end Lift

end LanglandsSpectral.FrameTorsor

end
