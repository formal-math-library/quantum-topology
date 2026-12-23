import Canon.Lemmas.HigherCat.CommaSquare
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.VertexPower

/-!
# The points of a space up to homotopy

A contractible space over a space `X` is a point of `X` up to homotopy.  These points form a
category, whose nerve is invariant under weak equivalences of `X`.  So the points of the values of a
diagram of Kan complexes and weak equivalences form a category over the shape of the diagram, and
its restriction along any functor is a homotopy pullback of nerves.

## Main definitions

* `HigherCat.PointOver X`: the contractible Kan complexes over `X`.
* `HigherCat.pointsOver V`: the categories of points of the values of a diagram `V`.

## Main results

* `HigherCat.PointOver.isWeakEquivalence_nerveMap_push`: invariance under weak equivalences.
* `HigherCat.isHomotopyPullback_pointsOver`: restriction along functors.
-/

universe u v w

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open FurtherProofs.MultifusionClassification (isSharp_nerveMap_forget)

namespace HigherCat

noncomputable section

/-- A contractible Kan complex over a space. -/
structure PointOver (X : SSet.{u}) where
  /-- The Kan complex. -/
  space : SSet.{u}
  /-- Its map to `X`. -/
  map : space ⟶ X
  kanComplex : SSet.KanComplex space
  isWeakEquivalence : IsWeakEquivalence (toUnit space)

namespace PointOver

variable {X Y : SSet.{u}}

instance : Category.{u} (PointOver X) where
  Hom P Q := {u : P.space ⟶ Q.space // u ≫ Q.map = P.map}
  id P := ⟨𝟙 _, Category.id_comp _⟩
  comp f g := ⟨f.1 ≫ g.1, by rw [Category.assoc, g.2, f.2]⟩

variable (X) in
/-- The Kan complexes of points. -/
@[simps]
def forget : PointOver X ⥤ SSet.{u} where
  obj P := P.space
  map u := u.1

variable (X) in
/-- Their maps to `X`. -/
@[simps]
def toSpace : forget X ⟶ (Functor.const _).obj X where
  app P := P.map
  naturality _ _ u := u.2.trans (Category.comp_id _).symm

section

variable {A : Type v} [Category.{w} A] {W W' : A ⥤ SSet.{u}}

/-- A diagram of contractible Kan complexes over `X` is a diagram of points. -/
@[simps]
def lift (g : W ⟶ (Functor.const A).obj X) (hW : ∀ a, SSet.KanComplex (W.obj a))
    (hW' : ∀ a, IsWeakEquivalence (toUnit (W.obj a))) : A ⥤ PointOver X where
  obj a := ⟨W.obj a, g.app a, hW a, hW' a⟩
  map φ := ⟨W.map φ, (g.naturality φ).trans (Category.comp_id _)⟩
  map_id a := Subtype.ext (W.map_id a)
  map_comp φ ψ := Subtype.ext (W.map_comp φ ψ)

/-- A map over `X` of diagrams of contractible Kan complexes. -/
@[simps]
def liftHom {F G : A ⥤ PointOver X} (α : F ⋙ forget X ⟶ G ⋙ forget X)
    (h : α ≫ Functor.whiskerLeft G (toSpace X) = Functor.whiskerLeft F (toSpace X)) : F ⟶ G where
  app a := ⟨α.app a, congrArg (fun β => β.app a) h⟩
  naturality _ _ φ := Subtype.ext (α.naturality φ)

end

/-- A map of spaces carries points along. -/
abbrev push (f : X ⟶ Y) : PointOver X ⥤ PointOver Y :=
  lift (toSpace X ≫ (Functor.const _).map f) (fun P => P.kanComplex) fun P => P.isWeakEquivalence

/-- The points of `X` with a path from their images to a point of `Y`. -/
abbrev paths (f : X ⟶ Y) : PointOver Y ⥤ SSet.{u} :=
  hoPullbackFunctor ((Functor.const _).map f) (toSpace Y)

variable [SSet.KanComplex X] [SSet.KanComplex Y] {f : X ⟶ Y}

/-- The points of `X` with a path from their images to a point of `Y`, with a map to `Z`. -/
abbrev pathPoints (hf : IsWeakEquivalence f) {Z : SSet.{u}}
    (g : paths f ⟶ (Functor.const _).obj Z) : PointOver Y ⥤ PointOver Z :=
  lift g (fun P => have := P.kanComplex; kanComplex_hoPullback f P.map) fun P =>
    have := P.kanComplex
    (isWeakEquivalence_toUnit_iff (isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence hf
      P.map)).2 P.isWeakEquivalence

/-- The points of `Y` with a path to a point of `Y`. -/
abbrev freePaths : PointOver Y ⥤ PointOver Y :=
  lift (W := hoPullbackFunctor (toSpace Y) ((Functor.const _).map (𝟙 Y)))
    { app := fun _ => hoPullback.snd _ _
      naturality := fun _ _ u => hoPullback.map_snd _ _ _ ((toSpace Y).naturality u).symm
        (((Functor.const _).map (𝟙 Y)).naturality u).symm }
    (fun P => have := P.kanComplex; kanComplex_hoPullback P.map (𝟙 Y)) fun P =>
      have := P.kanComplex
      (isWeakEquivalence_toUnit_iff (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence P.map
        (isWeakEquivalence_id Y))).2 P.isWeakEquivalence

/-- Weak equivalences of Kan complexes have equivalent categories of points. -/
theorem isWeakEquivalence_nerveMap_push (hf : IsWeakEquivalence f) :
    IsWeakEquivalence (nerveMap (push f)) := by
  let s : paths f ⟶ forget Y :=
    { app := fun _ => hoPullback.snd _ _
      naturality := fun _ _ u => hoPullback.map_snd _ _ _
        (((Functor.const _).map f).naturality u).symm ((toSpace Y).naturality u).symm }
  let G : PointOver Y ⥤ PointOver X := pathPoints hf (hoPullbackFunctor.fst _ _)
  have h₁ {P Q : PointOver X} (u : P ⟶ Q) :
      u.1 ≫ hoPullback.lift (f := f) (g := Q.map ≫ f) (a := Q.map) (b := 𝟙 _) (by simp) =
        hoPullback.lift (f := f) (g := P.map ≫ f) (a := P.map) (b := 𝟙 _) (by simp) ≫
          hoPullback.map (𝟙 X) u.1 (𝟙 Y) (by simp) (by simp [reassoc_of% u.2]) :=
    hoPullback.hom_ext (by simp [u.2]) (by simp) (by simp [reassoc_of% u.2])
  have h₂ {P Q : PointOver Y} (u : P ⟶ Q) :
      u.1 ≫ hoPullback.lift (f := Q.map) (g := 𝟙 Y) (a := 𝟙 _) (b := Q.map) (by simp) =
        hoPullback.lift (f := P.map) (g := 𝟙 Y) (a := 𝟙 _) (b := P.map) (by simp) ≫
          hoPullback.map u.1 (𝟙 Y) (𝟙 Y) (by simp [u.2]) (by simp) :=
    hoPullback.hom_ext (by simp) (by simp [u.2]) (by simp [reassoc_of% u.2])
  let α : 𝟭 _ ⟶ push f ⋙ G := liftHom
    { app := fun P => hoPullback.lift (a := P.map) (b := 𝟙 _) (Category.id_comp _).symm
      naturality := fun _ _ u => h₁ u }
    (NatTrans.ext (funext fun _ => hoPullback.lift_fst (Category.id_comp _).symm))
  let β : 𝟭 _ ⟶ freePaths := liftHom
    { app := fun P => hoPullback.lift (a := 𝟙 _) (b := P.map)
        ((Category.id_comp _).trans (Category.comp_id _).symm)
      naturality := fun _ _ u => h₂ u }
    (NatTrans.ext (funext fun _ => hoPullback.lift_snd
      ((Category.id_comp _).trans (Category.comp_id _).symm)))
  have h₃ {P Q : PointOver Y} (u : P ⟶ Q) :
      hoPullback.map (f := f) (g := P.map) (f' := f) (g' := Q.map) (𝟙 X) u.1 (𝟙 Y) (by simp)
            (by simp [u.2]) ≫
          hoPullback.mk (f := hoPullback.fst f Q.map ≫ f) (g := 𝟙 Y) (𝟙 _)
            (hoPullback.snd f Q.map ≫ Q.map) (hoPullback.path f Q.map)
            (by simp [hoPullback.condition₀]) (by simp [hoPullback.condition₁]) =
        hoPullback.mk (f := hoPullback.fst f P.map ≫ f) (g := 𝟙 Y) (𝟙 _)
            (hoPullback.snd f P.map ≫ P.map) (hoPullback.path f P.map)
            (by simp [hoPullback.condition₀]) (by simp [hoPullback.condition₁]) ≫
          hoPullback.map (hoPullback.map (𝟙 X) u.1 (𝟙 Y) (by simp) (by simp [u.2])) (𝟙 Y) (𝟙 Y)
            (by simp) (by simp) :=
    hoPullback.hom_ext (by simp) (by simp [u.2]) (by simp)
  let γ : pathPoints hf (s ≫ toSpace Y) ⟶ (G ⋙ push f) ⋙ freePaths := liftHom
    { app := fun P => hoPullback.mk (𝟙 _) (hoPullback.snd f P.map ≫ P.map) (hoPullback.path f P.map)
        ((Category.id_comp _).trans (hoPullback.condition₀ _ _))
        ((Category.comp_id _).trans (hoPullback.condition₁ _ _))
      naturality := fun _ _ u => h₃ u }
    (NatTrans.ext (funext fun P => hoPullback.mk_snd _ _ _
      ((Category.id_comp _).trans (hoPullback.condition₀ f P.map))
      ((Category.comp_id _).trans (hoPullback.condition₁ f P.map))))
  let ε : pathPoints hf (s ≫ toSpace Y) ⟶ 𝟭 _ := liftHom s rfl
  refine isWeakEquivalence_of_homotopyInverse _ (nerveMap G) (homotopyClass_nerveMap_eq α).symm ?_
  exact (homotopyClass_nerveMap_eq (Functor.whiskerLeft (G ⋙ push f) β)).trans
    ((homotopyClass_nerveMap_eq γ).symm.trans (homotopyClass_nerveMap_eq ε))

end PointOver

variable {B : Type 1} [Category.{0} B] (V : B ⥤ SSet.{0})

/-- The categories of points of the values of a diagram of spaces. -/
def pointsOver : B ⥤ Cat.{0, 1} where
  obj b := Cat.of (PointOver (V.obj b))
  map f := (PointOver.push (V.map f)).toCatHom
  map_id b := by
    rw [V.map_id]
    rfl
  map_comp f g := by
    rw [V.map_comp]
    rfl

namespace pointsOver

variable {V} {x y z : Grothendieck (pointsOver V)}

/-- The map of spaces under a map of points. -/
def spaceMap (f : x ⟶ y) : x.fiber.space ⟶ y.fiber.space := f.fiber.1

theorem hom_ext {f g : x ⟶ y} (h : f.base = g.base) (h' : spaceMap f = spaceMap g) : f = g := by
  obtain ⟨b, u⟩ := f
  obtain ⟨b', u'⟩ := g
  obtain rfl : b = b' := h
  exact congrArg _ (Subtype.ext h')

theorem eqToHom_val {X : SSet.{0}} {P Q : PointOver X} (h : P = Q) :
    (eqToHom h).1 = eqToHom (congrArg PointOver.space h) := by
  subst h
  rfl

theorem spaceMap_id : spaceMap (𝟙 x) = 𝟙 _ :=
  eqToHom_val (by rw [(pointsOver V).map_id]; rfl)

theorem spaceMap_comp (f : x ⟶ y) (g : y ⟶ z) : spaceMap (f ≫ g) = spaceMap f ≫ spaceMap g := by
  refine (congrArg Subtype.val (Grothendieck.comp_fiber f g)).trans ?_
  generalize_proofs h
  exact (congrArg (fun t : x.fiber.space ⟶ x.fiber.space => t ≫ spaceMap f ≫ spaceMap g)
    (eqToHom_val h)).trans (Category.id_comp _)

variable {A : Type 1} [Category.{0} A]

/-- Functors to the points of the values of a diagram: the values with points. -/
def lift (U : A ⥤ B) {W : A ⥤ SSet.{0}} (g : W ⟶ U ⋙ V) (hW : ∀ a, SSet.KanComplex (W.obj a))
    (hW' : ∀ a, IsWeakEquivalence (toUnit (W.obj a))) : A ⥤ Grothendieck (pointsOver V) where
  obj a := ⟨U.obj a, ⟨W.obj a, g.app a, hW a, hW' a⟩⟩
  map f := ⟨U.map f, ⟨W.map f, g.naturality f⟩⟩
  map_id a := hom_ext (U.map_id a) (spaceMap_id.trans (W.map_id a).symm).symm
  map_comp f h := hom_ext (U.map_comp f h) (by
    refine Eq.trans ?_ (spaceMap_comp _ _).symm
    exact W.map_comp f h)

end pointsOver

/-- The points of the values of a diagram of Kan complexes and weak equivalences are a homotopy
pullback along every functor. -/
theorem isHomotopyPullback_pointsOver {A : Type 1} [Category.{0} A] (G : A ⥤ B)
    (hV : ∀ b, SSet.KanComplex (V.obj b)) (hV' : ∀ ⦃b c⦄ (f : b ⟶ c), IsWeakEquivalence (V.map f)) :
    IsHomotopyPullback (nerveMap (Grothendieck.forget (G ⋙ pointsOver V)))
      (nerveMap (Grothendieck.pre (pointsOver V) G)) (nerveMap G)
      (nerveMap (Grothendieck.forget (pointsOver V))) :=
  AdditionalLemmas.PBordSegal.isHomotopyPullback_of_isSharp
    (isSharp_nerveMap_forget.{0, 0, 1} (pointsOver V) fun b c f =>
      have := hV b
      have := hV c
      PointOver.isWeakEquivalence_nerveMap_push (hV' f))
    (isPullback_nerveMap_pre (pointsOver V) G)

section

variable {J : Type} [SmallCategory J] {j₀ : J} (h : IsInitial j₀) {F G : J ⥤ SSet.{0}}

variable (F) in
/-- A point of the value of a diagram at an initial object maps to all its values. -/
def fromPoint (P : PointOver (F.obj j₀)) : (Functor.const J).obj P.space ⟶ F where
  app j := P.map ≫ F.map (h.to j)
  naturality i j f := by
    change 𝟙 _ ≫ P.map ≫ F.map (h.to j) = (P.map ≫ F.map (h.to i)) ≫ F.map f
    rw [Category.id_comp, Category.assoc, ← F.map_comp, h.hom_ext (h.to i ≫ f) (h.to j)]

theorem fromPoint_naturality (α : F ⟶ G) {P : PointOver (F.obj j₀)} {Q : PointOver (G.obj j₀)}
    (u : (PointOver.push (α.app j₀)).obj P ⟶ Q) (j : J) :
    (fromPoint h F P).app j ≫ α.app j = u.1 ≫ (fromPoint h G Q).app j := by
  have hu : u.1 ≫ Q.map = P.map ≫ α.app j₀ := u.2
  change (P.map ≫ F.map (h.to j)) ≫ α.app j = u.1 ≫ Q.map ≫ G.map (h.to j)
  rw [reassoc_of% hu, Category.assoc, α.naturality]
  exact (Category.assoc _ _ _).symm

end

end

end HigherCat
