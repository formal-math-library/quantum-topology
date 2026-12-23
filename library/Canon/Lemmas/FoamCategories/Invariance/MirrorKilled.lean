/-
The translated mirror symmetry of gl_m without unbounded weights.
-/
import Canon.Lemmas.FoamCategories.Invariance.ImageComposite
import Canon.Lemmas.FoamCategories.Invariance.KilledWords
import Canon.Lemmas.FoamCategories.Invariance.MirrorTranslateCompletion

/-!
# Reading `gl_m` without unbounded weights from right to left

Sending a weight `λ` to `(n, …, n) - λ` keeps the `n`-bounded weights, so the translated mirror
image gives functors between the hom categories without the unbounded weights that turn composites
round, and so bounded complexes go to bounded complexes, homotopy equivalences to homotopy
equivalences and a composite to the composite of the images in the other order.

## Main results

* `FoamCat.glMirror`, `FoamCat.killedMirror`: the functors.
* `FoamCat.nonempty_killedMirror_killedWord`: the image of a word.
* `FoamCat.killedMirrorComplex`, `FoamCat.killedMirrorHomotopyEquiv`: the image of a complex.
* `FoamCat.nonempty_killedMirror_hcompComplex`: the image of a composite.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody Idempotents Limits
  HomologicalComplex QuantumGroup

noncomputable section

namespace FoamCat

section Mirror

variable (k : Type u) [CommRing k] (n m : ℕ)

/-- The weight `(n, …, n)` of `gl_m`. -/
abbrev topWeight : Fin m → ℤ := fun _ => (n : ℤ)

/-- The coroots vanish on `(n, …, n)`. -/
theorem coroot_topWeight (i : Fin (m - 1)) :
    (ReductiveDatum.gl m).coroot i (topWeight n m) = 0 := by
  simp [ReductiveDatum.gl, topWeight]

/-- `gl_m` read from right to left, the weight `λ` sent to `(n, …, n) - λ`. -/
def glMirrorData : GradedMirror (CategorifiedGl.Diagrams k m) (CategorifiedGl.Diagrams k m) :=
  translatedMirrorData (QuantumGroup.glCartan m)
    (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k) (fun s t => glQ_eq_rename_swap k t s) (topWeight n m)
    (coroot_topWeight n m)

variable {k m}

/-- The mirror functor on a completed hom category of `gl_m`. -/
abbrev glMirror (lam mu : Fin m → ℤ) :
    GlCompletedHom (k := k) lam mu ⥤
      GlCompletedHom (k := k) (topWeight n m - mu) (topWeight n m - lam) :=
  (glMirrorData k n m).completed
    (Shifted.mk (U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) lam))
    (Shifted.mk (U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) mu))

/-- The mirror functor is additive. -/
instance glMirror_additive (lam mu : Fin m → ℤ) : (glMirror (k := k) n lam mu).Additive :=
  (glMirrorData k n m).completed_additive _ _

variable {n}

/-- Subtracting from `(n, …, n)` keeps the `n`-bounded weights. -/
theorem isBounded_topWeight_sub (lam : Fin m → ℤ) :
    IsBounded n (topWeight n m - lam) ↔ IsBounded n lam := by
  refine forall_congr' fun a => ?_
  simp only [Pi.sub_apply, topWeight]
  omega

/-- The reversed word leads back between the images of the ends. -/
theorem wordAct_reverse_topWeight {w : List (Letter (Fin (m - 1)))} {lam mu : Fin m → ℤ}
    (hw : wordAct (act (glRoot m)) w lam = mu) :
    wordAct (act (glRoot m)) w.reverse (topWeight n m - mu) = topWeight n m - lam := by
  rw [← hw]
  exact wordAct_reverse (neg := fun z => topWeight n m - z) (act_sub_mirror _) w lam

/-- The image of the shift of a word is the shift of the reversed word. -/
theorem nonempty_glMirror_shiftObj {a b : Fin m → ℤ}
    (f : U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) a ⟶
      U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) b)
    {g : U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
        (topWeight n m - b) ⟶
      U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
        (topWeight n m - a)}
    (hg : g.1 = f.1.reverse) (t : ℤ) :
    Nonempty ((glMirror (k := k) n a b).obj
      (Shifted.shiftObj (B := CategorifiedGl.Diagrams k m) f t) ≅
      Shifted.shiftObj (B := CategorifiedGl.Diagrams k m) g t) := by
  have hp : (glMirrorData k n m).hom f = g := Subtype.ext hg.symm
  subst hp
  refine ⟨(glMirrorData k n m).completedIdemIso (he' := Category.comp_id _) rfl rfl ?_ ?_⟩ <;>
    simp [(glMirrorData k n m).map_id]

/-- The functor `glMirror` kills the killed words. -/
theorem id_toKilled_glMirror_eq_zero {a b : Fin m → ℤ} {z : GlCompletedHom (k := k) a b}
    (hz : killedObjects (k := k) (α := glRoot m) (h := (ReductiveDatum.gl m).coroot)
      (Q := glQ k m) (c := glBubble k m) {nu | ¬ IsBounded n nu} a b z) :
    𝟙 ((toKilled (k := k) n (topWeight n m - b) (topWeight n m - a)).obj
      ((glMirror n a b).obj z)) = 0 := by
  obtain ⟨f, t, ⟨u, v, huv, hbad⟩, rfl⟩ := hz
  let g : U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
      (topWeight n m - b) ⟶ U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m)
      (glBubble k m) (topWeight n m - a) :=
    homMk f.1.reverse (wordAct_reverse_topWeight f.2)
  obtain ⟨e⟩ := nonempty_glMirror_shiftObj (n := n) f (g := g) rfl t
  refine id_map_eq_zero_of_iso _ e (id_objectQuotient_eq_zero ⟨g, t, ?_, rfl⟩)
  refine ⟨v.reverse, u.reverse, ?_, ?_⟩
  · show f.1.reverse = _
    rw [huv, List.reverse_append]
  · show ¬ IsBounded n (wordAct (act (glRoot m)) u.reverse (topWeight n m - b))
    have hu : wordAct (act (glRoot m)) u (wordAct (act (glRoot m)) v a) = b := by
      rw [← wordAct_append, ← huv]
      exact f.2
    rw [wordAct_reverse_topWeight hu, isBounded_topWeight_sub]
    exact hbad

variable (n)

/-- The mirror functor followed by the quotient is additive. -/
instance glMirror_toKilled_additive (lam mu : Fin m → ℤ) :
    (glMirror n lam mu ⋙
      toKilled (k := k) n (topWeight n m - mu) (topWeight n m - lam)).Additive where
  map_add {_ _ φ ψ} :=
    (congrArg (toKilled (k := k) n (topWeight n m - mu) (topWeight n m - lam)).map
      ((glMirror_additive n lam mu).map_add (f := φ) (g := ψ))).trans
        ((toKilled_additive (k := k) n (topWeight n m - mu) (topWeight n m - lam)).map_add)

/-- The mirror functor without the unbounded weights. -/
def killedMirror (lam mu : Fin m → ℤ) :
    (killedWeight (k := k) n lam ⟶ killedWeight n mu) ⥤
      (killedWeight (k := k) n (topWeight n m - mu) ⟶ killedWeight n (topWeight n m - lam)) :=
  @liftObjectQuotient _ _ _ _ _ _ _
    (glMirror n lam mu ⋙ toKilled n (topWeight n m - mu) (topWeight n m - lam))
    (glMirror_toKilled_additive n lam mu) fun _ hz => id_toKilled_glMirror_eq_zero hz

instance killedMirror_additive (lam mu : Fin m → ℤ) :
    (killedMirror (k := k) n lam mu).Additive := by
  delta killedMirror
  exact @liftObjectQuotient_additive _ _ _ _ _ _ _ _ (glMirror_toKilled_additive n lam mu) _

/-- The image of a composite in `gl_m` is the composite of the images in the other order. -/
def glMirrorCompIso {lam mu nu : Fin m → ℤ} (P : GlCompletedHom (k := k) lam mu)
    (Q : GlCompletedHom (k := k) mu nu) :
    (glMirror n lam nu).obj (karoubiHComp P Q) ≅
      karoubiHComp ((glMirror n mu nu).obj Q) ((glMirror n lam mu).obj P) where
  hom := ⟨((glMirrorData k n m).completedComp P Q).hom.f,
    (congrArg₂ (fun x y => ((glMirrorData k n m).shifted _ _).mapMat_.map x ≫ _ ≫ y)
      (hcomp₂_eq_matCompMap _ _) (hcomp₂_eq_matCompMap _ _)).trans
        ((glMirrorData k n m).completedComp P Q).hom.comm⟩
  inv := ⟨((glMirrorData k n m).completedComp P Q).inv.f,
    (congrArg₂ (fun x y => y ≫ _ ≫ ((glMirrorData k n m).shifted _ _).mapMat_.map x)
      (hcomp₂_eq_matCompMap _ _) (hcomp₂_eq_matCompMap _ _)).trans
        ((glMirrorData k n m).completedComp P Q).inv.comm⟩
  hom_inv_id := Karoubi.hom_ext _ _
    ((congrArg Karoubi.Hom.f ((glMirrorData k n m).completedComp P Q).hom_inv_id).trans
      (congrArg ((glMirrorData k n m).shifted _ _).mapMat_.map (hcomp₂_eq_matCompMap _ _).symm))
  inv_hom_id := Karoubi.hom_ext _ _
    ((congrArg Karoubi.Hom.f ((glMirrorData k n m).completedComp P Q).inv_hom_id).trans
      (hcomp₂_eq_matCompMap _ _).symm)

variable {n}

/-- The comparison of composites is natural in both factors. -/
theorem glMirrorCompIso_natural {lam mu nu : Fin m → ℤ} {P P' : GlCompletedHom (k := k) lam mu}
    {Q Q' : GlCompletedHom (k := k) mu nu} (η : P ⟶ P') (θ : Q ⟶ Q')
    {φ : karoubiHComp P Q ⟶ karoubiHComp P' Q'} (hφ : φ.f = hcomp₂ η.f θ.f) :
    ((glMirror n lam nu).map φ).f ≫ (glMirrorCompIso n P' Q').hom.f =
      (glMirrorCompIso n P Q).hom.f ≫
        hcomp₂ ((glMirror n mu nu).map θ).f ((glMirror n lam mu).map η).f := by
  refine (congrArg (fun x => ((glMirrorData k n m).shifted _ _).mapMat_.map x ≫ _)
    (hφ.trans (hcomp₂_eq_matCompMap _ _))).trans ?_
  exact (congrArg Karoubi.Hom.f ((glMirrorData k n m).completed_map_karCompMap η θ)).trans
    (congrArg (_ ≫ ·) (hcomp₂_eq_matCompMap _ _).symm)

end Mirror

variable {k : Type u} [Field k] {n m : ℕ}

/-- The image of a word is the reversed word with the same shift. -/
theorem nonempty_killedMirror_killedWord (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu) (t : ℤ) :
    Nonempty ((killedMirror n lam mu).obj (killedWord (k := k) n w lam mu hw t) ≅
      killedWord n w.reverse (topWeight n m - mu) (topWeight n m - lam)
        (wordAct_reverse_topWeight hw) t) :=
  (nonempty_glMirror_shiftObj (k := k) (n := n) (homMk w hw)
    (g := homMk w.reverse (wordAct_reverse_topWeight hw)) rfl t).map
      fun e => (toKilled n (topWeight n m - mu) (topWeight n m - lam)).mapIso e

/-- Naturality of the comparison of composites in the first factor. -/
theorem glMirrorCompIso_natural_left {lam mu nu : Fin m → ℤ}
    {P P' : GlCompletedHom (k := k) lam mu} (Q : GlCompletedHom (k := k) mu nu) (η : P ⟶ P')
    {φ : karoubiHComp P Q ⟶ karoubiHComp P' Q} (hφ : φ.f = hcomp₂ η.f Q.p) :
    ((glMirror n lam nu).map φ).f ≫ (glMirrorCompIso n P' Q).hom.f =
      (glMirrorCompIso n P Q).hom.f ≫
        hcomp₂ ((glMirror n mu nu).obj Q).p ((glMirror n lam mu).map η).f := by
  have e : ((glMirror (k := k) n mu nu).map (𝟙 Q)).f = ((glMirror n mu nu).obj Q).p :=
    congrArg Karoubi.Hom.f ((glMirror n mu nu).map_id Q)
  rw [← e]
  exact glMirrorCompIso_natural η (𝟙 Q) hφ

/-- Naturality of the comparison of composites in the second factor. -/
theorem glMirrorCompIso_natural_right {lam mu nu : Fin m → ℤ}
    (P : GlCompletedHom (k := k) lam mu) {Q Q' : GlCompletedHom (k := k) mu nu} (θ : Q ⟶ Q')
    {φ : karoubiHComp P Q ⟶ karoubiHComp P Q'} (hφ : φ.f = hcomp₂ P.p θ.f) :
    ((glMirror n lam nu).map φ).f ≫ (glMirrorCompIso n P Q').hom.f =
      (glMirrorCompIso n P Q).hom.f ≫
        hcomp₂ ((glMirror n mu nu).map θ).f ((glMirror n lam mu).obj P).p := by
  have e : ((glMirror (k := k) n lam mu).map (𝟙 P)).f = ((glMirror n lam mu).obj P).p :=
    congrArg Karoubi.Hom.f ((glMirror n lam mu).map_id P)
  rw [← e]
  exact glMirrorCompIso_natural (𝟙 P) θ hφ

/-- The image of a composite with a given first factor, naturally in the second one. -/
def killedMirrorCompObjIso {lam mu : Fin m → ℤ} (nu : Fin m → ℤ)
    (P : killedWeight (k := k) n lam ⟶ killedWeight n mu) :
    (postBifunctor (precomposing (killedWeight (k := k) n lam) (killedWeight n mu)
        (killedWeight n nu)) (killedMirror n lam nu)).obj P ≅
      (restrictBifunctor (killedMirror (k := k) n mu nu) (killedMirror n lam mu)
        (precomposing (killedWeight n (topWeight n m - nu)) (killedWeight n (topWeight n m - mu))
          (killedWeight n (topWeight n m - lam)))).flip.obj P :=
  NatIso.ofComponents
    (fun Q => (toKilled n (topWeight n m - nu) (topWeight n m - lam)).mapIso
      (glMirrorCompIso n P.as Q.as))
    (by
      intro Q Q' θ
      obtain ⟨θ, rfl⟩ : ∃ t, (objectQuotientFunctor _).map t = θ :=
        (objectQuotientFunctor _).map_surjective θ
      exact ((toKilled n _ _).map_comp _ _).symm.trans ((congrArg (toKilled n _ _).map
        (Karoubi.hom_ext _ _ (glMirrorCompIso_natural_right P.as θ rfl))).trans
          ((toKilled n _ _).map_comp _ _)))

/-- The comparison is natural in the first factor. -/
theorem killedMirrorCompObjIso_natural {lam mu : Fin m → ℤ} (nu : Fin m → ℤ)
    {P P' : killedWeight (k := k) n lam ⟶ killedWeight n mu} (η : P ⟶ P') :
    (postBifunctor (precomposing (killedWeight (k := k) n lam) (killedWeight n mu)
        (killedWeight n nu)) (killedMirror n lam nu)).map η ≫ (killedMirrorCompObjIso nu P').hom =
      (killedMirrorCompObjIso nu P).hom ≫
        (restrictBifunctor (killedMirror (k := k) n mu nu) (killedMirror n lam mu)
          (precomposing (killedWeight n (topWeight n m - nu)) (killedWeight n (topWeight n m - mu))
            (killedWeight n (topWeight n m - lam)))).flip.map η := by
  obtain ⟨η, rfl⟩ : ∃ t, (objectQuotientFunctor _).map t = η :=
    (objectQuotientFunctor _).map_surjective η
  refine NatTrans.ext (funext fun Q => ?_)
  exact ((toKilled n _ _).map_comp _ _).symm.trans ((congrArg (toKilled n _ _).map
    (Karoubi.hom_ext _ _ (glMirrorCompIso_natural_left Q.as η rfl))).trans
      ((toKilled n _ _).map_comp _ _))

/-- The image of a composite is the composite of the images in the other order, as an isomorphism
of bifunctors. -/
def killedMirrorCompIso (lam mu nu : Fin m → ℤ) :
    postBifunctor (precomposing (killedWeight (k := k) n lam) (killedWeight n mu)
        (killedWeight n nu)) (killedMirror n lam nu) ≅
      (restrictBifunctor (killedMirror (k := k) n mu nu) (killedMirror n lam mu)
        (precomposing (killedWeight n (topWeight n m - nu)) (killedWeight n (topWeight n m - mu))
          (killedWeight n (topWeight n m - lam)))).flip :=
  NatIso.ofComponents (killedMirrorCompObjIso nu) (killedMirrorCompObjIso_natural nu)

variable {lam mu nu : Fin m → ℤ}

/-- The image of a bounded complex. -/
def killedMirrorComplex (K : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu)) :
    BoundedHomComplex (killedWeight (k := k) n (topWeight n m - mu))
      (killedWeight n (topWeight n m - lam)) :=
  ⟨((killedMirror n lam mu).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.1,
    K.2.subset fun _ hp hz => hp ((killedMirror n lam mu).map_isZero hz)⟩

/-- Homotopy equivalent complexes have homotopy equivalent images. -/
def killedMirrorHomotopyEquiv
    {K L : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu)}
    (e : HomotopyEquiv K.1 L.1) :
    HomotopyEquiv (killedMirrorComplex K).1 (killedMirrorComplex L).1 :=
  (killedMirror n lam mu).mapHomotopyEquiv e

/-- A complex alone in one degree goes to one. -/
theorem nonempty_killedMirror_single (P : killedWeight (k := k) n lam ⟶ killedWeight n mu) :
    Nonempty ((killedMirrorComplex (singleComplex P)).1 ≅
      (singleComplex ((killedMirror n lam mu).obj P)).1) :=
  ⟨(singleMapHomologicalComplex (killedMirror (k := k) n lam mu) (ComplexShape.up ℤ) 0).app _⟩

/-- **The image of a composite is the composite of the images in the other order.** -/
theorem nonempty_killedMirror_hcompComplex
    (K : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu))
    (L : BoundedHomComplex (killedWeight (k := k) n mu) (killedWeight n nu)) :
    Nonempty ((killedMirrorComplex (hcompComplex K L)).1 ≅
      (hcompComplex (killedMirrorComplex L) (killedMirrorComplex K)).1) := by
  have := precomposing_additive (killedWeight (k := k) n lam) (killedWeight n mu)
    (killedWeight n nu)
  have : ∀ f, ((precomposing (killedWeight (k := k) n lam) (killedWeight n mu)
    (killedWeight n nu)).obj f).Additive := precomposing_obj_additive _ _ _
  have := precomposing_additive (killedWeight (k := k) n (topWeight n m - nu))
    (killedWeight n (topWeight n m - mu)) (killedWeight n (topWeight n m - lam))
  have : ∀ f, ((precomposing (killedWeight (k := k) n (topWeight n m - nu))
    (killedWeight n (topWeight n m - mu)) (killedWeight n (topWeight n m - lam))).obj f).Additive :=
      precomposing_obj_additive _ _ _
  have := hasMapBifunctor_of_isBounded (precomposing (killedWeight (k := k) n lam)
    (killedWeight n mu) (killedWeight n nu)) K.2 L.2
  have := hasMapBifunctor_of_isBounded (postBifunctor (precomposing (killedWeight (k := k) n lam)
    (killedWeight n mu) (killedWeight n nu)) (killedMirror n lam nu)) K.2 L.2
  have := hasMapBifunctor_of_isBounded (restrictBifunctor (killedMirror (k := k) n mu nu)
    (killedMirror n lam mu) (precomposing (killedWeight n (topWeight n m - nu))
      (killedWeight n (topWeight n m - mu)) (killedWeight n (topWeight n m - lam)))) L.2 K.2
  have : HasMapBifunctor
      (((killedMirror n mu nu).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.1)
      (((killedMirror n lam mu).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.1)
      (precomposing (killedWeight (k := k) n (topWeight n m - nu))
        (killedWeight n (topWeight n m - mu)) (killedWeight n (topWeight n m - lam)))
      (ComplexShape.up ℤ) :=
    hasMapBifunctor_of_isBounded _ (killedMirrorComplex L).2 (killedMirrorComplex K).2
  obtain ⟨e⟩ := nonempty_mapBifunctorPostIso (precomposing (killedWeight (k := k) n lam)
    (killedWeight n mu) (killedWeight n nu)) (killedMirror n lam nu) (L := L.1) K.2
  exact ⟨e.symm ≪≫
    mapBifunctorExchangeIso (ComplexShape.up ℤ) (killedMirrorCompIso lam mu nu) K.1 L.1 ≪≫
      (mapBifunctorMapComplexIso (ComplexShape.up ℤ) _ _ _ L.1 K.1).symm⟩

end FoamCat

end
