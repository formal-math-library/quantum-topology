import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.StrictPushoutSquare
import Canon.Lemmas.InfinityCat.CoherentStrictPullback
import Canon.Lemmas.InfinityCat.SpacesStrictPullback

/-!
# A strict pullback square with fibrations is a pullback square of spaces

Read backwards in the opposite simplicial category, a commutative square that is a pullback on
the simplices of the mapping objects into it, composition with the two maps into the last corner
being Kan fibrations, is a strict pushout square, so the square of the coherent nerve given by it
is a pullback square.  In particular a cartesian square of Kan complexes whose two maps into the
last corner are Kan fibrations is a pullback square of the infinity-category of spaces.

## Main results

* `FoundationalLemmas.SigmaInfinity.isPullbackSquare_strictSquare_of_strictPullback`
* `FoundationalLemmas.SigmaInfinity.isPullbackSquare_strictSquare`
-/

universe v u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat Limits HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

open CoherentNerve (sPrecomp sComp constSimplex)

attribute [local instance 2000] Preorder.smallCategory

section Coherent

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (S : Fin 2 × Fin 2 ⥤ C)

/-- The square read backwards in the opposite category, its two coordinates exchanged. -/
def reversedSquare : Fin 2 × Fin 2 ⥤ Cᵒᵖ where
  obj c := op (S.obj (c.2.rev, c.1.rev))
  map h := (S.map (homOfLE ⟨Fin.rev_le_rev.2 (leOfHom h).2, Fin.rev_le_rev.2 (leOfHom h).1⟩)).op
  map_id _ := Quiver.Hom.unop_inj ((congrArg S.map (Subsingleton.elim _ _)).trans (S.map_id _))
  map_comp _ _ := Quiver.Hom.unop_inj ((congrArg S.map (Subsingleton.elim _ _)).trans
    (S.map_comp _ _))

/-- The strict square of the reversed square is the reversal of the strict square. -/
theorem strictSquare_reversedSquare :
    CoherentNerve.strictSquare (reversedSquare S) ≫ (CoherentNerve.opNerveIso C).hom =
      opSquare (CoherentNerve.strictSquare S) := by
  ext d x
  refine congrArg opObjEquiv.symm (CoherentNerve.enrichedFunctor_ext_of_sigma
    fun i j e w => ?_)
  have hij : i.as ≤ j.as := SimplicialThickening.Path.le (w.obj 0)
  have key : ∀ {a b a' b' : Fin 2 × Fin 2} (_ : a = a') (_ : b = b') (h : a ≤ b) (h' : a' ≤ b'),
      (⟨S.obj a, S.obj b, constSimplex (S.map (homOfLE h)) e⟩ :
        Σ X Y : C, (sHom X Y).obj e) =
        ⟨S.obj a', S.obj b', constSimplex (S.map (homOfLE h')) e⟩ := by
    intro a b a' b' ha hb h h'
    subst ha hb
    rfl
  refine key ?_ ?_ _ _ <;>
    refine Prod.ext ?_ ?_ <;> rfl

/-- **A strict pullback square with fibrations is a pullback square of the coherent nerve.** -/
theorem isPullbackSquare_strictSquare_of_strictPullback [∀ X Y : C, SSet.KanComplex (sHom X Y)]
    (hpf : ∀ T : C, Fibration (eHomWhiskerLeft SSet T (cornerMap S (1, 0) (1, 1))))
    (hqf : ∀ T : C, Fibration (eHomWhiskerLeft SSet T (cornerMap S (0, 1) (1, 1))))
    (h : ∀ (T : C) (d : SimplexCategoryᵒᵖ) (wp : (sHom T (S.obj (1, 0))).obj d)
      (wq : (sHom T (S.obj (0, 1))).obj d),
      sComp wp (constSimplex (cornerMap S (1, 0) (1, 1)) d) =
          sComp wq (constSimplex (cornerMap S (0, 1) (1, 1)) d) →
        ∃! x : (sHom T (S.obj (0, 0))).obj d,
          sComp x (constSimplex (cornerMap S (0, 0) (1, 0)) d) = wp ∧
            sComp x (constSimplex (cornerMap S (0, 0) (0, 1)) d) = wq) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map (CoherentNerve.strictSquare S))
      ((unitSquareTriangle 1 0).map (CoherentNerve.strictSquare S)) := by
  have : ∀ A B : Cᵒᵖ, SSet.KanComplex (sHom A B) := fun A B =>
    inferInstanceAs (SSet.KanComplex (sHom B.unop A.unop))
  have : ∀ T : Cᵒᵖ, Fibration (sPrecomp (cornerMap (reversedSquare S) (0, 0) (0, 1)) T) :=
    fun T => by
      have := hqf T.unop
      rw [← CoherentNerve.sPrecomp_op] at this
      exact this
  have : ∀ T : Cᵒᵖ, Fibration (sPrecomp (cornerMap (reversedSquare S) (0, 0) (1, 0)) T) :=
    fun T => by
      have := hpf T.unop
      rw [← CoherentNerve.sPrecomp_op] at this
      exact this
  have ht := isPushoutSquare_strictSquare_of_strictPushout (reversedSquare S)
    fun T d wa wb e => by
      obtain ⟨x, ⟨h₁, h₂⟩, hu⟩ := h T.unop d wb wa e.symm
      exact ⟨x, ⟨h₂, h₁⟩, fun y hy => hu y ⟨hy.2, hy.1⟩⟩
  have : Quasicategory (SimplicialNerve C).op := SSet.JoyalHorn.quasicategory_op
  rw [← isPushoutSquare_comp_iso_iff _ (CoherentNerve.opNerveIso C).hom,
    strictSquare_reversedSquare] at ht
  exact (isPullbackSquare_iff_opSquare _).2 ht

end Coherent

variable (S : Fin 2 × Fin 2 ⥤ InfinityCat.Kan.{u})

/-- A commutative square of Kan complexes that is cartesian, the two maps into the last corner
being Kan fibrations. -/
structure IsFibrantPullback : Prop where
  /-- The square is cartesian. -/
  isPullback : IsPullback (cornerMap S (0, 0) (1, 0)).hom (cornerMap S (0, 0) (0, 1)).hom
    (cornerMap S (1, 0) (1, 1)).hom (cornerMap S (0, 1) (1, 1)).hom
  /-- The right side is a Kan fibration. -/
  fibration_right : Fibration (cornerMap S (1, 0) (1, 1)).hom
  /-- The lower side is a Kan fibration. -/
  fibration_bottom : Fibration (cornerMap S (0, 1) (1, 1)).hom

variable {S}

/-- **A cartesian square of Kan complexes with fibrations into the last corner is a pullback
square of spaces.** -/
theorem isPullbackSquare_strictSquare (hS : IsFibrantPullback S) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map (CoherentNerve.strictSquare S))
      ((unitSquareTriangle 1 0).map (CoherentNerve.strictSquare S)) := by
  have : ∀ A B : InfinityCat.Kan.{u}, SSet.KanComplex (sHom A B) := fun A B =>
    have : SSet.KanComplex B.obj := B.property
    inferInstanceAs (SSet.KanComplex ((ihom A.obj).obj B.obj))
  have := hS.fibration_right
  have := hS.fibration_bottom
  refine isPullbackSquare_strictSquare_of_strictPullback S
    (fun T => inferInstanceAs (Fibration ((ihom T.obj).map (cornerMap S (1, 0) (1, 1)).hom)))
    (fun T => inferInstanceAs (Fibration ((ihom T.obj).map (cornerMap S (0, 1) (1, 1)).hom)))
    fun T d wp wq e => ?_
  have h := (hS.isPullback.map (ihom T.obj)).map ((evaluation _ (Type u)).obj d)
  rw [← CoherentNerve.eHomWhiskerLeft_app, ← CoherentNerve.eHomWhiskerLeft_app] at e
  obtain ⟨x, h₁, h₂⟩ := Types.exists_of_isPullback h wp wq e
  refine ⟨x, ⟨(CoherentNerve.eHomWhiskerLeft_app T _ d x).symm.trans h₁,
    (CoherentNerve.eHomWhiskerLeft_app T _ d x).symm.trans h₂⟩, fun y hy => ?_⟩
  exact Types.ext_of_isPullback h
    (((CoherentNerve.eHomWhiskerLeft_app T _ d y).trans hy.1).trans h₁.symm)
    (((CoherentNerve.eHomWhiskerLeft_app T _ d y).trans hy.2).trans h₂.symm)

end FoundationalLemmas.SigmaInfinity
