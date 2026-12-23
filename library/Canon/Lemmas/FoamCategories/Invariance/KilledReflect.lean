/-
The symmetry reversing the 2-morphisms on gl_m without unbounded weights.
-/
import Canon.Lemmas.FoamCategories.Invariance.KilledGl
import Canon.Lemmas.FoamCategories.Invariance.ReflectComposite
import Canon.Lemmas.KacMoody.Canonical.ReflectionClasses

/-!
# Reversing the 2-morphisms in `gl_m` without unbounded weights

The reflection of the categorified quantum group fixes 1-morphisms and weights and negates the
shifts, so it descends to the quotient by the unbounded weights, as a contravariant functor on
each hom category that respects horizontal composition.

## Main results

* `FoamCat.killedReflect`: the functor.
* `FoamCat.killedReflectCompIso`: composites, natural in both factors.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody Idempotents Opposite

noncomputable section

namespace FoamCat

variable {k : Type u} [Field k] {n m : ℕ}

variable (k m) in
/-- The reflection of the categorified quantum group of `gl_m`. -/
abbrev glSymmetry : Grading.Symmetry (CategorifiedGl.Diagrams k m) :=
  U.reflectionSymmetry (h := (QuantumGroup.ReductiveDatum.gl m).coroot) (Q := glQ k m)
    (c := glBubble k m) (QuantumGroup.glCartan m)
    (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j) (fun i => by simp [glQ])
    (glQ_isWeightedHomogeneous k)

/-- The reflection on a completed hom category. -/
abbrev glReflectHom (lam mu : Fin m → ℤ) :
    (GlCompletedHom (k := k) lam mu)ᵒᵖ ⥤ GlCompletedHom (k := k) lam mu :=
  (glSymmetry k m).completed _ _

instance glReflectHom_additive (lam mu : Fin m → ℤ) :
    (glReflectHom (k := k) lam mu).Additive :=
  (glSymmetry k m).completed_additive _ _

variable {lam mu nu : Fin m → ℤ}

/-- The reflection of the idempotent of a composite, with matrices. -/
theorem glReflectHom_karoubiHComp_p (P : GlCompletedHom (k := k) lam mu)
    (Q : GlCompletedHom (k := k) mu nu) :
    ((glReflectHom lam nu).obj (op (karoubiHComp P Q))).p =
      ((glReflectHom lam nu).obj (op
        (karComp (B := Shifted (CategorifiedGl.Diagrams k m)) P Q))).p :=
  congrArg (fun f => (Mat_.mapTranspose ((glSymmetry k m).shifted _ _)).map (Quiver.Hom.op f))
    (hcomp₂_eq_matCompMap P.p Q.p)

/-- The reflection of a composite is the composite of the reflections. -/
def glReflectCompIso (P : GlCompletedHom (k := k) lam mu) (Q : GlCompletedHom (k := k) mu nu) :
    (glReflectHom lam nu).obj (op (karoubiHComp P Q)) ≅
      karoubiHComp ((glReflectHom lam mu).obj (op P)) ((glReflectHom mu nu).obj (op Q)) where
  hom := ⟨(completedReflectIso (glSymmetry k m) P Q).hom.f,
    (congrArg₂ (fun x y => x ≫ _ ≫ y) (glReflectHom_karoubiHComp_p P Q)
      (hcomp₂_eq_matCompMap _ _)).trans (completedReflectIso (glSymmetry k m) P Q).hom.comm⟩
  inv := ⟨(completedReflectIso (glSymmetry k m) P Q).inv.f,
    (congrArg₂ (fun x y => x ≫ _ ≫ y) (hcomp₂_eq_matCompMap _ _)
      (glReflectHom_karoubiHComp_p P Q)).trans
        (completedReflectIso (glSymmetry k m) P Q).inv.comm⟩
  hom_inv_id := Karoubi.hom_ext _ _
    ((congrArg Karoubi.Hom.f (completedReflectIso (glSymmetry k m) P Q).hom_inv_id).trans
      (glReflectHom_karoubiHComp_p P Q).symm)
  inv_hom_id := Karoubi.hom_ext _ _
    ((congrArg Karoubi.Hom.f (completedReflectIso (glSymmetry k m) P Q).inv_hom_id).trans
      (hcomp₂_eq_matCompMap _ _).symm)

/-- The comparison is natural in both factors. -/
theorem glReflectCompIso_natural {P P' : GlCompletedHom (k := k) lam mu}
    {Q Q' : GlCompletedHom (k := k) mu nu} (η : P ⟶ P') (θ : Q ⟶ Q') :
    (Mat_.mapTranspose ((glSymmetry k m).shifted _ _)).map (Quiver.Hom.op (hcomp₂ η.f θ.f)) ≫
        (glReflectCompIso P Q).hom.f =
      (glReflectCompIso P' Q').hom.f ≫ hcomp₂ ((glReflectHom lam mu).map η.op).f
        ((glReflectHom mu nu).map θ.op).f :=
  (congrArg (fun f => (Mat_.mapTranspose ((glSymmetry k m).shifted _ _)).map (Quiver.Hom.op f) ≫ _)
      (hcomp₂_eq_matCompMap η.f θ.f)).trans
    ((congrArg Karoubi.Hom.f (completedReflectIso_natural (glSymmetry k m) η θ)).trans
      (congrArg (_ ≫ ·) (hcomp₂_eq_matCompMap _ _).symm))

/-- The reflection kills what is killed. -/
theorem id_toKilled_glReflectHom {z : GlCompletedHom (k := k) lam mu}
    (hz : killedObjects {nu | ¬ IsBounded n nu} lam mu z) :
    𝟙 ((toKilled (k := k) n lam mu).obj ((glReflectHom lam mu).obj (op z))) = 0 := by
  obtain ⟨f, s, hf, rfl⟩ := hz
  exact id_objectQuotient_eq_zero ⟨f, -s, hf, Shifted.karoubi_ext
    (B := CategorifiedGl.Diagrams k m) (f := fun _ => f) (s := fun _ => -s) (t := fun _ => -s) rfl
    fun _ _ => (glSymmetry k m).dual_id f⟩

variable (n) in
/-- The reflection without the unbounded weights. -/
def killedReflect (lam mu : Fin m → ℤ) :
    (killedWeight (k := k) n lam ⟶ killedWeight n mu)ᵒᵖ ⥤
      (killedWeight (k := k) n lam ⟶ killedWeight n mu) :=
  (liftObjectQuotient (glReflectHom lam mu ⋙ toKilled (k := k) n lam mu).rightOp
    fun _ hz => congrArg Quiver.Hom.op (id_toKilled_glReflectHom hz)).leftOp

instance killedReflect_additive (lam mu : Fin m → ℤ) :
    (killedReflect (k := k) n lam mu).Additive where
  map_add {X Y f g} := by
    obtain ⟨f, rfl⟩ : ∃ t, ((objectQuotientFunctor _).map t).op = f :=
      ⟨_, congrArg Quiver.Hom.op ((objectQuotientFunctor _).map_surjective f.unop).choose_spec⟩
    obtain ⟨g, rfl⟩ : ∃ t, ((objectQuotientFunctor _).map t).op = g :=
      ⟨_, congrArg Quiver.Hom.op ((objectQuotientFunctor _).map_surjective g.unop).choose_spec⟩
    exact (congrArg (fun x => (killedReflect (k := k) n lam mu).map (Quiver.Hom.op x))
      (toKilled n lam mu).map_add.symm).trans ((congrArg (toKilled n lam mu).map
        (glReflectHom lam mu).map_add).trans (toKilled n lam mu).map_add)

/-- The reflection of a composite without the unbounded weights. -/
def killedReflectCompIso (P : killedWeight (k := k) n lam ⟶ killedWeight n mu)
    (Q : killedWeight (k := k) n mu ⟶ killedWeight n nu) :
    (killedReflect n lam nu).obj (op (P ≫ Q)) ≅
      (killedReflect n lam mu).obj (op P) ≫ (killedReflect n mu nu).obj (op Q) :=
  (toKilled n lam nu).mapIso (glReflectCompIso P.as Q.as)

/-- The comparison is natural in the first factor. -/
theorem killedReflectCompIso_natural_left {P P' : killedWeight (k := k) n lam ⟶ killedWeight n mu}
    (η : P ⟶ P') (Q : killedWeight (k := k) n mu ⟶ killedWeight n nu) :
    (killedReflect n lam nu).map (η ▷ Q).op ≫ (killedReflectCompIso P Q).hom =
      (killedReflectCompIso P' Q).hom ≫
        ((killedReflect n lam mu).map η.op ▷ (killedReflect n mu nu).obj (op Q)) := by
  obtain ⟨η, rfl⟩ : ∃ t, (objectQuotientFunctor _).map t = η :=
    (objectQuotientFunctor _).map_surjective η
  exact ((toKilled n lam nu).map_comp _ _).symm.trans ((congrArg (toKilled n lam nu).map
    (Karoubi.hom_ext _ _ ((glReflectCompIso_natural η (𝟙 Q.as)).trans
      (congrArg (fun f => _ ≫ hcomp₂ _ f)
        (congrArg Karoubi.Hom.f ((glReflectHom mu nu).map_id (op Q.as))))))).trans
          ((toKilled n lam nu).map_comp _ _))

/-- The comparison is natural in the second factor. -/
theorem killedReflectCompIso_natural_right (P : killedWeight (k := k) n lam ⟶ killedWeight n mu)
    {Q Q' : killedWeight (k := k) n mu ⟶ killedWeight n nu} (θ : Q ⟶ Q') :
    (killedReflect n lam nu).map (P ◁ θ).op ≫ (killedReflectCompIso P Q).hom =
      (killedReflectCompIso P Q').hom ≫
        ((killedReflect n lam mu).obj (op P) ◁ (killedReflect n mu nu).map θ.op) := by
  obtain ⟨θ, rfl⟩ : ∃ t, (objectQuotientFunctor _).map t = θ :=
    (objectQuotientFunctor _).map_surjective θ
  exact ((toKilled n lam nu).map_comp _ _).symm.trans ((congrArg (toKilled n lam nu).map
    (Karoubi.hom_ext _ _ ((glReflectCompIso_natural (𝟙 P.as) θ).trans
      (congrArg (fun f => _ ≫ hcomp₂ f _)
        (congrArg Karoubi.Hom.f ((glReflectHom lam mu).map_id (op P.as))))))).trans
          ((toKilled n lam nu).map_comp _ _))

end FoamCat

end
