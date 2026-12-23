/-
The values of the functor of the factorizations on the shifts of an identity.
-/
import Canon.Lemmas.FoamCategories.Comparison.FoamSide
import Canon.Lemmas.FoamCategories.Comparison.ModelValues
import Canon.Lemmas.FoamCategories.Comparison.ProductFunctor
import Canon.Lemmas.FoamCategories.Comparison.UnitImage
import Canon.Lemmas.FoamCategories.Comparison.UnitModel
import Canon.Lemmas.FoamCategories.Invariance.KilledReflectComplexes

/-!
# The model at a weight

At the augmentation ideal of the ends, the pieces of the homology of the identity web have degrees
and the foams of non-zero degree act on them by zero.  So the functor of the factorizations kills
the maps between different shifts of an identity.  With the reflection it gives, in each quantum
degree, a contravariant functor without unbounded weights.

* `FoamCat.unitPiece`: the pieces of the homology of an identity web.
* `FoamCat.IsFoamation.augmentedPiece`: the functor of the factorizations at this ideal.
* `FoamCat.IsFoamation.nonempty_augmentedPiece_unit`,
  `FoamCat.IsFoamation.augmentedPiece_map_eq_zero`: shifts of an identity.
* `FoamCat.killedReflect_map_smul`: the reflection is linear.
* `FoamCat.IsFoamation.modelFunctor`: the contravariant functor of a parity.
* `FoamCat.IsFoamation.nonempty_modelFunctor_unit`: its values on shifts of an identity.
-/

open CategoryTheory CategoryTheory.Bicategory MvPolynomial PresentedBicategory KacMoody Opposite

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] [CharZero k] {m M : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k M)}

/-- The augmentation ideal of the two ends of webs between two sequences. -/
abbrev webEndIdeal (k : Type) [Field k] (l l' : List ℕ) :
    Ideal (MvPolynomial (Σ e, Fin (endColour l l' e)) k) :=
  RingHom.ker (constantCoeff (R := k) (σ := Σ e, Fin (endColour l l' e)))

/-- The pieces of the homology of an identity web at this ideal. -/
abbrev unitPiece (a : NFoamDiagrams k M) (l : List ℕ) (n : ℕ) (ε : ZMod 2) (j : ℤ) :=
  webPiece (f := 𝟙 a) (l := l) (l' := l) n (webEndIdeal k l l) rfl ε j

section Ranges

universe v v'

variable {C : Type v} [Category.{v'} C] [Preadditive C] (F : C ⥤ ModuleCat.{0} k) [F.Additive]

omit [CharZero k] in
/-- A matrix of entries that go to zero goes to zero. -/
theorem rangeFunctor_map_eq_zero {P Q : Idempotents.Karoubi (Mat_ C)} (f : P ⟶ Q)
    (h : ∀ p q, F.map (f.f p q) = 0) : (rangeFunctor F).map f = 0 :=
  ModuleCat.hom_ext <| LinearMap.ext fun z => Subtype.ext <|
    (rangeFunctor_map_val F f z).trans <| funext fun q => by
      rw [sumMap_apply]
      simp [h]
      rfl

end Ranges

section Shifts

variable {a : NFoam k M}
  (F : Shifted.Hom (Shifted.mk (underObj a)) (Shifted.mk (underObj a)) ⥤ ModuleCat.{0} k)
  [F.Additive]

omit [CharZero k] in
/-- The value at a shifted identity web is the value at the web with that shift. -/
theorem nonempty_rangeFunctor_qIdentity (t : ℤ) :
    Nonempty ((rangeFunctor F).obj (qIdentity a t) ≃ₗ[k]
      F.obj (Shifted.Hom.mk (𝟙 (underObj a)) (-t))) :=
  ⟨rangeIsoEquiv F (qIdentity a t) (Iso.refl _) (LinearEquiv.piUnique k fun i : PUnit =>
    F.obj ((Shifted.oneSum (Shifted.Hom.mk (𝟙 (underObj a)) (-t)) : a ⟶ a).X i))⟩

omit [CharZero k] in
/-- If the foams between two shifts of the identity web go to zero, so do their matrices. -/
theorem rangeFunctor_map_qIdentity_eq_zero {t t' : ℤ}
    (hF : ∀ η : (Shifted.Hom.mk (𝟙 (underObj a)) (-t) :
        Shifted.Hom (Shifted.mk (underObj a)) (Shifted.mk (underObj a))) ⟶
      Shifted.Hom.mk (𝟙 (underObj a)) (-t'), F.map η = 0)
    (φ : qIdentity a t ⟶ qIdentity a t') : (rangeFunctor F).map φ = 0 :=
  rangeFunctor_map_eq_zero F φ fun p q => hF (φ.f p q)

end Shifts

/-- If a functor kills the morphisms between two objects, so does it after a functor that takes
objects to isomorphic ones. -/
theorem comp_map_eq_zero {B C D : Type*} [Category B] [Category C] [Category D]
    [Limits.HasZeroMorphisms D] (G : B ⥤ C) (T : C ⥤ D) {X Y : B} {X' Y' : C} (e : G.obj X ≅ X')
    (e' : G.obj Y ≅ Y') (hz : ∀ ψ : X' ⟶ Y', T.map ψ = 0) (φ : X ⟶ Y) :
    (G ⋙ T).map φ = 0 := by
  rw [Functor.comp_map, show G.map φ = e.hom ≫ (e.inv ≫ G.map φ ≫ e'.hom) ≫ e'.inv by simp,
    T.map_comp, T.map_comp, hz, Limits.zero_comp, Limits.comp_zero]

section Completed

variable {lam : Fin m → ℤ} {l : List ℕ}
  (ha : eraseObject (FoamTwoCategory.label (underObj (Φ.obj (glWeight k lam)))) = some l) (n : ℕ)
  {K : Type} [Field K] [Algebra k K] {x : Fin M → K} (hx : AlgebraicIndependent k x)
  (hl : l.sum ≤ M) (ε : ZMod 2) (j : ℤ)

/-- The value of the functor at a shifted identity web. -/
def unitPieceEquiv (v j' : ℤ) (h : j - v = j') :
    (homologyPieceFunctor ha ha n (webEndIdeal k l l) hx hl ε j).obj
        (Shifted.Hom.mk (𝟙 (underObj (Φ.obj (glWeight k lam)))) v) ≃ₗ[k]
      unitPiece (underObj (Φ.obj (glWeight k lam))) l n ε j' :=
  (homologyPieceEquiv ha ha n (webEndIdeal k l l) hx hl ε j
      (u := Shifted.Hom.mk (𝟙 (underObj (Φ.obj (glWeight k lam)))) v) rfl).trans
    (LinearEquiv.ofEq _ _ (congrArg (unitPiece (underObj (Φ.obj (glWeight k lam))) l n ε) h))

/-- The pieces of a shifted identity web are those of the identity web. -/
theorem nonempty_completedPiece_qIdentity (t : ℤ) :
    Nonempty ((completedPiece ha ha n (webEndIdeal k l l) hx hl ε j).obj
        (qIdentity (Φ.obj (glWeight k lam)) (-t)) ≃ₗ[k]
      unitPiece (underObj (Φ.obj (glWeight k lam))) l n ε (j - t)) := by
  delta completedPiece
  exact ⟨(@nonempty_rangeFunctor_qIdentity k _ M (Φ.obj (glWeight k lam))
    (homologyPieceFunctor ha ha n (webEndIdeal k l l) hx hl ε j)
    (homologyPieceFunctor_additive ha ha n (webEndIdeal k l l) hx hl ε j) (-t)).some.trans
      (unitPieceEquiv ha n hx hl ε j (- -t) (j - t) (by rw [neg_neg]))⟩

/-- A foam of non-zero degree between shifted identity webs has no map on the pieces. -/
theorem homologyPieceFunctor_map_eq_zero
    {u v : Shifted.Hom (Shifted.mk (underObj (Φ.obj (glWeight k lam))))
      (Shifted.mk (underObj (Φ.obj (glWeight k lam))))}
    (hu : FoamTwoCategory.word u.1 = []) (hv : FoamTwoCategory.word v.1 = []) (η : u ⟶ v)
    (h : u.2 ≠ v.2) :
    (homologyPieceFunctor ha ha n (webEndIdeal k l l) hx hl ε j).map η = 0 := by
  have hu' : wordAct (webAct M) (FoamTwoCategory.word u.1) (some l) = some l := by rw [hu]; rfl
  have hv' : wordAct (webAct M) (FoamTwoCategory.word v.1) (some l) = some l := by rw [hv]; rfl
  refine ModuleCat.hom_ext <| LinearMap.ext fun z =>
    (homologyPieceEquiv ha ha n (webEndIdeal k l l) hx hl ε j hv').injective <| Subtype.ext <|
      (homologyPieceEquiv_map ha ha n (webEndIdeal k l l) hx hl ε j hu' hv' η z).trans <|
        (LinearMap.congr_fun (foamHomologyMap_eq_zero_of_nil ha n hx hl hu' hv' hu hv η.2
          (sub_ne_zero.2 h)) _).trans ?_
  exact (congrArg Subtype.val
    (map_zero (homologyPieceEquiv ha ha n (webEndIdeal k l l) hx hl ε j hv'))).symm

/-- Foams between different shifts of an identity web act on the pieces by zero. -/
theorem completedPiece_map_eq_zero {t t' : ℤ} (h : t ≠ t')
    (φ : qIdentity (Φ.obj (glWeight k lam)) t ⟶ qIdentity (Φ.obj (glWeight k lam)) t') :
    (completedPiece ha ha n (webEndIdeal k l l) hx hl ε j).map φ = 0 := by
  obtain ⟨F, hA, hF, e⟩ : ∃ (F : Shifted.Hom (Shifted.mk (underObj (Φ.obj (glWeight k lam))))
      (Shifted.mk (underObj (Φ.obj (glWeight k lam)))) ⥤ ModuleCat.{0} k) (hA : F.Additive),
      (∀ (u v : Shifted.Hom (Shifted.mk (underObj (Φ.obj (glWeight k lam))))
        (Shifted.mk (underObj (Φ.obj (glWeight k lam))))) (η : u ⟶ v),
          FoamTwoCategory.word u.1 = [] → FoamTwoCategory.word v.1 = [] → u.2 ≠ v.2 →
            F.map η = 0) ∧
        completedPiece ha ha n (webEndIdeal k l l) hx hl ε j = @rangeFunctor k _ _ _ _ F hA :=
    ⟨homologyPieceFunctor ha ha n (webEndIdeal k l l) hx hl ε j,
      homologyPieceFunctor_additive ha ha n (webEndIdeal k l l) hx hl ε j,
      fun _ _ η hu hv hne => homologyPieceFunctor_map_eq_zero ha n hx hl ε j hu hv η hne, rfl⟩
  rw [e]
  exact @rangeFunctor_map_qIdentity_eq_zero k _ M (Φ.obj (glWeight k lam)) F hA t t'
    (fun η => hF _ _ η rfl rfl fun e' => h (neg_injective e')) φ

end Completed

section Reflect

variable {n : ℕ} {lam mu : Fin m → ℤ}

omit [CharZero k] in
/-- The reflection of the categorified quantum group is linear. -/
theorem glSymmetry_dual_smul {a b : CategorifiedGl.Diagrams k m} {f g : a ⟶ b} (r : k)
    (x : f ⟶ g) : (glSymmetry k m).dual (r • x) = r • (glSymmetry k m).dual x :=
  map_smul (Hom₂.flipMap (isReflection_gen (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot
    (glQ k m) (glBubble k m)) a.as f.1 g.1) r x

omit [CharZero k] in
/-- The reflection without the unbounded weights is linear. -/
theorem killedReflect_map_smul {X Z : killedWeight (k := k) n lam ⟶ killedWeight n mu} (r : k)
    (f : X ⟶ Z) :
    (killedReflect n lam mu).map (r • f).op = r • (killedReflect n lam mu).map f.op := by
  obtain ⟨g, rfl⟩ := (objectQuotientFunctor _).map_surjective f
  exact congrArg (toKilled n lam mu).map (Idempotents.Karoubi.hom_ext _ _
    (Mat_.hom_ext _ _ fun p q => Subtype.ext (glSymmetry_dual_smul r (g.f q p).1)))

end Reflect

variable {n : ℕ} (h : IsFoamation M Φ) {lam : Fin m → ℤ} (hb : IsBounded M lam)
  {K : Type} [Field K] [Algebra k K] {x : Fin M → K} (hx : AlgebraicIndependent k x)
  (hl : (eraseZeros (labels lam)).sum ≤ M)

/-- The pieces at the augmentation ideal as a functor without the unbounded weights. -/
def IsFoamation.augmentedPiece (ε : ZMod 2) (j : ℤ) :
    (killedWeight (k := k) n lam ⟶ killedWeight n lam) ⥤ ModuleCat.{0} k :=
  h.modelPiece (n := n) (h.eraseObject_label_obj hb) (h.eraseObject_label_obj hb)
    (webEndIdeal k (eraseZeros (labels lam)) (eraseZeros (labels lam))) hx hl ε j

instance IsFoamation.augmentedPiece_additive (ε : ZMod 2) (j : ℤ) :
    (h.augmentedPiece (n := n) hb hx hl ε j).Additive :=
  @liftObjectQuotient_additive _ _ _ _ _ _ _
    (completedFunctor Φ lam lam ⋙ completedPiece (h.eraseObject_label_obj hb)
      (h.eraseObject_label_obj hb) n
      (webEndIdeal k (eraseZeros (labels lam)) (eraseZeros (labels lam))) hx hl ε j)
    (completedComp_additive _ _ n _ hx hl ε j h)
    fun _ hz => h.isZero_completedPiece _ _ n _ hx hl ε j hz

/-- The functor on a shift of the identity is that of the image. -/
theorem IsFoamation.augmentedPiece_obj_killedWord (ε : ZMod 2) (j t : ℤ) :
    (h.augmentedPiece (n := n) hb hx hl ε j).obj (killedWord n [] lam lam rfl t) =
      (completedPiece (h.eraseObject_label_obj hb) (h.eraseObject_label_obj hb) n
        (webEndIdeal k (eraseZeros (labels lam)) (eraseZeros (labels lam))) hx hl ε j).obj
        ((completedFunctor Φ lam lam).obj (Shifted.shiftObj (B := CategorifiedGl.Diagrams k m)
          (homMk [] rfl : U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
            (glBubble k m) lam ⟶ U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot
              (glQ k m) (glBubble k m) lam) t)) :=
  rfl

/-- **The values on the shifts of the identity.** -/
theorem IsFoamation.nonempty_augmentedPiece_unit (ε : ZMod 2) (j t : ℤ) :
    Nonempty ((h.augmentedPiece (n := n) hb hx hl ε j).obj (killedWord n [] lam lam rfl t) ≃ₗ[k]
      unitPiece (underObj (Φ.obj (glWeight k lam))) (eraseZeros (labels lam)) n ε (j - t)) := by
  let T := completedPiece (h.eraseObject_label_obj hb) (h.eraseObject_label_obj hb) n
    (webEndIdeal k (eraseZeros (labels lam)) (eraseZeros (labels lam))) hx hl ε j
  have e := (eqToIso (h.augmentedPiece_obj_killedWord (n := n) hb hx hl ε j t) ≪≫
    T.mapIso (h.nonempty_completedFunctor_shiftedUnit hb t).some).toLinearEquiv
  exact ⟨e.trans
    (nonempty_completedPiece_qIdentity (h.eraseObject_label_obj hb) n hx hl ε j t).some⟩

/-- The images of the morphisms between different shifts of the identity are killed. -/
theorem IsFoamation.completedComp_map_eq_zero (ε : ZMod 2) (j : ℤ) {t t' : ℤ} (ht : t ≠ t')
    (φ : (Shifted.shiftObj (B := CategorifiedGl.Diagrams k m)
        (homMk [] rfl : U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
          (glBubble k m) lam ⟶ U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot
            (glQ k m) (glBubble k m) lam) t : GlCompletedHom (k := k) lam lam) ⟶
      Shifted.shiftObj (B := CategorifiedGl.Diagrams k m)
        (homMk [] rfl : U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
          (glBubble k m) lam ⟶ U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot
            (glQ k m) (glBubble k m) lam) t') :
    (completedFunctor Φ lam lam ⋙ completedPiece (h.eraseObject_label_obj hb)
      (h.eraseObject_label_obj hb) n
      (webEndIdeal k (eraseZeros (labels lam)) (eraseZeros (labels lam))) hx hl ε j).map φ = 0 := by
  obtain ⟨T, hT, eT⟩ : ∃ T : (completedObj Φ lam ⟶ completedObj Φ lam) ⥤ ModuleCat.{0} k,
      (∀ ψ : qIdentity (Φ.obj (glWeight k lam)) (-t) ⟶ qIdentity (Φ.obj (glWeight k lam)) (-t'),
        T.map ψ = 0) ∧
      completedPiece (h.eraseObject_label_obj hb) (h.eraseObject_label_obj hb) n
        (webEndIdeal k (eraseZeros (labels lam)) (eraseZeros (labels lam))) hx hl ε j = T :=
    ⟨_, completedPiece_map_eq_zero (h.eraseObject_label_obj hb) n hx hl ε j
      (fun he => ht (by omega)), rfl⟩
  rw [eT]
  exact comp_map_eq_zero _ T (h.nonempty_completedFunctor_shiftedUnit hb t).some
    (h.nonempty_completedFunctor_shiftedUnit hb t').some hT φ

omit [CharZero k] in
/-- A lift without the unbounded weights kills the maps between two shifts of the identity
if the functor does. -/
theorem killedLift_map_eq_zero {t t' : ℤ} (F : GlCompletedHom (k := k) lam lam ⥤ ModuleCat.{0} k)
    (hA : F.Additive)
    (hZ : ∀ z, killedObjects {nu | ¬ IsBounded n nu} lam lam z → 𝟙 (F.obj z) = 0)
    (hz : ∀ φ : (Shifted.shiftObj (B := CategorifiedGl.Diagrams k m)
        (homMk [] rfl : U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
          (glBubble k m) lam ⟶ U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot
            (glQ k m) (glBubble k m) lam) t : GlCompletedHom (k := k) lam lam) ⟶
      (Shifted.shiftObj (B := CategorifiedGl.Diagrams k m)
        (homMk [] rfl : U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
          (glBubble k m) lam ⟶ U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot
            (glQ k m) (glBubble k m) lam) t' : GlCompletedHom (k := k) lam lam), F.map φ = 0)
    (g : killedWord (k := k) n [] lam lam rfl t ⟶ killedWord n [] lam lam rfl t') :
    (@liftObjectQuotient (GlCompletedHom (k := k) lam lam) _ _
      (killedObjects {nu | ¬ IsBounded n nu} lam lam) (ModuleCat.{0} k) _ _ F hA hZ).map g = 0 := by
  obtain ⟨φ, rfl⟩ := (objectQuotientFunctor _).map_surjective g
  exact hz φ

/-- **The maps between different shifts of the identity are killed.** -/
theorem IsFoamation.augmentedPiece_map_eq_zero (ε : ZMod 2) (j : ℤ) {t t' : ℤ} (ht : t ≠ t')
    (g : killedWord (k := k) n [] lam lam rfl t ⟶ killedWord n [] lam lam rfl t') :
    (h.augmentedPiece (n := n) hb hx hl ε j).map g = 0 := by
  have hk := killedLift_map_eq_zero
    (completedFunctor Φ lam lam ⋙ completedPiece (h.eraseObject_label_obj hb)
      (h.eraseObject_label_obj hb) n
      (webEndIdeal k (eraseZeros (labels lam)) (eraseZeros (labels lam))) hx hl ε j)
    (completedComp_additive _ _ n _ hx hl ε j h)
    (fun z hz => h.isZero_completedPiece _ _ n _ hx hl ε j (z := z) hz)
    (h.completedComp_map_eq_zero (n := n) hb hx hl ε j ht) g
  have e : h.augmentedPiece (n := n) hb hx hl ε j =
    @liftObjectQuotient (GlCompletedHom (k := k) lam lam) _ _
      (killedObjects {nu | ¬ IsBounded n nu} lam lam) (ModuleCat.{0} k) _ _
      (completedFunctor Φ lam lam ⋙ completedPiece (h.eraseObject_label_obj hb)
        (h.eraseObject_label_obj hb) n
        (webEndIdeal k (eraseZeros (labels lam)) (eraseZeros (labels lam))) hx hl ε j)
    (completedComp_additive _ _ n _ hx hl ε j h)
    (fun z hz => h.isZero_completedPiece _ _ n _ hx hl ε j (z := z) hz) := rfl
  rw [e]
  exact hk

/-- **The model in a parity and quantum degree**: the pieces of the reflected 1-morphisms. -/
def IsFoamation.modelFunctor (ε : ZMod 2) (j : ℤ) :
    (killedWeight (k := k) n lam ⟶ killedWeight n lam)ᵒᵖ ⥤ ModuleCat.{0} k :=
  killedReflect n lam lam ⋙ h.augmentedPiece (n := n) hb hx hl ε j

instance IsFoamation.modelFunctor_additive (ε : ZMod 2) (j : ℤ) :
    (h.modelFunctor (n := n) hb hx hl ε j).Additive :=
  inferInstanceAs (killedReflect n lam lam ⋙ h.augmentedPiece (n := n) hb hx hl ε j).Additive

/-- The pieces at the augmentation ideal are linear. -/
theorem IsFoamation.augmentedPiece_map_smul (ε : ZMod 2) (j : ℤ)
    {X Z : killedWeight (k := k) n lam ⟶ killedWeight n lam} (r : k) (f : X ⟶ Z) :
    (h.augmentedPiece (n := n) hb hx hl ε j).map (r • f) =
      r • (h.augmentedPiece (n := n) hb hx hl ε j).map f :=
  h.modelPiece_map_smul (n := n) _ _ _ hx hl ε j X Z r f

/-- **The model is linear.** -/
theorem IsFoamation.modelFunctor_map_smul (ε : ZMod 2) (j : ℤ)
    {X Z : killedWeight (k := k) n lam ⟶ killedWeight n lam} (r : k) (f : X ⟶ Z) :
    (h.modelFunctor (n := n) hb hx hl ε j).map (r • f).op =
      r • (h.modelFunctor (n := n) hb hx hl ε j).map f.op := by
  obtain ⟨T, hT, e⟩ : ∃ T : (killedWeight (k := k) n lam ⟶ killedWeight n lam) ⥤ ModuleCat.{0} k,
      (∀ (P Q : killedWeight (k := k) n lam ⟶ killedWeight n lam) (g : P ⟶ Q),
        T.map (r • g) = r • T.map g) ∧
      h.modelFunctor (n := n) hb hx hl ε j = killedReflect n lam lam ⋙ T :=
    ⟨_, fun _ _ g => h.augmentedPiece_map_smul (n := n) hb hx hl ε j r g, rfl⟩
  rw [e, Functor.comp_map, Functor.comp_map, killedReflect_map_smul, hT]

/-- **The model kills the maps between different shifts of the identity.** -/
theorem IsFoamation.modelFunctor_map_eq_zero (ε : ZMod 2) (j : ℤ) {t t' : ℤ} (ht : t ≠ t')
    (f : killedWord (k := k) n [] lam lam rfl t ⟶ killedWord n [] lam lam rfl t') :
    (h.modelFunctor (n := n) hb hx hl ε j).map f.op = 0 := by
  obtain ⟨T, hT, e⟩ : ∃ T : (killedWeight (k := k) n lam ⟶ killedWeight n lam) ⥤ ModuleCat.{0} k,
      (∀ g : killedWord (k := k) n [] lam lam rfl (-t') ⟶ killedWord n [] lam lam rfl (-t),
        T.map g = 0) ∧
      h.modelFunctor (n := n) hb hx hl ε j = killedReflect n lam lam ⋙ T :=
    ⟨_, h.augmentedPiece_map_eq_zero (n := n) hb hx hl ε j (fun he => ht (by omega)), rfl⟩
  rw [e]
  exact comp_map_eq_zero (killedReflect n lam lam) T
    (nonempty_killedReflect_killedWord (k := k) (n := n) [] lam lam rfl (t := t')
      (s := -t') (add_neg_cancel t')).some
    (nonempty_killedReflect_killedWord (k := k) (n := n) [] lam lam rfl (t := t)
      (s := -t) (add_neg_cancel t)).some hT f.op

omit [CharZero k] in
/-- The value of a functor after the reflection on a shift of the identity. -/
theorem nonempty_killedReflect_comp_unit
    (T : (killedWeight (k := k) n lam ⟶ killedWeight n lam) ⥤ ModuleCat.{0} k) (t : ℤ) {V : Type*}
    [AddCommGroup V] [Module k V]
    (hT : Nonempty (T.obj (killedWord (k := k) n [] lam lam rfl (-t)) ≃ₗ[k] V)) :
    Nonempty ((killedReflect n lam lam ⋙ T).obj
      (op (killedWord (k := k) n [] lam lam rfl t)) ≃ₗ[k] V) :=
  ⟨(T.mapIso (nonempty_killedReflect_killedWord (k := k) (n := n) [] lam lam rfl (t := t)
    (s := -t) (add_neg_cancel t)).some).toLinearEquiv.trans hT.some⟩

/-- The value of the model on a shift of the identity, one parity. -/
theorem IsFoamation.nonempty_modelFunctor_parity_unit (ε : ZMod 2) (j t : ℤ) :
    Nonempty ((h.modelFunctor (n := n) hb hx hl ε j).obj
        (op (killedWord (k := k) n [] lam lam rfl t)) ≃ₗ[k]
      unitPiece (underObj (Φ.obj (glWeight k lam))) (eraseZeros (labels lam)) n ε (j - -t)) := by
  have e : h.modelFunctor (n := n) hb hx hl ε j =
      killedReflect n lam lam ⋙ h.augmentedPiece (n := n) hb hx hl ε j := rfl
  have i := (nonempty_killedReflect_comp_unit (h.augmentedPiece (n := n) hb hx hl ε j) t
    (h.nonempty_augmentedPiece_unit (n := n) hb hx hl ε j (-t))).some
  exact ⟨((eqToIso e).app (op (killedWord (k := k) n [] lam lam rfl t))).toLinearEquiv.trans i⟩

/-- **The values of the model on the shifts of the identity**: one finite family of degrees. -/
theorem IsFoamation.nonempty_modelFunctor_unit (hbn : IsBounded n lam) (j t : ℤ) :
    Nonempty ((∀ ε, (h.modelFunctor (n := n) hb hx hl ε j).obj
        (op (killedWord (k := k) n [] lam lam rfl t))) ≃ₗ[k]
      ({b : Finset (Fin (straightWeb (eraseZeros (labels lam))).numRows) //
        j - (straightWeb (eraseZeros (labels lam))).genDegree n b = -t} → k)) := by
  have hN : ∀ c ∈ eraseZeros (labels lam), c ≤ n := fun c hc => by
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 (List.mem_filter.1 hc).1
    have := hbn a
    omega
  obtain ⟨hd⟩ := nonempty_wordHomology_equiv_degrees (k := k) (M := M) (w := [])
    (l := eraseZeros (labels lam)) rfl (N := n) rfl hN (j - -t)
  have eε := fun ε : ZMod 2 => (h.nonempty_modelFunctor_parity_unit (n := n) hb hx hl ε j t).some
  exact ⟨((LinearEquiv.piCongrRight eε).trans (LinearEquiv.piFinTwo k _)).trans
    (hd.trans (LinearEquiv.funCongrLeft k k (Equiv.subtypeEquivRight fun b => by omega)))⟩

end FoamCat

end
