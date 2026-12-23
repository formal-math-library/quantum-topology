/-
The augmentation of the first steps of a transform, pushed forward, keeps twists.
-/
import Canon.Lemmas.FloerLinks.CautisKamnitzer.AugmentationSquare
import Canon.Lemmas.FloerLinks.CautisKamnitzer.AugmentationInnerTwist

/-!
# The augmentation of the first steps of a transform, pushed forward, keeps twists

The augmentation of the first three steps carries twists, and total complexes over systems carry a
square of functors to the composite square.  So the augmentation pushed forward carries the twist
of the transform on complexes to that of the underived transform.

## Main results

* `FloerLinks.keepsExchange_of_threeStepsSquare`
* `FloerLinks.augmentationKeepsTwist`
-/

open CategoryTheory Category Limits ComplexShape

noncomputable section

namespace FloerLinks

section Bridge

variable {A W₁ V V' B : Type*} [Category* A] [Category* W₁] [Category* V] [Category* V']
  [Category* B] {q : A ⥤ W₁} {E : W₁ ⥤ W₁ ⥤ V} {Δ : V ⥤ V'} {π : V' ⥤ B} {a : W₁}
  {G₀ : A ⥤ V'} {G : A ⥤ B} {β : q ⋙ E.flip.obj a ⋙ Δ ⟶ G₀} {pre : G₀ ⋙ π ⟶ G}
  {TA : A ⥤ A} {TW : W₁ ⥤ W₁} {TV : V ⥤ V} {TV' : V' ⥤ V'} {TB : B ⥤ B}
  {t : TA ⋙ G ⟶ G ⋙ TB} {d₁ : TA ⋙ q ⟶ q ⋙ TW}
  {d₂ : TW ⋙ E ⟶ E ⋙ (Functor.whiskeringRight W₁ V V).obj TV} {d₃ : TV ⋙ Δ ⟶ Δ ⋙ TV'}
  {r : TV' ⋙ π ⟶ π ⋙ TB} {u : TA ⋙ G₀ ⟶ G₀ ⋙ TV'} {M : A}

/-- A map out of the composite of a functor and a fourth step carries the exchanges of the two to
one of its codomain. -/
def OuterSquare {G₀ : A ⥤ V'} {π : V' ⥤ B} {G : A ⥤ B} (u : TA ⋙ G₀ ⟶ G₀ ⋙ TV')
    (r : TV' ⋙ π ⟶ π ⋙ TB) (pre : G₀ ⋙ π ⟶ G) (t : TA ⋙ G ⟶ G ⋙ TB) (M : A) : Prop :=
  π.map (u.app M) ≫ r.app (G₀.obj M) ≫ TB.map (pre.app M) = pre.app (TA.obj M) ≫ t.app M

/-- A square of three steps and one of the fourth give a map that keeps an exchange. -/
theorem keepsExchange_of_threeStepsSquare (hin : ThreeStepsSquare d₁ d₂ d₃ β u M)
    (hout : OuterSquare u r pre t M) :
    KeepsExchange β pre t (fun z => exchangeComp (TW := TA) (TU := TV') (TZ := TB)
      (G := (q ⋙ E.flip.obj a) ⋙ Δ) (H := π)
      (exchangeComp (TW := TA) (TU := TV) (TZ := TV') (G := q ⋙ E.flip.obj a) (H := Δ)
        (exchangeComp (TW := TA) (TU := TW) (TZ := TV) (G := q) (H := E.flip.obj a) d₁.app
          fun v => ((((flipFunctor _ _ _).map d₂).app a).app v)) d₃.app) r.app z) M :=
  pushSquare r hin hout

end Bridge

section Systems

open CategoryTheory.AlternatingCech

universe w

variable {ι : Type w} [LinearOrder ι] {U : Finset (Finset ι)} (hU : IsUpperFamily U)
  {E : Type*} [Category* E] [Preadditive E] {Z : Type*} [Category* Z] [Preadditive Z]
  {A : Type*} [Category* A] [Abelian A] {F : E ⥤ Z} [F.Additive]
  {S : Z ⥤ Finset ι ⥤ A} [S.Additive] {T : E ⥤ E} [T.Additive] {T₁ : Z ⥤ Z} [T₁.Additive]
  {H : A ⥤ A} [H.Additive]

/-- Total complexes over systems carry a square of functors to the composite square. -/
theorem outerSquare_totalOn (t : T ⋙ F ≅ F ⋙ T₁)
    (r : T₁ ⋙ S ≅ S ⋙ (Functor.whiskeringRight (Finset ι) A A).obj H) (K : CochainComplex E ℤ) :
    OuterSquare (squareMap t)
      (totalOnPrecompIso S hU T₁ ≪≫ totalOnIso hU r ≪≫ (totalOnPostcompIso S hU H).symm).hom
      (totalOnPrecompIso S hU F).hom (systemTrans hU (composeSquares t r).hom) K :=
  totalOn_map_comp_systemTrans_app hU t r K

end Systems

section Transform

open AlgebraicGeometry AlgebraicGeometry.GradedRingDiagram

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)
  (P : (X.prod Y).Modules) (m : ℤ)

/-- **The augmentation of the first steps of the transform of a sheaf, pushed forward, carries the
twist of the transform on complexes to that of the underived transform.** -/
theorem augmentationKeepsTwist : AugmentationKeepsTwist X Y P m := by
  intro M
  refine keepsExchange_of_threeStepsSquare (r := (twistPushforwardComplexIso m X Y).hom)
    (u := squareMap (pullTensorTwistIso (Map.fst X Y) P m))
    (pullTensorAugmentation_twist (Map.fst X Y) P m M) ?_
  exact outerSquare_totalOn (F := (Map.fst X Y).pullTensor P)
    (T := X.twist m) (T₁ := (X.prod Y).twist m) (H := Y.twist m)
    (AlternatingCech.isUpperFamily_nonemptyFamily ι)
    (pullTensorTwistIso (Map.fst X Y) P m)
    (twistSndSystemIso m GradedRingDiagram.chartPos
      fun hS h => GradedRingDiagram.chartPos_mono hS h) M

end Transform

end FloerLinks

end
