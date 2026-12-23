import Canon.Lemmas.HigherCat.LabelledShape
import Canon.HigherCat.RowsAmbient

/-!
# Naturality of the algebras of pushforwards

As maps into the simplicial sets containing the powers, the algebras of pushforwards commute
with the maps of labels, with restriction along morphisms of shapes and with the maps of `Γ`.

## Main results

* `InfinityCat.LabFam.curry_shapeAmbient_mapLab`
* `InfinityCat.LabFam.curry_shapeAmbient_over`
* `InfinityCat.LabFam.curry_shapeAmbient_gamma`
* `InfinityCat.LabFam.mono_shapeAlg`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace LabFam

variable {A B : Type} [AddCommMonoid A] [AddCommMonoid B] {n : ℕ} {k : HigherCat.SegalGamma}
  {I : Fin n → SimplexCategory}

/-- The vertex of the algebras at a family, followed by the inclusion of the power. -/
theorem homVertexEquiv_symm_shapeAlg_ι (z : (nerve (Fibre A (shapeCard n k I))) _⦋0⦌) :
    (homVertexEquiv _ _).symm ((shapeAlg A n k I).app _ z) ≫ (deltaPower (proj A) n k).ι =
      lift (𝟙 _) (SSet.const z) ≫ shapeAmbient A n k I := by
  rw [← homVertexEquiv_symm_ihom_map]
  refine (congrArg (homVertexEquiv _ _).symm (congrArg (fun φ => φ.app (op ⦋0⦌) z)
    (shapeAlg_ι (A := A) n k I))).trans ?_
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]

/-- A map of labels carries the algebras of pushforwards to the algebras of pushforwards. -/
theorem curry_shapeAmbient_mapLab (φ : A →+ B) :
    nerveMap (mapFibre φ (shapeCard n k I)) ≫ MonoidalClosed.curry (shapeAmbient B n k I) =
      MonoidalClosed.curry (shapeAmbient A n k I) ≫ (ihom (NDelta.over.{0} I)).map
        ((ihom (gammaUnder.{0}.obj (op k))).map (nerveMap (mapLab φ)) ▷ NDelta.{0} n) := by
  rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_right]
  refine congrArg MonoidalClosed.curry (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [shapeAmbient, shapeAmbient, Category.assoc, Category.assoc, lift_fst,
      whiskerRight_fst, lift_fst_assoc, ← MonoidalClosed.curry_natural_left,
      ← MonoidalClosed.curry_natural_right, shapePairing_mapLab]
  · rw [shapeAmbient, shapeAmbient, Category.assoc, Category.assoc, lift_snd,
      whiskerRight_snd, lift_snd, whiskerLeft_fst_assoc]

variable (k) in
/-- The pointed map between the pairs induced by a morphism of shapes. -/
def shapeOverMap {I' : Fin n → SimplexCategory} (g : DeltaN.of.{0} I' ⟶ DeltaN.of I) :
    FinPtd.of.{0} (shapeCard n k I) ⟶ FinPtd.of (shapeCard n k I') :=
  (cutSmash n (FinPtd.ofGamma.{0}.obj k)).map g.op

variable (I) in
/-- The pointed map between the pairs induced by a map of `Γ`. -/
def shapeGammaMap {k' : HigherCat.SegalGamma} (f : k ⟶ k') :
    FinPtd.of.{0} (shapeCard n k I) ⟶ FinPtd.of (shapeCard n k' I) :=
  ((Functor.curry.obj FinPtd.smash.{0}).map (FinPtd.ofGamma.{0}.map f)).app
    ((DeltaN.cut.{0} n).obj (op (DeltaN.of I)))

variable (A) in
/-- Restricting along a morphism of shapes pushes the families forward along its cut. -/
theorem curry_shapeAmbient_over {I' : Fin n → SimplexCategory}
    (g : DeltaN.of.{0} I' ⟶ DeltaN.of I) :
    nerveMap (pushFunctor (shapeOverMap k g)) ≫
        MonoidalClosed.curry (shapeAmbient A n k I') =
      MonoidalClosed.curry (shapeAmbient A n k I) ≫
        (MonoidalClosed.pre (nerveMap (Over.map g).op)).app
          ((ihom (gammaUnder.{0}.obj (op k))).obj (nerve (LabFam A)) ⊗ NDelta.{0} n) := by
  rw [← MonoidalClosed.curry_natural_left, MonoidalClosed.curry_pre_app]
  refine congrArg MonoidalClosed.curry (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [shapeAmbient, shapeAmbient, Category.assoc, Category.assoc, lift_fst, lift_fst,
      ← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
    exact congrArg MonoidalClosed.curry (shapePairing_over (A := A) n k g)
  · rw [shapeAmbient, shapeAmbient, Category.assoc, Category.assoc, lift_snd, lift_snd,
      whiskerLeft_fst_assoc, whiskerRight_fst_assoc]
    rfl

variable (A I) in
/-- The maps of `Γ` push the families forward. -/
theorem curry_shapeAmbient_gamma {k' : HigherCat.SegalGamma} (f : k ⟶ k') :
    nerveMap (pushFunctor (shapeGammaMap I f)) ≫
        MonoidalClosed.curry (shapeAmbient A n k' I) =
      MonoidalClosed.curry (shapeAmbient A n k I) ≫ (ihom (NDelta.over.{0} I)).map
        ((MonoidalClosed.pre (gammaUnder.{0}.map f.op)).app (nerve (LabFam A)) ▷
          NDelta.{0} n) := by
  rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_right]
  refine congrArg MonoidalClosed.curry (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [shapeAmbient, shapeAmbient, Category.assoc, Category.assoc, lift_fst,
      whiskerRight_fst, lift_fst_assoc, ← MonoidalClosed.curry_natural_left,
      MonoidalClosed.curry_pre_app]
    exact congrArg MonoidalClosed.curry (shapePairing_gamma (A := A) n k I f)
  · rw [shapeAmbient, shapeAmbient, Category.assoc, Category.assoc, lift_snd,
      whiskerRight_snd, lift_snd, whiskerLeft_fst_assoc]

variable (A n k I) in
/-- The algebras of pushforwards determine the family. -/
theorem mono_shapeAlg : Mono (shapeAlg A n k I) := by
  refine ⟨fun {Z} g h e => ?_⟩
  have e' : g ≫ MonoidalClosed.curry (shapeAmbient A n k I) =
      h ≫ MonoidalClosed.curry (shapeAmbient A n k I) := by
    rw [← shapeAlg_ι, reassoc_of% e]
  rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left] at e'
  have e'' := congrArg (fun φ => φ ≫ fst _ _) (MonoidalClosed.curry_injective e')
  simp only [shapeAmbient, Category.assoc, lift_fst] at e''
  rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left] at e''
  have e₃ := congrArg
    (fun φ => lift (SSet.const (nerveEquiv.symm (PropFam.underInit k) :
      (gammaUnder.{0}.obj (op k)) _⦋0⦌)) (lift (SSet.const (nerveEquiv.symm
        (op (Over.mk (𝟙 (DeltaN.of.{0} I)))) : (NDelta.over.{0} I) _⦋0⦌)) (𝟙 Z)) ≫ φ)
    (MonoidalClosed.curry_injective e'')
  have key : ∀ g : Z ⟶ nerve (Fibre A (shapeCard n k I)),
      lift (SSet.const (nerveEquiv.symm (PropFam.underInit k) :
        (gammaUnder.{0}.obj (op k)) _⦋0⦌)) (lift (SSet.const (nerveEquiv.symm
          (op (Over.mk (𝟙 (DeltaN.of.{0} I)))) : (NDelta.over.{0} I) _⦋0⦌)) (𝟙 Z)) ≫
        gammaUnder.{0}.obj (op k) ◁ (NDelta.over.{0} I ◁ g) ≫ shapePairing A n k I =
      g ≫ nerveMap (fibreIncl (shapeCard n k I)) := fun g => by
    rw [← shapePairing_init]
    ext Δ σ
    rfl
  rw [key, key] at e₃
  have hι : nerveMap (fibreIncl (A := A) (shapeCard n k I)) =
      (fibreIso (shapeCard n k I)).hom ≫ (fibre (proj A) (NFin.pt (shapeCard n k I))).ι := rfl
  rw [hι, ← Category.assoc, ← Category.assoc, cancel_mono, cancel_mono] at e₃
  exact e₃

end LabFam

end InfinityCat
