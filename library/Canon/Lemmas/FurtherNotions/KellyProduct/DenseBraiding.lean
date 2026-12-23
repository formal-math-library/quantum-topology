/-
A braiding from a dense functor that is multiplicative for a functor of two variables.
-/
import Canon.Lemmas.FurtherNotions.KellyProduct.DenseTensor

/-!
# Braidings given on a dense functor

Let `U : W ⥤ P` be a dense functor from a braided monoidal category and `R` a tensor product on `P`
with `(U X, U Y) ↦ U (X ⊗ Y)`.

* `FurtherNotions.KellyProduct.DenseTensor.braidedCategory`: the tensor category `P` is braided, with
  the braiding of `W` on the image of `U` (`braiding_app`).
-/

universe w v u

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability.TensDual

namespace FurtherNotions.KellyProduct.DenseTensor

variable {k : Type u} [Field k] {W : Type w} [Category.{v} W] [MonoidalCategory W]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P] [IsLocallyPresentable.{u} P]
  {U : W ⥤ P} (R : DenseTensor k U) (hU : IsCocontDense k U) [BraidedCategory W]

/-- The exchange of the two variables on the image of `U`. -/
def swapIso (X Y : W) :
    (R.tensor.obj (U.obj X)).obj (U.obj Y) ≅ (R.tensor.obj (U.obj Y)).obj (U.obj X) :=
  R.iso X Y ≪≫ U.mapIso (β_ X Y) ≪≫ (R.iso Y X).symm

include hU

/-- The functor of two variables is symmetric, compatibly with the braiding of `W`. -/
theorem exists_braiding :
    ∃ b : R.tensor ≅ R.tensor.flip, ∀ X Y,
      (b.hom.app (U.obj X)).app (U.obj Y) = (R.swapIso X Y).hom := by
  obtain ⟨h₁, h₂⟩ := R.isCocontinuousBilinear
  exact hU.exists_natIso₂ hU ⟨h₁, h₂⟩ ⟨h₂, h₁⟩ R.swapIso
    (fun {_ _} f Y => Transport.square₃ (R.naturality f Y)
      ((CommSq.mk (BraidedCategory.braiding_naturality_left f Y)).map U).w
      (CommSq.mk (R.naturality' Y f)).vert_inv.w)
    (fun X {_ _} g => Transport.square₃ (R.naturality' X g)
      ((CommSq.mk (BraidedCategory.braiding_naturality_right X g)).map U).w
      (CommSq.mk (R.naturality g X)).vert_inv.w)

section Hexagon

variable (b : R.tensor ≅ R.tensor.flip)
  (hb : ∀ X Y, (b.hom.app (U.obj X)).app (U.obj Y) = (R.swapIso X Y).hom)

include hb

omit hU [IsLocallyPresentable.{u} P] in
/-- The symmetry on the image of `U` followed by the way to the image. -/
@[reassoc]
theorem symmetry_comp_iso (X Y : W) :
    (b.hom.app (U.obj X)).app (U.obj Y) ≫ (R.iso Y X).hom =
      (R.iso X Y).hom ≫ U.map (β_ X Y).hom := by
  simp [hb, swapIso]

/-- A symmetry of the functor of two variables that agrees with the braiding of `W` on the image
satisfies the hexagon there. -/
theorem hexagon_image (X Y Z : W) :
    let T := R.tensor
    let α := Transport.assocApp T (R.associator hU)
    (α (U.obj X) (U.obj Y) (U.obj Z)).hom ≫
        (b.hom.app (U.obj X)).app ((T.obj (U.obj Y)).obj (U.obj Z)) ≫
          (α (U.obj Y) (U.obj Z) (U.obj X)).hom =
      (T.map ((b.hom.app (U.obj X)).app (U.obj Y))).app (U.obj Z) ≫
        (α (U.obj Y) (U.obj X) (U.obj Z)).hom ≫
          (T.obj (U.obj Y)).map ((b.hom.app (U.obj X)).app (U.obj Z)) := by
  intro T α
  have way (X Y Z : W) := Transport.assocApp_comp_rightWay T U R.iso (R.associator hU)
    (R.associator_app hU) X Y Z
  have nb : (T.obj (U.obj X)).map (R.iso Y Z).hom ≫ (b.hom.app (U.obj X)).app (U.obj (Y ⊗ Z)) =
      (b.hom.app (U.obj X)).app _ ≫ (T.map (R.iso Y Z).hom).app (U.obj X) :=
    (b.hom.app _).naturality _
  have sq : (T.map ((b.hom.app (U.obj X)).app (U.obj Y))).app (U.obj Z) ≫
      (T.map (R.iso Y X).hom).app (U.obj Z) = (T.map (R.iso X Y).hom).app (U.obj Z) ≫
        (T.map (U.map (β_ X Y).hom)).app (U.obj Z) :=
    ((CommSq.mk (R.symmetry_comp_iso b hb X Y)).map (T.flip.obj (U.obj Z))).w
  have sq' : (T.obj (U.obj Y)).map ((b.hom.app (U.obj X)).app (U.obj Z)) ≫
      (T.obj (U.obj Y)).map (R.iso Z X).hom = (T.obj (U.obj Y)).map (R.iso X Z).hom ≫
        (T.obj (U.obj Y)).map (U.map (β_ X Z).hom) :=
    ((CommSq.mk (R.symmetry_comp_iso b hb X Z)).map (T.obj (U.obj Y))).w
  rw [← cancel_mono ((T.obj (U.obj Y)).map (R.iso Z X).hom ≫ (R.iso Y (Z ⊗ X)).hom)]
  trans (T.map (R.iso X Y).hom).app (U.obj Z) ≫ (R.iso (X ⊗ Y) Z).hom ≫
    U.map ((α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom)
  · simp only [Category.assoc, U.map_comp]
    rw [way Y Z X, ← reassoc_of% nb, R.symmetry_comp_iso_assoc b hb, reassoc_of% (way X Y Z)]
  · rw [BraidedCategory.hexagon_forward]
    simp only [Category.assoc, U.map_comp]
    rw [reassoc_of% sq', R.naturality', reassoc_of% (way Y X Z), reassoc_of% sq,
      reassoc_of% (R.naturality (β_ X Y).hom Z)]

/-- A symmetry of the functor of two variables that agrees with the braiding of `W` on the image
satisfies the hexagon. -/
theorem hexagon (x y z : P) :
    let T := R.tensor
    let α := Transport.assocApp T (R.associator hU)
    (α x y z).hom ≫ (b.hom.app x).app ((T.obj y).obj z) ≫ (α y z x).hom =
      (T.map ((b.hom.app x).app y)).app z ≫ (α y x z).hom ≫
        (T.obj y).map ((b.hom.app x).app z) := by
  intro T α
  obtain ⟨h₁, h₂⟩ : IsCocontinuousBilinear k T := R.isCocontinuousBilinear
  have n₁ {x x' : P} (f : x ⟶ x') (y z : P) :=
    Transport.assocApp_naturality₁ (R.associator hU) f y z
  have n₂ (x : P) {y y' : P} (g : y ⟶ y') (z : P) :=
    Transport.assocApp_naturality₂ (R.associator hU) x g z
  have n₃ (x y : P) {z z' : P} (h : z ⟶ z') :=
    Transport.assocApp_naturality₃ (R.associator hU) x y h
  have b₁ {x x' : P} (f : x ⟶ x') (y : P) : (T.map f).app y ≫ (b.hom.app x').app y =
      (b.hom.app x).app y ≫ (T.obj y).map f := congrArg (fun t => t.app y) (b.hom.naturality f)
  have b₂ (x : P) {y y' : P} (g : y ⟶ y') : (T.obj x).map g ≫ (b.hom.app x).app y' =
      (b.hom.app x).app y ≫ (T.map g).app x := (b.hom.app x).naturality g
  have sq (F : P ⥤ P) {a b c d : P} {f : a ⟶ b} {g : b ⟶ d} {f' : a ⟶ c} {g' : c ⟶ d}
      (h : f ≫ g = f' ≫ g') : F.map f ≫ F.map g = F.map f' ≫ F.map g' := ((CommSq.mk h).map F).w
  let l (x y z : P) := (α x y z).hom ≫ (b.hom.app x).app ((T.obj y).obj z) ≫ (α y z x).hom
  let r (x y z : P) := (T.map ((b.hom.app x).app y)).app z ≫ (α y x z).hom ≫
    (T.obj y).map ((b.hom.app x).app z)
  refine app_eq hU (F := T.flip.obj y ⋙ T.flip.obj z) (G := T.obj z ⋙ T.obj y)
    ((h₂ y).comp k (h₂ z)) ((h₁ z).comp k (h₁ y)) (l := fun x => l x y z) (r := fun x => r x y z)
    (fun f => Transport.square₃ (n₁ f y z) (b₁ f _) (n₃ y z f))
    (fun f => Transport.square₃ (sq (T.flip.obj z) (b₁ f y)) (n₂ y f z) (sq (T.obj y) (b₁ f z)))
    (fun X => ?_) x
  refine app_eq hU (F := T.obj (U.obj X) ⋙ T.flip.obj z) (G := T.flip.obj ((T.obj z).obj (U.obj X)))
    ((h₁ _).comp k (h₂ z)) (h₂ _) (l := fun y => l (U.obj X) y z) (r := fun y => r (U.obj X) y z)
    (fun g => Transport.square₃ (n₂ _ g z) (b₂ _ ((T.map g).app z)) (n₁ g z _))
    (fun g => Transport.square₃ (sq (T.flip.obj z) (b₂ _ g)) (n₁ g _ z)
      ((T.map g).naturality _).symm)
    (fun Y => ?_) y
  exact app_eq hU (F := T.obj ((T.obj (U.obj X)).obj (U.obj Y)))
    (G := T.flip.obj (U.obj X) ⋙ T.obj (U.obj Y)) (h₁ _) ((h₂ _).comp k (h₁ _))
    (l := fun z => l (U.obj X) (U.obj Y) z) (r := fun z => r (U.obj X) (U.obj Y) z)
    (fun h => Transport.square₃ (n₃ _ _ h) (b₂ _ ((T.obj _).map h)) (n₂ _ h _))
    (fun h => Transport.square₃ ((T.map _).naturality h) (n₃ _ _ h) (sq (T.obj _) (b₂ _ h)))
    (R.hexagon_image hU b hb X Y) z

end Hexagon

/-- The braiding of the tensor product. -/
noncomputable def braiding : R.tensor ≅ R.tensor.flip :=
  (R.exists_braiding hU).choose

/-- The braiding on the image of `U` is that of `W`. -/
theorem braiding_app (X Y : W) :
    ((R.braiding hU).hom.app (U.obj X)).app (U.obj Y) = (R.swapIso X Y).hom :=
  (R.exists_braiding hU).choose_spec X Y

/-- The braiding of the tensor category. -/
@[instance_reducible]
noncomputable def braidedCategory :
    letI := R.monoidalCategory hU
    BraidedCategory P :=
  letI := R.monoidalCategory hU
  { braiding := fun x y => ((R.braiding hU).app x).app y
    braiding_naturality_right := fun x _ _ g => ((R.braiding hU).hom.app x).naturality g
    braiding_naturality_left := fun f y =>
      congrArg (fun t => t.app y) ((R.braiding hU).hom.naturality f)
    hexagon_forward := R.hexagon hU _ (R.braiding_app hU)
    hexagon_reverse := fun x y z => by
      let b : R.tensor ≅ R.tensor.flip := ((flipFunctor P P P).mapIso (R.braiding hU)).symm
      have hb (X Y : W) : (b.hom.app (U.obj X)).app (U.obj Y) = (R.swapIso Y X).inv := by
        have : ((R.braiding hU).app (U.obj Y)).app (U.obj X) = R.swapIso Y X :=
          Iso.ext (R.braiding_app hU Y X)
        exact congrArg Iso.inv this
      have h := @hexagon k _ W _ _ P _ _ _ _ U R hU (reverseBraiding W) b (fun X Y => (hb X Y).trans
        (by simp only [swapIso, Iso.trans_inv, Iso.symm_inv, Category.assoc]; rfl)) z x y
      let β (x y : P) : x ⊗ y ≅ y ⊗ x := ((R.braiding hU).app x).app y
      have h' : α_ z x y ≪≫ (β (x ⊗ y) z).symm ≪≫ α_ x y z = whiskerRightIso (β x z).symm y ≪≫
          α_ x z y ≪≫ whiskerLeftIso x (β y z).symm := Iso.ext h
      simpa [β] using congrArg Iso.inv h' }

end FurtherNotions.KellyProduct.DenseTensor
