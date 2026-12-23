/-
A tensor category from a dense functor that is multiplicative for a functor of two variables.
-/
import Canon.Lemmas.BraidedDualizability.Dense.Transformations
import Canon.Lemmas.PrTensor.TensorTransport

/-!
# Tensor products given on a dense functor

Let `U : W ⥤ P` be a functor from a monoidal category to a locally presentable `k`-linear category,
dense for cocontinuous functors.

* `FurtherNotions.KellyProduct.DenseTensor k U`: a functor of two variables on `P`, cocontinuous and
  linear in each, with `(U X, U Y) ↦ U (X ⊗ Y)`.
* `FurtherNotions.KellyProduct.DenseTensor.monoidalCategory`, `isPrTensor`, `monoidal`: it makes `P` a
  tensor category for which `U` is monoidal.
-/

universe w v u

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability.TensDual

namespace FurtherNotions.KellyProduct

/-- A functor of two variables on `P`, cocontinuous and linear in each, whose values at the images
of two objects under `U` are the images of their tensor product. -/
structure DenseTensor (k : Type u) [Field k] {W : Type w} [Category.{v} W] [MonoidalCategory W]
    {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P] (U : W ⥤ P) where
  /-- The functor of two variables. -/
  tensor : P ⥤ P ⥤ P
  /-- It is cocontinuous and linear in each variable. -/
  isCocontinuousBilinear : IsCocontinuousBilinear k tensor
  /-- Its values at the images of two objects. -/
  iso (X Y : W) : (tensor.obj (U.obj X)).obj (U.obj Y) ≅ U.obj (X ⊗ Y)
  /-- The values are natural in the first variable. -/
  naturality {X X' : W} (f : X ⟶ X') (Y : W) :
    (tensor.map (U.map f)).app (U.obj Y) ≫ (iso X' Y).hom = (iso X Y).hom ≫ U.map (f ▷ Y)
  /-- The values are natural in the second variable. -/
  naturality' (X : W) {Y Y' : W} (g : Y ⟶ Y') :
    (tensor.obj (U.obj X)).map (U.map g) ≫ (iso X Y').hom = (iso X Y).hom ≫ U.map (X ◁ g)

namespace DenseTensor

variable {k : Type u} [Field k] {W : Type w} [Category.{v} W] [MonoidalCategory W]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P] [IsLocallyPresentable.{u} P]
  {U : W ⥤ P} (R : DenseTensor k U) (hU : IsCocontDense k U)

include hU

/-- The functor of two variables is associative, compatibly with the associator of `W`. -/
theorem exists_associator :
    ∃ φ : bifunctorComp₁₂ R.tensor R.tensor ≅ bifunctorComp₂₃ R.tensor R.tensor,
      ∀ X Y Z, (Transport.assocApp R.tensor φ (U.obj X) (U.obj Y) (U.obj Z)).hom =
        (Transport.assocIso R.tensor U R.iso X Y Z).hom :=
  hU.exists_natIso₃ hU hU
    (isCocontinuousTrilinear_bifunctorComp₁₂ R.isCocontinuousBilinear R.isCocontinuousBilinear)
    (isCocontinuousTrilinear_bifunctorComp₂₃ R.isCocontinuousBilinear R.isCocontinuousBilinear)
    (Transport.assocIso R.tensor U R.iso)
    (Transport.assocIso_naturality₁ R.tensor U R.iso R.naturality)
    (fun X _ _ g Z => Transport.assocIso_naturality₂ R.tensor U R.iso R.naturality R.naturality'
      X g Z)
    (fun X Y _ _ h => Transport.assocIso_naturality₃ R.tensor U R.iso R.naturality' X Y h)

/-- The image of the unit is a left unit. -/
theorem exists_leftUnitor :
    ∃ e : R.tensor.obj (U.obj (𝟙_ W)) ≅ 𝟭 P,
      ∀ X, e.hom.app (U.obj X) = (R.iso (𝟙_ W) X).hom ≫ U.map (λ_ X).hom :=
  hU.exists_natIso (R.isCocontinuousBilinear.1 _) (isCocontinuousLinear_id k)
    (fun X => R.iso (𝟙_ W) X ≪≫ U.mapIso (λ_ X))
    (fun {_ _} g => Transport.square₂ (R.naturality' (𝟙_ W) g)
      ((U.map_comp _ _).symm.trans
        ((congrArg U.map (leftUnitor_naturality g)).trans (U.map_comp _ _))))

/-- The image of the unit is a right unit. -/
theorem exists_rightUnitor :
    ∃ e : R.tensor.flip.obj (U.obj (𝟙_ W)) ≅ 𝟭 P,
      ∀ X, e.hom.app (U.obj X) = (R.iso X (𝟙_ W)).hom ≫ U.map (ρ_ X).hom :=
  hU.exists_natIso (R.isCocontinuousBilinear.2 _) (isCocontinuousLinear_id k)
    (fun X => R.iso X (𝟙_ W) ≪≫ U.mapIso (ρ_ X))
    (fun {_ _} g => Transport.square₂ (R.naturality g (𝟙_ W))
      ((U.map_comp _ _).symm.trans
        ((congrArg U.map (rightUnitor_naturality g)).trans (U.map_comp _ _))))

/-- The associativity isomorphism of the tensor product. -/
noncomputable def associator :
    bifunctorComp₁₂ R.tensor R.tensor ≅ bifunctorComp₂₃ R.tensor R.tensor :=
  (R.exists_associator hU).choose

/-- The associativity isomorphism on the image of `U` is that of `W`. -/
theorem associator_app (X Y Z : W) :
    (Transport.assocApp R.tensor (R.associator hU) (U.obj X) (U.obj Y) (U.obj Z)).hom =
      (Transport.assocIso R.tensor U R.iso X Y Z).hom :=
  (R.exists_associator hU).choose_spec X Y Z

/-- The left unit isomorphism of the tensor product. -/
noncomputable def leftUnitor : R.tensor.obj (U.obj (𝟙_ W)) ≅ 𝟭 P :=
  (R.exists_leftUnitor hU).choose

/-- The left unit isomorphism on the image of `U` is that of `W`. -/
theorem leftUnitor_app (X : W) :
    (R.leftUnitor hU).hom.app (U.obj X) = (R.iso (𝟙_ W) X).hom ≫ U.map (λ_ X).hom :=
  (R.exists_leftUnitor hU).choose_spec X

/-- The right unit isomorphism of the tensor product. -/
noncomputable def rightUnitor : R.tensor.flip.obj (U.obj (𝟙_ W)) ≅ 𝟭 P :=
  (R.exists_rightUnitor hU).choose

/-- The right unit isomorphism on the image of `U` is that of `W`. -/
theorem rightUnitor_app (X : W) :
    (R.rightUnitor hU).hom.app (U.obj X) = (R.iso X (𝟙_ W)).hom ≫ U.map (ρ_ X).hom :=
  (R.exists_rightUnitor hU).choose_spec X

omit [MonoidalCategory W] R in
/-- Transformations of cocontinuous linear functors that agree on the image of `U` agree. -/
theorem app_eq {F G : P ⥤ P} (hF : IsCocontinuousLinear k F) (hG : IsCocontinuousLinear k G)
    {l r : ∀ p, F.obj p ⟶ G.obj p} (hl : ∀ {p q : P} (f : p ⟶ q), F.map f ≫ l q = l p ≫ G.map f)
    (hr : ∀ {p q : P} (f : p ⟶ q), F.map f ≫ r q = r p ≫ G.map f)
    (h : ∀ X, l (U.obj X) = r (U.obj X)) (p : P) : l p = r p :=
  congrArg (fun t => t.app p) (hU.natTrans_ext hF hG (γ := ⟨l, fun _ _ => hl⟩)
    (γ' := ⟨r, fun _ _ => hr⟩) h)

/-- The associativity isomorphism satisfies the pentagon. -/
theorem pentagon (w x y z : P) :
    let T := R.tensor
    let α := Transport.assocApp T (R.associator hU)
    (T.map (α w x y).hom).app z ≫ (α w ((T.obj x).obj y) z).hom ≫ (T.obj w).map (α x y z).hom =
      (α ((T.obj w).obj x) y z).hom ≫ (α w x ((T.obj y).obj z)).hom := by
  intro T α
  obtain ⟨h₁, h₂⟩ : IsCocontinuousBilinear k T := R.isCocontinuousBilinear
  have n₁ {x x' : P} (f : x ⟶ x') (y z : P) :=
    Transport.assocApp_naturality₁ (R.associator hU) f y z
  have n₂ (x : P) {y y' : P} (g : y ⟶ y') (z : P) :=
    Transport.assocApp_naturality₂ (R.associator hU) x g z
  have n₃ (x y : P) {z z' : P} (h : z ⟶ z') :=
    Transport.assocApp_naturality₃ (R.associator hU) x y h
  let l (w x y z : P) := (T.map (α w x y).hom).app z ≫ (α w ((T.obj x).obj y) z).hom ≫
    (T.obj w).map (α x y z).hom
  let r (w x y z : P) := (α ((T.obj w).obj x) y z).hom ≫ (α w x ((T.obj y).obj z)).hom
  have sq (F : P ⥤ P) {a b c d : P} {f : a ⟶ b} {g : b ⟶ d} {f' : a ⟶ c} {g' : c ⟶ d}
      (h : f ≫ g = f' ≫ g') : F.map f ≫ F.map g = F.map f' ≫ F.map g' := ((CommSq.mk h).map F).w
  refine app_eq hU (F := T.flip.obj x ⋙ T.flip.obj y ⋙ T.flip.obj z)
    (G := T.flip.obj ((T.obj x).obj ((T.obj y).obj z)))
    ((h₂ x).comp k ((h₂ y).comp k (h₂ z))) (h₂ _) (l := fun w => l w x y z)
    (r := fun w => r w x y z)
    (fun f => Transport.square₃ (sq (T.flip.obj z) (n₁ f x y)) (n₁ f _ z)
      ((T.map f).naturality _).symm)
    (fun f => Transport.square₂ (n₁ ((T.map f).app x) y z) (n₁ f x _)) (fun A => ?_) w
  refine app_eq hU (F := T.obj (U.obj A) ⋙ T.flip.obj y ⋙ T.flip.obj z)
    (G := T.flip.obj ((T.obj y).obj z) ⋙ T.obj (U.obj A))
    ((h₁ _).comp k ((h₂ y).comp k (h₂ z))) ((h₂ _).comp k (h₁ _)) (l := fun x => l (U.obj A) x y z)
    (r := fun x => r (U.obj A) x y z)
    (fun f => Transport.square₃ (sq (T.flip.obj z) (n₂ _ f y)) (n₂ _ ((T.map f).app y) z)
      (sq (T.obj _) (n₁ f y z)))
    (fun f => Transport.square₂ (n₁ ((T.obj _).map f) y z) (n₂ _ f _)) (fun B => ?_) x
  refine app_eq hU (F := T.obj ((T.obj (U.obj A)).obj (U.obj B)) ⋙ T.flip.obj z)
    (G := T.flip.obj z ⋙ T.obj (U.obj B) ⋙ T.obj (U.obj A))
    ((h₁ _).comp k (h₂ z)) ((h₂ _).comp k ((h₁ _).comp k (h₁ _)))
    (l := fun y => l (U.obj A) (U.obj B) y z) (r := fun y => r (U.obj A) (U.obj B) y z)
    (fun f => Transport.square₃ (sq (T.flip.obj z) (n₃ _ _ f)) (n₂ _ ((T.obj _).map f) z)
      (sq (T.obj _) (n₂ _ f z)))
    (fun f => Transport.square₂ (n₂ _ f z) (n₃ _ _ ((T.map f).app z))) (fun C => ?_) y
  exact app_eq hU (F := T.obj ((T.obj ((T.obj (U.obj A)).obj (U.obj B))).obj (U.obj C)))
    (G := T.obj (U.obj C) ⋙ T.obj (U.obj B) ⋙ T.obj (U.obj A))
    (h₁ _) ((h₁ _).comp k ((h₁ _).comp k (h₁ _)))
    (l := fun z => l (U.obj A) (U.obj B) (U.obj C) z)
    (r := fun z => r (U.obj A) (U.obj B) (U.obj C) z)
    (fun f => Transport.square₃ ((T.map _).naturality f) (n₃ _ _ f) (sq (T.obj _) (n₃ _ _ f)))
    (fun f => Transport.square₂ (n₃ _ _ f) (n₃ _ _ ((T.obj _).map f)))
    (Transport.pentagon T U R.iso R.naturality R.naturality' (R.associator hU)
      (R.associator_app hU) A B C) z

/-- The unit isomorphisms satisfy the triangle. -/
theorem triangle (x y : P) :
    let T := R.tensor
    (Transport.assocApp T (R.associator hU) x (U.obj (𝟙_ W)) y).hom ≫
        (T.obj x).map ((R.leftUnitor hU).hom.app y) =
      (T.map ((R.rightUnitor hU).hom.app x)).app y := by
  intro T
  obtain ⟨h₁, h₂⟩ : IsCocontinuousBilinear k T := R.isCocontinuousBilinear
  let l (x y : P) := (Transport.assocApp T (R.associator hU) x (U.obj (𝟙_ W)) y).hom ≫
    (T.obj x).map ((R.leftUnitor hU).hom.app y)
  let r (x y : P) := (T.map ((R.rightUnitor hU).hom.app x)).app y
  have sq (F : P ⥤ P) {a b c d : P} {f : a ⟶ b} {g : b ⟶ d} {f' : a ⟶ c} {g' : c ⟶ d}
      (h : f ≫ g = f' ≫ g') : F.map f ≫ F.map g = F.map f' ≫ F.map g' := ((CommSq.mk h).map F).w
  refine app_eq hU (F := T.flip.obj (U.obj (𝟙_ W)) ⋙ T.flip.obj y) (G := T.flip.obj y)
    ((h₂ _).comp k (h₂ y)) (h₂ y) (l := fun x => l x y) (r := fun x => r x y)
    (fun f => Transport.square₂ (Transport.assocApp_naturality₁ (R.associator hU) f _ _)
      ((T.map f).naturality _).symm)
    (fun f => sq (T.flip.obj y) ((R.rightUnitor hU).hom.naturality f)) (fun A => ?_) x
  exact app_eq hU (F := T.obj ((T.obj (U.obj A)).obj (U.obj (𝟙_ W)))) (G := T.obj (U.obj A))
    (h₁ _) (h₁ _) (l := fun y => l (U.obj A) y) (r := fun y => r (U.obj A) y)
    (fun f => Transport.square₂ (Transport.assocApp_naturality₃ (R.associator hU) _ _ f)
      (sq (T.obj _) ((R.leftUnitor hU).hom.naturality f)))
    (fun f => (T.map _).naturality f)
    (fun B => Transport.triangle T U R.iso R.naturality R.naturality' (R.associator hU)
      (R.associator_app hU) (fun q => (R.leftUnitor hU).app q)
      (fun q => (R.rightUnitor hU).app q) (R.leftUnitor_app hU) (R.rightUnitor_app hU) A B) y

/-- The monoidal structure on `P`, with the image of the unit as unit. -/
@[instance_reducible]
noncomputable def monoidalCategory : MonoidalCategory P :=
  letI : MonoidalCategoryStruct P :=
    { tensorObj := fun x y => (R.tensor.obj x).obj y
      whiskerLeft := fun x _ _ g => (R.tensor.obj x).map g
      whiskerRight := fun f y => (R.tensor.map f).app y
      tensorUnit := U.obj (𝟙_ W)
      associator := Transport.assocApp R.tensor (R.associator hU)
      leftUnitor := fun x => (R.leftUnitor hU).app x
      rightUnitor := fun x => (R.rightUnitor hU).app x }
  { id_tensorHom_id := fun X Y => by
      change (R.tensor.map (𝟙 X)).app Y ≫ (R.tensor.obj X).map (𝟙 Y) = 𝟙 _
      simp
    tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => by
      change ((R.tensor.map f₁).app _ ≫ (R.tensor.obj _).map f₂) ≫
          (R.tensor.map g₁).app _ ≫ (R.tensor.obj _).map g₂ =
        (R.tensor.map (f₁ ≫ g₁)).app _ ≫ (R.tensor.obj _).map (f₂ ≫ g₂)
      simp
    whiskerLeft_id := fun X Y => (R.tensor.obj X).map_id Y
    id_whiskerRight := fun X Y => congrArg (fun t => t.app Y) (R.tensor.map_id X)
    associator_naturality := fun f₁ f₂ f₃ => by
      change ((R.tensor.map ((R.tensor.map f₁).app _ ≫ (R.tensor.obj _).map f₂)).app _ ≫
          (R.tensor.obj _).map f₃) ≫ (Transport.assocApp R.tensor (R.associator hU) _ _ _).hom =
        (Transport.assocApp R.tensor (R.associator hU) _ _ _).hom ≫
          (R.tensor.map f₁).app _ ≫
            (R.tensor.obj _).map ((R.tensor.map f₂).app _ ≫ (R.tensor.obj _).map f₃)
      rw [Functor.map_comp, NatTrans.comp_app, Category.assoc, Category.assoc,
        Transport.assocApp_naturality₃, Transport.assocApp_naturality₂_assoc,
        Transport.assocApp_naturality₁_assoc, Functor.map_comp]
    leftUnitor_naturality := fun f => (R.leftUnitor hU).hom.naturality f
    rightUnitor_naturality := fun f => (R.rightUnitor hU).hom.naturality f
    pentagon := R.pentagon hU
    triangle := R.triangle hU }

/-- The monoidal structure is that of a tensor category in the presentable setting. -/
theorem isPrTensor :
    letI := R.monoidalCategory hU
    IsPrTensor k P := by
  let := R.monoidalCategory hU
  obtain ⟨h₁, h₂⟩ := R.isCocontinuousBilinear
  have : MonoidalPreadditive P :=
    { whiskerLeft_zero := fun {X _ _} => have := (h₁ X).1; (R.tensor.obj X).map_zero _ _
      zero_whiskerRight := fun {X _ _} => have := (h₂ X).1; (R.tensor.flip.obj X).map_zero _ _
      whiskerLeft_add := fun {X _ _} _ _ => (h₁ X).1.map_add
      add_whiskerRight := fun {X _ _} _ _ => (h₂ X).1.map_add }
  exact
    { locallyPresentable := ‹_›
      monoidalPreadditiveB := this
      monoidalLinear :=
        { whiskerLeft_smul := fun X _ _ r f => (h₁ X).2.1.map_smul f r
          smul_whiskerRight := fun r _ _ f X => (h₂ X).2.1.map_smul f r }
      preservesColimits_tensorLeft := fun x => (h₁ x).2.2
      preservesColimits_tensorRight := fun x => (h₂ x).2.2 }

/-- The functor `U` is monoidal. -/
@[instance_reducible]
noncomputable def monoidal :
    letI := R.monoidalCategory hU
    U.Monoidal :=
  letI := R.monoidalCategory hU
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := R.iso
      μIso_hom_natural_left := R.naturality
      μIso_hom_natural_right := fun X g => R.naturality' X g
      associativity := fun X Y Z => (Transport.assocApp_comp_rightWay R.tensor U R.iso
        (R.associator hU) (R.associator_app hU) X Y Z).symm
      left_unitality := fun X => (R.leftUnitor_app hU X).trans (by
        rw [Iso.refl_hom, id_whiskerRight, Category.id_comp])
      right_unitality := fun X => (R.rightUnitor_app hU X).trans (by
        rw [Iso.refl_hom, whiskerLeft_id, Category.id_comp]) }

end DenseTensor

end FurtherNotions.KellyProduct
