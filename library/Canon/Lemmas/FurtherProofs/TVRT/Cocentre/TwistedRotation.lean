/-
Twisted half-braidings and rotations of the morphisms out of an object.
-/
import Canon.Lemmas.FurtherProofs.TVRT.Cocentre.BalancedRotation
import Canon.Lemmas.Pivotal.DualFamily
import Canon.Lemmas.FieldTheoryResults.TVRT.CocentreInduced

/-!
# Twisted half-braidings as rotations

Let `x` be an object of a rigid monoidal category. By duality a twisted half-braiding of `x`, that
is, a natural and multiplicative family of isomorphisms `x ⊗ d ≅ dᘁᘁ ⊗ x`, is the same as a rotation
of the morphisms out of `x`: natural bijections `Hom (x, u ⊗ y) ≃ Hom (x, y ⊗ u)` that move a tensor
product by moving its factors.

* `FurtherProofs.TVRT.HomRotation`: rotations of the morphisms out of an object.
* `FurtherProofs.TVRT.HomRotation.toCocentre`: the twisted half-braiding of a rotation.
* `FurtherProofs.TVRT.HomRotation.ofCocentre`: the rotation of a twisted half-braiding.
* `FurtherProofs.TVRT.HomRotation.ofCocentre_twist`: the twisted half-braiding is recovered.
-/

namespace FurtherProofs.TVRT

open CategoryTheory MonoidalCategory TensorCat Pivotal

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Bend

variable {x y d d' u u' w w' : C} [ExactPairing d u] [ExactPairing d' u'] [ExactPairing u w]
  [ExactPairing u' w']

/-- Transposes on the left commute with mates. -/
theorem tensorLeftHomEquiv_mate (f : u' ⟶ u) (g : w' ⊗ x ⟶ y) :
    tensorLeftHomEquiv x u' w' y g ≫ f ▷ y =
      tensorLeftHomEquiv x u w y (rightMate u' w' u w f ▷ x ≫ g) := by
  have h := coevaluation_rightMate u' w' u w f
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk]
  calc
    _ = 𝟙 _ ⊗≫ η_ u' w' ▷ x ⊗≫ (u' ◁ g ≫ f ▷ y) := by monoidal
    _ = 𝟙 _ ⊗≫ (η_ u' w' ≫ f ▷ w') ▷ x ⊗≫ u ◁ g := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [← h]
      monoidal

/-- Transposes on the right commute with mates. -/
theorem tensorRightHomEquiv_mate (f : d ⟶ d') (g : x ⊗ d' ⟶ y) :
    tensorRightHomEquiv x d' u' y g ≫ y ◁ rightMate d u d' u' f =
      tensorRightHomEquiv x d u y (x ◁ f ≫ g) := by
  have h := coevaluation_rightMate d u d' u' f
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk]
  calc
    _ = 𝟙 _ ⊗≫ x ◁ η_ d' u' ⊗≫ (g ▷ u' ≫ y ◁ rightMate d u d' u' f) := by monoidal
    _ = 𝟙 _ ⊗≫ x ◁ (η_ d' u' ≫ d' ◁ rightMate d u d' u' f) ⊗≫ g ▷ u := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [h]
      monoidal

/-- The transpose on the left along a tensor product. -/
theorem tensorLeftHomEquiv_tensor' (g : (w ⊗ w') ⊗ x ⟶ y) :
    tensorLeftHomEquiv x (u' ⊗ u) (w ⊗ w') y g ≫ (α_ u' u y).hom =
      tensorLeftHomEquiv x u' w' (u ⊗ y)
        (tensorLeftHomEquiv (w' ⊗ x) u w y ((α_ w w' x).inv ≫ g)) := by
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk, ExactPairing.tensor_coevaluation]
  monoidal

/-- The transpose on the right along a tensor product. -/
theorem tensorRightHomEquiv_tensor' (g : (x ⊗ d) ⊗ d' ⟶ y) :
    tensorRightHomEquiv x d u (y ⊗ u') (tensorRightHomEquiv (x ⊗ d) d' u' y g) ≫
        (α_ y u' u).hom =
      tensorRightHomEquiv x (d ⊗ d') (u' ⊗ u) y ((α_ x d d').inv ≫ g) := by
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, ExactPairing.tensor_coevaluation]
  monoidal

/-- Transposes on the left and on the right commute. -/
theorem tensorRightHomEquiv_tensorLeftHomEquiv (g : w ⊗ (x ⊗ d') ⟶ y) :
    tensorRightHomEquiv x d' u' (u ⊗ y) (tensorLeftHomEquiv (x ⊗ d') u w y g) ≫
        (α_ u y u').hom =
      tensorLeftHomEquiv x u w (y ⊗ u')
        (tensorRightHomEquiv (w ⊗ x) d' u' y ((α_ w x d').hom ≫ g)) := by
  simp only [tensorLeftHomEquiv, tensorRightHomEquiv, Equiv.coe_fn_mk]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (x ◁ η_ d' u') ≫ η_ u w ▷ (x ⊗ (d' ⊗ u'))) ⊗≫ u ◁ (g ▷ u') ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ u w ▷ (x ⊗ 𝟙_ C) ≫ (u ⊗ w) ◁ (x ◁ η_ d' u')) ⊗≫ u ◁ (g ▷ u') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by monoidal

/-- Transposes on the left are natural in the object out of which they go. -/
theorem comp_tensorLeftHomEquiv {x' : C} (f : x' ⟶ x) (g : w ⊗ x ⟶ y) :
    f ≫ tensorLeftHomEquiv x u w y g = tensorLeftHomEquiv x' u w y (w ◁ f ≫ g) := by
  rw [← Equiv.symm_apply_eq, tensorLeftHomEquiv_symm_naturality, Equiv.symm_apply_apply]

/-- Transposes on the right are natural in the object out of which they go. -/
theorem comp_tensorRightHomEquiv {x' : C} (f : x' ⟶ x) (g : x ⊗ d ⟶ y) :
    f ≫ tensorRightHomEquiv x d u y g = tensorRightHomEquiv x' d u y (f ▷ d ≫ g) := by
  rw [← Equiv.symm_apply_eq, tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply]

end Bend

/-- Bijections `Hom (x, u ⊗ y) ≃ Hom (x, y ⊗ u)`, natural in `u` and `y`, that move a tensor product
`u ⊗ v` past `y` by moving `u` and then `v`. -/
structure HomRotation (x : C) where
  /-- The bijection `Hom (x, u ⊗ y) ≃ Hom (x, y ⊗ u)`. -/
  equiv (u y : C) : (x ⟶ u ⊗ y) ≃ (x ⟶ y ⊗ u)
  natural_left {u u' : C} (f : u ⟶ u') (y : C) (a : x ⟶ u ⊗ y) :
    equiv u' y (a ≫ f ▷ y) = equiv u y a ≫ y ◁ f
  natural_right (u : C) {y y' : C} (g : y ⟶ y') (a : x ⟶ u ⊗ y) :
    equiv u y' (a ≫ u ◁ g) = equiv u y a ≫ g ▷ u
  tensor (u v y : C) (a : x ⟶ (u ⊗ v) ⊗ y) : equiv (u ⊗ v) y a =
    equiv v (y ⊗ u) (equiv u (v ⊗ y) (a ≫ (α_ u v y).hom) ≫ (α_ v y u).hom) ≫ (α_ y u v).hom

namespace HomRotation

variable {x : C} (r : HomRotation x)

/-- The inverse bijections are natural in the object that is passed. -/
theorem symm_natural_right (u : C) {y y' : C} (g : y ⟶ y') (a : x ⟶ y ⊗ u) :
    (r.equiv u y').symm (a ≫ g ▷ u) = (r.equiv u y).symm a ≫ u ◁ g := by
  rw [Equiv.symm_apply_eq, r.natural_right, Equiv.apply_symm_apply]

variable (d u w : C) [ExactPairing d u] [ExactPairing u w]

/-- The morphism `x ⊗ d ⟶ w ⊗ x` given by a rotation of the morphisms out of `x`, for an object `d`
with right dual `u` and double right dual `w`. -/
def twistHom : x ⊗ d ⟶ w ⊗ x :=
  (tensorRightHomEquiv x d u (w ⊗ x)).symm
    (r.equiv u (w ⊗ x) (tensorLeftHomEquiv x u w (w ⊗ x) (𝟙 _)))

/-- The morphism `w ⊗ x ⟶ x ⊗ d` given by the inverse bijections. -/
def twistInv : w ⊗ x ⟶ x ⊗ d :=
  (tensorLeftHomEquiv x u w (x ⊗ d)).symm
    ((r.equiv u (x ⊗ d)).symm (tensorRightHomEquiv x d u (x ⊗ d) (𝟙 _)))

/-- The rotation turns transposes on the left into transposes on the right. -/
theorem equiv_tensorLeftHomEquiv {y : C} (g : w ⊗ x ⟶ y) :
    r.equiv u y (tensorLeftHomEquiv x u w y g) =
      tensorRightHomEquiv x d u y (r.twistHom d u w ≫ g) := by
  have h : tensorLeftHomEquiv x u w y g = tensorLeftHomEquiv x u w (w ⊗ x) (𝟙 _) ≫ u ◁ g := by
    rw [← tensorLeftHomEquiv_naturality, Category.id_comp]
  rw [h, r.natural_right, tensorRightHomEquiv_naturality, twistHom, Equiv.apply_symm_apply]

/-- The inverse bijections turn transposes on the right into transposes on the left. -/
theorem equiv_symm_tensorRightHomEquiv {y : C} (g : x ⊗ d ⟶ y) :
    (r.equiv u y).symm (tensorRightHomEquiv x d u y g) =
      tensorLeftHomEquiv x u w y (r.twistInv d u w ≫ g) := by
  have h : tensorRightHomEquiv x d u y g = tensorRightHomEquiv x d u (x ⊗ d) (𝟙 _) ≫ g ▷ u := by
    rw [← tensorRightHomEquiv_naturality, Category.id_comp]
  rw [h, r.symm_natural_right, tensorLeftHomEquiv_naturality, twistInv, Equiv.apply_symm_apply]

/-- The isomorphism `x ⊗ d ≅ w ⊗ x` given by a rotation of the morphisms out of `x`, for an object
`d` with right dual `u` and double right dual `w`. -/
def twist : x ⊗ d ≅ w ⊗ x where
  hom := r.twistHom d u w
  inv := r.twistInv d u w
  hom_inv_id := by
    apply (tensorRightHomEquiv x d u (x ⊗ d)).injective
    rw [← r.equiv_tensorLeftHomEquiv, twistInv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  inv_hom_id := by
    apply (tensorLeftHomEquiv x u w (w ⊗ x)).injective
    rw [← r.equiv_symm_tensorRightHomEquiv, twistHom, Equiv.apply_symm_apply,
      Equiv.symm_apply_apply]

variable {d u w} in
/-- The isomorphisms given by a rotation are natural, for any choice of duals. -/
theorem twist_natural {d' u' w' : C} [ExactPairing d' u'] [ExactPairing u' w'] (f : d ⟶ d') :
    x ◁ f ≫ (r.twist d' u' w').hom =
      (r.twist d u w).hom ≫ doubleMate d u w d' u' w' f ▷ x := by
  apply (tensorRightHomEquiv x d u (w' ⊗ x)).injective
  change _ = tensorRightHomEquiv x d u (w' ⊗ x) (r.twistHom d u w ≫ _)
  rw [← r.equiv_tensorLeftHomEquiv, ← tensorRightHomEquiv_mate (u' := u')]
  have h := tensorLeftHomEquiv_mate (x := x) (u := u) (w := w) (u' := u') (w' := w')
    (rightMate d u d' u' f) (𝟙 (w' ⊗ x))
  rw [Category.comp_id] at h
  change _ = r.equiv u (w' ⊗ x) (tensorLeftHomEquiv x u w (w' ⊗ x)
    (rightMate u' w' u w (rightMate d u d' u' f) ▷ x))
  rw [← h, r.natural_left, r.equiv_tensorLeftHomEquiv d' u' w', Category.comp_id]
  rfl

/-- The isomorphism given by a rotation at a tensor product, for the tensor product duals. -/
theorem twist_tensor (d' u' w' : C) [ExactPairing d' u'] [ExactPairing u' w'] :
    (r.twist (d ⊗ d') (u' ⊗ u) (w ⊗ w')).hom =
      (α_ x d d').inv ≫ (r.twist d u w).hom ▷ d' ≫ (α_ w x d').hom ≫
        w ◁ (r.twist d' u' w').hom ≫ (α_ w w' x).inv := by
  apply (tensorRightHomEquiv x (d ⊗ d') (u' ⊗ u) ((w ⊗ w') ⊗ x)).injective
  have h := r.equiv_tensorLeftHomEquiv (d ⊗ d') (u' ⊗ u) (w ⊗ w') (𝟙 ((w ⊗ w') ⊗ x))
  rw [Category.comp_id] at h
  refine h.symm.trans ?_
  rw [r.tensor, tensorLeftHomEquiv_tensor', r.equiv_tensorLeftHomEquiv d', comp_tensorLeftHomEquiv,
    tensorRightHomEquiv_tensorLeftHomEquiv, r.equiv_tensorLeftHomEquiv d, comp_tensorRightHomEquiv,
    tensorRightHomEquiv_tensor', Category.comp_id]
  rfl

/-- A morphism `f : x ⟶ x'` commutes with rotations of the morphisms out of `x` and out of `x'`. -/
def IsHom {x x' : C} (r : HomRotation x) (r' : HomRotation x') (f : x ⟶ x') : Prop :=
  ∀ (u y : C) (a : x' ⟶ u ⊗ y), r.equiv u y (f ≫ a) = f ≫ r'.equiv u y a

/-- A morphism that commutes with rotations commutes with the isomorphisms `x ⊗ d ≅ w ⊗ x`. -/
theorem IsHom.twist {x x' : C} {r : HomRotation x} {r' : HomRotation x'} {f : x ⟶ x'}
    (hf : IsHom r r' f) (d u w : C) [ExactPairing d u] [ExactPairing u w] :
    f ▷ d ≫ (r'.twist d u w).hom = (r.twist d u w).hom ≫ w ◁ f := by
  apply (tensorRightHomEquiv x d u (w ⊗ x')).injective
  change _ = tensorRightHomEquiv x d u (w ⊗ x') (r.twistHom d u w ≫ w ◁ f)
  have h := r'.equiv_tensorLeftHomEquiv d u w (𝟙 (w ⊗ x'))
  rw [Category.comp_id] at h
  rw [← r.equiv_tensorLeftHomEquiv, ← comp_tensorRightHomEquiv]
  change f ≫ tensorRightHomEquiv x' d u (w ⊗ x') (r'.twistHom d u w) = _
  rw [← h, ← hf, comp_tensorLeftHomEquiv, Category.comp_id]

/-- A morphism commutes with rotations when it commutes with the isomorphisms `x ⊗ d ≅ w ⊗ x` for
one choice of duals. -/
theorem isHom_of_twist {x x' : C} {r : HomRotation x} {r' : HomRotation x'} {f : x ⟶ x'}
    (hf : ∀ u : C, ∃ (d w : C) (_ : ExactPairing d u) (_ : ExactPairing u w),
      f ▷ d ≫ (r'.twist d u w).hom = (r.twist d u w).hom ≫ w ◁ f) : IsHom r r' f := by
  intro u y a
  obtain ⟨d, w, _, _, h⟩ := hf u
  obtain ⟨g, rfl⟩ := (tensorLeftHomEquiv x' u w y).surjective a
  rw [comp_tensorLeftHomEquiv, r.equiv_tensorLeftHomEquiv d u w,
    r'.equiv_tensorLeftHomEquiv d u w, comp_tensorRightHomEquiv]
  change f ▷ d ≫ r'.twistHom d u w = r.twistHom d u w ≫ w ◁ f at h
  rw [reassoc_of% h]

/-- The object of the cocentre given by a rotation of the morphisms out of an object. -/
def toCocentre [RightRigidCategory C] {x : C} (r : HomRotation x) : DrinfeldCocenter.ofRigid C :=
  FieldTheoryResults.TVRT.ofMultiplicative x (fun U => r.twist U (Uᘁ : C) ((Uᘁ : C)ᘁ : C))
    (fun f => r.twist_natural f)
    (fun U V => by
      have h := r.twist_natural (d := U ⊗ V) (u := (Vᘁ : C) ⊗ (Uᘁ : C))
        (w := ((Uᘁ : C)ᘁ : C) ⊗ ((Vᘁ : C)ᘁ : C)) (u' := ((U ⊗ V)ᘁ : C))
        (w' := (((U ⊗ V)ᘁ : C)ᘁ : C)) (𝟙 (U ⊗ V))
      rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
      rw [h, r.twist_tensor, inv_doubleDualTensorHom_eq_doubleMate]
      simp only [Category.assoc])

end HomRotation

section Cocentre

open DrinfeldCocenter (forget halfBraiding)

variable [RightRigidCategory C] (X : DrinfeldCocenter.ofRigid C)

/-- The twisted half-braiding of an object `x` of the cocentre for an object `d` with any right dual
`u` and any double right dual `w`: the isomorphism `x ⊗ d ≅ w ⊗ x`. -/
def bent (d u w : C) [ExactPairing d u] [ExactPairing u w] :
    (forget C).obj X ⊗ d ≅ w ⊗ (forget C).obj X :=
  halfBraiding X d ≪≫ whiskerRightIso
    { hom := doubleMate d (dᘁ : C) ((dᘁ : C)ᘁ : C) d u w (𝟙 d)
      inv := doubleMate d u w d (dᘁ : C) ((dᘁ : C)ᘁ : C) (𝟙 d)
      hom_inv_id := by rw [← doubleMate_comp, Category.comp_id, doubleMate_id]
      inv_hom_id := by rw [← doubleMate_comp, Category.comp_id, doubleMate_id] }
    ((forget C).obj X)

/-- The twisted half-braidings for any duals are natural. -/
theorem bent_natural {d u w d' u' w' : C} [ExactPairing d u] [ExactPairing u w]
    [ExactPairing d' u'] [ExactPairing u' w'] (f : d ⟶ d') :
    (forget C).obj X ◁ f ≫ (bent X d' u' w').hom =
      (bent X d u w).hom ≫ doubleMate d u w d' u' w' f ▷ (forget C).obj X := by
  have h₁ : (fᘁ)ᘁ ≫ doubleMate d' (d'ᘁ : C) ((d'ᘁ : C)ᘁ : C) d' u' w' (𝟙 d') =
      doubleMate d (dᘁ : C) ((dᘁ : C)ᘁ : C) d u w (𝟙 d) ≫ doubleMate d u w d' u' w' f := by
    rw [← doubleMate_chosen, ← doubleMate_comp, ← doubleMate_comp, Category.comp_id,
      Category.id_comp]
  simp only [bent, Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [FieldTheoryResults.TVRT.halfBraiding_natural_assoc, ← comp_whiskerRight, h₁, comp_whiskerRight]

/-- The twisted half-braiding at a tensor product, for the tensor product duals. -/
theorem bent_tensor (d u w d' u' w' : C) [ExactPairing d u] [ExactPairing u w]
    [ExactPairing d' u'] [ExactPairing u' w'] :
    (bent X (d ⊗ d') (u' ⊗ u) (w ⊗ w')).hom =
      (α_ _ d d').inv ≫ (bent X d u w).hom ▷ d' ≫ (α_ w _ d').hom ≫
        w ◁ (bent X d' u' w').hom ≫ (α_ w w' _).inv := by
  have h₁ : inv (doubleDualTensorHom d d') ≫ doubleMate (d ⊗ d') ((d ⊗ d')ᘁ : C)
      (((d ⊗ d')ᘁ : C)ᘁ : C) (d ⊗ d') (u' ⊗ u) (w ⊗ w') (𝟙 (d ⊗ d')) =
        doubleMate d (dᘁ : C) ((dᘁ : C)ᘁ : C) d u w (𝟙 d) ⊗ₘ
          doubleMate d' (d'ᘁ : C) ((d'ᘁ : C)ᘁ : C) d' u' w' (𝟙 d') := by
    rw [inv_doubleDualTensorHom_eq_doubleMate, ← doubleMate_comp, Category.comp_id,
      ← doubleMate_tensorHom, id_tensorHom_id]
  simp only [bent, Iso.trans_hom, whiskerRightIso_hom, Category.assoc,
    FieldTheoryResults.TVRT.halfBraiding_mul]
  rw [← comp_whiskerRight, h₁]
  generalize doubleMate d (dᘁ : C) ((dᘁ : C)ᘁ : C) d u w (𝟙 d) = p
  generalize doubleMate d' (d'ᘁ : C) ((d'ᘁ : C)ᘁ : C) d' u' w' (𝟙 d') = p'
  rw [MonoidalCategory.tensorHom_def, comp_whiskerRight, ← associator_inv_naturality_left_assoc,
    whisker_exchange_assoc]
  monoidal

/-- The bijection `Hom (x, u ⊗ y) ≃ Hom (x, y ⊗ u)` that the twisted half-braiding of an object `x`
of the cocentre gives, for a left dual `d` and a right dual `w` of `u`. -/
def bend (d u w y : C) [ExactPairing d u] [ExactPairing u w] :
    ((forget C).obj X ⟶ u ⊗ y) ≃ ((forget C).obj X ⟶ y ⊗ u) :=
  (tensorLeftHomEquiv _ u w y).symm.trans
    ((bent X d u w).symm.homFromEquiv.trans (tensorRightHomEquiv _ d u y))

/-- The bijections turn transposes on the left into transposes on the right. -/
theorem bend_tensorLeftHomEquiv (d u w : C) [ExactPairing d u] [ExactPairing u w] {y : C}
    (g : w ⊗ (forget C).obj X ⟶ y) :
    bend X d u w y (tensorLeftHomEquiv _ u w y g) =
      tensorRightHomEquiv _ d u y ((bent X d u w).hom ≫ g) := by
  simp [bend]

/-- The bijections are natural in the object that moves, for any duals. -/
theorem bend_natural_left {d u w d' u' w' : C} [ExactPairing d u] [ExactPairing u w]
    [ExactPairing d' u'] [ExactPairing u' w'] (f : u ⟶ u') (y : C)
    (a : (forget C).obj X ⟶ u ⊗ y) :
    bend X d' u' w' y (a ≫ f ▷ y) = bend X d u w y a ≫ y ◁ f := by
  obtain ⟨g, rfl⟩ := (tensorLeftHomEquiv _ u w y).surjective a
  obtain ⟨e, rfl⟩ := (rightMateEquiv d' u' d u).surjective f
  change bend X d' u' w' y (tensorLeftHomEquiv _ u w y g ≫ rightMate d' u' d u e ▷ y) =
    bend X d u w y (tensorLeftHomEquiv _ u w y g) ≫ y ◁ rightMate d' u' d u e
  rw [tensorLeftHomEquiv_mate (w := w'), bend_tensorLeftHomEquiv, bend_tensorLeftHomEquiv,
    tensorRightHomEquiv_mate, reassoc_of% (bent_natural X (d := d') (u := u') (w := w') (u' := u)
      (w' := w) e)]
  rfl

/-- The bijections are natural in the object that is passed. -/
theorem bend_natural_right (d u w : C) [ExactPairing d u] [ExactPairing u w] {y y' : C}
    (g : y ⟶ y') (a : (forget C).obj X ⟶ u ⊗ y) :
    bend X d u w y' (a ≫ u ◁ g) = bend X d u w y a ≫ g ▷ u := by
  obtain ⟨b, rfl⟩ := (tensorLeftHomEquiv _ u w y).surjective a
  rw [← tensorLeftHomEquiv_naturality, bend_tensorLeftHomEquiv, bend_tensorLeftHomEquiv,
    ← tensorRightHomEquiv_naturality, Category.assoc]

/-- The bijections move a tensor product by moving its factors. -/
theorem bend_tensor (d u w d' u' w' y : C) [ExactPairing d u] [ExactPairing u w]
    [ExactPairing d' u'] [ExactPairing u' w'] (a : (forget C).obj X ⟶ (u' ⊗ u) ⊗ y) :
    bend X (d ⊗ d') (u' ⊗ u) (w ⊗ w') y a =
      bend X d u w (y ⊗ u') (bend X d' u' w' (u ⊗ y) (a ≫ (α_ u' u y).hom) ≫ (α_ u y u').hom) ≫
        (α_ y u' u).hom := by
  obtain ⟨b, rfl⟩ := (tensorLeftHomEquiv _ (u' ⊗ u) (w ⊗ w') y).surjective a
  rw [bend_tensorLeftHomEquiv, tensorLeftHomEquiv_tensor', bend_tensorLeftHomEquiv,
    comp_tensorLeftHomEquiv, tensorRightHomEquiv_tensorLeftHomEquiv, bend_tensorLeftHomEquiv,
    comp_tensorRightHomEquiv, tensorRightHomEquiv_tensor', bent_tensor]
  simp only [Category.assoc]

/-- The rotation of the morphisms out of an object of the cocentre, in a category with left
duals. -/
def HomRotation.ofCocentre [LeftRigidCategory C] : HomRotation ((forget C).obj X) where
  equiv u y := bend X (ᘁu : C) u (uᘁ : C) y
  natural_left f y a := bend_natural_left X f y a
  natural_right u _ _ g a := bend_natural_right X _ u _ g a
  tensor u v y a := by
    have h := bend_natural_left X (d := (ᘁv : C) ⊗ (ᘁu : C)) (u := u ⊗ v)
      (w := (vᘁ : C) ⊗ (uᘁ : C)) (d' := (ᘁ(u ⊗ v) : C)) (w' := ((u ⊗ v)ᘁ : C)) (𝟙 (u ⊗ v)) y a
    rw [id_whiskerRight, Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
    rw [h, bend_tensor]

/-- The rotation of the morphisms out of an object of the cocentre, by any choice of duals. -/
theorem HomRotation.ofCocentre_equiv [LeftRigidCategory C] (d u w y : C) [ExactPairing d u]
    [ExactPairing u w] (a : (forget C).obj X ⟶ u ⊗ y) :
    (HomRotation.ofCocentre X).equiv u y a = bend X d u w y a := by
  have h := bend_natural_left X (d := d) (u := u) (w := w) (d' := (ᘁu : C)) (w' := (uᘁ : C))
    (𝟙 u) y a
  rw [id_whiskerRight, Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
  exact h

/-- The twisted half-braiding is recovered from the rotation that it gives. -/
theorem HomRotation.ofCocentre_twist [LeftRigidCategory C] (U : C) :
    ((HomRotation.ofCocentre X).twist U (Uᘁ : C) ((Uᘁ : C)ᘁ : C)).hom =
      (halfBraiding X U).hom := by
  have h₁ : (bent X U (Uᘁ : C) ((Uᘁ : C)ᘁ : C)).hom = (halfBraiding X U).hom := by
    simp only [bent, Iso.trans_hom, whiskerRightIso_hom, doubleMate_id, id_whiskerRight,
      Category.comp_id]
  rw [← h₁]
  apply (tensorRightHomEquiv _ U (Uᘁ : C) _).injective
  have h₂ := (HomRotation.ofCocentre X).equiv_tensorLeftHomEquiv U (Uᘁ : C) ((Uᘁ : C)ᘁ : C) (𝟙 _)
  rw [Category.comp_id, HomRotation.ofCocentre_equiv X U (Uᘁ : C) ((Uᘁ : C)ᘁ : C),
    bend_tensorLeftHomEquiv, Category.comp_id] at h₂
  exact h₂.symm

end Cocentre

end FurtherProofs.TVRT
