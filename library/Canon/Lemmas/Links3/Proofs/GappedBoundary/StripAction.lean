import Canon.Lemmas.TensorCat.BoundaryStrip.FusionEquivalence

/-!
# Strip actions and boundary excitations

A strip action on a profunctor `P` and a boundary excitation are the same data when the values of
`P` are finite-dimensional and `P` is linear in both variables: the space with the label `a` before
and `b` after the excitation is `P b a`.

## Main definitions

* `excitationEquiv`: the resulting bijection.
-/

universe w v u v' u'

open CategoryTheory MonoidalCategory MonoidalLeftAction Opposite TensorCat TensorCat.BoundaryStrip

namespace Published3.Links.StripAction

variable (k : Type w) [Field k] (C : Type u') [Category.{v'} C] [MonoidalCategory C]
  (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

/-- A profunctor is linear in both variables and has finite-dimensional values. -/
structure IsFiniteLinear (P : M ⥤ Mᵒᵖ ⥤ ModuleCat.{v} k) : Prop where
  finite (a : M) (b : Mᵒᵖ) : Module.Finite k ((P.obj a).obj b)
  map_left {a a' : M} (r : k) (f g : a ⟶ a') (b : Mᵒᵖ) :
    (P.map (r • f + g)).app b = r • (P.map f).app b + (P.map g).app b
  map_right (a : M) {b b' : M} (r : k) (f g : b ⟶ b') :
    (P.obj a).map (r • f + g).op = r • (P.obj a).map f.op + (P.obj a).map g.op

variable {k M} in
/-- A family of morphisms of modules that is linear, as a linear map. -/
def linearHom {A : Type*} [AddCommGroup A] [Module k A] {X Y : ModuleCat.{v} k} (φ : A → (X ⟶ Y))
    (h : ∀ (r : k) (f g : A), φ (r • f + g) = r • φ f + φ g) : A →ₗ[k] X →ₗ[k] Y where
  toFun f := (φ f).hom
  map_add' f g := by
    have := h 1 f g
    rw [one_smul, one_smul] at this
    exact congrArg ModuleCat.Hom.hom this
  map_smul' r f := by
    have h0 : φ 0 = 0 := by simpa using h 1 0 0
    have := h r f 0
    rw [add_zero, h0, add_zero] at this
    exact congrArg ModuleCat.Hom.hom this

omit [Preadditive M] [Linear k M] in
variable {k M} in
/-- The action of an isomorphism on a profunctor is undone by its inverse. -/
theorem eq_map_inv (P : M ⥤ Mᵒᵖ ⥤ ModuleCat.{v} k) {a a' : M} (i : a ≅ a') (b : Mᵒᵖ)
    {y : (P.obj a).obj b} {z : (P.obj a').obj b} (h : (P.map i.hom).app b y = z) :
    y = (P.map i.inv).app b z :=
  h ▸ (((P.mapIso i).app b).hom_inv_id_apply y).symm

omit [Preadditive M] [Linear k M] in
variable {k M} in
/-- The maps of a profunctor in its two variables commute. -/
theorem map_map_apply (P : M ⥤ Mᵒᵖ ⥤ ModuleCat.{v} k) {a a' b b' : M} (f : a' ⟶ a) (g : b ⟶ b')
    (y : (P.obj b).obj (op a)) : (P.map g).app (op a') ((P.obj b).map f.op y) =
      (P.obj b').map f.op ((P.map g).app (op a) y) :=
  congrArg (fun t => t.hom y) ((P.map g).naturality f.op)

/-- Boundary excitations are the strip actions on the profunctors that are linear in both variables
and have finite-dimensional values. -/
def excitationEquiv : BoundaryExcitation k C M ≃
    { P : Σ P : M ⥤ Mᵒᵖ ⥤ ModuleCat.{v} k, StripAction k C P // IsFiniteLinear k M P.1 } where
  toFun E := ⟨⟨excitationProfunctor E, excitationStripAction E⟩,
    { finite := fun b a => E.finite a.unop b
      map_left := fun r f g a => ModuleCat.hom_ext <| by
        change E.mapRight a.unop (r • f + g) = r • E.mapRight a.unop f + E.mapRight a.unop g
        rw [map_add, map_smul]
      map_right := fun b _ _ r f g => ModuleCat.hom_ext <| by
        change E.mapLeft b (r • f + g) = r • E.mapLeft b f + E.mapLeft b g
        rw [map_add, map_smul] }⟩
  invFun P :=
    { obj a b := (P.1.1.obj b).obj (op a)
      finite a b := P.2.finite b (op a)
      mapLeft b := linearHom (fun f => (P.1.1.obj b).map f.op) (P.2.map_right b)
      mapRight a _ _ := linearHom (fun g => (P.1.1.map g).app (op a))
        fun r f g => P.2.map_left r f g (op a)
      strip x a b := P.1.2.σ x b a
      mapLeft_id a b e := congrArg (fun t => t.hom e) ((P.1.1.obj b).map_id (op a))
      mapLeft_comp b f g e := congrArg (fun t => t.hom e) ((P.1.1.obj b).map_comp g.op f.op)
      mapRight_id a b e := congrArg (fun t => (t.app (op a)).hom e) (P.1.1.map_id b)
      mapRight_comp a _ _ _ f g e := congrArg (fun t => (t.app (op a)).hom e) (P.1.1.map_comp f g)
      mapRight_mapLeft f g e := map_map_apply P.1.1 f g e
      strip_mapLeft x _ _ b f e := P.1.2.σ_right x b f e
      strip_mapRight x a _ _ f e := P.1.2.σ_left x f a e
      strip_slide g a b e := P.1.2.σ_slide g b a e
      strip_tensor x y a b e := (eq_map_inv _ _ _ (P.1.2.σ_tensor x y b a e)).trans
        (map_map_apply P.1.1 (αₗ x y a).hom (αₗ x y b).inv _)
      strip_unit a b e := (eq_map_inv _ _ _ (P.1.2.σ_unit b a e)).trans
        (map_map_apply P.1.1 (λₗ[C] a).hom (λₗ[C] b).inv e) }
  left_inv _ := rfl
  right_inv _ := rfl

end Published3.Links.StripAction
