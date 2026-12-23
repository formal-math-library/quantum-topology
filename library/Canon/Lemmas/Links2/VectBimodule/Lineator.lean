/-
Over vector spaces a right exact linear functor commutes with the actions in exactly one way.
-/
import Canon.Lemmas.TensorCat.FiniteModules.VectBalanced
import Canon.TensorCat.Bimodule

/-!
# The canonical lineators of a linear functor over vector spaces

Let the monoidal category `FGModuleCat k` of finite-dimensional vector spaces act on the
`k`-linear categories `M` and `N`, by functors right exact and linear in each variable, and let
`F : M ⥤ N` be a right exact linear functor. There is exactly one family of isomorphisms
`V ⊙ₗ F m ≅ F (V ⊙ₗ m)`, natural in the vector space `V`, that is the comparison by the unit
isomorphisms of the two actions at the one-dimensional space. It is natural in `m` and compatible
with the associators: both sides of each law are natural in a vector space, so it is enough to
compare them at the one-dimensional space. The same holds for actions from the right.

## Main definitions

* `Published2.VectBimodule.leftLineator`, `Published2.VectBimodule.rightLineator`: the
  isomorphisms.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.FiniteModules

open scoped MonoidalLeftAction MonoidalRightAction

universe w

namespace Published2.VectBimodule

variable {k : Type w} [Field k]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
variable {F : M ⥤ N} (hF : IsRightExactLinear k F)

section Left

variable [MonoidalLeftAction (FGModuleCat.{w} k) M] [MonoidalLeftAction (FGModuleCat.{w} k) N]
variable (hM : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M))
  (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N))

/-- The functor `V ↦ V ⊙ₗ F m` on finite-dimensional vector spaces. -/
abbrev actAfter (F : M ⥤ N) (m : M) : FGModuleCat.{w} k ⥤ N :=
  (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N).flip.obj (F.obj m)

/-- The functor `V ↦ F (V ⊙ₗ m)` on finite-dimensional vector spaces. -/
abbrev actBefore (F : M ⥤ N) (m : M) : FGModuleCat.{w} k ⥤ N :=
  (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M).flip.obj m ⋙ F

include hF hM hN in
/-- There is an isomorphism `V ⊙ₗ F m ≅ F (V ⊙ₗ m)`, natural in the vector space `V`, that is the
comparison by the unit isomorphisms of the two actions at the one-dimensional space. -/
theorem exists_leftLineator (m : M) :
    ∃ β : actAfter (k := k) F m ≅ actBefore F m,
      β.hom.app (𝟙_ (FGModuleCat.{w} k)) =
        (λₗ[FGModuleCat.{w} k] (F.obj m)).hom ≫ F.map (λₗ[FGModuleCat.{w} k] m).inv := by
  have h1 : IsRightExactLinear k (actAfter (k := k) F m) := hN.2 _
  have h2 : IsRightExactLinear k (actBefore (k := k) F m) := (hM.2 m).comp hF
  obtain ⟨θ, hθ⟩ := exists_natTrans_app_unit h1 h2
    ((λₗ[FGModuleCat.{w} k] (F.obj m)).hom ≫ F.map (λₗ[FGModuleCat.{w} k] m).inv)
  obtain ⟨θ', hθ'⟩ := exists_natTrans_app_unit h2 h1
    (F.map (λₗ[FGModuleCat.{w} k] m).hom ≫ (λₗ[FGModuleCat.{w} k] (F.obj m)).inv)
  refine ⟨⟨θ, θ', ?_, ?_⟩, hθ⟩
  · obtain ⟨hadd, -, hcolim⟩ := h1
    apply natTrans_ext_of_app_ring (R := k)
    have e : ((λₗ[FGModuleCat.{w} k] (F.obj m)).hom ≫ F.map (λₗ[FGModuleCat.{w} k] m).inv) ≫
        F.map (λₗ[FGModuleCat.{w} k] m).hom ≫ (λₗ[FGModuleCat.{w} k] (F.obj m)).inv =
          𝟙 (𝟙_ (FGModuleCat.{w} k) ⊙ₗ F.obj m) := by
      rw [Category.assoc, ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp,
        Iso.hom_inv_id]
    exact (congrArg₂ (fun x y => x ≫ y) hθ hθ').trans e
  · obtain ⟨hadd, -, hcolim⟩ := h2
    apply natTrans_ext_of_app_ring (R := k)
    have e : (F.map (λₗ[FGModuleCat.{w} k] m).hom ≫ (λₗ[FGModuleCat.{w} k] (F.obj m)).inv) ≫
        (λₗ[FGModuleCat.{w} k] (F.obj m)).hom ≫ F.map (λₗ[FGModuleCat.{w} k] m).inv =
          𝟙 (F.obj (𝟙_ (FGModuleCat.{w} k) ⊙ₗ m)) := by
      rw [Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id]
    exact (congrArg₂ (fun x y => x ≫ y) hθ' hθ).trans e

/-- The isomorphism `V ⊙ₗ F m ≅ F (V ⊙ₗ m)` for a right exact linear functor `F`: the only one,
natural in the vector space `V`, that is the comparison by the unit isomorphisms at the
one-dimensional space. -/
noncomputable def leftLineator (V : FGModuleCat.{w} k) (m : M) :
    V ⊙ₗ F.obj m ≅ F.obj (V ⊙ₗ m) :=
  (exists_leftLineator hF hM hN m).choose.app V

/-- At the one-dimensional space the isomorphism is the comparison by the unit isomorphisms. -/
theorem leftLineator_unit (m : M) :
    (leftLineator hF hM hN (𝟙_ (FGModuleCat.{w} k)) m).hom =
      (λₗ[FGModuleCat.{w} k] (F.obj m)).hom ≫ F.map (λₗ[FGModuleCat.{w} k] m).inv :=
  (exists_leftLineator hF hM hN m).choose_spec

/-- The isomorphism is natural in the vector space. -/
@[reassoc]
theorem leftLineator_naturality_left {V V' : FGModuleCat.{w} k} (f : V ⟶ V') (m : M) :
    f ⊵ₗ F.obj m ≫ (leftLineator hF hM hN V' m).hom =
      (leftLineator hF hM hN V m).hom ≫ F.map (f ⊵ₗ m) :=
  (exists_leftLineator hF hM hN m).choose.hom.naturality f

/-- The isomorphism is natural in the object of `M`. -/
@[reassoc]
theorem leftLineator_naturality_right (V : FGModuleCat.{w} k) {m m' : M} (f : m ⟶ m') :
    V ⊴ₗ F.map f ≫ (leftLineator hF hM hN V m').hom =
      (leftLineator hF hM hN V m).hom ≫ F.map (V ⊴ₗ f) := by
  refine eq_of_naturality_of_unit (G := actAfter (k := k) F m) (G' := actBefore F m') (hN.2 _)
    (a := fun V => V ⊴ₗ F.map f ≫ (leftLineator hF hM hN V m').hom)
    (b := fun V => (leftLineator hF hM hN V m).hom ≫ F.map (V ⊴ₗ f))
    (fun {V V'} g => ?_) (fun {V V'} g => ?_) ?_ V
  · change g ⊵ₗ F.obj m ≫ V' ⊴ₗ F.map f ≫ (leftLineator hF hM hN V' m').hom =
      (V ⊴ₗ F.map f ≫ (leftLineator hF hM hN V m').hom) ≫ F.map (g ⊵ₗ m')
    rw [← MonoidalLeftAction.action_exchange_assoc, leftLineator_naturality_left, Category.assoc]
  · change g ⊵ₗ F.obj m ≫ (leftLineator hF hM hN V' m).hom ≫ F.map (V' ⊴ₗ f) =
      ((leftLineator hF hM hN V m).hom ≫ F.map (V ⊴ₗ f)) ≫ F.map (g ⊵ₗ m')
    rw [leftLineator_naturality_left_assoc, Category.assoc, ← F.map_comp, ← F.map_comp,
      MonoidalLeftAction.action_exchange]
  · change 𝟙_ (FGModuleCat.{w} k) ⊴ₗ F.map f ≫ (leftLineator hF hM hN (𝟙_ _) m').hom =
      (leftLineator hF hM hN (𝟙_ _) m).hom ≫ F.map (𝟙_ (FGModuleCat.{w} k) ⊴ₗ f)
    rw [leftLineator_unit, leftLineator_unit,
      ← MonoidalLeftAction.actionUnitIso_hom_naturality_assoc, Category.assoc, ← F.map_comp,
      ← F.map_comp, MonoidalLeftAction.actionUnitIso_inv_naturality]

/-- The isomorphism is compatible with the associators of the two actions. -/
theorem leftLineator_associativity (V W : FGModuleCat.{w} k) (m : M) :
    (leftLineator hF hM hN (V ⊗ W) m).hom ≫ F.map (αₗ V W m).hom =
      (αₗ V W (F.obj m)).hom ≫ V ⊴ₗ (leftLineator hF hM hN W m).hom ≫
        (leftLineator hF hM hN V (W ⊙ₗ m)).hom := by
  rw [← Iso.inv_comp_eq]
  refine eq_of_naturality_of_unit
    (G := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N).flip.obj (W ⊙ₗ F.obj m))
    (G' := actBefore F (W ⊙ₗ m)) (hN.2 _)
    (a := fun V => (αₗ V W (F.obj m)).inv ≫ (leftLineator hF hM hN (V ⊗ W) m).hom ≫
      F.map (αₗ V W m).hom)
    (b := fun V => V ⊴ₗ (leftLineator hF hM hN W m).hom ≫ (leftLineator hF hM hN V (W ⊙ₗ m)).hom)
    (fun {V V'} g => ?_) (fun {V V'} g => ?_) ?_ V
  · change g ⊵ₗ (W ⊙ₗ F.obj m) ≫ (αₗ V' W (F.obj m)).inv ≫
        (leftLineator hF hM hN (V' ⊗ W) m).hom ≫ F.map (αₗ V' W m).hom =
      ((αₗ V W (F.obj m)).inv ≫ (leftLineator hF hM hN (V ⊗ W) m).hom ≫
        F.map (αₗ V W m).hom) ≫ F.map (g ⊵ₗ (W ⊙ₗ m))
    rw [MonoidalLeftAction.actionHomLeft_action, MonoidalLeftAction.actionHomLeft_action]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← F.map_comp]
    rw [leftLineator_naturality_left_assoc, ← F.map_comp]
  · change g ⊵ₗ (W ⊙ₗ F.obj m) ≫ V' ⊴ₗ (leftLineator hF hM hN W m).hom ≫
        (leftLineator hF hM hN V' (W ⊙ₗ m)).hom =
      (V ⊴ₗ (leftLineator hF hM hN W m).hom ≫ (leftLineator hF hM hN V (W ⊙ₗ m)).hom) ≫
        F.map (g ⊵ₗ (W ⊙ₗ m))
    rw [← MonoidalLeftAction.action_exchange_assoc, leftLineator_naturality_left, Category.assoc]
  · change (αₗ (𝟙_ (FGModuleCat.{w} k)) W (F.obj m)).inv ≫
        (leftLineator hF hM hN (𝟙_ _ ⊗ W) m).hom ≫ F.map (αₗ (𝟙_ (FGModuleCat.{w} k)) W m).hom =
      𝟙_ (FGModuleCat.{w} k) ⊴ₗ (leftLineator hF hM hN W m).hom ≫
        (leftLineator hF hM hN (𝟙_ _) (W ⊙ₗ m)).hom
    have h := leftLineator_naturality_left hF hM hN (λ_ W).hom m
    rw [MonoidalLeftAction.leftUnitor_actionHom, MonoidalLeftAction.leftUnitor_actionHom,
      F.map_comp, Category.assoc] at h
    rw [leftLineator_unit, ← MonoidalLeftAction.actionUnitIso_hom_naturality_assoc,
      Iso.inv_comp_eq, reassoc_of% h, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]

end Left

section Right

variable [MonoidalRightAction (FGModuleCat.{w} k) M] [MonoidalRightAction (FGModuleCat.{w} k) N]
variable (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))
  (hN : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) N))

/-- The functor `V ↦ F m ⊙ᵣ V` on finite-dimensional vector spaces. -/
abbrev rightActAfter (F : M ⥤ N) (m : M) : FGModuleCat.{w} k ⥤ N :=
  (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) N).flip.obj (F.obj m)

/-- The functor `V ↦ F (m ⊙ᵣ V)` on finite-dimensional vector spaces. -/
abbrev rightActBefore (F : M ⥤ N) (m : M) : FGModuleCat.{w} k ⥤ N :=
  (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M).flip.obj m ⋙ F

include hF hM hN in
/-- There is an isomorphism `F m ⊙ᵣ V ≅ F (m ⊙ᵣ V)`, natural in the vector space `V`, that is the
comparison by the unit isomorphisms of the two actions at the one-dimensional space. -/
theorem exists_rightLineator (m : M) :
    ∃ β : rightActAfter (k := k) F m ≅ rightActBefore F m,
      β.hom.app (𝟙_ (FGModuleCat.{w} k)) =
        (ρᵣ[FGModuleCat.{w} k] (F.obj m)).hom ≫ F.map (ρᵣ[FGModuleCat.{w} k] m).inv := by
  have h1 : IsRightExactLinear k (rightActAfter (k := k) F m) := hN.2 _
  have h2 : IsRightExactLinear k (rightActBefore (k := k) F m) := (hM.2 m).comp hF
  obtain ⟨θ, hθ⟩ := exists_natTrans_app_unit h1 h2
    ((ρᵣ[FGModuleCat.{w} k] (F.obj m)).hom ≫ F.map (ρᵣ[FGModuleCat.{w} k] m).inv)
  obtain ⟨θ', hθ'⟩ := exists_natTrans_app_unit h2 h1
    (F.map (ρᵣ[FGModuleCat.{w} k] m).hom ≫ (ρᵣ[FGModuleCat.{w} k] (F.obj m)).inv)
  refine ⟨⟨θ, θ', ?_, ?_⟩, hθ⟩
  · obtain ⟨hadd, -, hcolim⟩ := h1
    apply natTrans_ext_of_app_ring (R := k)
    have e : ((ρᵣ[FGModuleCat.{w} k] (F.obj m)).hom ≫ F.map (ρᵣ[FGModuleCat.{w} k] m).inv) ≫
        F.map (ρᵣ[FGModuleCat.{w} k] m).hom ≫ (ρᵣ[FGModuleCat.{w} k] (F.obj m)).inv =
          𝟙 (F.obj m ⊙ᵣ 𝟙_ (FGModuleCat.{w} k)) := by
      rw [Category.assoc, ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp,
        Iso.hom_inv_id]
    exact (congrArg₂ (fun x y => x ≫ y) hθ hθ').trans e
  · obtain ⟨hadd, -, hcolim⟩ := h2
    apply natTrans_ext_of_app_ring (R := k)
    have e : (F.map (ρᵣ[FGModuleCat.{w} k] m).hom ≫ (ρᵣ[FGModuleCat.{w} k] (F.obj m)).inv) ≫
        (ρᵣ[FGModuleCat.{w} k] (F.obj m)).hom ≫ F.map (ρᵣ[FGModuleCat.{w} k] m).inv =
          𝟙 (F.obj (m ⊙ᵣ 𝟙_ (FGModuleCat.{w} k))) := by
      rw [Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id]
    exact (congrArg₂ (fun x y => x ≫ y) hθ' hθ).trans e

/-- The isomorphism `F m ⊙ᵣ V ≅ F (m ⊙ᵣ V)` for a right exact linear functor `F`: the only one,
natural in the vector space `V`, that is the comparison by the unit isomorphisms at the
one-dimensional space. -/
noncomputable def rightLineator (m : M) (V : FGModuleCat.{w} k) :
    F.obj m ⊙ᵣ V ≅ F.obj (m ⊙ᵣ V) :=
  (exists_rightLineator hF hM hN m).choose.app V

/-- At the one-dimensional space the isomorphism is the comparison by the unit isomorphisms. -/
theorem rightLineator_unit (m : M) :
    (rightLineator hF hM hN m (𝟙_ (FGModuleCat.{w} k))).hom =
      (ρᵣ[FGModuleCat.{w} k] (F.obj m)).hom ≫ F.map (ρᵣ[FGModuleCat.{w} k] m).inv :=
  (exists_rightLineator hF hM hN m).choose_spec

/-- The isomorphism is natural in the vector space. -/
@[reassoc]
theorem rightLineator_naturality_right (m : M) {V V' : FGModuleCat.{w} k} (f : V ⟶ V') :
    F.obj m ⊴ᵣ f ≫ (rightLineator hF hM hN m V').hom =
      (rightLineator hF hM hN m V).hom ≫ F.map (m ⊴ᵣ f) :=
  (exists_rightLineator hF hM hN m).choose.hom.naturality f

/-- The isomorphism is natural in the object of `M`. -/
@[reassoc]
theorem rightLineator_naturality_left {m m' : M} (f : m ⟶ m') (V : FGModuleCat.{w} k) :
    F.map f ⊵ᵣ V ≫ (rightLineator hF hM hN m' V).hom =
      (rightLineator hF hM hN m V).hom ≫ F.map (f ⊵ᵣ V) := by
  refine eq_of_naturality_of_unit (G := rightActAfter (k := k) F m) (G' := rightActBefore F m')
    (hN.2 _)
    (a := fun V => F.map f ⊵ᵣ V ≫ (rightLineator hF hM hN m' V).hom)
    (b := fun V => (rightLineator hF hM hN m V).hom ≫ F.map (f ⊵ᵣ V))
    (fun {V V'} g => ?_) (fun {V V'} g => ?_) ?_ V
  · change F.obj m ⊴ᵣ g ≫ F.map f ⊵ᵣ V' ≫ (rightLineator hF hM hN m' V').hom =
      (F.map f ⊵ᵣ V ≫ (rightLineator hF hM hN m' V).hom) ≫ F.map (m' ⊴ᵣ g)
    rw [MonoidalRightAction.action_exchange_assoc, rightLineator_naturality_right, Category.assoc]
  · change F.obj m ⊴ᵣ g ≫ (rightLineator hF hM hN m V').hom ≫ F.map (f ⊵ᵣ V') =
      ((rightLineator hF hM hN m V).hom ≫ F.map (f ⊵ᵣ V)) ≫ F.map (m' ⊴ᵣ g)
    rw [rightLineator_naturality_right_assoc, Category.assoc, ← F.map_comp, ← F.map_comp,
      MonoidalRightAction.action_exchange]
  · change F.map f ⊵ᵣ 𝟙_ (FGModuleCat.{w} k) ≫ (rightLineator hF hM hN m' (𝟙_ _)).hom =
      (rightLineator hF hM hN m (𝟙_ _)).hom ≫ F.map (f ⊵ᵣ 𝟙_ (FGModuleCat.{w} k))
    rw [rightLineator_unit, rightLineator_unit,
      ← MonoidalRightAction.actionUnitIso_hom_naturality_assoc, Category.assoc, ← F.map_comp,
      ← F.map_comp, MonoidalRightAction.actionUnitIso_inv_naturality]

/-- The isomorphism is compatible with the associators of the two actions. -/
theorem rightLineator_associativity (m : M) (V W : FGModuleCat.{w} k) :
    (rightLineator hF hM hN m (V ⊗ W)).hom ≫ F.map (αᵣ m V W).hom =
      (αᵣ (F.obj m) V W).hom ≫ (rightLineator hF hM hN m V).hom ⊵ᵣ W ≫
        (rightLineator hF hM hN (m ⊙ᵣ V) W).hom := by
  rw [← Iso.inv_comp_eq]
  refine eq_of_naturality_of_unit
    (G := (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) N).flip.obj (F.obj m ⊙ᵣ V))
    (G' := rightActBefore F (m ⊙ᵣ V)) (hN.2 _)
    (a := fun W => (αᵣ (F.obj m) V W).inv ≫ (rightLineator hF hM hN m (V ⊗ W)).hom ≫
      F.map (αᵣ m V W).hom)
    (b := fun W => (rightLineator hF hM hN m V).hom ⊵ᵣ W ≫
      (rightLineator hF hM hN (m ⊙ᵣ V) W).hom)
    (fun {W W'} g => ?_) (fun {W W'} g => ?_) ?_ W
  · change (F.obj m ⊙ᵣ V) ⊴ᵣ g ≫ (αᵣ (F.obj m) V W').inv ≫
        (rightLineator hF hM hN m (V ⊗ W')).hom ≫ F.map (αᵣ m V W').hom =
      ((αᵣ (F.obj m) V W).inv ≫ (rightLineator hF hM hN m (V ⊗ W)).hom ≫
        F.map (αᵣ m V W).hom) ≫ F.map ((m ⊙ᵣ V) ⊴ᵣ g)
    rw [MonoidalRightAction.action_actionHomRight, MonoidalRightAction.action_actionHomRight]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← F.map_comp]
    rw [rightLineator_naturality_right_assoc, ← F.map_comp]
  · change (F.obj m ⊙ᵣ V) ⊴ᵣ g ≫ (rightLineator hF hM hN m V).hom ⊵ᵣ W' ≫
        (rightLineator hF hM hN (m ⊙ᵣ V) W').hom =
      ((rightLineator hF hM hN m V).hom ⊵ᵣ W ≫ (rightLineator hF hM hN (m ⊙ᵣ V) W).hom) ≫
        F.map ((m ⊙ᵣ V) ⊴ᵣ g)
    rw [MonoidalRightAction.action_exchange_assoc, rightLineator_naturality_right, Category.assoc]
  · change (αᵣ (F.obj m) V (𝟙_ (FGModuleCat.{w} k))).inv ≫
        (rightLineator hF hM hN m (V ⊗ 𝟙_ _)).hom ≫
          F.map (αᵣ m V (𝟙_ (FGModuleCat.{w} k))).hom =
      (rightLineator hF hM hN m V).hom ⊵ᵣ 𝟙_ (FGModuleCat.{w} k) ≫
        (rightLineator hF hM hN (m ⊙ᵣ V) (𝟙_ _)).hom
    have h := rightLineator_naturality_right hF hM hN m (ρ_ V).hom
    rw [MonoidalRightAction.actionHom_rightUnitor, MonoidalRightAction.actionHom_rightUnitor,
      F.map_comp, Category.assoc] at h
    rw [rightLineator_unit, ← MonoidalRightAction.actionUnitIso_hom_naturality_assoc,
      Iso.inv_comp_eq, reassoc_of% h, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]

end Right

section Middle

variable [MonoidalLeftAction (FGModuleCat.{w} k) M] [MonoidalRightAction (FGModuleCat.{w} k) M]
  [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) M]
  [MonoidalLeftAction (FGModuleCat.{w} k) N] [MonoidalRightAction (FGModuleCat.{w} k) N]
  [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) N]
variable
  (hMl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M))
  (hMr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))
  (hNl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N))
  (hNr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) N))

/-- The isomorphisms for the left and the right actions are compatible with the middle
associators of the two bimodule categories. -/
theorem leftLineator_rightLineator_middle (V : FGModuleCat.{w} k) (m : M) (W : FGModuleCat.{w} k) :
    V ⊴ₗ (rightLineator hF hMr hNr m W).hom ≫ (leftLineator hF hMl hNl V (m ⊙ᵣ W)).hom ≫
        F.map (BimoduleCategory.middleAssocIso V m W).inv =
      (BimoduleCategory.middleAssocIso V (F.obj m) W).inv ≫
        (leftLineator hF hMl hNl V m).hom ⊵ᵣ W ≫
          (rightLineator hF hMr hNr (V ⊙ₗ m) W).hom := by
  have nat : ∀ {P : Type (w + 1)} [Category.{w} P] [MonoidalLeftAction (FGModuleCat.{w} k) P]
      [MonoidalRightAction (FGModuleCat.{w} k) P]
      [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) P] (p : P)
      {W W' : FGModuleCat.{w} k} (g : W ⟶ W'),
      V ⊴ₗ (p ⊴ᵣ g) ≫ (BimoduleCategory.middleAssocIso V p W').inv =
        (BimoduleCategory.middleAssocIso V p W).inv ≫ (V ⊙ₗ p) ⊴ᵣ g := fun p W W' g => by
    have h := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 V) (𝟙 p) g
    rw [MonoidalLeftAction.id_actionHom, MonoidalRightAction.id_actionHom,
      MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_id,
      MonoidalRightAction.id_actionHom] at h
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  refine eq_of_naturality_of_unit
    (G := rightActAfter (k := k) F m ⋙
      (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N).obj V)
    (G' := rightActBefore F (V ⊙ₗ m)) ((hNr.2 _).comp (hNl.1 V))
    (a := fun W => V ⊴ₗ (rightLineator hF hMr hNr m W).hom ≫
      (leftLineator hF hMl hNl V (m ⊙ᵣ W)).hom ≫
        F.map (BimoduleCategory.middleAssocIso V m W).inv)
    (b := fun W => (BimoduleCategory.middleAssocIso V (F.obj m) W).inv ≫
      (leftLineator hF hMl hNl V m).hom ⊵ᵣ W ≫ (rightLineator hF hMr hNr (V ⊙ₗ m) W).hom)
    (fun {W W'} g => ?_) (fun {W W'} g => ?_) ?_ W
  · change V ⊴ₗ (F.obj m ⊴ᵣ g) ≫ V ⊴ₗ (rightLineator hF hMr hNr m W').hom ≫
        (leftLineator hF hMl hNl V (m ⊙ᵣ W')).hom ≫
          F.map (BimoduleCategory.middleAssocIso V m W').inv =
      (V ⊴ₗ (rightLineator hF hMr hNr m W).hom ≫ (leftLineator hF hMl hNl V (m ⊙ᵣ W)).hom ≫
        F.map (BimoduleCategory.middleAssocIso V m W).inv) ≫ F.map ((V ⊙ₗ m) ⊴ᵣ g)
    rw [← MonoidalLeftAction.actionHomRight_comp_assoc, rightLineator_naturality_right,
      MonoidalLeftAction.actionHomRight_comp_assoc, leftLineator_naturality_right_assoc,
      ← F.map_comp, nat, F.map_comp]
    simp only [Category.assoc]
  · change V ⊴ₗ (F.obj m ⊴ᵣ g) ≫ (BimoduleCategory.middleAssocIso V (F.obj m) W').inv ≫
        (leftLineator hF hMl hNl V m).hom ⊵ᵣ W' ≫ (rightLineator hF hMr hNr (V ⊙ₗ m) W').hom =
      ((BimoduleCategory.middleAssocIso V (F.obj m) W).inv ≫
        (leftLineator hF hMl hNl V m).hom ⊵ᵣ W ≫
          (rightLineator hF hMr hNr (V ⊙ₗ m) W).hom) ≫ F.map ((V ⊙ₗ m) ⊴ᵣ g)
    rw [reassoc_of% nat (F.obj m) g, MonoidalRightAction.action_exchange_assoc,
      rightLineator_naturality_right]
    simp only [Category.assoc]
  · change V ⊴ₗ (rightLineator hF hMr hNr m (𝟙_ (FGModuleCat.{w} k))).hom ≫
        (leftLineator hF hMl hNl V (m ⊙ᵣ 𝟙_ (FGModuleCat.{w} k))).hom ≫
          F.map (BimoduleCategory.middleAssocIso V m (𝟙_ (FGModuleCat.{w} k))).inv =
      (BimoduleCategory.middleAssocIso V (F.obj m) (𝟙_ (FGModuleCat.{w} k))).inv ≫
        (leftLineator hF hMl hNl V m).hom ⊵ᵣ 𝟙_ (FGModuleCat.{w} k) ≫
          (rightLineator hF hMr hNr (V ⊙ₗ m) (𝟙_ (FGModuleCat.{w} k))).hom
    have hinv : V ⊴ₗ (ρᵣ[FGModuleCat.{w} k] m).inv ≫
        (BimoduleCategory.middleAssocIso V m (𝟙_ (FGModuleCat.{w} k))).inv =
          (ρᵣ[FGModuleCat.{w} k] (V ⊙ₗ m)).inv := by
      rw [Iso.comp_inv_eq, Iso.eq_inv_comp, ← BimoduleCategory.triangle_right, Category.assoc,
        MonoidalLeftAction.actionHomRight_hom_inv, Category.comp_id]
    rw [rightLineator_unit, rightLineator_unit, MonoidalLeftAction.actionHomRight_comp_assoc,
      leftLineator_naturality_right_assoc, ← F.map_comp, hinv, Iso.eq_inv_comp,
      ← MonoidalRightAction.actionUnitIso_hom_naturality_assoc,
      ← BimoduleCategory.triangle_right, Category.assoc]

end Middle

end Published2.VectBimodule
