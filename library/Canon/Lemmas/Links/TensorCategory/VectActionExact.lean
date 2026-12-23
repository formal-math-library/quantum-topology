/-
The canonical action of finite-dimensional vector spaces is right exact in each variable.
-/
import Canon.Published.TensorCategory.VectAction
import Canon.TensorCat.LinearFunctor
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# The canonical action of finite-dimensional vector spaces is right exact

The category of finite-dimensional vector spaces over `k` acts on every `k`-linear category with
finite direct sums. By the universal property of `V ⊙ X`, the action preserves the finite colimits
in `V` and those in `X`.

* `Published.TensorCategory.isRightExactBilinear_vectLeftAction`: the left action.
* `Published.TensorCategory.isRightExactBilinear_vectRightAction`: the right action.
-/

noncomputable section

namespace Published.TensorCategory

open CategoryTheory Limits MonoidalCategory Module TensorCat

universe w

variable {k : Type w} [Field k] {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  [HasFiniteBiproducts M]

/-- The functor `X ↦ V ⊙ X`. -/
@[simps]
def copowerLeft (V : FGModuleCat.{w} k) : M ⥤ M where
  obj X := copower V X
  map f := copowerMap (𝟙 V) f
  map_id X := copowerMap_id V X
  map_comp f g := by rw [← copowerMap_comp, Category.id_comp]

/-- The functor `V ↦ V ⊙ X`. -/
@[simps]
def copowerRight (X : M) : FGModuleCat.{w} k ⥤ M where
  obj V := copower V X
  map a := copowerMap a (𝟙 X)
  map_id V := copowerMap_id V X
  map_comp a b := by rw [← copowerMap_comp, Category.id_comp]

/-- The functor `X ↦ V ⊙ X` is linear and right exact. -/
theorem isRightExactLinear_copowerLeft (V : FGModuleCat.{w} k) :
    IsRightExactLinear k (copowerLeft (M := M) V) := by
  refine ⟨⟨copowerMap_add_right _ _ _⟩, ⟨fun f c => copowerMap_smul_right c _ f⟩, ⟨fun J _ _ =>
    ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩⟩
  let t (s : Cocone (K ⋙ copowerLeft V)) (v : V) : Cocone K :=
    { pt := s.pt
      ι :=
        { app := fun j => copowerι V (K.obj j) v ≫ s.ι.app j
          naturality := fun i j f => by
            rw [← s.w f]
            exact (copowerι_map_assoc (𝟙 V) (K.map f) v _).symm.trans (Category.comp_id _).symm } }
  let φ (s : Cocone (K ⋙ copowerLeft V)) : V →ₗ[k] (c.pt ⟶ s.pt) :=
    { toFun := fun v => hc.desc (t s v)
      map_add' := fun v v' => hc.hom_ext fun j => by
        rw [hc.fac, Preadditive.comp_add, hc.fac, hc.fac]
        exact (congrArg (· ≫ s.ι.app j) (map_add _ v v')).trans (Preadditive.add_comp _ _ _ _ _ _)
      map_smul' := fun r v => hc.hom_ext fun j => by
        rw [hc.fac, RingHom.id_apply, Linear.comp_smul, hc.fac]
        exact (congrArg (· ≫ s.ι.app j) (map_smul _ r v)).trans (Linear.smul_comp _ _ _ _ _ _) }
  exact
    { desc := fun s => copowerDesc (φ s)
      fac := fun s j => copower_hom_ext fun v => (copowerι_map_assoc (𝟙 V) (c.ι.app j) v _).trans <|
        (congrArg (c.ι.app j ≫ ·) (copowerι_desc (φ s) v)).trans (hc.fac (t s v) j)
      uniq := fun s m hm => copower_hom_ext fun v => hc.hom_ext fun j => by
        rw [copowerι_desc]
        exact (copowerι_map_assoc (𝟙 V) (c.ι.app j) v m).symm.trans
          ((congrArg (copowerι V (K.obj j) v ≫ ·) (hm j)).trans (hc.fac (t s v) j).symm) }

/-- The functor `V ↦ V ⊙ X` is linear and right exact. -/
theorem isRightExactLinear_copowerRight (X : M) :
    IsRightExactLinear k (copowerRight (k := k) X) := by
  refine ⟨⟨copowerMap_add_left _ _ _⟩, ⟨fun a c => copowerMap_smul_left c a _⟩, ⟨fun J _ _ =>
    ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩⟩
  have hc' := isColimitOfPreserves (forget₂ (FGModuleCat k) (ModuleCat.{w} k)) hc
  let t (s : Cocone (K ⋙ copowerRight X)) :
      Cocone (K ⋙ forget₂ (FGModuleCat k) (ModuleCat.{w} k)) :=
    { pt := ModuleCat.of k (X ⟶ s.pt)
      ι :=
        { app := fun j =>
            ModuleCat.ofHom (Linear.rightComp k X (s.ι.app j) ∘ₗ copowerι (K.obj j) X)
          naturality := fun i j f => ModuleCat.hom_ext <| LinearMap.ext fun v => by
            have h := copowerι_map_assoc (K.map f) (𝟙 X) v (s.ι.app j)
            rw [Category.id_comp] at h
            exact h.symm.trans (congrArg (copowerι (K.obj i) X v ≫ ·) (s.w f)) } }
  exact
    { desc := fun s => copowerDesc (hc'.desc (t s)).hom
      fac := fun s j => copower_hom_ext fun v => by
        have h := copowerι_map_assoc (c.ι.app j) (𝟙 X) v (copowerDesc (hc'.desc (t s)).hom)
        rw [Category.id_comp] at h
        refine h.trans ((copowerι_desc _ _).trans ?_)
        exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hc'.fac (t s) j)) v
      uniq := fun s m hm => copowerDesc.symm.injective <| by
        rw [LinearEquiv.symm_apply_apply]
        refine congrArg ModuleCat.Hom.hom (hc'.uniq (t s) (ModuleCat.ofHom (copowerDesc.symm m))
          fun j => ModuleCat.hom_ext <| LinearMap.ext fun v => ?_)
        have h := copowerι_map_assoc (c.ι.app j) (𝟙 X) v m
        rw [Category.id_comp] at h
        exact h.symm.trans (congrArg (copowerι (K.obj j) X v ≫ ·) (hm j)) }

variable (k M)

/-- The canonical left action of finite-dimensional vector spaces is linear and right exact in each
variable. -/
theorem isRightExactBilinear_vectLeftAction :
    letI := vectLeftAction k M
    IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M) :=
  ⟨isRightExactLinear_copowerLeft, isRightExactLinear_copowerRight⟩

/-- The canonical right action of finite-dimensional vector spaces is linear and right exact in each
variable. -/
theorem isRightExactBilinear_vectRightAction :
    letI := vectRightAction k M
    IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M) :=
  ⟨isRightExactLinear_copowerLeft, isRightExactLinear_copowerRight⟩

end Published.TensorCategory
