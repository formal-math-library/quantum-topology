/-
Relative products with a module category that has a retraction generator are semisimple.
-/
import Canon.Lemmas.TensorCat.Dual.BilinearLifting
import Canon.Lemmas.TensorCat.Dual.CompositeExtension
import Canon.Lemmas.TensorCat.Dual.DualHomFunctor
import Canon.Lemmas.TensorCat.Dual.CompositeExistence
import Canon.Lemmas.TensorCat.MoritaCentre.RetractGenerator
import Canon.Lemmas.TensorCat.Picard.ProductTransportExistence
import Canon.TensorCat.BalancedCategory

/-!
# Relative products with a module category that has a retraction generator

Let `N` be a module category with a retraction generator `p`. A natural transformation between
the restrictions to `p` of two balanced functors on `M × N` extends to a balanced transformation,
as every object of `N` is a retract of a free one. So balanced transformations lift along
epimorphisms when `M` is semisimple, and the relative Deligne tensor product is semisimple.

* `FurtherTheory.PicardClosure.extendBalanced`: the extension.
* `FurtherTheory.PicardClosure.isSemisimple_of_retractGenerator`: semisimplicity of the product.
* `FurtherTheory.PicardClosure.productOfPreComposite`: a universal balanced functor that commutes
  with the left action is a product of module categories over a braided category.
* `FurtherTheory.PicardClosure.exists_product_of_retractGenerator`: over a braided category, a
  module category has a product with one that has a retraction generator.
-/

noncomputable section

namespace FurtherTheory.PicardClosure

open TensorCat TensorCat.SemisimpleModuleCat CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section Free

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
  {F G H : BalancedFunctor k C M N L} {p : N}

/-- A transformation of balanced functors at `p`, at the free object `c ⊙ₗ p`. -/
def freeApp (τ : F.functor.flip.obj p ⟶ G.functor.flip.obj p) (m : M) (c : C) :
    (F.functor.obj m).obj (c ⊙ₗ p) ⟶ (G.functor.obj m).obj (c ⊙ₗ p) :=
  (F.balancing m c p).inv ≫ τ.app (m ⊙ᵣ c) ≫ (G.balancing m c p).hom

variable (τ : F.functor.flip.obj p ⟶ G.functor.flip.obj p)

/-- The transformation at free objects is natural in the first variable. -/
theorem freeApp_naturality_left {m m' : M} (f : m ⟶ m') (c : C) :
    (F.functor.map f).app (c ⊙ₗ p) ≫ freeApp τ m' c =
      freeApp τ m c ≫ (G.functor.map f).app (c ⊙ₗ p) := by
  have h := τ.naturality (f ⊵ᵣ c)
  dsimp only [Functor.flip_obj_map] at h
  rw [← cancel_epi (F.balancing m c p).hom, ← BalancedFunctor.balancing_naturality_left_assoc]
  simp only [freeApp, Iso.hom_inv_id_assoc, Category.assoc]
  rw [reassoc_of% h, BalancedFunctor.balancing_naturality_left]

/-- The transformation at free objects is natural in the coefficients. -/
theorem freeApp_naturality_right (m : M) {c c' : C} (g : c ⟶ c') :
    (F.functor.obj m).map (g ⊵ₗ p) ≫ freeApp τ m c' =
      freeApp τ m c ≫ (G.functor.obj m).map (g ⊵ₗ p) := by
  have h := τ.naturality (m ⊴ᵣ g)
  dsimp only [Functor.flip_obj_map] at h
  rw [← cancel_epi (F.balancing m c p).hom, ← BalancedFunctor.balancing_naturality_middle_assoc]
  simp only [freeApp, Iso.hom_inv_id_assoc, Category.assoc]
  rw [reassoc_of% h, BalancedFunctor.balancing_naturality_middle]

/-- The transformation at free objects is compatible with the balancings. -/
theorem freeApp_tensor (m : M) (c d : C) :
    (F.balancing m c (d ⊙ₗ p)).hom ≫ (F.functor.obj m).map (αₗ c d p).inv ≫ freeApp τ m (c ⊗ d) =
      freeApp τ (m ⊙ᵣ c) d ≫ (G.balancing m c (d ⊙ₗ p)).hom ≫
        (G.functor.obj m).map (αₗ c d p).inv := by
  have h := τ.naturality (αᵣ m c d).inv
  dsimp only [Functor.flip_obj_map] at h
  rw [← cancel_epi (F.balancing (m ⊙ᵣ c) d p).hom, F.balancing_comp_balancing_assoc,
    ← Functor.map_comp_assoc, Iso.hom_inv_id]
  simp only [freeApp, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
    Iso.hom_inv_id_assoc]
  rw [G.balancing_comp_balancing_assoc, ← Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id, reassoc_of% h]

/-- Composites of transformations, at free objects. -/
theorem freeApp_comp (σ : G.functor.flip.obj p ⟶ H.functor.flip.obj p) (m : M) (c : C) :
    freeApp (τ ≫ σ) m c = freeApp τ m c ≫ freeApp σ m c := by
  simp [freeApp]

/-- A balanced transformation at free objects is given by its components at `p`. -/
theorem freeApp_natTrans (θ : F ⟶ G) (m : M) (c : C) :
    freeApp (((flipFunctor _ _ _).map θ.natTrans).app p) m c = (θ.natTrans.app m).app (c ⊙ₗ p) :=
  (Iso.inv_comp_eq _).2 (θ.comm m c p).symm

variable [Preadditive C] [Linear k C] (R : RetractGenerator k C N)

/-- The balanced transformation with given components at a retraction generator. -/
def extendBalanced (τ : F.functor.flip.obj R.p ⟶ G.functor.flip.obj R.p) : F ⟶ G where
  natTrans :=
    { app m :=
        { app n := (F.functor.obj m).map (R.incl n) ≫ freeApp τ m (R.coord.obj n) ≫
            (G.functor.obj m).map (R.proj n)
          naturality n n' f := by
            rw [← Functor.map_comp_assoc, R.incl_naturality, Functor.map_comp_assoc,
              reassoc_of% freeApp_naturality_right τ m, ← Functor.map_comp, R.proj_naturality]
            simp }
      naturality m m' f := by
        ext n
        simp only [NatTrans.comp_app]
        rw [← NatTrans.naturality_assoc, reassoc_of% freeApp_naturality_left τ f]
        simp }
  comm m c n := by
    have h : (R.coordIso c n).hom ⊵ₗ R.p ≫ R.proj (c ⊙ₗ n) =
        (αₗ c (R.coord.obj n) R.p).hom ≫ c ⊴ₗ R.proj n := by
      rw [← R.proj_action, Iso.hom_inv_id_assoc]
    dsimp only
    rw [← R.incl_action]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% freeApp_naturality_right τ m, ← Functor.map_comp, h,
      ← reassoc_of% F.balancing_naturality_right m c (R.incl n), reassoc_of% freeApp_tensor τ m c,
      ← Functor.map_comp, Iso.inv_hom_id_assoc, G.balancing_naturality_right]

end Free

section Semisimple

variable {k : Type w} [Field k] {B : Type (w + 1)} [Category.{w} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction B M] {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P]

/-- **A relative Deligne tensor product of a finite semisimple category with a module category
that has a retraction generator is semisimple.** -/
theorem isSemisimple_of_retractGenerator [IsFiniteAbelian k M] [IsSemisimple M]
    [IsLocallyFinite k P] {T : BalancedFunctor k B M N P} (hT : IsRelativeDeligneProduct k T)
    (R : RetractGenerator k B N) : IsSemisimple P := by
  refine IsRelativeDeligneProduct.isSemisimple_of_lifting k hT fun F G H θ φ hθ => ?_
  obtain ⟨τ, hτ⟩ := IsFiniteAbelian.exists_natTrans_lift_of_isSemisimple k
    (F.isRightExactBilinear.2 R.p) (G.isRightExactBilinear.2 R.p)
    (((flipFunctor _ _ _).map θ.natTrans).app R.p) (((flipFunctor _ _ _).map φ.natTrans).app R.p)
    (fun m => hθ m R.p)
  refine ⟨extendBalanced R τ, BalancedFunctor.Hom.ext (NatTrans.ext (funext fun m =>
    NatTrans.ext (funext fun n => ?_)))⟩
  change ((H.functor.obj m).map (R.incl n) ≫ freeApp τ m (R.coord.obj n) ≫
    (F.functor.obj m).map (R.proj n)) ≫ (θ.natTrans.app m).app n = (φ.natTrans.app m).app n
  have h := freeApp_comp τ (((flipFunctor _ _ _).map θ.natTrans).app R.p) m (R.coord.obj n)
  rw [Category.assoc, Category.assoc, NatTrans.naturality, ← freeApp_natTrans, ← reassoc_of% h,
    hτ, freeApp_natTrans]
  refine (NatTrans.naturality_assoc _ _ _).trans ?_
  rw [← Functor.map_comp, R.incl_proj, CategoryTheory.Functor.map_id, Category.comp_id]

end Semisimple

section Product

variable {k : Type w} [Field k]

/-- A universal balanced functor that commutes with the left action is a product of module
categories: the right lineators are the ones that the balancing and the left lineators give. -/
def productOfPreComposite {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
    {M N P : SemisimpleModuleCat k C} (q : PreComposite M N P)
    (hq : IsRelativeDeligneProduct k q.functor) : Product M N P :=
  ⟨{ functor := q.functor
     isRelativeDeligneProduct := hq
     leftLinear := q.leftLinear
     rightLinear := fun m =>
       rightLinearOfLineator (q.functor.functor.obj m) (fun n x => rightLineatorIso q m x n)
         (fun n _ _ g => rightLineatorIso_naturality_middle q m g n)
         (fun g x => rightLineatorIso_naturality_right q m g x)
         (fun n x y => rightLineatorIso_assoc q m n x y)
         (fun n => rightLineatorIso_unit q m n)
     isBimoduleBalanced := ⟨q.lineator_natural,
       fun f n x => rightLineatorIso_naturality_left q f n x,
       fun a m n x => linIso_rightLineatorIso q a m n x,
       q.lineator_balancing,
       fun m y n x => balIso_rightLineatorIso q m y n x⟩ },
    fun _ _ _ => rfl⟩

/-- **A module category has a product with one that has a retraction generator.** -/
theorem exists_product_of_retractGenerator {C : FinTensorCat.{w, w, w + 1} k}
    [BraidedCategory C.carrier] (M : SemisimpleModuleCat k C) {N : SemisimpleModuleCat k C}
    (R : RetractGenerator k C.carrier N.carrier) :
    ∃ P : SemisimpleModuleCat k C, Nonempty (Product M N P) := by
  obtain ⟨P₀, ⟨c⟩⟩ := FinBimodCat.exists_composite M.toBimod N.toBimod
  have : IsFiniteAbelian k M.toBimod.carrier := M.isFiniteAbelian
  have : IsFiniteAbelian k P₀.carrier := P₀.isFiniteAbelian
  have : IsSemisimple M.toBimod.carrier := M.isSemisimple
  let P : SemisimpleModuleCat k C :=
    { carrier := P₀.carrier
      isFiniteAbelian := P₀.isFiniteAbelian
      isSemisimple := isSemisimple_of_retractGenerator c.isRelativeDeligneProduct R
      leftAction_bilinear := P₀.leftAction_bilinear }
  let q : PreComposite M N P :=
    { functor := c.functor
      leftLinear := c.leftLinear
      lineator_natural := c.isBimoduleBalanced.1
      lineator_balancing := c.isBimoduleBalanced.2.2.2.1 }
  exact ⟨P, ⟨productOfPreComposite q c.isRelativeDeligneProduct⟩⟩

end Product

end FurtherTheory.PicardClosure

end
