/-
Maps of modules act on the tensor product over an A∞ category.
-/
import Canon.Lemmas.FurtherNotions.CutDiagram.Functoriality

/-!
# Maps of modules and the tensor product

## Main definitions

* `FurtherNotions.AInfinityTensorProduct.RightModuleMap M M'`: the maps of right modules.
* `FurtherNotions.AInfinityTensorProduct.RightModuleMap.tensor g N`: the map of the tensor products.
-/

open CategoryTheory Limits MonoidalCategory Set
open PLBlob PLBlob.CutDiagram FurtherNotions.CutDiagram FurtherNotions.HomotopyColimit

universe w

noncomputable section

namespace FurtherNotions.AInfinityTensorProduct

variable {K : Type w} [CommRing K] {Obj : Type}
  {hom : Obj → Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} {A : AInfinityCategory hom}
  {right right' right'' left : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ}

/-- A map of right modules: chain maps for all labels and intervals that commute with
homeomorphisms and with the action of the category. -/
structure RightModuleMap (M : A.RightModule right) (M' : A.RightModule right') where
  /-- The chain maps. -/
  app (x : Obj) : right x ⟶ right' x
  act_app (x y : Obj) {a b c : ℝ} (h : a < b) (h' : b < c) :
    M.act x y h h' ≫ (app y).app _ = (app x).app _ ▷ _ ≫ M'.act x y h h'

namespace RightModuleMap

variable {M : A.RightModule right} {M' : A.RightModule right'} {M'' : A.RightModule right''}

variable (M) in
/-- The identity. -/
def id : RightModuleMap M M where
  app _ := 𝟙 _
  act_app x y _ _ _ h h' := by
    simp

/-- The composition. -/
def comp (g : RightModuleMap M M') (g' : RightModuleMap M' M'') : RightModuleMap M M'' where
  app x := g.app x ≫ g'.app x
  act_app x y _ _ _ h h' := by
    simp [g'.act_app, reassoc_of% g.act_app x y h h']

variable (g : RightModuleMap M M') (g' : RightModuleMap M' M'') (N : A.LeftModule left)

/-- The map on the diagrams on the permissible decompositions. -/
def diagramMap : AInfinityCategory.decompositionDiagram M N ⟶
    (cutsMove (RelEmbedding.refl _)).monotone.functor ⋙
      AInfinityCategory.decompositionDiagram M' N :=
  diagramMove (C := Ioo (0 : ℝ) 1) (C' := Ioo (0 : ℝ) 1) (Obj := Obj)
    (H := fun u v h => (hom u.2 v.2).obj (.mk (Subtype.coe_lt_coe.2 h)))
    (E := fun u => (left u.2).obj (.mk u.1.2.2)) (S := fun u => (right u.2).obj (.mk u.1.2.1))
    (H' := fun u v h => (hom u.2 v.2).obj (.mk (Subtype.coe_lt_coe.2 h)))
    (E' := fun u => (left u.2).obj (.mk u.1.2.2)) (S' := fun u => (right' u.2).obj (.mk u.1.2.1))
    (RelEmbedding.refl _)
    (fun u v w h h' => A.comp u.2 v.2 w.2 h h') (fun u v h => N.act u.2 v.2 h v.1.2.2)
    (fun u v h => M.act u.2 v.2 u.1.2.1 h)
    (fun u v w h h' => A.comp u.2 v.2 w.2 h h') (fun u v h => N.act u.2 v.2 h v.1.2.2)
    (fun u v h => M'.act u.2 v.2 u.1.2.1 h) (fun _ _ _ => 𝟙 _) (fun _ => 𝟙 _)
    (fun u => (g.app u.2).app _)
    (fun _ _ _ _ _ => (Category.comp_id _).trans
      ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm)
    (fun _ _ _ => (Category.comp_id _).trans
      ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm)
    (fun u v h => (g.act_app u.2 v.2 u.1.2.1 h).trans
      (congrArg (· ≫ _) (tensorHom_id _ _).symm)) _ _ _ _ _ _

/-- The **map of the tensor products**. -/
def tensor : AInfinityCategory.tensorProduct M N ⟶ AInfinityCategory.tensorProduct M' N :=
  hocolimMap _ (g.diagramMap N)

theorem tensor_id : (RightModuleMap.id M).tensor N = 𝟙 _ := by
  let α : AInfinityCategory.decompositionDiagram M N ⟶
      (OrderHom.id : _ →o _).monotone.functor ⋙ AInfinityCategory.decompositionDiagram M N :=
    { app _ := 𝟙 _
      naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm }
  exact (hocolimMap_congr cutsMove_refl (α' := α) fun x =>
    sumMove_refl (C := Ioo (0 : ℝ) 1) (Obj := Obj)
      (H := fun u v h => (hom u.2 v.2).obj (.mk (Subtype.coe_lt_coe.2 h)))
      (E := fun u => (left u.2).obj (.mk u.1.2.2)) (S := fun u => (right u.2).obj (.mk u.1.2.1))
      x.ofDual.1).trans (hocolimMap_id α fun _ => rfl)

theorem tensor_comp : (g.comp g').tensor N = g.tensor N ≫ g'.tensor N := by
  let γ : AInfinityCategory.decompositionDiagram M N ⟶
      ((cutsMove (RelEmbedding.refl _)).comp (cutsMove (RelEmbedding.refl _))).monotone.functor ⋙
        AInfinityCategory.decompositionDiagram M'' N :=
    g.diagramMap N ≫ Functor.whiskerLeft (cutsMove (RelEmbedding.refl _)).monotone.functor
      (g'.diagramMap N)
  refine (hocolimMap_congr (cutsMove_trans (RelEmbedding.refl _) (RelEmbedding.refl _)) (α' := γ)
    fun x => ?_).trans (hocolimMap_comp _ _ _ _ γ fun _ => rfl)
  have h := sumMove_trans (C := Ioo (0 : ℝ) 1) (C' := Ioo (0 : ℝ) 1) (C'' := Ioo (0 : ℝ) 1)
    (Obj := Obj) (H := fun u v h => (hom u.2 v.2).obj (.mk (Subtype.coe_lt_coe.2 h)))
    (E := fun u => (left u.2).obj (.mk u.1.2.2)) (S := fun u => (right u.2).obj (.mk u.1.2.1))
    (H' := fun u v h => (hom u.2 v.2).obj (.mk (Subtype.coe_lt_coe.2 h)))
    (E' := fun u => (left u.2).obj (.mk u.1.2.2)) (S' := fun u => (right' u.2).obj (.mk u.1.2.1))
    (H'' := fun u v h => (hom u.2 v.2).obj (.mk (Subtype.coe_lt_coe.2 h)))
    (E'' := fun u => (left u.2).obj (.mk u.1.2.2)) (S'' := fun u => (right'' u.2).obj (.mk u.1.2.1))
    (RelEmbedding.refl _) (RelEmbedding.refl _) (fun _ _ _ => 𝟙 _) (fun _ => 𝟙 _)
    (fun u => (g.app u.2).app _) (fun _ _ _ => 𝟙 _) (fun _ => 𝟙 _) (fun u => (g'.app u.2).app _)
    x.ofDual.1
  refine .trans (congrArg (· ≫ _) ?_) h
  exact sumMove_congr (fun _ _ _ => (Category.id_comp _).symm) (fun _ => (Category.id_comp _).symm)
    (fun _ => rfl) _

theorem cuts_congr {x x' : Finset (Ioo (0 : ℝ) 1)} (e : x = x') (hx : x.Nonempty)
    (hx' : x'.Nonempty) {β : x → Obj} {β' : x' → Obj} {l : List (Ioo (0 : ℝ) 1 × Obj)}
    (hl : labelled x β = l) (hl' : labelled x' β' = l) (h : l.Pairwise (·.1 < ·.1)) :
    AInfinityCategory.cuts M N hx hl h = AInfinityCategory.cuts M N hx' hl' h := by
  subst e
  obtain rfl := labelled_injective (hl.trans hl'.symm)
  rfl

/-- The map of the tensor products on the pieces of one cut. -/
theorem cut_tensor (u : Ioo (0 : ℝ) 1 × Obj) : AInfinityCategory.cut M N u ≫ g.tensor N =
    (g.app u.2).app _ ▷ _ ≫ AInfinityCategory.cut M' N u := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (vertex_hocolimMap _ _ _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (incl_sumMove _ _ _ _ _ _)).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (· ≫ _) (tensorHom_id _ _)).trans
    (congrArg (_ ≫ ·) ?_))
  exact cuts_congr N Finset.map_refl _ _ _ _ _

end RightModuleMap

end FurtherNotions.AInfinityTensorProduct

end
