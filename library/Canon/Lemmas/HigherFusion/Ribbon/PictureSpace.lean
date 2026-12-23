/-
The simplicial set of pictures into the cell of one point over the parameters of a cell.
-/
import Canon.Lemmas.HigherFusion.Ribbon.SpreadSpace

/-!
# Pictures into the cell of one point over a cell

The pictures into the cell of one point from the restrictions of a cell along operators on its
parameters are the simplices of a simplicial set over its simplex of parameters: an operator acts
by composition with the inclusion, that is by preimages.

## Main definitions

* `HigherFusion.PictureSimplex J p`: the simplices.
* `HigherFusion.pictureSSet J`: the simplicial set.
-/

open CategoryTheory Simplicial Opposite HigherBord Set

noncomputable section

namespace HigherFusion

variable {J : Cell} {p q r : ℕ}

/-- A picture into the cell of one point from a restriction of the cell `J`. -/
structure PictureSimplex (J : Cell) (p : ℕ) where
  /-- The operator on the parameters. -/
  param : Fin (p + 1) →o Fin (J.dim + 1)
  /-- The picture. -/
  picture : PictureCell.mk (J.restrictParam param) ⟶ PictureCell.mk pointCell

/-- The inclusion of a further restricted cell. -/
def restrictPictureTo (θ : Fin (p + 1) →o Fin (J.dim + 1)) (α : Fin (q + 1) →o Fin (p + 1)) :
    PictureCell.mk (J.restrictParam (θ.comp α)) ⟶ PictureCell.mk (J.restrictParam θ) :=
  (inclusionPicture (J.restrictParam (θ.comp α)) (J.restrictParam θ) α
    (fun x hx => (mem_box_restrictParam_comp θ α x).1 hx)
    fun i x hx => (inSlab_restrictParam_comp θ α i x).1 hx).1

/-- Composition with the inclusion takes preimages. -/
theorem restrictPictureTo_comp (θ : Fin (p + 1) →o Fin (J.dim + 1))
    (α : Fin (q + 1) →o Fin (p + 1)) {K : Cell}
    (f : PictureCell.mk (J.restrictParam θ) ⟶ PictureCell.mk K) :
    (restrictPictureTo θ α ≫ f).tube.U = overParam α ⁻¹' f.tube.U ∧
      (∀ x, (restrictPictureTo θ α ≫ f).tube.ψ x = f.tube.ψ (overParam α x)) ∧
      (restrictPictureTo θ α ≫ f).rot =
        f.rot.comp ⟨ExtSimplex.map α, ExtSimplex.continuous_map α⟩ ∧
      ∀ x, (restrictPictureTo θ α ≫ f).frame x = f.frame (overParam α x) := by
  have hin : ∀ {x : SpacePoint q}, overParam α x ∈ f.tube.U →
      x ∈ (restrictPictureTo θ α).tube.U := fun {x} hx =>
    have h := f.tube.subset hx
    ⟨(mem_box_restrictParam_comp θ α x).2 h.1, h⟩
  have htarget : ∀ {x : SpacePoint q}, x ∈ (restrictPictureTo θ α).tube.U →
      (restrictPictureTo θ α).tube.toTarget x = overParam α x := fun hx =>
    Prod.ext (indicator_of_mem hx _) rfl
  have hU : (restrictPictureTo θ α ≫ f).tube.U = overParam α ⁻¹' f.tube.U := by
    ext x
    exact ⟨fun h => (congrArg (· ∈ f.tube.U) (htarget h.1)).mp h.2,
      fun h => ⟨hin h, (congrArg (· ∈ f.tube.U) (htarget (hin h))).mpr h⟩⟩
  refine ⟨hU, fun x => ?_, ContinuousMap.ext fun s => mul_one _, fun x => ?_⟩
  · by_cases hx : x ∈ (restrictPictureTo θ α ≫ f).tube.U
    · exact (TubeMap.compMap_of_mem _ _ hx).trans (congrArg f.tube.ψ (htarget hx.1))
    · exact ((restrictPictureTo θ α ≫ f).tube.eq_zero x hx).trans
        (f.tube.eq_zero _ (hU ▸ hx : x ∉ overParam α ⁻¹' f.tube.U)).symm
  · funext t
    by_cases hx : x ∈ (restrictPictureTo θ α ≫ f).tube.U
    · refine (Picture.compFrame_of_mem _ _ hx t).trans ?_
      change _ * (restrictPictureTo θ α).tube.U.indicator (1 : SpacePoint _ → unitInterval →
        Matrix (Fin 3) (Fin 3) ℝ) x t = _
      rw [indicator_of_mem hx.1, htarget hx.1]
      exact mul_one _
    · exact ((restrictPictureTo θ α ≫ f).frame_eq_zero x hx t).trans
        (f.frame_eq_zero _ (hU ▸ hx : x ∉ overParam α ⁻¹' f.tube.U) t).symm

/-- Pictures with the same operator, set, map, rotations and frames are equal. -/
theorem PictureSimplex.ext' {a b : PictureSimplex J p} (h₀ : a.param = b.param)
    (h₁ : a.picture.tube.U = b.picture.tube.U) (h₂ : a.picture.tube.ψ = b.picture.tube.ψ)
    (h₃ : a.picture.rot = b.picture.rot) (h₄ : a.picture.frame = b.picture.frame) : a = b := by
  obtain ⟨θ, f⟩ := a
  obtain ⟨θ', g⟩ := b
  subst h₀
  exact congrArg _ (Picture.ext (TubeMap.ext (OrderHom.ext _ _ (funext fun i =>
    Subsingleton.elim (α := Fin 1) _ _)) h₁ h₂) h₃ h₄)

/-- The restriction of a picture along an operator. -/
def PictureSimplex.restrict (α : Fin (q + 1) →o Fin (p + 1)) (a : PictureSimplex J p) :
    PictureSimplex J q :=
  ⟨a.param.comp α, restrictPictureTo a.param α ≫ a.picture⟩

/-- The set of a restriction. -/
theorem PictureSimplex.restrict_U (α : Fin (q + 1) →o Fin (p + 1)) (a : PictureSimplex J p) :
    (a.restrict α).picture.tube.U = overParam α ⁻¹' a.picture.tube.U :=
  (restrictPictureTo_comp a.param α a.picture).1

/-- The map of a restriction. -/
theorem PictureSimplex.restrict_ψ (α : Fin (q + 1) →o Fin (p + 1)) (a : PictureSimplex J p)
    (x : SpacePoint q) :
    (a.restrict α).picture.tube.ψ x = a.picture.tube.ψ (overParam α x) :=
  (restrictPictureTo_comp a.param α a.picture).2.1 x

/-- The rotations of a restriction. -/
theorem PictureSimplex.restrict_rot (α : Fin (q + 1) →o Fin (p + 1)) (a : PictureSimplex J p) :
    (a.restrict α).picture.rot =
      a.picture.rot.comp ⟨ExtSimplex.map α, ExtSimplex.continuous_map α⟩ :=
  (restrictPictureTo_comp a.param α a.picture).2.2.1

/-- The frames of a restriction. -/
theorem PictureSimplex.restrict_frame (α : Fin (q + 1) →o Fin (p + 1)) (a : PictureSimplex J p)
    (x : SpacePoint q) :
    (a.restrict α).picture.frame x = a.picture.frame (overParam α x) :=
  (restrictPictureTo_comp a.param α a.picture).2.2.2 x

/-- Restriction of pictures along the identity changes nothing. -/
theorem PictureSimplex.restrict_id (a : PictureSimplex J p) : a.restrict OrderHom.id = a :=
  PictureSimplex.ext' rfl
    ((a.restrict_U _).trans
      (Set.ext fun x => iff_of_eq (congrArg (· ∈ a.picture.tube.U) (overParam_id x))))
    (funext fun x => (a.restrict_ψ _ x).trans (congrArg _ (overParam_id x)))
    ((a.restrict_rot _).trans
      (ContinuousMap.ext fun s => congrArg a.picture.rot (ExtSimplex.map_id s)))
    (funext fun x => (a.restrict_frame _ x).trans (congrArg _ (overParam_id x)))

/-- Restriction of pictures in two steps is restriction along the composite. -/
theorem PictureSimplex.restrict_comp (α : Fin (q + 1) →o Fin (p + 1))
    (β : Fin (r + 1) →o Fin (q + 1)) (a : PictureSimplex J p) :
    a.restrict (α.comp β) = (a.restrict α).restrict β :=
  PictureSimplex.ext' rfl
    ((a.restrict_U _).trans (((Set.ext fun (x : SpacePoint r) => iff_of_eq
      (congrArg (· ∈ a.picture.tube.U) (overParam_comp α β x))).trans
        (congrArg (overParam β ⁻¹' ·) (a.restrict_U α)).symm).trans
          ((a.restrict α).restrict_U β).symm))
    (funext fun x => (a.restrict_ψ _ x).trans (((congrArg _ (overParam_comp α β x)).trans
      (a.restrict_ψ α _).symm).trans ((a.restrict α).restrict_ψ β x).symm))
    ((a.restrict_rot _).trans (((ContinuousMap.ext fun (s : ExtSimplex r) =>
      congrArg a.picture.rot (ExtSimplex.map_comp β α s)).trans
        (congrArg (fun γ => γ.comp ⟨ExtSimplex.map β, ExtSimplex.continuous_map β⟩)
          (a.restrict_rot α)).symm).trans ((a.restrict α).restrict_rot β).symm))
    (funext fun x => (a.restrict_frame _ x).trans (((congrArg _ (overParam_comp α β x)).trans
      (a.restrict_frame α _).symm).trans ((a.restrict α).restrict_frame β x).symm))

variable (J)

/-- The pictures into the cell of one point over the parameters of a cell, as a simplicial set. -/
def pictureSSet : SSet.{0} where
  obj L := PictureSimplex J L.unop.len
  map f := TypeCat.ofHom (PictureSimplex.restrict f.unop.toOrderHom)
  map_id L := by
    ext a : 3
    exact a.restrict_id
  map_comp f g := by
    ext a : 3
    exact a.restrict_comp f.unop.toOrderHom g.unop.toOrderHom

/-- The operator of a picture. -/
def pictureProj : pictureSSet J ⟶ Δ[J.dim] where
  app _ := TypeCat.ofHom fun a => paramSimplex J a.param
  naturality _ _ _ := rfl

end HigherFusion

end
