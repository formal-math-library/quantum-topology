import Canon.Lemmas.HigherFusion.Ribbon.InclusionPictures
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# Restricting cells along operators on the parameters

A cell restricts along an operator on the simplex of its parameters, and its restriction includes
in it by a picture.  A picture to the cell whose parameters factor through the operator factors
uniquely through this inclusion with the given factorisation: the same set, map, rotations and
frames.

## Main definitions

* `HigherFusion.pictureParam`: the simplex of parameters, as a functor on pictures.
* `HigherFusion.Cell.restrictParam`, `HigherFusion.restrictPicture`

## Main results

* `HigherFusion.exists_unique_factor_restrictPicture`
-/

open scoped Matrix

open CategoryTheory HigherBord

noncomputable section

namespace HigherFusion

/-- The simplex of parameters of a cell, functorial in pictures. -/
def pictureParam : PictureCell ⥤ SimplexCategory where
  obj J := SimplexCategory.mk J.cell.dim
  map f := SimplexCategory.Hom.mk f.tube.param
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The cell restricted along an operator on its parameters. -/
def Cell.restrictParam (J : Cell) {m : ℕ} (α : Fin (m + 1) →o Fin (J.dim + 1)) : Cell :=
  ⟨m, J.len, fun i => (J.I i).spatial α, fun i _ _ h s => J.separated i h (ExtSimplex.map α s)⟩

/-- The inclusion of a restricted cell, as a picture. -/
def restrictPicture (J : Cell) {m : ℕ} (α : Fin (m + 1) →o Fin (J.dim + 1)) :
    PictureCell.mk (J.restrictParam α) ⟶ PictureCell.mk J :=
  (inclusionPicture (J.restrictParam α) J α (fun _ hx => hx) fun _ _ hx => hx).1

variable {J K : Cell} {m : ℕ} {α : Fin (m + 1) →o Fin (J.dim + 1)}

/-- The set of the inclusion of a restricted cell is its whole strand region. -/
theorem restrictPicture_U :
    (restrictPicture J α).tube.U = (J.restrictParam α).tubeSpace := by
  ext x
  exact ⟨fun h => ⟨h.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.1, h.2.1, h.2.2⟩⟩

/-- Composition with the inclusion of a restricted cell changes only the operator. -/
theorem comp_restrictPicture (g : PictureCell.mk K ⟶ PictureCell.mk (J.restrictParam α)) :
    (g ≫ restrictPicture J α).tube.U = g.tube.U ∧
      (g ≫ restrictPicture J α).tube.ψ = g.tube.ψ ∧
      (g ≫ restrictPicture J α).rot = g.rot ∧
      (g ≫ restrictPicture J α).frame = g.frame := by
  have hU : (g ≫ restrictPicture J α).tube.U = g.tube.U := by
    ext x
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rw [restrictPicture_U]
    exact g.tube.mapsTo x h
  have hmem : ∀ {x}, x ∈ g.tube.U → g.tube.toTarget x ∈ (restrictPicture J α).tube.U :=
    fun hx => restrictPicture_U.ge (g.tube.mapsTo _ hx)
  refine ⟨hU, funext fun x => ?_, ContinuousMap.ext fun s => one_mul _,
    funext fun x => funext fun t => ?_⟩
  · by_cases hx : x ∈ g.tube.U
    · exact (TubeMap.compMap_of_mem _ _ ⟨hx, hmem hx⟩).trans
        (Set.indicator_of_mem (hmem hx) Prod.fst)
    · exact ((g ≫ restrictPicture J α).tube.eq_zero x (hU.symm ▸ hx)).trans
        (g.tube.eq_zero x hx).symm
  · by_cases hx : x ∈ g.tube.U
    · refine (Picture.compFrame_of_mem _ _ ⟨hx, hmem hx⟩ t).trans ?_
      change (restrictPicture J α).tube.U.indicator (1 : SpacePoint _ → unitInterval →
        Matrix (Fin 3) (Fin 3) ℝ) (g.tube.toTarget x) t * g.frame x t = g.frame x t
      rw [Set.indicator_of_mem (hmem hx)]
      exact one_mul _
    · exact ((g ≫ restrictPicture J α).frame_eq_zero x (hU.symm ▸ hx) t).trans
        (g.frame_eq_zero x hx t).symm

/-- A tube to a cell whose operator factors is a tube to the restricted cell. -/
theorem isTubeMap_restrictParam (f : TubeMap K J) (r : Fin (K.dim + 1) →o Fin (m + 1))
    (hr : f.param = α.comp r) : IsTubeMap K (J.restrictParam α) r f.U f.ψ := by
  have e : ∀ s, ExtSimplex.map f.param s = ExtSimplex.map α (ExtSimplex.map r s) := fun s => by
    rw [hr, OrderHom.comp_coe]
    exact ExtSimplex.map_comp (r : _ → _) (α : _ → _) s
  refine ⟨f.isOpen, f.subset, f.eq_zero, fun x hx => ?_, f.smooth, f.submersion, f.det_nonneg,
    fun x hx h => ?_, fun x hx h => ?_, fun L hL hLc => ?_, fun L hL hLc W hW hWc => ?_⟩
  · have h := f.mapsTo x hx
    rw [e] at h
    exact h
  · have h := f.singular x hx h
    rw [e] at h
    exact h
  · have h := f.cut x hx h
    rw [e] at h
    exact h
  · obtain ⟨L', hL', hLc', h⟩ := f.bounded L hL hLc
    refine ⟨((Prod.fst '' L') ×ˢ ((fun x => ExtSimplex.map r x.2) '' L)) ∩
      (fun z => (z.1, ExtSimplex.map α z.2)) ⁻¹' L', fun z hz => hL' hz.2,
      ((hLc'.image continuous_fst).prod
        (hLc.image ((ExtSimplex.continuous_map r).comp' continuous_snd))).inter_right
          (hLc'.isClosed.preimage
            (continuous_fst.prodMk ((ExtSimplex.continuous_map α).comp' continuous_snd))),
      fun x hx hxL => ⟨⟨⟨_, h x hx hxL, rfl⟩, x, hxL, rfl⟩, ?_⟩⟩
    have h' := h x hx hxL
    rw [e] at h'
    exact h'
  · have hS := f.proper L hL hLc ((fun z => (z.1, ExtSimplex.map α z.2)) '' W)
      (by rintro _ ⟨z, hz, rfl⟩
          exact ⟨(hW hz).1, (hW hz).2.1, (hW hz).2.2⟩)
      (hWc.image (continuous_fst.prodMk ((ExtSimplex.continuous_map α).comp' continuous_snd)))
    have hc : ContinuousOn (fun x => (f.ψ x, ExtSimplex.map r x.2))
        {x ∈ f.U | x ∈ L ∧ (f.ψ x, ExtSimplex.map f.param x.2) ∈
          (fun z => (z.1, ExtSimplex.map α z.2)) '' W} :=
      ((continuous_fst.comp_continuousOn f.continuousOn_toTarget).mono fun x hx => hx.1).prodMk
        ((ExtSimplex.continuous_map r).comp' continuous_snd).continuousOn
    convert hS.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hS.isClosed hWc.isClosed)
      Set.inter_subset_left using 1
    ext x
    refine ⟨fun ⟨hx, hxL, hxW⟩ => ⟨⟨hx, hxL, _, hxW, ?_⟩, hxW⟩,
      fun ⟨⟨hx, hxL, _⟩, hxW⟩ => ⟨hx, hxL, hxW⟩⟩
    exact (congrArg (Prod.mk (f.ψ x)) (e x.2)).symm

/-- **A picture to a cell whose operator factors through an operator factors uniquely through
the inclusion of the restricted cell.** -/
theorem exists_unique_factor_restrictPicture (f : PictureCell.mk K ⟶ PictureCell.mk J)
    (r : Fin (K.dim + 1) →o Fin (m + 1)) (hr : f.tube.param = α.comp r) :
    ∃! g : PictureCell.mk K ⟶ PictureCell.mk (J.restrictParam α),
      g ≫ restrictPicture J α = f ∧ g.tube.param = r := by
  let g : PictureCell.mk K ⟶ PictureCell.mk (J.restrictParam α) :=
    ⟨(⟨(r, f.tube.U, f.tube.ψ), isTubeMap_restrictParam f.tube r hr⟩, f.rot, f.frame), f.2⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := comp_restrictPicture g
  refine ⟨g, ⟨Picture.ext (TubeMap.ext hr.symm h₁ h₂) h₃ h₄, rfl⟩, ?_⟩
  rintro g' ⟨rfl, hg'⟩
  obtain ⟨k₁, k₂, k₃, k₄⟩ := comp_restrictPicture g'
  exact Picture.ext (TubeMap.ext hg' k₁.symm k₂.symm) k₃.symm k₄.symm

end HigherFusion
