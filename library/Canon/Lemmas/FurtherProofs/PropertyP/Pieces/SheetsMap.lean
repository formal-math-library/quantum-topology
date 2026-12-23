/-
Maps between copies of a three-manifold.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.LayerMap
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SheetsCylinder

/-!
# Maps between copies of a three-manifold

## Main results

* `FurtherProofs.PropertyP.contMDiff_sheets`: functions on the copies.
* `FurtherProofs.PropertyP.isFrameEmbedding_sheetsMk`,
  `FurtherProofs.PropertyP.isFrameEmbedding_sheetsMap`: the copies are mapped to other copies.
-/

open scoped Manifold ContDiff
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {ι κ N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {f : Fin 3 → (y : N) → TangentSpace J y}

/-- **A function on the copies** is smooth if it is smooth on every copy. -/
theorem contMDiff_sheets {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q]
    {F : ι → N → Q} (hF : ∀ a, ContMDiff J I ∞ (F a)) :
    ContMDiff J I ∞ fun y : Sheets ι N => F (Sheets.index y) (Sheets.proj y) := fun y => by
  refine (((hF (Sheets.index y)).comp Sheets.isLocalDiffeomorph_proj.contMDiff)
    y).congr_of_eventuallyEq ?_
  filter_upwards [(Sheets.isOpen_index (N := N) (Sheets.index y)).mem_nhds rfl] with z hz
  rw [show Sheets.index z = Sheets.index y from hz, comp_apply]

variable {G : Type} [Group G] [MulAction G N]

/-- **A copy** of a framed three-manifold. -/
theorem isFrameEmbedding_sheetsMk (ε : ι → ℤˣ) (a : ι) :
    IsFrameEmbedding J J G (fun i y => ((ε a : ℤ) : ℝ) • f i y) (sheetsFrame ε f)
      (Sheets.mk a) where
  isLocalDiffeomorph y := IsLocalDiffeomorphAt.of_comp_left (q := Sheets.proj)
    (Sheets.isOpenEmbedding_mk a).continuous.continuousAt (Sheets.isLocalDiffeomorph_proj _)
    ((Diffeomorph.refl J N ∞).isLocalDiffeomorph y)
  injective := (Sheets.isOpenEmbedding_mk a).injective
  map_smul _ _ := rfl
  mfderiv_eq i y := by
    have h1 : IsLocalDiffeomorph J J ∞ (Sheets.proj : Sheets ι N → N) :=
      Sheets.isLocalDiffeomorph_proj
    refine ((h1 _).mfderivToContinuousLinearEquiv (by simp)).injective ?_
    refine (mfderiv_comp_apply y ((h1 _).mdifferentiableAt (by simp))
      ((Sheets.contMDiff_mk (n := ∞) a y).mdifferentiableAt (by simp)) _).symm.trans ?_
    exact (DFunLike.congr_fun (mfderiv_id (I := J) (x := y)) _).trans
      (mfderiv_proj_sheetsFrame i (Sheets.mk a y)).symm

/-- **Copies** of a framed three-manifold are mapped to other copies. -/
theorem isFrameEmbedding_sheetsMap {p : ι → κ} (hp : Injective p) (ε : κ → ℤˣ) :
    IsFrameEmbedding J J G (sheetsFrame (fun a => ε (p a)) f) (sheetsFrame ε f)
      (Sheets.map p id) where
  isLocalDiffeomorph y := IsLocalDiffeomorphAt.of_comp_left (q := Sheets.proj)
    (Sheets.continuous_map p continuous_id).continuousAt (Sheets.isLocalDiffeomorph_proj _)
    (Sheets.isLocalDiffeomorph_proj y)
  injective y z h := by
    have h1 := congrArg Sheets.proj h
    exact Sigma.ext (hp (congrArg Sheets.index h)) (heq_of_eq h1)
  map_smul _ _ := rfl
  mfderiv_eq i y := by
    have h1 : IsLocalDiffeomorph J J ∞ (Sheets.proj : Sheets κ N → N) :=
      Sheets.isLocalDiffeomorph_proj
    refine ((h1 _).mfderivToContinuousLinearEquiv (by simp)).injective ?_
    refine (mfderiv_comp_apply y ((h1 _).mdifferentiableAt (by simp))
      ((Sheets.contMDiff_map (n := ∞) p contMDiff_id y).mdifferentiableAt (by simp)) _).symm.trans
        ?_
    exact (mfderiv_proj_sheetsFrame i y).trans (mfderiv_proj_sheetsFrame i (Sheets.map p id y)).symm

end FurtherProofs.PropertyP
