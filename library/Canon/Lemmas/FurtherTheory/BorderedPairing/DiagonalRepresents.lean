/-
The diagonal diagram represents the solid torus.
-/
import Canon.BorderedFloer.AnalyticDiagram
import Canon.Lemmas.BorderedFloer.SolidTorusRepresents.Represents
import Canon.Lemmas.FurtherTheory.BorderedPairing.SlantedPiece
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# The diagonal diagram of the solid torus

The diagonal diagram has the arcs of the standard one and another `β`-circle.  The shear of the
solid torus that makes this circle a meridian carries the splitting by the standard diagram to one
by the diagonal diagram.

## Main results

* `BorderedFloer.SolidModel.diagonalTorus_represents`: the diagram represents the solid torus, with
  the boundary parametrised by a shear.
-/

open scoped Manifold ContDiff Real Topology
open Set Complex Module Function HeegaardFloer BorderedFloer.PointedMatchedCircle
open BorderedFloer.AnalyticDiagramTest (solidTorus diagonalTorus torusCircle diagonal)

noncomputable section

namespace BorderedFloer.SolidModel

/-- The shear changes the parametrisation of the boundary by an integer matrix. -/
theorem shear_boundaryMap (x : torusCircle.Surface) :
    shear (-1) (boundaryMap x) = framed torusCircle !![1, 0; -1, 1] x := by
  rw [← framed_one]
  induction x using Quot.ind with
  | mk x =>
    change shear (-1) (atAngles 1 (plane 1 (toAngles x))) = atAngles 1 (plane _ (toAngles x))
    rw [plane_one, shear_atAngles (-1) one_pos le_rfl]

/-- An embedding off the core stays one after a shear. -/
theorem isEmbedding_shear_comp {X : Type*} [TopologicalSpace X] {F : X → SolidModel}
    (hF : Topology.IsEmbedding F) (h : ∀ x, (coe (F x)).1 ≠ 0) (n : ℤ) :
    Topology.IsEmbedding (shear n ∘ F) :=
  (isEmbedding_shear n).comp (hF.codRestrict {y : SolidModel | (coe y).1 ≠ 0} h)

/-- The outer piece does not meet the core. -/
theorem ne_zero_of_mem_outerPiece {y : SolidModel} (hy : y ∈ outerPiece) : (coe y).1 ≠ 0 :=
  norm_pos_iff.1 ((wall_pos y).trans_le hy.2)

/-- The wall does not meet the core. -/
theorem wallMap_ne_zero {q : AngleTorus} (hq : q ≠ solidTorus.puncture) :
    (coe (wallMap q)).1 ≠ 0 :=
  norm_pos_iff.1 (by linarith [(wallMap_spec hq).2.2.1])

/-- The sheared wall. -/
def slantedMap (q : AngleTorus) : SolidModel := shear (-1) (wallMap q)

/-- The sheared wall is a smooth regular surface in the interior. -/
theorem slantedMap_regular {q : AngleTorus} (hq : q ≠ solidTorus.puncture) :
    (𝓡∂ 3).IsInteriorPoint (slantedMap q) ∧ ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ slantedMap q ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) slantedMap q) := by
  obtain ⟨h1, h2, -, h4⟩ := wallMap_regular hq
  obtain ⟨hs, A, hA, -⟩ := preservesAt_shear (-1) (wallMap_ne_zero hq)
  refine ⟨?_, hs.comp q h2, ?_⟩
  · have := (isInteriorPoint_iff _).1 h1
    rw [slantedMap, isInteriorPoint_iff, coe_shear]
    exact this
  · rw [show slantedMap = shear (-1) ∘ wallMap from rfl,
      mfderiv_comp q (hs.mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp))]
    exact fun v w h => h4 (A.injective ((hA _).trans (h.trans (hA _).symm)))

/-- At the puncture the sheared wall fills up continuously to the marked circle. -/
theorem continuousOn_slanted_collar :
    ContinuousOn (fun v : ℝ × ℝ => if v.2 = 0 then
        framed torusCircle !![1, 0; -1, 1] (Surface.markedCircle torusCircle v.1)
      else slantedMap (solidTorus.endChart.symm
        ((v.2 : ℂ) * Complex.exp ((turn v.1 : ℂ) * Complex.I)))) (Icc 0 1 ×ˢ Ico 0 1) := by
  let f : ℝ × ℝ → SolidModel := fun v => if v.2 = 0 then
      boundaryMap (Surface.markedCircle torusCircle v.1)
    else wallMap (solidTorus.endChart.symm
      ((v.2 : ℂ) * Complex.exp ((turn v.1 : ℂ) * Complex.I)))
  have hc : ∀ v ∈ Icc (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, (coe (f v)).1 ≠ 0 := fun v hv => by
    simp only [f]
    split_ifs with h
    · have hb : boundaryMap (Surface.markedCircle torusCircle v.1) ∈ range boundaryMap :=
        mem_range_self _
      rw [isBorderedManifold.isEmbedding_boundary.2, boundary_eq] at hb
      exact norm_ne_zero_iff.1 (by rw [hb]; exact one_ne_zero)
    · refine wallMap_ne_zero fun h' => h ?_
      obtain ⟨-, h0, ht, -⟩ := solidTorus.endChart_spec
      have hn : ‖(v.2 : ℂ) * Complex.exp ((turn v.1 : ℂ) * Complex.I)‖ = v.2 := by
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hv.2.1]
      have := solidTorus.endChart.right_inv
        (show (v.2 : ℂ) * Complex.exp ((turn v.1 : ℂ) * Complex.I) ∈ _ by
          rw [ht, mem_ball_zero_iff, hn]
          exact hv.2.2)
      rw [h', h0] at this
      rw [← hn, ← this, norm_zero]
  have hf : ContinuousOn f (Icc 0 1 ×ˢ Ico 0 1) := continuousOn_collar
  refine ContinuousOn.congr (f := shear (-1) ∘ f) (fun v hv =>
    (preservesAt_shear (-1) (hc v hv)).1.continuousAt.comp_continuousWithinAt (hf v hv))
    fun v hv => ?_
  simp only [comp_apply, f, slantedMap]
  split_ifs with h
  · exact (shear_boundaryMap _).symm
  · rfl

/-- The orientation of the sheared wall followed by a vector into the inner piece is positive. -/
theorem isCooriented_slantedMap :
    diagonalTorus.IsCooriented orientation slantedMap (shear (-1) '' innerPiece) := by
  intro (x : AngleTorus) (hx : x ≠ solidTorus.puncture)
  obtain ⟨γ, b, hγ0, hγ, hγd, h2, h0, h1, hb⟩ := isCooriented_wallMap x hx
  obtain ⟨hs, A, hA, hAo⟩ := preservesAt_shear (-1) (wallMap_ne_zero hx)
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 3) wallMap x :=
    (wallMap_regular hx).2.1.mdifferentiableAt (by simp)
  have hG : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) (shear (-1)) (wallMap x) :=
    hs.mdifferentiableAt (by simp)
  have hG' : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) (shear (-1)) (γ 0) := hγ0.symm ▸ hG
  have hm : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) slantedMap x v =
      mfderiv (𝓡∂ 3) (𝓡∂ 3) (shear (-1)) (wallMap x) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) wallMap x v) :=
    fun v => congrArg (fun L => L v) (mfderiv_comp x hG hd)
  refine ⟨shear (-1) ∘ γ, b.map A, congrArg (shear (-1)) hγ0,
    hγ.mono fun t ht => mem_image_of_mem _ ht, hG'.comp 0 hγd, ?_, ?_, ?_, ?_⟩
  · refine (Basis.map_apply b A _).trans ((hA _).trans ?_)
    rw [mfderiv_comp (0 : ℝ) hG' hγd, hγ0]
    exact congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) (shear (-1)) (wallMap x)) h2
  · exact (Basis.map_apply b A _).trans ((hA _).trans ((congrArg _ h0).trans (hm 1).symm))
  · exact (Basis.map_apply b A _).trans ((hA _).trans ((congrArg _ h1).trans (hm Complex.I).symm))
  · exact (Basis.orientation_map b A).trans ((congrArg (_root_.Orientation.map _ A) hb).trans
      ((Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo))

/-- **The diagonal diagram represents the solid torus**, its boundary parametrised so that the
diagonal circle bounds a disc. -/
theorem diagonalTorus_represents :
    diagonalTorus.Represents orientation (framed torusCircle !![1, 0; -1, 1]) := by
  have hdet : (!![1, 0; -1, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by simp [Matrix.det_fin_two]
  obtain ⟨hcover, hinter, hout, hin⟩ := pieces_spec
  obtain ⟨fβ, hfβ⟩ := exists_homeomorph_image_innerPiece
  obtain ⟨fα, hfα⟩ := exists_homeomorph_outerPiece
  obtain ⟨D, hD1, hD2, hD3, hD4⟩ := exists_diagonal_disc
  have hσ : Injective (shear (-1)) := (shear (-1)).injective
  have hcomp : ∀ s, framed torusCircle !![1, 0; -1, 1] '' s = shear (-1) '' (boundaryMap '' s) :=
    fun s => by
      rw [image_image]
      exact image_congr fun x _ => (shear_boundaryMap x).symm
  have hran : range (framed torusCircle !![1, 0; -1, 1]) = shear (-1) '' range boundaryMap := by
    rw [← image_univ, hcomp, image_univ]
  refine ⟨(isBorderedManifold_framed_iff _ (hdet ▸ isUnit_one)).2 hdet, slantedMap,
    shear (-1) '' outerPiece, shear (-1) '' innerPiece, turn, ?_⟩
  intro S disc outside
  have hS : S = shear (-1) '' {y | radius ≤ angleDist y ∧ ‖(coe y).1‖ = wall y} := by
    rw [← wall_closure, image_union, image_image, ← range_comp]
    exact congrArg₂ (· ∪ ·) rfl (congrArg range (funext fun t => (shear_boundaryMap _).symm))
  have hdisc : disc = shear (-1) '' (boundaryMap '' Surface.markedDisc torusCircle) := hcomp _
  have houtside : outside = shear (-1) '' (boundaryMap '' Surface.markedComplement torusCircle) :=
    hcomp _
  have hβ : ∀ y, y ∈ S ∪ disc ↔ ‖(coe y).1‖ = slantedWall y := fun y => by
    rw [hS, hdisc, ← image_union, border_innerPiece, Equiv.image_eq_preimage_symm, shear_symm,
      neg_neg]
    change ‖(coe (shear 1 y)).1‖ = wall (shear 1 y) ↔ _
    rw [coe_shear]
    rfl
  have hα : ∀ y, shear (-1) y ∈ S ∪ outside ↔
      radius ≤ angleDist y ∧ (‖(coe y).1‖ = wall y ∨ ‖(coe y).1‖ = 1) := fun y => by
    rw [hS, houtside, ← image_union, border_outerPiece, hσ.mem_set_image]
    rfl
  have hout0 : ∀ y : outerPiece, (coe (y : SolidModel)).1 ≠ 0 := fun y =>
    ne_zero_of_mem_outerPiece y.2
  obtain ⟨g, hg⟩ : ∃ g : outerPiece ≃ₜ (shear (-1) '' outerPiece : Set SolidModel),
      ∀ y, (g y : SolidModel) = shear (-1) y :=
    ⟨(isEmbedding_shear_comp Topology.IsEmbedding.subtypeVal hout0 (-1)).toHomeomorph.trans
      (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe])), fun y => rfl⟩
  have hfα' : ∀ y : (shear (-1) '' outerPiece : Set SolidModel), (y : SolidModel) ∈ S ∪ outside ↔
      ((g.symm.trans fα) y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody 2) := fun y => by
    obtain ⟨y, rfl⟩ := g.surjective y
    rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, ← hfα y, hg]
    exact hα y
  refine ⟨fun x hx => slantedMap_regular hx,
    isEmbedding_shear_comp isEmbedding_wallMap (fun x => wallMap_ne_zero x.2) _, isTurn_turn,
    continuousOn_slanted_collar, ?_, ?_, ⟨?_, ?_⟩, ⟨fβ, fun y => (hβ y).trans (hfβ y)⟩,
    ⟨g.symm.trans fα, hfα'⟩, fun j => ⟨D, hD1, hD2, fun z => (hβ _).trans (hD3 z), hD4⟩,
    fun i => i.elim0, fun i => ?_, isCooriented_slantedMap⟩
  · rw [← image_union, hcover, image_univ, (shear (-1)).surjective.range_eq]
  · rw [← image_inter hσ, hinter, hS]
  · rw [hran, ← image_inter hσ, hout, houtside]
  · rw [hran, ← image_inter hσ, hin, hdisc]
  · obtain ⟨F, hF1, hF2, hF3, hF4⟩ := exists_arc_disc i
    refine ⟨shear (-1) ∘ F, isEmbedding_shear_comp hF1 (fun z =>
      ne_zero_of_mem_outerPiece (hF2 (mem_range_self z))) _, ?_, fun z => (hα _).trans (hF3 z), ?_⟩
    · rw [range_comp]
      exact image_mono hF2
    · rw [image_comp, hF4, image_union, image_image, hcomp]
      rfl

end BorderedFloer.SolidModel
