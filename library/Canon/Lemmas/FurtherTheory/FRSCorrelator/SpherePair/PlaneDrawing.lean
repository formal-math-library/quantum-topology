/-
Networks on the round sphere with two bulk insertions which are drawn over the plane.
-/
import Canon.DefectTQFT.FRS.Network
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.World

/-!
# Drawings over the plane

The plane covers the round sphere without a point, so the plane times the line covers the sphere
times the line without a line.  A drawing over the plane of a network on the sphere with two bulk
insertions gives its ribbons as smooth framed curves in space and its coupons as smooth upright
squares of the plane; near the poles of the double the columns are vertical, framed as the marks.

## Main definitions

* `FurtherTheory.FRSCorrelator.lay`: the plane times the line over the sheet.
* `FurtherTheory.FRSCorrelator.markDir`: the direction of the plane which is framed at a pole.
* `FurtherTheory.FRSCorrelator.PlaneDrawing N`: drawings of `N` over the plane.

## Main results

* `FurtherTheory.FRSCorrelator.curveVelocity_lay`,
  `FurtherTheory.FRSCorrelator.squareDeriv_worldPt_comp`: derivatives of curves and squares.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter RibbonGraphB
open DefectTQFT DefectTQFT.FRS DefectTQFT.FRS.SphereSketch DefectTQFT.RoundSphere
open DefectTQFT.RoundSheets
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

/-- The point over the plane with a height, a place and a level, in the sheet times the line. -/
def lay (p : ℝ × ℝ × ℝ) : Sheet × ℝ :=
  (worldPt p.2, p.1)

theorem lay_injective : Function.Injective lay := fun _ _ h =>
  Prod.ext (congrArg Prod.snd h) (worldPt_injective (congrArg Prod.fst h))

theorem contMDiff_lay : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ lay :=
  (contMDiff_worldPt.comp contDiff_snd.contMDiff).prodMk contDiff_fst.contMDiff

/-- The differential of the map acts on both factors. -/
theorem mfderiv_lay (p v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) lay p v : EuclideanSpace ℝ (Fin 2) × ℝ) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt p.2 v.2, v.1) := by
  have h := (((contMDiff_worldPt.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).hasMFDerivAt).prodMk
      hasFDerivAt_fst.hasMFDerivAt).mfderiv
  erw [h]
  rfl

theorem injective_mfderiv_lay (p : ℝ × ℝ × ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) lay p) := by
  intro u v e
  erw [mfderiv_lay, mfderiv_lay] at e
  exact Prod.ext (congrArg Prod.snd e) (injective_mfderiv_worldPt _ (congrArg Prod.fst e))

/-- The velocity of a smooth curve of space, read in the sheet times the line. -/
theorem curveVelocity_lay {c : ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ ∞ c) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    curveVelocity (lay ∘ c) s =
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) lay (c s) (deriv c s) :
        EuclideanSpace ℝ (Fin 2) × ℝ) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
    ((uniqueDiffOn_Icc zero_lt_one) s hs).uniqueMDiffWithinAt
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) c s :=
    hc.contMDiff.mdifferentiableAt (by simp)
  have hw : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) lay (c s) :=
    contMDiff_lay.mdifferentiableAt (by simp)
  unfold curveVelocity
  erw [mfderivWithin_eq_mfderiv hu (hw.comp s hd), mfderiv_comp_apply s hw hd 1]
  rw [mfderiv_eq_fderiv]
  exact congrArg _ (fderiv_apply_one_eq_deriv (f := c) (x := s))

/-- The derivative of a smooth square of the plane, read on the sheet. -/
theorem squareDeriv_worldPt_comp {g : ℝ × ℝ → ℝ × ℝ} (hg : ContDiff ℝ ∞ g) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) (v : ℝ × ℝ) :
    squareDeriv (worldPt ∘ g) q v =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt (g q) (fderiv ℝ g q v) :
        EuclideanSpace ℝ (Fin 2)) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) unitSquare q :=
    (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq).uniqueMDiffWithinAt
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g q :=
    hg.contMDiff.mdifferentiableAt (by simp)
  have hw : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt (g q) :=
    contMDiff_worldPt.mdifferentiableAt (by simp)
  unfold squareDeriv
  erw [mfderivWithin_eq_mfderiv hu (hw.comp q hd), mfderiv_comp_apply q hw hd v]
  rw [mfderiv_eq_fderiv]
  rfl

/-- The direction of the plane along which the ribbon above, or below, a pole is framed. -/
def markDir (above : Bool) : ℝ × ℝ :=
  (side above / 2, side above / 2 * tilt)

/-- **The framed direction is that of the mark.** -/
theorem mfderiv_worldPt_markDir (b above : Bool) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt (0, poleLevel b) (markDir above) :
        EuclideanSpace ℝ (Fin 2)) =
      (sheetVec b (0, side above, 0) : EuclideanSpace ℝ (Fin 2)) := by
  have hsp : planeSpace (0, poleLevel b) = shifted b (0, 0, heightSign b) := by
    cases b <;> norm_num [planeSpace, shifted, heightSign, poleLevel]
  have hw : planeTilt (0, poleLevel b) = (0, poleLevel b) := by simp [planeTilt_apply]
  refine (mfderiv_worldPt_eq _ _ hw).trans ?_
  unfold sheetVec poleVec
  congr 1
  · rw [← planePt_pole b]
    rfl
  rw [hsp]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show -(2 * 0 * _) - 2 * poleLevel b * ((markDir above).2 - tilt * (markDir above).1) = 0
    simp only [markDir]
    ring
  · show 2 * (markDir above).1 = _
    simp only [markDir]
    ring
  · show 2 * ((markDir above).2 - tilt * (markDir above).1) = 0
    simp only [markDir]
    ring

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {l r : Bool → C}
  {φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A} {hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b)}

/-- A network on the sphere with two bulk insertions, drawn over the plane: framed curves in space,
given by height, place and level, and squares of the plane, upright, all near the origin; the
columns start vertically, framed as the marks of the double. -/
structure PlaneDrawing (N : Network (spherePair φ hφ)) where
  /-- The curves of the ribbons. -/
  core : Fin N.graph.ribbons → ℝ → ℝ × ℝ × ℝ
  /-- Their framing vectors. -/
  normal : Fin N.graph.ribbons → ℝ → ℝ × ℝ × ℝ
  /-- The squares of the coupons. -/
  square : Fin N.graph.coupons → ℝ × ℝ → ℝ × ℝ
  contDiff_core : ∀ n, ContDiff ℝ ∞ (core n)
  contDiff_normal : ∀ n, ContDiff ℝ ∞ (normal n)
  contDiff_square : ∀ c, ContDiff ℝ ∞ (square c)
  strand_eq : ∀ n, N.strand n = lay ∘ core n
  framing_eq : ∀ n s, N.framing n s =
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) lay (core n s) (normal n s)
  plaque_eq : ∀ c, N.plaque c = worldPt ∘ square c
  square_upward : ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (square c) q (0, 1)).2
  core_mem : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (core n s).2 ∈ Ioo (-10 : ℝ) 10 ×ˢ Ioo (-10 : ℝ) 10
  square_mem : ∀ c, ∀ q ∈ unitSquare, square c q ∈ Ioo (-10 : ℝ) 10 ×ˢ Ioo (-10 : ℝ) 10
  column : ∀ b above n, N.IsVertical b above n → ∀ᶠ s in 𝓝 (0 : ℝ),
    (core n s).2 = (0, poleLevel b) ∧ normal n s = (0, markDir above)

end FurtherTheory.FRSCorrelator

end
