/-
The strip over the half-plane is a punctured bordered surface.
-/
import Canon.Lemmas.Kirby.DiscPoint
import Canon.Lemmas.Manifold.HalfLineProdReal
import Canon.Lemmas.Skein.BigonPunctured
import Canon.Lemmas.StableMappingClass.Examples.Hemisphere
import Canon.Lemmas.Surface.PuncturedBorderedCompl
import Canon.Lemmas.Surface.PuncturedBorderedTransfer

/-!
# The bigon is a punctured bordered surface

The closed half-plane is the closed disc without the point `(1, 0)` of its circle, by the fraction
`(z - 1) / (z + 1)` of the complex coordinate.  So it is a punctured bordered surface, and so is
the strip `[0, 1] × ℝ`, which is the half-plane without the origin.

## Main statements

* `FurtherTheory.CornerGeneration.isPuncturedBordered_halfPlane`: the half-plane.
* `FurtherTheory.CornerGeneration.isPuncturedBordered_bigon`: the strip, charted over the
  half-plane.
-/

open scoped Manifold ContDiff
open Set Kirby.UnknotZeroTrace

noncomputable section

namespace FurtherTheory.CornerGeneration

open Skein

/-- The fraction `(z - 1) / (z + 1)` of the complex coordinate `z` of the plane. -/
def cayley (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(v 0 ^ 2 + v 1 ^ 2 - 1) / ((1 + v 0) ^ 2 + v 1 ^ 2), 2 * v 1 / ((1 + v 0) ^ 2 + v 1 ^ 2)]

/-- The fraction `(1 + w) / (1 - w)` of the complex coordinate `w` of the plane. -/
def cayleyInv (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(1 - w 0 ^ 2 - w 1 ^ 2) / ((1 - w 0) ^ 2 + w 1 ^ 2), 2 * w 1 / ((1 - w 0) ^ 2 + w 1 ^ 2)]

/-- The square of the norm in the plane. -/
theorem norm_sq_plane (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

/-- The half-plane goes into the disc. -/
theorem norm_cayley_le {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 ≤ v 0) : ‖cayley v‖ ≤ 1 := by
  have hd : 0 < (1 + v 0) ^ 2 + v 1 ^ 2 := by positivity
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_plane]
  simp only [cayley, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [div_pow, div_pow, ← add_div, div_le_one (by positivity)]
  nlinarith [mul_nonneg hv hd.le]

/-- The two fractions are inverse to each other on the half-plane. -/
theorem cayleyInv_cayley {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 ≤ v 0) :
    cayleyInv (cayley v) = v := by
  have hd : (1 + v 0) ^ 2 + v 1 ^ 2 ≠ 0 := by positivity
  have h1 : (1 - (v 0 ^ 2 + v 1 ^ 2 - 1) / ((1 + v 0) ^ 2 + v 1 ^ 2)) ^ 2 +
      (2 * v 1 / ((1 + v 0) ^ 2 + v 1 ^ 2)) ^ 2 = 4 / ((1 + v 0) ^ 2 + v 1 ^ 2) := by
    field_simp
    ring
  ext i
  fin_cases i
  · simp only [cayleyInv, cayley, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, h1]
    field_simp
    ring
  · simp only [cayleyInv, cayley, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.mk_one, h1]
    field_simp
    ring

/-- A point of the disc whose complex coordinate is not `1` has a positive distance from `1`. -/
theorem denom_pos {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ !₂[1, 0]) :
    0 < (1 - w 0) ^ 2 + w 1 ^ 2 := by
  refine lt_of_le_of_ne (by positivity) fun h => hw ?_
  have h0 : 1 - w 0 = 0 := by nlinarith [sq_nonneg (1 - w 0), sq_nonneg (w 1)]
  have h1 : w 1 = 0 := by nlinarith [sq_nonneg (1 - w 0), sq_nonneg (w 1)]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    linarith
  · simp only [Fin.mk_one, Matrix.cons_val_one]
    exact h1

/-- The disc without `1` goes into the half-plane. -/
theorem cayleyInv_nonneg {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ ≤ 1) : 0 ≤ cayleyInv w 0 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_plane] at hw
  simp only [cayleyInv, PiLp.toLp_apply, Matrix.cons_val_zero]
  exact div_nonneg (by linarith) (by positivity)

/-- The two fractions are inverse to each other on the disc without `1`. -/
theorem cayley_cayleyInv {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ !₂[1, 0]) :
    cayley (cayleyInv w) = w := by
  have hd := (denom_pos hw).ne'
  have h1 : (1 + (1 - w 0 ^ 2 - w 1 ^ 2) / ((1 - w 0) ^ 2 + w 1 ^ 2)) ^ 2 +
      (2 * w 1 / ((1 - w 0) ^ 2 + w 1 ^ 2)) ^ 2 = 4 / ((1 - w 0) ^ 2 + w 1 ^ 2) := by
    field_simp
    ring
  ext i
  fin_cases i
  · simp only [cayleyInv, cayley, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, h1]
    field_simp
    ring
  · simp only [cayleyInv, cayley, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.mk_one, h1]
    field_simp
    ring

/-- The half-plane does not reach `1`. -/
theorem cayley_ne {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 ≤ v 0) : cayley v ≠ !₂[1, 0] := by
  intro h
  have hd : (1 + v 0) ^ 2 + v 1 ^ 2 ≠ 0 := by positivity
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) h
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) h
  simp only [cayley, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rw [div_eq_iff hd] at h0 h1
  nlinarith

/-- The first fraction is smooth on the half-plane. -/
theorem contDiffAt_cayley {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 ≤ v 0) :
    ContDiffAt ℝ ∞ cayley v := by
  have hd : (1 + v 0) ^ 2 + v 1 ^ 2 ≠ 0 := by positivity
  have h0 : ContDiffAt ℝ ∞ (fun u : EuclideanSpace ℝ (Fin 2) => u 0) v :=
    (contDiff_piLp_apply 2).contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun u : EuclideanSpace ℝ (Fin 2) => u 1) v :=
    (contDiff_piLp_apply 2).contDiffAt
  have hden : ContDiffAt ℝ ∞ (fun u : EuclideanSpace ℝ (Fin 2) => (1 + u 0) ^ 2 + u 1 ^ 2) v :=
    ((contDiffAt_const.add h0).pow 2).add (h1.pow 2)
  refine contDiffAt_piLp' 2 fun i => ?_
  fin_cases i
  · exact (((h0.pow 2).add (h1.pow 2)).sub contDiffAt_const).div hden hd
  · exact (contDiffAt_const.mul h1).div hden hd

/-- The second fraction is smooth away from `1`. -/
theorem contDiffAt_cayleyInv {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ !₂[1, 0]) :
    ContDiffAt ℝ ∞ cayleyInv w := by
  have hd := (denom_pos hw).ne'
  have h0 : ContDiffAt ℝ ∞ (fun u : EuclideanSpace ℝ (Fin 2) => u 0) w :=
    (contDiff_piLp_apply 2).contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun u : EuclideanSpace ℝ (Fin 2) => u 1) w :=
    (contDiff_piLp_apply 2).contDiffAt
  have hden : ContDiffAt ℝ ∞ (fun u : EuclideanSpace ℝ (Fin 2) => (1 - u 0) ^ 2 + u 1 ^ 2) w :=
    ((contDiffAt_const.sub h0).pow 2).add (h1.pow 2)
  refine contDiffAt_piLp' 2 fun i => ?_
  fin_cases i
  · exact ((contDiffAt_const.sub (h0.pow 2)).sub (h1.pow 2)).div hden hd
  · exact (contDiffAt_const.mul h1).div hden hd

/-- The point `1` of the circle. -/
def one : Disc :=
  Disc.mk !₂[1, 0] (by
    rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_plane]
    simp)

/-- The point `1` has the coordinates `(1, 0)`. -/
theorem val_one : one.val = !₂[1, 0] :=
  Disc.val_mk _ _

/-- The disc without the point `1`. -/
def discCompl : TopologicalSpace.Opens Disc :=
  ⟨{one}ᶜ, isOpen_compl_singleton⟩

/-- The points of the disc without the point `1`. -/
theorem mem_discCompl_iff (p : Disc) : p ∈ discCompl ↔ p.val ≠ !₂[1, 0] := by
  rw [← val_one]
  exact not_congr ⟨fun h => congrArg Disc.val h, Disc.ext⟩

/-- A point of the half-plane, in the disc. -/
theorem val_toDisc_cayley (z : EuclideanHalfSpace 2) :
    (toDisc (cayley z.val)).val = cayley z.val :=
  val_toDisc (norm_cayley_le z.2)

/-- **The half-plane is the disc without a point of its circle.** -/
def halfPlaneDiffeomorph : EuclideanHalfSpace 2 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ discCompl where
  toFun z := ⟨toDisc (cayley z.val), (mem_discCompl_iff _).2 (by
    rw [val_toDisc_cayley]
    exact cayley_ne z.2)⟩
  invFun p := ⟨cayleyInv p.1.val, cayleyInv_nonneg p.1.norm_val_le⟩
  left_inv z := Subtype.ext (by
    show cayleyInv (toDisc (cayley z.val)).val = z.val
    rw [val_toDisc_cayley, cayleyInv_cayley z.2])
  right_inv p := Subtype.ext (Disc.ext (by
    show (toDisc (cayley (cayleyInv p.1.val))).val = p.1.val
    rw [cayley_cayleyInv ((mem_discCompl_iff _).1 p.2), val_toDisc p.1.norm_val_le]))
  contMDiff_toFun := by
    refine (ContMDiff.subtypeVal_comp_iff discCompl _).1 fun z => ?_
    have h := contMDiffWithinAt_toDisc_comp (s := {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0})
      (contDiffAt_cayley z.2) (fun q hq => norm_cayley_le hq) z.2
    exact contMDiffWithinAt_univ.1 (h.comp z
      (contMDiffWithinAt_univ.2 ((ModelWithCorners.contMDiff (𝓡∂ 2)) z)) fun y _ => y.2)
  contMDiff_invFun := by
    refine contMDiff_halfPlane_of_val fun p => ?_
    exact ContMDiffAt.comp (g := cayleyInv) (f := fun q : discCompl => q.1.val) p
      (contDiffAt_cayleyInv ((mem_discCompl_iff _).1 p.2)).contMDiffAt
      ((Disc.contMDiff_val.comp contMDiff_subtype_val) p)

/-- The opposite orientation of a punctured bordered surface gives one. -/
theorem isPuncturedBordered_neg {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : Surface.IsPuncturedBordered o) :
    Surface.IsPuncturedBordered (-o) := by
  obtain ⟨K, _, _, _, oK, P, U, e, hK, hT2, hP, hne, hb, hU, ho⟩ := h
  exact ⟨K, inferInstance, inferInstance, inferInstance, -oK, P, U, e, hK, hT2, hP, hne, hb, hU,
    Manifold.Orientation.preserves_neg_neg_iff.2 ho⟩

/-- The disc without a point of its circle is a punctured bordered surface. -/
theorem isPuncturedBordered_discCompl :
    Surface.IsPuncturedBordered (Disc.orientation.restrictOpens discCompl) := by
  refine ⟨Disc, inferInstance, inferInstance, inferInstance, Disc.orientation, {one}, discCompl,
    Diffeomorph.refl (𝓡∂ 2) _ ∞, inferInstance, inferInstance, finite_singleton _,
    singleton_nonempty _, fun y hy => ⟨one, ?_, rfl⟩, rfl,
    Manifold.Orientation.restrictOpens_preserves _ _⟩
  have hc : IsPreconnected ((𝓡∂ 2).boundary Disc) :=
    StableMappingClass.Hemisphere.isConnected_boundary_hemi.isPreconnected
  rw [hc.connectedComponentIn hy, ← Disc.norm_val_eq_one_iff, val_one,
    ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_sq_plane]
  simp

/-- **The half-plane is a punctured bordered surface**, for each of its orientations. -/
theorem isPuncturedBordered_halfPlane (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2)) :
    Surface.IsPuncturedBordered o := by
  rcases o.preserves_or_neg_of_diffeomorph (Disc.orientation.restrictOpens discCompl)
    halfPlaneDiffeomorph with h | h
  · exact isPuncturedBordered_discCompl.of_diffeomorph _ h.diffeomorph_symm
  · exact (isPuncturedBordered_neg isPuncturedBordered_discCompl).of_diffeomorph _
      h.diffeomorph_symm

/-- The strip `[0, 1] × ℝ`, charted over the half-plane. -/
abbrev Bigon : Type :=
  Manifold.HalfLineProdRealOverHalfSpace (Icc (0 : ℝ) 1 × ℝ)

/-- The identity of the strip, from its own charts to those over the half-plane. -/
def bigonDiffeomorph : (Icc (0 : ℝ) 1 × ℝ) ≃ₘ^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ Bigon :=
  Manifold.ModelChange.diffeomorph ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2)
    (Manifold.contMDiffOn_halfLineProdReal ∞ _) (Manifold.contMDiffOn_halfLineProdReal_symm ∞ _)
    _ _

/-- The orientation of the strip over the half-plane. -/
abbrev bigonOrientation : Manifold.Orientation (𝓡∂ 2) Bigon :=
  Manifold.HalfLineProdRealOverHalfSpace.orientation Skein.Bigon.orientation

/-- The identity of the strip preserves the orientation. -/
theorem preserves_bigonDiffeomorph :
    Skein.Bigon.orientation.Preserves bigonOrientation bigonDiffeomorph :=
  Manifold.ModelChange.preserves_equiv _ _ Skein.Bigon.orientation

/-- **The bigon is a punctured bordered surface**: the strip, charted over the half-plane, is the
closed disc without two points of its circle. -/
theorem isPuncturedBordered_bigon : Surface.IsPuncturedBordered bigonOrientation := by
  have h₀ : Surface.IsPuncturedBordered (halfPlaneOrientation.restrictOpens puncturedHalfPlane) :=
    (isPuncturedBordered_halfPlane halfPlaneOrientation).restrictOpens (finite_singleton 0)
      puncturedHalfPlane rfl
  rcases Skein.Bigon.preserves_puncturedDiffeomorph_or
    (halfPlaneOrientation.restrictOpens puncturedHalfPlane) with h | h
  · exact h₀.of_diffeomorph (Skein.Bigon.puncturedDiffeomorph.symm.trans bigonDiffeomorph)
      (h.diffeomorph_symm.diffeomorph_trans preserves_bigonDiffeomorph)
  · exact (isPuncturedBordered_neg h₀).of_diffeomorph
      (Skein.Bigon.puncturedDiffeomorph.symm.trans bigonDiffeomorph)
      (h.diffeomorph_symm.diffeomorph_trans preserves_bigonDiffeomorph)

end FurtherTheory.CornerGeneration
