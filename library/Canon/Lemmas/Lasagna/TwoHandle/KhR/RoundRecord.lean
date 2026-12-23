/-
The record that the round circle of the plane shows.
-/
import Canon.BarNatan.Movie
import Canon.Lemmas.BarNatan.PlaneRecord
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Jordan.Annulus

/-!
# The record of the round circle

A frame on the round circle of the plane, run counterclockwise, shows a record of one circle in
which the left of the circle is the inside of the disc.

## Main results

* `Lasagna.DeathMovie.inner_side_round`: near the circle the left side is the inside.
* `Lasagna.DeathMovie.isRelabelling_round`: every record of one circle with the inside on the left
  is the record of such a frame.
-/

open BarNatan Knot Filter
open scoped Topology Manifold ContDiff
open Metric

noncomputable section

namespace Lasagna.DeathMovie

variable {X : OrientedTangleDiagram []} (F : Frame X.toCode)

/-- The round circle is the exponential of the imaginary line. -/
theorem planeToComplex_roundCurve (t : ℝ) :
    Diagram.planeToComplex (Diagram.roundCurve t) = Complex.exp (t * Complex.I) := by
  apply Complex.ext <;>
    simp [Diagram.planeToComplex_re, Diagram.planeToComplex_im, Diagram.roundCurve,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Just to the left of the round circle lies the inside of its image. -/
theorem inner_side_round (hround : ∀ i t, F.diagram i t = Diagram.roundCurve t)
    (l : Fin X.arcs.loops) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, F.complexDrawing.curve (F.partData.free l) 0 +
      ε * (F.complexDrawing.velocity (F.partData.free l) 0 * Complex.I) ∈
        Jordan.inside (F.partData.loopSet l) := by
  have hc : F.complexDrawing.curve (F.partData.free l) =
      fun t : ℝ => Complex.exp (t * Complex.I) := funext fun t => by
    rw [Frame.complexDrawing_curve, hround, planeToComplex_roundCurve]
  have hd : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I)) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
  have hv : F.complexDrawing.velocity (F.partData.free l) 0 = Complex.I :=
    (F.complexDrawing.hasDerivAt _ 0).unique (hc ▸ hd)
  have hs : F.partData.loopSet l = sphere (0 : ℂ) 1 := by
    show Set.range (F.complexDrawing.curve (F.partData.free l)) = _
    rw [hc]
    ext z
    exact ⟨fun ⟨t, ht⟩ => by simp [← ht, Complex.norm_exp_ofReal_mul_I],
      fun hz => (Complex.norm_eq_one_iff z).1 (mem_sphere_zero_iff_norm.1 hz)⟩
  rw [hs, Jordan.inside_sphere one_pos, hc, hv]
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
  have e : Complex.exp (((0 : ℝ) : ℂ) * Complex.I) + (ε : ℂ) * (Complex.I * Complex.I) =
      ((1 - ε : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.I_mul_I]
    push_cast
    ring
  rw [e, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith [hε.1, hε.2]

/-- In the record of a frame on the round circle the left of the circle is not the outer
region. -/
theorem left_ofFrame_ne_base (hround : ∀ i t, F.diagram i t = Diagram.roundCurve t)
    (l : Fin X.arcs.loops) : (X.ofFrame F).left l ≠ (X.ofFrame F).base none := by
  intro e
  have e' : X.frameRegion F (F.partData.innerValue_mem l) =
      X.frameRegion F (Set.mem_insert _ _) :=
    Eq.trans (if_pos (inner_side_round F hround l)).symm e
  have h := congrFun (congrArg Subtype.val ((X.frameRegionEquiv F).injective e')) (Sum.inr l)
  simp [Diagram.RawPD.ComplexDrawing.PartData.innerValue, PlaneMap.nestedValue] at h

/-- A record of one circle with the inside on the left is what a frame on the round circle
shows. -/
theorem isRelabelling_round (hround : ∀ i t, F.diagram i t = Diagram.roundCurve t)
    (hn : X.numCrossings = 0) (hl : X.arcs.loops = 1) (hr : X.regions = 2)
    (hside : ∀ l, X.sides l = s(X.base none, X.left l) ∧ X.left l ≠ X.base none) :
    X.IsRelabelling (X.ofFrame F) (Equiv.refl _) (fun _ => 0) (Equiv.refl _) := by
  let Y := X.ofFrame F
  let l₀ : Fin X.arcs.loops := ⟨0, by omega⟩
  have hY : Y.regions = X.regions := by
    have h := Y.isRegions.2.2.2.2
    have h' := X.isRegions.2.2.2.2
    change X.arcs.numFaces + X.arcs.loops + 1 = X.arcs.numPieces + Y.regions at h
    omega
  have hYne : Y.left l₀ ≠ Y.base none := left_ofFrame_ne_base F hround l₀
  let g : Fin X.regions → Fin Y.regions :=
    fun a => if a = X.base none then Y.base none else Y.left l₀
  have hg : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a a' h => ?_, by simp [hY]⟩
    by_cases ha : a = X.base none <;> by_cases ha' : a' = X.base none
    · rw [ha, ha']
    · exact absurd (by simpa [g, ha, ha'] using h) hYne.symm
    · exact absurd (by simpa [g, ha, ha'] using h) hYne
    · omega
  refine ⟨fun x => x.elim (fun q => q.elim0) (fun y => (Fin.cast hn y.1).elim0),
    fun c => (Fin.cast hn c).elim0,
    fun x => x.elim (fun q => q.elim0) (fun y => (Fin.cast hn y.1).elim0),
    Equiv.ofBijective g hg,
    fun x => x.elim (fun q => q.elim0) (fun y => (Fin.cast hn y.1).elim0),
    (if_pos rfl).symm, fun l => ?_, fun l => ?_⟩
  · obtain rfl : l = l₀ := Fin.ext (by omega)
    show Y.sides l₀ = (X.sides l₀).map g
    rw [(hside l₀).1, Sym2.map_mk, show g (X.base none) = Y.base none from if_pos rfl,
      show g (X.left l₀) = Y.left l₀ from if_neg (hside l₀).2]
    obtain ⟨r, h⟩ := Y.left_mem l₀
    rcases (show r = Y.base none ∨ r = Y.left l₀ by omega) with rfl | rfl
    · rw [h, Sym2.eq_swap]
    · have e : F.partData.innerValue l₀ = F.partData.outerValue l₀ := by
        rcases Sym2.eq_iff.1 h with ⟨a, b⟩ | ⟨a, b⟩ <;>
          exact congrArg Subtype.val ((X.frameRegionEquiv F).injective (a.trans b.symm))
      have h1 := congrFun e (Sum.inr l₀)
      simp [Diagram.RawPD.ComplexDrawing.PartData.innerValue,
        Diagram.RawPD.ComplexDrawing.PartData.outerValue, PlaneMap.nestedValue] at h1
  · obtain rfl : l = l₀ := Fin.ext (by omega)
    exact (if_neg (hside l₀).2).symm

end Lasagna.DeathMovie

end
