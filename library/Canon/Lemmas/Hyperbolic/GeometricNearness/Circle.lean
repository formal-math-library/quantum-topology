/-
The hyperbolic circles as manifolds of finite volume, and their thick parts.
-/
import Canon.Lemmas.Hyperbolic.GeodesicCircle
import Canon.Lemmas.Hyperbolic.GeometricNearness.Loops
import Canon.Lemmas.Hyperbolic.GeometricNearness.Quotient

/-!
# Hyperbolic circles in geometric nearness

The circle of length `L > 0` is a complete hyperbolic manifold of finite volume. Its `ε`-thick
part is everything for `ε ≤ L` and empty for `ε > L`, and the stretching maps between circles are
bilipschitz with the quotient of the lengths.

## Main definitions and results

* `Hyperbolic.GeodesicCircle.manifold L hL`: the circle of length `L`.
* `Hyperbolic.GeodesicCircle.thickPart_eq_univ`, `Hyperbolic.GeodesicCircle.thickPart_eq_empty`:
  its thick parts.
-/

open Set Topology Filter Metric unitInterval
open scoped ENNReal ContDiff

noncomputable section

namespace Hyperbolic.GeodesicCircle

variable {L L' : ℝ}

/-- The hyperbolic circle of length `L`. -/
def manifold (L : ℝ) (hL : 0 < L) : CompleteFiniteVolumeManifold 0 :=
  ⟨⟨QuotientManifold (group L), inferInstance, hypStructure hL⟩, connectedSpace,
    have := compactSpace hL
    ManifoldStructure.isCompleteOfFiniteVolume_of_compactSpace _⟩

/-- Below its length everything in a circle is thick. -/
theorem thickPart_eq_univ (hL : 0 < L) {ε : ℝ} (h : ε ≤ L) :
    (hypStructure hL).thickPart ε = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  refine (QuotientManifold.mk_mem_thickPart_iff (free (L := L)) (finite_setOf hL)).2
    fun g hg hg1 => ?_
  obtain ⟨k, hk⟩ := mem_group_iff.1 hg
  have hk0 : k ≠ 0 := fun h0 => hg1 <| IsometryEquiv.ext fun q =>
    ext_logHeight (by rw [hk q, h0]; simp)
  rw [dist_eq, hk, sub_add_cancel_right, abs_neg, abs_mul, abs_of_pos hL]
  refine h.trans (le_mul_of_one_le_left hL.le ?_)
  exact_mod_cast Int.one_le_abs hk0

/-- Above its length nothing in a circle is thick. -/
theorem thickPart_eq_empty (hL : 0 < L) {ε : ℝ} (h : L < ε) :
    (hypStructure hL).thickPart ε = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨γ, hγ, hlen⟩ := exists_loop hL x
  have h1 := (hx γ hγ).trans_eq hlen
  rw [ENNReal.ofReal_le_ofReal_iff hL.le] at h1
  linarith

/-- The stretching map read in the charts is smooth and multiplies the hyperbolic lengths of
tangent vectors by `L' / L`. -/
theorem exists_charts_readIn_stretch (hL : 0 < L) (hL' : 0 < L')
    (x : QuotientManifold (group L)) :
    ∃ φ ∈ (hypStructure hL).atlas, ∃ ψ ∈ (hypStructure hL').atlas,
      x ∈ φ.source ∧ stretch hL.ne' L' x ∈ ψ.source ∧
      ContDiffAt ℝ ∞ (ManifoldStructure.readIn φ ψ (stretch hL.ne' L')) (Space.coord (φ x)) ∧
      ∀ v, Space.tangentNorm (ψ (stretch hL.ne' L' x))
          (fderiv ℝ (ManifoldStructure.readIn φ ψ (stretch hL.ne' L')) (Space.coord (φ x)) v) =
        L' / L * Space.tangentNorm (φ x) v := by
  obtain ⟨φ, ψ, F, hφ, hψ, hx, hfx, hread, hd, hv⟩ := exists_charts_stretch hL hL' x
  have hread' : ManifoldStructure.readIn (n := 0) φ ψ (stretch hL.ne' L') =ᶠ[
      𝓝 (Space.coord (n := 0) (φ x))] F := hread
  refine ⟨φ, hφ, ψ, hψ, hx, hfx, ContDiffAt.congr_of_eventuallyEq hd hread', fun v => ?_⟩
  refine (congrArg (fun D : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) =>
    Space.tangentNorm (n := 0) (ψ (stretch hL.ne' L' x)) (D v)) hread'.fderiv_eq).trans ?_
  exact (Space.tangentNorm_eq (n := 0) _ _).trans
    ((hv v).trans (congrArg (L' / L * ·) (Space.tangentNorm_eq (n := 0) _ _).symm))

end Hyperbolic.GeodesicCircle

end
