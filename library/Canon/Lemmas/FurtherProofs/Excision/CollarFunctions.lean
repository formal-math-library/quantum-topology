/-
Smooth functions on a three-manifold from functions on the collars of two tori.
-/
import Canon.Lemmas.GaugeAnalysis.ExcisionDataExample.TorusPieces
import Canon.Lemmas.Manifold.CutSurgeryUnique
import Canon.Lemmas.Manifold.LocalDiffeomorphFibres

/-!
# Functions spread over collars

A function of the angles and the height that vanishes from some height on gives a function on the
manifold, the same on both collars.  In this way the cosines and sines of the angles and the height
give five functions that near the tori have the flat metric as the sum of their squares.

## Main definitions

* `FarTopology.Excision.spread`: the function on the manifold.
* `FarTopology.Excision.flatCoord`: the five functions.

## Main results

* `FarTopology.Excision.IsCollarPair.contMDiff_spread`: the function is smooth.
* `FarTopology.Excision.sum_fderiv_flatCoord`: the five functions give the flat metric.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb
open GaugeAnalysis.ExcisionDataExample (exists_torusCoord)

noncomputable section

namespace FarTopology.Excision

/-- A function on the torus times the line is smooth if it is so in the angles and the height. -/
theorem contMDiff_of_torusCoord {G : TorusLine → ℝ} (hG : ContDiff ℝ ∞ (G ∘ torusCoord)) :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ G :=
  isLocalDiffeomorph_torusCoord.contMDiff_of_comp
    (fun p => let ⟨q, _, h⟩ := exists_torusCoord p; ⟨q, h⟩) hG.contMDiff

/-- The torus times the line in Euclidean space, with the flat metric. -/
def flatCoord : Fin 5 → TorusLine → ℝ :=
  ![fun p => (p.1.1 : ℂ).re, fun p => (p.1.1 : ℂ).im, fun p => (p.1.2 : ℂ).re,
    fun p => (p.1.2 : ℂ).im, fun p => p.2]

theorem flatCoord_comp_torusCoord : (fun a => flatCoord a ∘ torusCoord) =
    ![fun q => Real.cos (q 0), fun q => Real.sin (q 0), fun q => Real.cos (q 1),
      fun q => Real.sin (q 1), fun q => q 2] := by
  funext a q
  fin_cases a <;> simp [flatCoord, torusCoord, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The squares of the derivatives of the five functions sum to the flat metric. -/
theorem sum_fderiv_flatCoord (q w : Coord 3) :
    ∑ a, fderiv ℝ (flatCoord a ∘ torusCoord) q w ^ 2 = ‖w‖ ^ 2 := by
  have hp : ∀ a : Fin 3, HasFDerivAt (fun y : Coord 3 => y a)
      (EuclideanSpace.proj a : Coord 3 →L[ℝ] ℝ) q := fun a =>
    (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt
  have h : ∀ a, fderiv ℝ (flatCoord a ∘ torusCoord) q w = ![-Real.sin (q 0) * w 0,
      Real.cos (q 0) * w 0, -Real.sin (q 1) * w 1, Real.cos (q 1) * w 1, w 2] a := fun a => by
    rw [show flatCoord a ∘ torusCoord = _ from congrFun flatCoord_comp_torusCoord a]
    fin_cases a
    · exact DFunLike.congr_fun (hp 0).cos.fderiv w
    · exact DFunLike.congr_fun (hp 0).sin.fderiv w
    · exact DFunLike.congr_fun (hp 1).cos.fderiv w
    · exact DFunLike.congr_fun (hp 1).sin.fderiv w
    · exact DFunLike.congr_fun (hp 2).fderiv w
  simp only [h, Fin.sum_univ_five, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp
  linear_combination w 0 ^ 2 * Real.sin_sq_add_cos_sq (q 0) +
    w 1 ^ 2 * Real.sin_sq_add_cos_sq (q 1)

theorem contDiff_flatCoord (a : Fin 5) : ContDiff ℝ ∞ (flatCoord a ∘ torusCoord) := by
  rw [show flatCoord a ∘ torusCoord = _ from congrFun flatCoord_comp_torusCoord a]
  have hp : ∀ a : Fin 3, ContDiff ℝ ∞ fun y : Coord 3 => y a := fun a => contDiff_piLp_apply 2
  fin_cases a
  · exact (hp 0).cos
  · exact (hp 0).sin
  · exact (hp 1).cos
  · exact (hp 1).sin
  · exact hp 2

/-- A smooth function of the height, equal to one up to the height `√(r - 1)` and to zero from
`√r` on. -/
def plateau (r : ℝ) (p : TorusLine) : ℝ := Real.smoothTransition (r - p.2 ^ 2)

theorem contDiff_plateau (r : ℝ) : ContDiff ℝ ∞ (plateau r ∘ torusCoord) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_piLp_apply 2).pow 2))

theorem plateau_eq_zero {r : ℝ} {p : TorusLine} (h : r ≤ p.2 ^ 2) : plateau r p = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem plateau_eq_one {r : ℝ} {p : TorusLine} (h : p.2 ^ 2 ≤ r - 1) : plateau r p = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- A function on the torus times the line, spread over the images of two collars. -/
def spread {Y : Type} (c : Fin 2 → TorusLine → Y) (G : TorusLine → ℝ) : Y → ℝ :=
  Function.extend (fun p : Fin 2 × TorusLine => c p.1 p.2) (fun p => G p.2) 0

variable {X : TwistedLink} {F : Finset (Circle × Circle)} {c : Fin 2 → TorusLine → X.Y}
  (hc : IsCollarPair X F c) {G : TorusLine → ℝ}

include hc

/-- Together the two collars are injective. -/
theorem IsCollarPair.injective : Function.Injective fun p : Fin 2 × TorusLine => c p.1 p.2 := by
  rintro ⟨i, a⟩ ⟨j, b⟩ (e : c i a = c j b)
  have hij : i = j := by
    by_contra hij
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact disjoint_left.1 hc.2 ⟨a, rfl⟩ ⟨b, e.symm⟩
    · exact disjoint_left.1 hc.2 ⟨b, rfl⟩ ⟨a, e⟩
    · exact hij rfl
  subst hij
  exact Prod.ext rfl ((hc.1 i).1.injective e)

theorem IsCollarPair.spread_apply (k : Fin 2) (p : TorusLine) : spread c G (c k p) = G p :=
  hc.injective.extend_apply _ _ (k, p)

/-- The part of the collars up to a height is closed. -/
theorem IsCollarPair.isClosed_thick (R : ℝ) : IsClosed (⋃ k, c k '' (univ ×ˢ Icc (-R) R)) :=
  isClosed_iUnion_of_finite fun k => ((isCompact_univ.prod isCompact_Icc).image
    (hc.1 k).1.continuous).isClosed

/-- Functions that vanish from some height on are spread to functions that vanish off a part of
the collars. -/
theorem IsCollarPair.spread_eq_zero {R : ℝ} (hR : ∀ p, R ≤ |p.2| → G p = 0) {y : X.Y}
    (hy : y ∉ ⋃ k, c k '' (univ ×ˢ Icc (-R) R)) : spread c G y = 0 := by
  by_cases h : ∃ p : Fin 2 × TorusLine, c p.1 p.2 = y
  · obtain ⟨⟨k, p⟩, rfl⟩ := h
    refine (hc.spread_apply k p).trans (hR p (le_of_not_gt fun hp => hy ?_))
    exact mem_iUnion.2 ⟨k, p, ⟨trivial, abs_le.1 hp.le⟩, rfl⟩
  · exact Function.extend_apply' _ _ _ h

/-- Smooth functions that vanish from some height on are spread smoothly. -/
theorem IsCollarPair.contMDiff_spread (hG : ContDiff ℝ ∞ (G ∘ torusCoord)) {R : ℝ}
    (hR : ∀ p, R ≤ |p.2| → G p = 0) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (spread c G) := by
  intro y
  by_cases hy : y ∈ ⋃ k, c k '' (univ ×ˢ Icc (-R) R)
  · obtain ⟨k, p, -, rfl⟩ := mem_iUnion.1 hy
    exact Manifold.contMDiffAt_of_eventually_comp_eq (hc.isLocalDiffeomorph k p)
      (contMDiff_of_torusCoord hG p) (Eventually.of_forall fun q => hc.spread_apply k q)
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(hc.isClosed_thick R).isOpen_compl.mem_nhds hy] with z hz using
      hc.spread_eq_zero hR hz

end FarTopology.Excision
