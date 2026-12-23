/-
Families of curves in the ribbons of a tube.
-/
import Canon.Lasagna.SphereProduct.Proofs.Exchange.TubeFamily

/-!
# Families of curves in ribbons

The points of a tube with real disc coordinates form a ribbon along each component.  Real functions
of a parameter and of the coordinates of the ribbons with regular zeros cut out families of links in
the ribbons.

## Main definitions

* `Knot.ribbonFun g`: the function of the coordinates of the tube.
* `Knot.IsRibbonFamily D g`: the functions, for the parameters in `D`.
* `Knot.IsRibbonFamily.family`: the family of levels.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function
open Lasagna.GlTwo

noncomputable section

namespace Knot

variable {Q : Type*}

/-- The function of the coordinates of a tube whose zeros are the zeros of `g` in the ribbon. -/
def ribbonFun (g : Q × ℝ × ℝ → ℝ) (y : Q × ℝ × ℂ) : ℂ :=
  Complex.equivRealProdCLM.symm (g (y.1, y.2.1, y.2.2.re), y.2.2.im)

theorem ribbonFun_eq_zero_iff {g : Q × ℝ × ℝ → ℝ} {y : Q × ℝ × ℂ} :
    ribbonFun g y = 0 ↔ ∃ x : ℝ, y.2.2 = x ∧ g (y.1, y.2.1, x) = 0 := by
  rw [ribbonFun, map_eq_zero_iff _ Complex.equivRealProdCLM.symm.injective, Prod.mk_eq_zero]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨y.2.2.re, Complex.ext rfl (by simpa using h'), h⟩
  · rintro ⟨x, hx, h⟩
    rw [hx]
    exact ⟨h, Complex.ofReal_im x⟩

theorem equivRealProdCLM_symm_eq {a b : ℝ} {w : ℂ} (h : a = w.re) (h' : b = w.im) :
    Complex.equivRealProdCLM.symm (a, b) = w := by
  rw [h, h']
  rfl

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem contDiff_ribbonFun {g : Q × ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (ribbonFun g) :=
  Complex.equivRealProdCLM.symm.contDiff.comp ((hg.comp (contDiff_fst.prodMk
    ((contDiff_fst.comp contDiff_snd).prodMk
      (Complex.reCLM.contDiff.comp (contDiff_snd.comp contDiff_snd))))).prodMk
        (Complex.imCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)))

theorem fderiv_ribbonFun {g : Q × ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (y v : Q × ℝ × ℂ) :
    fderiv ℝ (ribbonFun g) y v = Complex.equivRealProdCLM.symm
      (fderiv ℝ g (y.1, y.2.1, y.2.2.re) (v.1, v.2.1, v.2.2.re), v.2.2.im) := by
  let A : Q × ℝ × ℂ →L[ℝ] Q × ℝ × ℝ := (ContinuousLinearMap.fst ℝ Q (ℝ × ℂ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ Q (ℝ × ℂ))).prod
      (Complex.reCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp
        (ContinuousLinearMap.snd ℝ Q (ℝ × ℂ)))))
  let B : Q × ℝ × ℂ →L[ℝ] ℝ := Complex.imCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp
    (ContinuousLinearMap.snd ℝ Q (ℝ × ℂ)))
  have h := Complex.equivRealProdCLM.symm.hasFDerivAt.comp y
    (((hg (A y)).hasFDerivAt.comp y A.hasFDerivAt).prodMk B.hasFDerivAt)
  exact DFunLike.congr_fun h.fderiv v

/-- **A family of equations in ribbons** over the open set `D` of parameters. -/
structure IsRibbonFamily {n : ℕ} (D : Set Q) (g : Fin n → Q × ℝ × ℝ → ℝ) : Prop where
  /-- The parameters form an open set. -/
  isOpen : IsOpen D
  /-- The functions are smooth. -/
  contDiff : ∀ j, ContDiff ℝ ∞ (g j)
  /-- They are periodic in the circle coordinate. -/
  periodic : ∀ j q θ x, g j (q, θ + 2 * Real.pi, x) = g j (q, θ, x)
  /-- The zeros over a compact set of parameters stay in a compact part of the ribbons. -/
  bounded : ∀ K ⊆ D, IsCompact K → ∃ R : ℝ, ∀ j, ∀ q ∈ K, ∀ θ x, g j (q, θ, x) = 0 → |x| ≤ R
  /-- The zeros are regular. -/
  regular : ∀ j y, y.1 ∈ D → g j y = 0 → fderiv ℝ (g j) y ≠ 0

/-- The points of the ribbons at which the function of their component is zero. -/
def Tube.ribbonSet {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Tube L)
    (f : Fin n → ℝ × ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | ∃ (j : Fin n) (θ x : ℝ), f j (θ, x) = 0 ∧ T j (θ, (x : ℂ)) = y}

namespace IsRibbonFamily

variable {n m : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {D : Set Q}
  {g : Fin n → Q × ℝ × ℝ → ℝ}

theorem isTubeFamily (hg : IsRibbonFamily D g) : IsTubeFamily D fun j => ribbonFun (g j) where
  isOpen := hg.isOpen
  contDiff j := contDiff_ribbonFun (hg.contDiff j)
  periodic j q θ z := by simp only [ribbonFun, hg.periodic]
  bounded K hKD hK := by
    obtain ⟨R, hR⟩ := hg.bounded K hKD hK
    refine ⟨R, fun j q hq θ z h => ?_⟩
    obtain ⟨x, rfl, hx⟩ := ribbonFun_eq_zero_iff.1 h
    simpa using hR j q hq θ x hx
  regular j y hy h := by
    intro w
    obtain ⟨x, hx, h0⟩ := ribbonFun_eq_zero_iff.1 h
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ (g j) (y.1, y.2.1, x) v ≠ 0 := by
      by_contra! hall
      exact hg.regular j _ hy h0 (ContinuousLinearMap.ext hall)
    set c := w.re / fderiv ℝ (g j) (y.1, y.2.1, x) v
    refine ⟨(c • v.1, c • v.2.1, ⟨c • v.2.2, w.im⟩), ?_⟩
    rw [fderiv_ribbonFun ((hg.contDiff j).differentiable (by simp)),
      show y.2.2.re = x by rw [hx]; exact Complex.ofReal_re x]
    refine equivRealProdCLM_symm_eq ?_ rfl
    show fderiv ℝ (g j) (y.1, y.2.1, x) (c • v) = w.re
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]

/-- **The family of levels** in the ribbons. -/
def family (hg : IsRibbonFamily D g) (T : Tube L) : LevelFamily Q := hg.isTubeFamily.family T

variable (hg : IsRibbonFamily D g) (T : Tube L)
include hg

theorem mem_family_iff {q : Q} {y : R3} :
    (q, y) ∈ (hg.family T).carrier ↔ y ∈ T.ribbonSet fun j p => g j (q, p) := by
  constructor
  · rintro ⟨j, ⟨θ, z⟩, h, e⟩
    obtain ⟨x, rfl, hx⟩ := ribbonFun_eq_zero_iff.1 h
    exact ⟨j, θ, x, hx, e⟩
  · rintro ⟨j, θ, x, h, e⟩
    exact ⟨j, (θ, x), ribbonFun_eq_zero_iff.2 ⟨x, rfl, h⟩, e⟩

/-- A parameter is regular if the zeros over it are. -/
theorem isRegular {q : Q} (hq : q ∈ D)
    (h : ∀ j θ x, g j (q, θ, x) = 0 → ∃ v : ℝ × ℝ, fderiv ℝ (g j) (q, θ, x) (0, v) ≠ 0) :
    (hg.family T).IsRegular q := by
  refine hg.isTubeFamily.isRegular T hq fun j p h0 w => ?_
  obtain ⟨x, hx, h0⟩ := ribbonFun_eq_zero_iff.1 h0
  obtain ⟨v, hv⟩ := h j p.1 x h0
  set c := w.re / fderiv ℝ (g j) (q, p.1, x) (0, v)
  refine ⟨(c • v.1, ⟨c • v.2, w.im⟩), ?_⟩
  dsimp only
  rw [fderiv_ribbonFun ((hg.contDiff j).differentiable (by simp)),
    show (q, p).2.2.re = x by rw [hx]; exact Complex.ofReal_re x]
  refine equivRealProdCLM_symm_eq ?_ rfl
  have e : ((0, c • v.1, c • v.2) : Q × ℝ × ℝ) = c • (0, v) := Prod.ext (smul_zero c).symm rfl
  show fderiv ℝ (g j) (q, p.1, x) (0, c • v.1, c • v.2) = w.re
  rw [e, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]

/-- A path is transversal if the zeros along it are regular. -/
theorem isTransversal {γ : ℝ → Q} (hγ : ContDiff ℝ ∞ γ)
    (hrest : ∃ ε > 0, (∀ t < ε, γ t = γ 0) ∧ ∀ t > 1 - ε, γ t = γ 1) (hD : ∀ t, γ t ∈ D)
    (h : ∀ j t θ x, g j (γ t, θ, x) = 0 →
      ∃ v : ℝ × ℝ × ℝ, fderiv ℝ (g j) (γ t, θ, x) (v.1 • deriv γ t, v.2) ≠ 0) :
    (hg.family T).IsTransversal γ := by
  refine hg.isTubeFamily.isTransversal T hγ hrest hD fun j t p h0 w => ?_
  obtain ⟨x, hx, h0⟩ := ribbonFun_eq_zero_iff.1 h0
  obtain ⟨v, hv⟩ := h j t p.1 x h0
  set c := w.re / fderiv ℝ (g j) (γ t, p.1, x) (v.1 • deriv γ t, v.2)
  refine ⟨(c • v.1, c • v.2.1, ⟨c • v.2.2, w.im⟩), ?_⟩
  dsimp only
  rw [fderiv_ribbonFun ((hg.contDiff j).differentiable (by simp)),
    show (γ t, p).2.2.re = x by rw [hx]; exact Complex.ofReal_re x]
  refine equivRealProdCLM_symm_eq ?_ rfl
  have e : (((c • v.1) • deriv γ t, c • v.2.1, c • v.2.2) : Q × ℝ × ℝ) =
      c • (v.1 • deriv γ t, v.2) := Prod.ext (smul_assoc ..) rfl
  show fderiv ℝ (g j) (γ t, p.1, x) ((c • v.1) • deriv γ t, c • v.2.1, c • v.2.2) = w.re
  rw [e, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]

end IsRibbonFamily

end Knot

end
