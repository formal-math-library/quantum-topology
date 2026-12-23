/-
The covariant derivatives of 1-forms on a cylinder.
-/
import Canon.Lemmas.TopologicalTheories.Excision.EndOperators
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Covariance
import Canon.Lemmas.InstantonFloer.Webs.CylinderDolbeault

/-!
# Covariant derivatives on a cylinder

A path of pairs `(γ, b)` is the 1-form `γ dt + b` on the cylinder over a 3-dimensional bifold.  For
a connection without time component its exterior derivative and its divergence are those of the
slices, and derivatives in time.

## Main definition

* `InstantonWeb.Dolbeault.IsDifferentiableAt`: differentiability of a path of pairs.

## Main results

* `InstantonWeb.Dolbeault.derivOne_cylinderForm_zero`, `derivOne_cylinderForm_succ`: the exterior
  derivative.
* `InstantonWeb.Dolbeault.neg_derivAdjoint_cylinderForm`: the divergence.
-/

open scoped Manifold ContDiff Topology
open Set Filter
open FarTopology.Excision.EndOperators (inv_productGram pderiv_succ pderiv_zero)
open InstantonWeb.CylinderModel (det_blockOne spaceProj)
open InstantonWeb.FlatModel (zero_smul_end)

noncomputable section

namespace InstantonWeb.Dolbeault

section Split

variable {F : ℝ × Coord 3 → End3} {t : ℝ} {x : Coord 3}

/-- A function of the time and the point in space is differentiable in the product chart. -/
theorem differentiableAt_split (hF : DifferentiableAt ℝ F (t, x)) :
    DifferentiableAt ℝ (fun z : Coord 4 => F (z 0, spacePart z)) (timeCons t x) := by
  have h : DifferentiableAt ℝ (fun z : Coord 4 => (z 0, spacePart z)) (timeCons t x) := by
    refine DifferentiableAt.prodMk (by fun_prop) ?_
    exact (spaceProj.differentiableAt : DifferentiableAt ℝ spaceProj (timeCons t x))
  exact DifferentiableAt.comp (g := F) (timeCons t x) hF h

/-- The derivative in time. -/
theorem pderiv_zero_split (hF : DifferentiableAt ℝ F (t, x)) :
    pderiv 0 (fun z : Coord 4 => F (z 0, spacePart z)) (timeCons t x) =
      deriv (fun s => F (s, x)) t :=
  pderiv_zero (differentiableAt_split hF)

/-- A derivative in space. -/
theorem pderiv_succ_split (hF : DifferentiableAt ℝ F (t, x)) (k : Fin 3) :
    pderiv k.succ (fun z : Coord 4 => F (z 0, spacePart z)) (timeCons t x) =
      pderiv k (fun y => F (t, y)) x :=
  pderiv_succ (differentiableAt_split hF) k

end Split

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas 3 I M S}

/-- The path `u` of pairs is differentiable, in time and space, at the point `x` of a chart. -/
def IsDifferentiableAt (u : ℝ → FramePair A) (i : A.Index) (t : ℝ) (x : Coord 3) : Prop :=
  DifferentiableAt ℝ (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (t, x) ∧
    ∀ μ, DifferentiableAt ℝ (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (t, x)

variable {u : ℝ → FramePair A} {i : A.Index} {t : ℝ} {x : Coord 3}
  (hu : IsDifferentiableAt u i t x) (B : ℝ → FrameOneForm A)
include hu

/-- The components of the exterior derivative with one index in time. -/
theorem derivOne_cylinderForm_zero (k : Fin 3) :
    derivOne (cylinderForm (fun s => (0, B s)) i) (cylinderForm u i) (timeCons t x) 0 k.succ =
      deriv (fun s => (u s).2 i x k) t - covDeriv (B t) (u t).1 i x k := by
  have h1 := pderiv_zero_split (hu.2 k)
  have h2 := pderiv_succ_split hu.1 k
  simp only [derivOne, covDeriv, cylinderForm, Fin.cons_succ, Fin.cons_zero] at h1 h2 ⊢
  rw [h1, h2]
  simp [timeCons]
  abel

/-- The components of the exterior derivative in space. -/
theorem derivOne_cylinderForm_succ (j k : Fin 3) :
    derivOne (cylinderForm (fun s => (0, B s)) i) (cylinderForm u i) (timeCons t x) j.succ k.succ =
      covCurl (B t) (u t).2 i x j k := by
  have h1 := pderiv_succ_split (hu.2 k) j
  have h2 := pderiv_succ_split (hu.2 j) k
  simp only [derivOne, covCurl, cylinderForm, Fin.cons_succ] at h1 h2 ⊢
  rw [h1, h2]
  rfl

/-- Minus the adjoint of the covariant derivative of functions. -/
theorem neg_derivAdjoint_cylinderForm (g : BifoldMetric A) (hx : x ∈ A.domain i) :
    -derivAdjoint (fun z => productGram (g.gram i (spacePart z)))
        (cylinderForm (fun s => (0, B s)) i) (cylinderForm u i) (timeCons t x) =
      deriv (fun s => (u s).1 i x) t - covAdjoint g (B t) (u t).2 i x := by
  have hpos := (g.posDef_gram i x hx).det_pos
  have hne {y} (hy : y ∈ A.domain i) : (g.gram i y).det ≠ 0 := (g.posDef_gram i y hy).det_pos.ne'
  have hdet (y) : (productGram (g.gram i y)).det = (g.gram i y).det := det_blockOne _
  set v : Fin 4 → Coord 4 → End3 := fun μ y => √(productGram (g.gram i (spacePart y))).det •
    ∑ ν, (productGram (g.gram i (spacePart y)))⁻¹ μ ν • cylinderForm u i y ν with hv
  -- the raised components on the cylinder
  have hr (y : Coord 4) (hy : spacePart y ∈ A.domain i) :
      v 0 y = √(g.gram i (spacePart y)).det • (u (y 0)).1 i (spacePart y) ∧
        ∀ k : Fin 3, v k.succ y = raised g (u (y 0)).2 i k (spacePart y) := by
    refine ⟨?_, fun k => ?_⟩ <;>
      simp only [hv, raised, hdet, inv_productGram (hne hy)] <;>
      simp [productGram, Fin.sum_univ_succ (n := 3), cylinderForm, zero_smul_end]
  have hn : ∀ᶠ y in 𝓝 (timeCons t x), spacePart y ∈ A.domain i :=
    (spaceProj.continuous.continuousAt (x := timeCons t x)).eventually
      ((A.isOpen_domain i).mem_nhds hx)
  have hm := (A.isOpen_domain i).mem_nhds hx
  have hs := ((GaugeAnalysis.contDiffOn_sqrt_det g i).contDiffAt hm).differentiableAt (by simp)
  have hG (μ ν) :=
    ((GaugeAnalysis.contDiffOn_inv_gram g i μ ν).contDiffAt hm).differentiableAt (by simp)
  have hc {f : Coord 3 → ℝ} (hf : DifferentiableAt ℝ f x) :
      DifferentiableAt ℝ (fun p : ℝ × Coord 3 => f p.2) (t, x) :=
    DifferentiableAt.comp (g := f) (t, x) hf differentiableAt_snd
  have h0 : pderiv 0 (v 0) (timeCons t x) =
      √(g.gram i x).det • deriv (fun s => (u s).1 i x) t := by
    have h1 : v 0 =ᶠ[𝓝 (timeCons t x)] fun y => √(g.gram i (spacePart y)).det •
        (u (y 0)).1 i (spacePart y) := hn.mono fun y hy => (hr y hy).1
    have h2 := pderiv_zero_split (F := fun p => √(g.gram i p.2).det • (u p.1).1 i p.2)
      ((hc hs).smul hu.1)
    rw [pderiv, h1.fderiv_eq]
    have h3 : DifferentiableAt ℝ (fun s => (u s).1 i x) t :=
      DifferentiableAt.comp (g := fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (f := fun s => (s, x)) t
        hu.1 (differentiableAt_id.prodMk (differentiableAt_const x))
    exact h2.trans (h3.hasDerivAt.const_smul (√(g.gram i x).det)).deriv
  have hk (k : Fin 3) : pderiv k.succ (v k.succ) (timeCons t x) =
      pderiv k (raised g (u t).2 i k) x := by
    have h1 : v k.succ =ᶠ[𝓝 (timeCons t x)] fun y => raised g (u (y 0)).2 i k (spacePart y) :=
      hn.mono fun y hy => (hr y hy).2 k
    rw [pderiv, h1.fderiv_eq]
    exact pderiv_succ_split (F := fun p => raised g (u p.1).2 i k p.2)
      ((hc hs).smul (DifferentiableAt.fun_sum fun ν _ => (hc (hG k ν)).smul (hu.2 ν))) k
  have hB : cylinderForm (fun s => ((0 : FrameZeroForm A), B s)) i (timeCons t x) 0 = 0 := rfl
  have hB' (k : Fin 3) : cylinderForm (fun s => ((0 : FrameZeroForm A), B s)) i (timeCons t x)
      k.succ = B t i x k := rfl
  have hvk (k : Fin 3) : v k.succ (timeCons t x) = raised g (u t).2 i k x :=
    (hr (timeCons t x) hx).2 k
  change - -((√(productGram (g.gram i x)).det)⁻¹ • ∑ μ, (pderiv μ (v μ) (timeCons t x) +
    (_ * v μ (timeCons t x) - v μ (timeCons t x) * _))) = _
  rw [neg_neg, hdet, Fin.sum_univ_succ]
  simp only [h0, hk, hvk, hB, hB', covAdjoint, smul_add, smul_smul,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 hpos)]
  simp

end Cylinder

end InstantonWeb.Dolbeault
