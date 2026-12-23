/-
Partial derivatives of fields with values in the endomorphisms of `ℝ³` under changes of variables.
-/
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Canon.InstantonFloer.Webs.BifoldConnection
import Canon.Lemmas.GaugeAnalysis.FrameAlgebra

/-!
# Partial derivatives under changes of variables and of frames

Rules for `InstantonWeb.pderiv` and for the covariant derivative `f ↦ ∂ f + [B, f]` of a field
`f` of endomorphisms, in one chart, when the variables change by a smooth map `ψ` and the frames by
rotations `h`.

## Main definitions

* `GaugeAnalysis.covAt`: the covariant derivative of a field of endomorphisms along one coordinate.

## Main results

* `GaugeAnalysis.pderiv_comp`: the chain rule.
* `GaugeAnalysis.pderiv_jacobian_comm`: second derivatives of a change of variables commute.
* `GaugeAnalysis.covAt_pullback`: the covariant derivative of a field that is pulled back.
-/

open Filter Set InstantonWeb
open scoped Topology ContDiff

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ}

/-- The covariant derivative along the coordinate `μ` of the field `f` of endomorphisms, for the
components `B` of a connection. -/
def covAt (B : Coord n → Fin n → End3) (μ : Fin n) (f : Coord n → End3) (x : Coord n) : End3 :=
  pderiv μ f x + (B x μ * f x - f x * B x μ)

/-- A multiple of a difference. -/
theorem smul_sub_end3 (c : ℝ) (a b : End3) : c • (a - b) = c • a - c • b :=
  smul_sub c a b

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The partial derivative of a product of fields of endomorphisms. -/
theorem pderiv_mul {μ : Fin n} {a b : Coord n → End3} {x : Coord n}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    pderiv μ (fun y => a y * b y) x = pderiv μ a x * b x + a x * pderiv μ b x := by
  simp only [pderiv]
  rw [fderiv_fun_mul' ha hb, add_apply, smul_apply,
    smul_eq_mul, add_comm]
  rfl

/-- The partial derivative of a multiple by a function. -/
theorem pderiv_smul {μ : Fin n} {c : Coord n → ℝ} {f : Coord n → F} {x : Coord n}
    (hc : DifferentiableAt ℝ c x) (hf : DifferentiableAt ℝ f x) :
    pderiv μ (fun y => c y • f y) x = pderiv μ c x • f x + c x • pderiv μ f x := by
  simp only [pderiv]
  rw [fderiv_fun_smul hc hf]
  simp [add_comm]

/-- The partial derivative of a finite sum. -/
theorem pderiv_sum {ι : Type*} [Fintype ι] {μ : Fin n} {f : ι → Coord n → F} {x : Coord n}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    pderiv μ (fun y => ∑ i, f i y) x = ∑ i, pderiv μ (f i) x := by
  simp only [pderiv]
  rw [fderiv_fun_sum fun i _ => hf i]
  simp

/-- The partial derivative of the adjoint of a field of endomorphisms. -/
theorem pderiv_star {μ : Fin n} {f : Coord n → End3} (x : Coord n) :
    pderiv μ (fun y => star (f y)) x = star (pderiv μ f x) := by
  simp only [pderiv]
  rw [show (fun y => star (f y)) = ⇑(starL' ℝ : End3 ≃L[ℝ] End3) ∘ f from rfl,
    ContinuousLinearEquiv.comp_fderiv]
  rfl

/-- The partial derivative depends on the field near the point only. -/
theorem pderiv_congr {μ : Fin n} {f g : Coord n → F} {x : Coord n} (h : f =ᶠ[𝓝 x] g) :
    pderiv μ f x = pderiv μ g x := by
  simp only [pderiv, h.fderiv_eq]

/-- The covariant derivative depends on the field near the point only. -/
theorem covAt_congr {B : Coord n → Fin n → End3} {μ : Fin n} {f g : Coord n → End3} {x : Coord n}
    (h : f =ᶠ[𝓝 x] g) : covAt B μ f x = covAt B μ g x := by
  simp only [covAt, pderiv_congr h, h.eq_of_nhds]

/-- The chain rule in coordinates: the columns of the Jacobian give the derivatives of a
composite. -/
theorem pderiv_comp {μ : Fin n} {ψ : Coord n → Coord n} {f : Coord n → F} {x : Coord n}
    (hf : DifferentiableAt ℝ f (ψ x)) (hψ : DifferentiableAt ℝ ψ x) :
    pderiv μ (fun y => f (ψ y)) x = ∑ ν, jacobian ψ x ν μ • pderiv ν f (ψ x) := by
  simp only [pderiv, jacobian, Matrix.of_apply]
  rw [fderiv_fun_comp x hf hψ, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr
    (fderiv ℝ ψ x (EuclideanSpace.single μ 1))]
  simp [map_sum, map_smul]

/-- The entries of the Jacobian of a smooth map are smooth. -/
theorem contDiffAt_jacobian {ψ : Coord n → Coord n} {x : Coord n} (h : ContDiffAt ℝ ∞ ψ x)
    (α μ : Fin n) : ContDiffAt ℝ ∞ (fun y => jacobian ψ y α μ) x := by
  have h' : ContDiffAt ℝ ∞ (fun y => fderiv ℝ ψ y (EuclideanSpace.single μ 1)) x :=
    (h.fderiv_right le_rfl).clm_apply contDiffAt_const
  exact (EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.contDiffAt.comp x h'

/-- Second derivatives commute: the derivative of the Jacobian is symmetric in the two
variables. -/
theorem pderiv_jacobian_comm {ψ : Coord n → Coord n} {x : Coord n} (h : ContDiffAt ℝ ∞ ψ x)
    (α μ ν : Fin n) :
    pderiv ν (fun y => jacobian ψ y α μ) x = pderiv μ (fun y => jacobian ψ y α ν) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (h.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero
  have hs : IsSymmSndFDerivAt ℝ ψ x := h.isSymmSndFDerivAt (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have key : ∀ a b : Fin n, pderiv b (fun y => jacobian ψ y α a) x =
      fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) α := by
    intro a b
    have hl := (ContinuousLinearMap.apply ℝ (Coord n) (EuclideanSpace.single a 1)).hasFDerivAt
      (x := fderiv ℝ ψ x)
    have h1 : HasFDerivAt (fun y => fderiv ℝ ψ y (EuclideanSpace.single a 1))
        ((ContinuousLinearMap.apply ℝ (Coord n) (EuclideanSpace.single a 1)).comp
          (fderiv ℝ (fderiv ℝ ψ) x)) x :=
      hl.comp x hd.hasFDerivAt
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.comp x h1
    have h3 : (fun y => jacobian ψ y α a) =
        ⇑(EuclideanSpace.proj (𝕜 := ℝ) α) ∘ fun y => fderiv ℝ ψ y (EuclideanSpace.single a 1) :=
      rfl
    rw [pderiv, h3, h2.fderiv]
    rfl
  rw [key, key, hs.eq]

/-- Conjugation by rotations carries the covariant derivative for `Bj` to that for the connection
in the turned frames: `h * (h⁻¹ φ h)' = (φ' + [Bj, φ]) h` in components. -/
theorem covAt_conjugate {B : Coord n → Fin n → End3} {μ : Fin n} {h φ : Coord n → End3}
    {f : Coord n → End3} {x : Coord n} {C : End3} (hh : DifferentiableAt ℝ h x)
    (hφ : DifferentiableAt ℝ φ x) (hfd : DifferentiableAt ℝ f x)
    (hB : C * h x = h x * B x μ - pderiv μ h x)
    (hf : (fun y => φ y * h y) =ᶠ[𝓝 x] fun y => h y * f y) :
    h x * covAt B μ f x = (pderiv μ φ x + (C * φ x - φ x * C)) * h x := by
  have hd : pderiv μ φ x * h x + φ x * pderiv μ h x = pderiv μ h x * f x + h x * pderiv μ f x := by
    rw [← pderiv_mul hφ hh, ← pderiv_mul hh hfd, pderiv_congr hf]
  have h0 : φ x * h x = h x * f x := hf.eq_of_nhds
  have hB' : h x * B x μ = C * h x + pderiv μ h x := by rw [hB]; abel
  have hd' : h x * pderiv μ f x =
      pderiv μ φ x * h x + φ x * pderiv μ h x - pderiv μ h x * f x := by rw [hd]; abel
  rw [covAt, mul_add, mul_sub, ← mul_assoc (h x) (B x μ), ← mul_assoc (h x) (f x), hd', hB', ← h0,
    mul_assoc (φ x) (h x), hB', add_mul, mul_assoc C, ← h0]
  simp only [mul_add, add_mul, sub_mul, mul_assoc]
  abel

/-- **The covariant derivative of a pulled back field.**  If `f` is, near `x` and in the turned
frames, a combination `∑ c α • (φ α ∘ ψ)` with coefficients `c α`, and `B` is the connection `Bj`
pulled back and turned, then its covariant derivative is the combination of the derivatives of the
coefficients and of the covariant derivatives of the `φ α` composed with the Jacobian. -/
theorem covAt_pullback {ι : Type*} [Fintype ι] {ψ : Coord n → Coord n} {h : Coord n → End3}
    {B Bj : Coord n → Fin n → End3} {f : Coord n → End3} {c : ι → Coord n → ℝ}
    {φ : ι → Coord n → End3} {x : Coord n} {μ : Fin n}
    (hψ : DifferentiableAt ℝ ψ x) (hh : DifferentiableAt ℝ h x) (hfd : DifferentiableAt ℝ f x)
    (hc : ∀ i, DifferentiableAt ℝ (c i) x) (hφ : ∀ i, DifferentiableAt ℝ (φ i) (ψ x))
    (hB : (∑ ν, jacobian ψ x ν μ • Bj (ψ x) ν) * h x = h x * B x μ - pderiv μ h x)
    (hf : (fun y => (∑ i, c i y • φ i (ψ y)) * h y) =ᶠ[𝓝 x] fun y => h y * f y) :
    h x * covAt B μ f x = (∑ i, (pderiv μ (c i) x • φ i (ψ x) +
      c i x • ∑ ν, jacobian ψ x ν μ • covAt Bj ν (φ i) (ψ x))) * h x := by
  have hcomp : ∀ i, DifferentiableAt ℝ (fun y => φ i (ψ y)) x := fun i => (hφ i).comp x hψ
  have hterm : ∀ i, DifferentiableAt ℝ (fun y => c i y • φ i (ψ y)) x := fun i =>
    (hc i).fun_smul (hcomp i)
  rw [covAt_conjugate hh (DifferentiableAt.fun_sum fun i _ => hterm i) hfd hB hf,
    pderiv_sum hterm]
  congr 1
  have hbr : ∀ u : End3, (∑ ν, jacobian ψ x ν μ • Bj (ψ x) ν) * u -
      u * ∑ ν, jacobian ψ x ν μ • Bj (ψ x) ν =
      ∑ ν, jacobian ψ x ν μ • (Bj (ψ x) ν * u - u * Bj (ψ x) ν) := fun u => by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, smul_mul_end3,
      mul_smul_end3, ← smul_sub_end3]
  have hall : ∀ i, pderiv μ (fun y => c i y • φ i (ψ y)) x +
      ((∑ ν, jacobian ψ x ν μ • Bj (ψ x) ν) * (c i x • φ i (ψ x)) -
        (c i x • φ i (ψ x)) * ∑ ν, jacobian ψ x ν μ • Bj (ψ x) ν) =
      pderiv μ (c i) x • φ i (ψ x) +
        c i x • ∑ ν, jacobian ψ x ν μ • covAt Bj ν (φ i) (ψ x) := fun i => by
    rw [pderiv_smul (hc i) (hcomp i), pderiv_comp (hφ i) hψ, mul_smul_end3, smul_mul_end3,
      ← smul_sub_end3, hbr, add_assoc, ← smul_add, ← Finset.sum_add_distrib]
    simp only [covAt, smul_add]
  rw [← Finset.sum_congr rfl fun i _ => hall i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_mul]

end GaugeAnalysis
