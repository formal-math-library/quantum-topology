/-
Translations of solutions of the Kapustin–Witten equations solve the linearised equations.
-/
import Canon.Gauge.NahmPole
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Ansatz
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Translations of solutions

For a solution `(A, Φ)` of the Kapustin–Witten equations in Euclidean coordinates the derivative in
the direction of a coordinate `x^ν`, made covariant, is the pair of one-forms `F_{νμ}`, `D_ν Φ_μ`.
It solves the linearised equations and the gauge condition.

## Main results

* `FurtherNotions.NahmPole.jetLinearization_translation`
-/

open Filter KapustinWitten
open scoped Topology ContDiff

noncomputable section

namespace FurtherNotions.NahmPole

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The covariant derivative `D_μ f = ∂_μ f + [A_μ, f]` of a section of the adjoint bundle. -/
def covDeriv (A : Coord → Fin 4 → 𝔸) (μ : Fin 4) (f : Coord → 𝔸) (z : Coord) : 𝔸 :=
  fderiv ℝ f z (Pi.single μ 1) + ⁅A z μ, f z⁆

/-- The components `F_{μν} = ∂_μ A_ν - ∂_ν A_μ + [A_μ, A_ν]` of the curvature. -/
def curvature (A : Coord → Fin 4 → 𝔸) (μ ν : Fin 4) (z : Coord) : 𝔸 :=
  fderiv ℝ (fun v => A v ν) z (Pi.single μ 1) - fderiv ℝ (fun v => A v μ) z (Pi.single ν 1) +
    ⁅A z μ, A z ν⁆

variable {A Φ : Coord → Fin 4 → 𝔸} {z : Coord} {f g : Coord → 𝔸}

/-! ### Calculus of covariant derivatives -/

/-- The commutator of differentiable functions is differentiable. -/
theorem differentiableAt_lie (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    DifferentiableAt ℝ (fun v => ⁅f v, g v⁆) z :=
  (hf.fun_mul hg).fun_sub (hg.fun_mul hf)

/-- The product rule for commutators. -/
theorem fderiv_lie (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (e : Coord) :
    fderiv ℝ (fun v => ⁅f v, g v⁆) z e = ⁅fderiv ℝ f z e, g z⁆ + ⁅f z, fderiv ℝ g z e⁆ := by
  simp only [Ring.lie_def]
  rw [fderiv_fun_sub (hf.fun_mul hg) (hg.fun_mul hf), fderiv_fun_mul' hf hg, fderiv_fun_mul' hg hf]
  simp
  abel

/-- The covariant derivative of a sum. -/
theorem covDeriv_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (μ : Fin 4) :
    covDeriv A μ (fun v => f v + g v) z = covDeriv A μ f z + covDeriv A μ g z := by
  simp only [covDeriv, fderiv_fun_add hf hg, add_apply, Ring.lie_def]
  noncomm_ring

/-- The covariant derivative of a difference. -/
theorem covDeriv_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (μ : Fin 4) :
    covDeriv A μ (fun v => f v - g v) z = covDeriv A μ f z - covDeriv A μ g z := by
  simp only [covDeriv, fderiv_fun_sub hf hg, sub_apply, Ring.lie_def]
  noncomm_ring

/-- The covariant derivative of a section that vanishes near the point. -/
theorem covDeriv_eq_zero (h : ∀ᶠ v in 𝓝 z, f v = 0) (μ : Fin 4) : covDeriv A μ f z = 0 := by
  rw [covDeriv, EventuallyEq.fderiv_eq (𝕜 := ℝ) (f := fun _ => 0) h, h.self_of_nhds]
  simp [Ring.lie_def]

/-- The covariant derivative of a sum over the indices. -/
theorem covDeriv_sum {f : Fin 4 → Coord → 𝔸} (hf : ∀ μ, DifferentiableAt ℝ (f μ) z) (ν : Fin 4) :
    covDeriv A ν (fun v => ∑ μ, f μ v) z = ∑ μ, covDeriv A ν (f μ) z := by
  simp only [covDeriv]
  rw [fderiv_fun_sum fun μ _ => hf μ]
  simp [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, Ring.lie_def]

/-- The covariant derivative is a derivation of the commutator. -/
theorem covDeriv_lie (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (μ : Fin 4) :
    covDeriv A μ (fun v => ⁅f v, g v⁆) z = ⁅covDeriv A μ f z, g z⁆ + ⁅f z, covDeriv A μ g z⁆ := by
  rw [covDeriv, fderiv_lie hf hg]
  simp only [covDeriv, Ring.lie_def]
  noncomm_ring

/-- The partial derivatives of a `C²` function are differentiable. -/
theorem differentiableAt_fderiv_apply (hf : ContDiffAt ℝ 2 f z) (e : Coord) :
    DifferentiableAt ℝ (fun v => fderiv ℝ f v e) z :=
  ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero

/-- Partial derivatives commute. -/
theorem fderiv_fderiv_comm (hf : ContDiffAt ℝ 2 f z) (e e' : Coord) :
    fderiv ℝ (fun v => fderiv ℝ f v e) z e' = fderiv ℝ (fun v => fderiv ℝ f v e') z e := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hd (differentiableAt_const e),
    fderiv_clm_apply hd (differentiableAt_const e')]
  simpa using hf.isSymmSndFDerivAt (by simp) e' e

/-- The covariant derivatives of a `C²` section are differentiable. -/
theorem differentiableAt_covDeriv (hA : ∀ μ, DifferentiableAt ℝ (fun v => A v μ) z)
    (hf : ContDiffAt ℝ 2 f z) (μ : Fin 4) : DifferentiableAt ℝ (covDeriv A μ f) z :=
  (differentiableAt_fderiv_apply hf _).fun_add
    (differentiableAt_lie (hA μ) (hf.differentiableAt two_ne_zero))

/-- The commutator of covariant derivatives is the curvature. -/
theorem covDeriv_comm (hA : ∀ μ, DifferentiableAt ℝ (fun v => A v μ) z) (hf : ContDiffAt ℝ 2 f z)
    (κ l : Fin 4) :
    covDeriv A κ (covDeriv A l f) z - covDeriv A l (covDeriv A κ f) z =
      ⁅curvature A κ l z, f z⁆ := by
  have hf1 : DifferentiableAt ℝ f z := hf.differentiableAt two_ne_zero
  have key : ∀ κ l, fderiv ℝ (covDeriv A l f) z (Pi.single κ 1) =
      fderiv ℝ (fun v => fderiv ℝ f v (Pi.single l 1)) z (Pi.single κ 1) +
        (⁅fderiv ℝ (fun v => A v l) z (Pi.single κ 1), f z⁆ +
          ⁅A z l, fderiv ℝ f z (Pi.single κ 1)⁆) := fun κ l => by
    unfold covDeriv
    rw [fderiv_fun_add (differentiableAt_fderiv_apply hf _) (differentiableAt_lie (hA l) hf1),
      add_apply, fderiv_lie (hA l) hf1]
  simp only [covDeriv, key]
  rw [fderiv_fderiv_comm hf]
  simp only [curvature, Ring.lie_def]
  noncomm_ring

/-- The covariant derivatives of a smooth section are smooth. -/
theorem contDiffOn_covDeriv {s : Set Coord} (hs : IsOpen s) (hA : ContDiffOn ℝ ∞ A s)
    (hf : ContDiffOn ℝ ∞ f s) (μ : Fin 4) : ContDiffOn ℝ ∞ (covDeriv A μ f) s := by
  have h := contDiffOn_pi.1 hA μ
  exact ((hf.fderiv_of_isOpen hs (by simp)).clm_apply contDiffOn_const).add
    ((h.mul hf).sub (hf.mul h))

/-- The curvature of a smooth connection is smooth. -/
theorem contDiffOn_curvature {s : Set Coord} (hs : IsOpen s) (hA : ContDiffOn ℝ ∞ A s)
    (μ ν : Fin 4) : ContDiffOn ℝ ∞ (curvature A μ ν) s := by
  have h := contDiffOn_pi.1 hA
  exact ((((h ν).fderiv_of_isOpen hs (by simp)).clm_apply contDiffOn_const).sub
    (((h μ).fderiv_of_isOpen hs (by simp)).clm_apply contDiffOn_const)).add
      (((h μ).mul (h ν)).sub ((h ν).mul (h μ)))

/-! ### Symmetries -/

/-- The derivative of a function of degree `-1` has degree `-2`. -/
theorem fderiv_smul_of_degree {c : ℝ} (hc : c ≠ 0) (hf : ∀ v, f (c • v) = c⁻¹ • f v)
    (z e : Coord) : fderiv ℝ f (c • z) e = (c ^ 2)⁻¹ • fderiv ℝ f z e := by
  have h := DFunLike.congr_fun (fderiv_comp_smul (𝕜 := ℝ) (f := f) (x := z) c) e
  rw [show (fun v => f (c • v)) = c⁻¹ • f from funext hf, fderiv_const_smul_field] at h
  simp only [Pi.smul_apply, smul_apply] at h
  rw [sq, mul_inv, mul_smul, h, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- The curvature of a connection of degree `-1` has degree `-2`. -/
theorem curvature_smul {c : ℝ} (hc : c ≠ 0) (hA : ∀ v, A (c • v) = c⁻¹ • A v) (μ ν : Fin 4)
    (z : Coord) : curvature A μ ν (c • z) = (c ^ 2)⁻¹ • curvature A μ ν z := by
  have h : ∀ μ v, A (c • v) μ = c⁻¹ • A v μ := fun μ v => by rw [hA]; rfl
  simp only [curvature, fderiv_smul_of_degree (f := fun v => A v _) hc (h _), h, Ring.lie_def,
    smul_mul_smul_comm, ← sq, inv_pow, smul_add, smul_sub]

/-- The covariant derivative of a section of degree `-1` has degree `-2`. -/
theorem covDeriv_smul {c : ℝ} (hc : c ≠ 0) (hA : ∀ v, A (c • v) = c⁻¹ • A v)
    (hf : ∀ v, f (c • v) = c⁻¹ • f v) (μ : Fin 4) (z : Coord) :
    covDeriv A μ f (c • z) = (c ^ 2)⁻¹ • covDeriv A μ f z := by
  have h : ∀ μ v, A (c • v) μ = c⁻¹ • A v μ := fun μ v => by rw [hA]; rfl
  simp only [covDeriv, fderiv_smul_of_degree hc hf, h, hf, Ring.lie_def, smul_mul_smul_comm,
    ← sq, inv_pow, smul_add, smul_sub]

/-- The curvature of a connection with a period has this period. -/
theorem curvature_add_right {s : Coord} (hA : ∀ v, A (v + s) = A v) (μ ν : Fin 4) (z : Coord) :
    curvature A μ ν (z + s) = curvature A μ ν z := by
  simp only [curvature, ← fderiv_comp_add_right, hA]

/-- The covariant derivative of a section with a period has this period. -/
theorem covDeriv_add_right {s : Coord} (hA : ∀ v, A (v + s) = A v) (hf : ∀ v, f (v + s) = f v)
    (μ : Fin 4) (z : Coord) : covDeriv A μ f (z + s) = covDeriv A μ f z := by
  simp only [covDeriv, ← fderiv_comp_add_right, hA, hf]

/-! ### The Bianchi identity -/

variable (hA : ∀ μ, ContDiffAt ℝ 2 (fun v => A v μ) z)
include hA

/-- The curvature of a `C²` connection is differentiable. -/
theorem differentiableAt_curvature (μ ν : Fin 4) : DifferentiableAt ℝ (curvature A μ ν) z :=
  ((differentiableAt_fderiv_apply (hA ν) _).fun_sub
    (differentiableAt_fderiv_apply (hA μ) _)).fun_add
      (differentiableAt_lie ((hA μ).differentiableAt two_ne_zero)
        ((hA ν).differentiableAt two_ne_zero))

/-- The Bianchi identity. -/
theorem covDeriv_curvature (κ l ν : Fin 4) :
    covDeriv A κ (curvature A ν l) z - covDeriv A l (curvature A ν κ) z =
      covDeriv A ν (curvature A κ l) z := by
  have hA1 : ∀ μ, DifferentiableAt ℝ (fun v => A v μ) z := fun μ =>
    (hA μ).differentiableAt two_ne_zero
  have key : ∀ κ l ν, fderiv ℝ (curvature A ν l) z (Pi.single κ 1) =
      fderiv ℝ (fun v => fderiv ℝ (fun v => A v l) v (Pi.single ν 1)) z (Pi.single κ 1) -
        fderiv ℝ (fun v => fderiv ℝ (fun v => A v ν) v (Pi.single l 1)) z (Pi.single κ 1) +
        (⁅fderiv ℝ (fun v => A v ν) z (Pi.single κ 1), A z l⁆ +
          ⁅A z ν, fderiv ℝ (fun v => A v l) z (Pi.single κ 1)⁆) := fun κ l ν => by
    unfold curvature
    rw [fderiv_fun_add ((differentiableAt_fderiv_apply (hA l) _).fun_sub
      (differentiableAt_fderiv_apply (hA ν) _)) (differentiableAt_lie (hA1 ν) (hA1 l)), add_apply,
      fderiv_lie (hA1 ν) (hA1 l), fderiv_fun_sub (differentiableAt_fderiv_apply (hA l) _)
        (differentiableAt_fderiv_apply (hA ν) _), sub_apply]
  simp only [covDeriv, key]
  rw [fderiv_fderiv_comm (hA l) (Pi.single ν 1) (Pi.single κ 1),
    fderiv_fderiv_comm (hA ν) (Pi.single l 1) (Pi.single κ 1),
    fderiv_fderiv_comm (hA κ) (Pi.single l 1) (Pi.single ν 1)]
  simp only [curvature, Ring.lie_def]
  noncomm_ring

omit hA

/-! ### The equations in terms of covariant derivatives -/

/-- The indices come in an even order `(ν, α, β, γ)`, in which the Euclidean star of a skew two-form
exchanges two complementary pairs. -/
theorem exists_even_order (ν : Fin 4) : ∃ α β γ : Fin 4,
    (∀ f : Fin 4 → 𝔸, ∑ μ, f μ = f ν + f α + f β + f γ) ∧
      (∀ l, l = ν ∨ l = α ∨ l = β ∨ l = γ) ∧
      ∀ b : Fin 4 → Fin 4 → 𝔸, (∀ μ ν, b ν μ = -b μ ν) →
        (starTwo 1 b ν α = b β γ ∧ starTwo 1 b ν β = b γ α ∧ starTwo 1 b ν γ = b α β) ∧
          starTwo 1 b β γ = b ν α ∧ starTwo 1 b γ α = b ν β ∧ starTwo 1 b α β = b ν γ := by
  have hs : ∀ {b : Fin 4 → Fin 4 → 𝔸}, (∀ μ ν, b ν μ = -b μ ν) → ∀ {μ l κ τ : Fin 4},
      starTwo 1 b μ l = b κ τ → starTwo 1 b l μ = b τ κ := fun {b} hb {μ l κ τ} h => by
    rw [starTwo_one_swap, h, hb τ κ, neg_neg]
  fin_cases ν
  · refine ⟨1, 2, 3, fun f => Fin.sum_univ_four f, by decide, fun b hb => ?_⟩
    obtain ⟨s03, s13, s23, s12, s20, s01⟩ := starTwo_one_values hb
    exact ⟨⟨s01, hs hb s20, s03⟩, s23, hs hb s13, s12⟩
  · refine ⟨0, 3, 2, fun f => by rw [Fin.sum_univ_four]; simp; abel, by decide, fun b hb => ?_⟩
    obtain ⟨s03, s13, s23, s12, s20, s01⟩ := starTwo_one_values hb
    exact ⟨⟨hs hb s01, s13, s12⟩, hs hb s23, s20, s03⟩
  · refine ⟨3, 0, 1, fun f => by rw [Fin.sum_univ_four]; simp; abel, by decide, fun b hb => ?_⟩
    obtain ⟨s03, s13, s23, s12, s20, s01⟩ := starTwo_one_values hb
    exact ⟨⟨s23, s20, hs hb s12⟩, s01, s13, hs hb s03⟩
  · refine ⟨2, 1, 0, fun f => by rw [Fin.sum_univ_four]; simp; abel, by decide, fun b hb => ?_⟩
    obtain ⟨s03, s13, s23, s12, s20, s01⟩ := starTwo_one_values hb
    exact ⟨⟨hs hb s23, hs hb s13, hs hb s03⟩, hs hb s01, hs hb s20, hs hb s12⟩

/-- Each component of the Euclidean star of a skew two-form is a component of the form. -/
theorem exists_starTwo_one (μ l : Fin 4) :
    ∃ κ τ, ∀ b : Fin 4 → Fin 4 → 𝔸, (∀ μ ν, b ν μ = -b μ ν) → starTwo 1 b μ l = b κ τ := by
  have h0 : ∀ b : Fin 4 → Fin 4 → 𝔸, (∀ μ ν, b ν μ = -b μ ν) → ∀ μ, b μ μ = 0 := fun b hb μ => by
    have h2 : (2 : ℝ) • b μ μ = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 (hb μ μ)
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  obtain ⟨α, β, γ, -, h, hs⟩ := exists_even_order (𝔸 := 𝔸) μ
  rcases h l with rfl | rfl | rfl | rfl
  exacts [⟨0, 0, fun b hb => (h0 _ (fun μ ν => starTwo_one_swap b μ ν) l).trans (h0 b hb 0).symm⟩,
    ⟨β, γ, fun b hb => (hs b hb).1.1⟩, ⟨γ, α, fun b hb => (hs b hb).1.2.1⟩,
    ⟨α, β, fun b hb => (hs b hb).1.2.2⟩]

/-- The linearised equations in terms of covariant derivatives. -/
theorem jetLinearization_eq_zero {a ϕ : Coord → Fin 4 → 𝔸}
    (h : ∀ μ l κ τ, (∀ b : Fin 4 → Fin 4 → 𝔸, (∀ μ ν, b ν μ = -b μ ν) → starTwo 1 b μ l = b κ τ) →
      covDeriv A μ (fun v => a v l) z - covDeriv A l (fun v => a v μ) z -
        (⁅Φ z μ, ϕ z l⁆ - ⁅Φ z l, ϕ z μ⁆) +
        (covDeriv A κ (fun v => ϕ v τ) z - covDeriv A τ (fun v => ϕ v κ) z +
          ⁅a z κ, Φ z τ⁆ - ⁅a z τ, Φ z κ⁆) = 0)
    (h2 : ∑ μ, (covDeriv A μ (fun v => ϕ v μ) z + ⁅a z μ, Φ z μ⁆) = 0)
    (h3 : ∑ μ, (covDeriv A μ (fun v => a v μ) z + ⁅Φ z μ, ϕ z μ⁆) = 0) :
    jetLinearization 1 0 (A z) (Φ z) (jet a z, jet ϕ z) = 0 := by
  refine Prod.ext (funext₂ fun μ l => ?_) (Prod.ext ?_ ?_)
  · obtain ⟨κ, τ, hs⟩ := exists_starTwo_one (𝔸 := 𝔸) μ l
    simp only [jetLinearization, jet]
    rw [hs _ fun κ l => by abel]
    refine Eq.trans ?_ (h μ l κ τ hs)
    simp only [covDeriv, Ring.lie_def]
    abel
  · refine Eq.trans ?_ h2
    simp [jetLinearization, jet, divergence, covDeriv, Matrix.one_apply, Finset.sum_add_distrib,
      Ring.lie_def]
  · refine Eq.trans ?_ (neg_eq_zero.2 h3)
    simp [jetLinearization, jet, divergence, covDeriv, Matrix.one_apply, Finset.sum_add_distrib,
      Ring.lie_def]

/-- The first equation in terms of covariant derivatives. -/
theorem curvature_sub_lie_add (h : jetEquations 1 0 (jet A z) (jet Φ z) = 0) {μ l κ τ : Fin 4}
    (hs : ∀ b : Fin 4 → Fin 4 → 𝔸, (∀ μ ν, b ν μ = -b μ ν) → starTwo 1 b μ l = b κ τ) :
    curvature A μ l z - ⁅Φ z μ, Φ z l⁆ +
      (covDeriv A κ (fun v => Φ v τ) z - covDeriv A τ (fun v => Φ v κ) z) = 0 := by
  have e := congrFun (congrFun (congrArg Prod.fst h) μ) l
  simp only [jetEquations, jet] at e
  rw [hs _ fun κ l => by abel] at e
  refine Eq.trans ?_ e
  simp only [covDeriv, curvature, Ring.lie_def]
  abel

/-- The second equation in terms of covariant derivatives. -/
theorem sum_covDeriv (h : jetEquations 1 0 (jet A z) (jet Φ z) = 0) :
    ∑ μ, covDeriv A μ (fun v => Φ v μ) z = 0 := by
  refine Eq.trans ?_ (congrArg Prod.snd h)
  simp [jetEquations, jet, divergence, covDeriv, Matrix.one_apply, Finset.sum_add_distrib,
    Ring.lie_def]

/-! ### The translations -/

variable (hΦ : ∀ μ, ContDiffAt ℝ 2 (fun v => Φ v μ) z)
  (h : ∀ᶠ v in 𝓝 z, jetEquations 1 0 (jet A v) (jet Φ v) = 0)
include hA hΦ h

/-- The derivative of the first equation. -/
theorem covDeriv_curvature_sub {μ l κ τ : Fin 4} (ν : Fin 4)
    (hs : ∀ b : Fin 4 → Fin 4 → 𝔸, (∀ μ ν, b ν μ = -b μ ν) → starTwo 1 b μ l = b κ τ) :
    covDeriv A ν (curvature A μ l) z -
      (⁅covDeriv A ν (fun v => Φ v μ) z, Φ z l⁆ + ⁅Φ z μ, covDeriv A ν (fun v => Φ v l) z⁆) +
      (covDeriv A ν (covDeriv A κ fun v => Φ v τ) z -
        covDeriv A ν (covDeriv A τ fun v => Φ v κ) z) = 0 := by
  have hA1 : ∀ μ, DifferentiableAt ℝ (fun v => A v μ) z := fun μ =>
    (hA μ).differentiableAt two_ne_zero
  have hΦ1 : ∀ μ, DifferentiableAt ℝ (fun v => Φ v μ) z := fun μ =>
    (hΦ μ).differentiableAt two_ne_zero
  have h0 := covDeriv_eq_zero (A := A) (h.mono fun v hv => curvature_sub_lie_add hv hs) ν
  rwa [covDeriv_add ((differentiableAt_curvature hA μ l).fun_sub
      (differentiableAt_lie (hΦ1 μ) (hΦ1 l)))
      ((differentiableAt_covDeriv hA1 (hΦ τ) κ).fun_sub (differentiableAt_covDeriv hA1 (hΦ κ) τ)),
    covDeriv_sub (differentiableAt_curvature hA μ l) (differentiableAt_lie (hΦ1 μ) (hΦ1 l)),
    covDeriv_sub (differentiableAt_covDeriv hA1 (hΦ τ) κ) (differentiableAt_covDeriv hA1 (hΦ κ) τ),
    covDeriv_lie (hΦ1 μ) (hΦ1 l)] at h0

/-- The divergence of the curvature of a solution. -/
theorem sum_covDeriv_curvature (ν : Fin 4) :
    ∑ μ, (covDeriv A μ (curvature A ν μ) z + ⁅Φ z μ, covDeriv A ν (fun v => Φ v μ) z⁆) = 0 := by
  have hA1 : ∀ μ, DifferentiableAt ℝ (fun v => A v μ) z := fun μ =>
    (hA μ).differentiableAt two_ne_zero
  obtain ⟨α, β, γ, hsum, -, hs⟩ := exists_even_order (𝔸 := 𝔸) ν
  have e1 := covDeriv_curvature_sub hA hΦ h α fun b hb => (hs b hb).1.1
  have e2 := covDeriv_curvature_sub hA hΦ h β fun b hb => (hs b hb).1.2.1
  have e3 := covDeriv_curvature_sub hA hΦ h γ fun b hb => (hs b hb).1.2.2
  have c1 := covDeriv_comm hA1 (hΦ γ) α β
  have c2 := covDeriv_comm hA1 (hΦ α) β γ
  have c3 := covDeriv_comm hA1 (hΦ β) γ α
  have f1 := curvature_sub_lie_add h.self_of_nhds fun b hb => (hs b hb).2.2.2
  have f2 := curvature_sub_lie_add h.self_of_nhds fun b hb => (hs b hb).2.1
  have f3 := curvature_sub_lie_add h.self_of_nhds fun b hb => (hs b hb).2.2.1
  have hd := sum_covDeriv h.self_of_nhds
  have h0 : covDeriv A ν (curvature A ν ν) z = 0 := by
    have : curvature A ν ν = fun _ => 0 := funext fun v => by simp [curvature, Ring.lie_def]
    simp [this, covDeriv, Ring.lie_def]
  rw [hsum] at hd ⊢
  rw [← sub_eq_zero] at c1 c2 c3
  simp only [Ring.lie_def] at *
  linear_combination (norm := noncomm_ring) h0 + e1 + e2 + e3 - c1 - c2 - c3 +
    (Φ z γ * f1 - f1 * Φ z γ) + (Φ z α * f2 - f2 * Φ z α) + (Φ z β * f3 - f3 * Φ z β) +
    (Φ z ν * hd - hd * Φ z ν)

/-- **Translations of a solution solve the linearised equations**, with the gauge condition: the
covariant derivative of `(A, Φ)` in the direction `x^ν` is the pair `(F_{νμ}, D_ν Φ_μ)`. -/
theorem jetLinearization_translation (ν : Fin 4) :
    jetLinearization 1 0 (A z) (Φ z) (jet (fun v μ => curvature A ν μ v) z,
      jet (fun v μ => covDeriv A ν (fun v => Φ v μ) v) z) = 0 := by
  have hA1 : ∀ μ, DifferentiableAt ℝ (fun v => A v μ) z := fun μ =>
    (hA μ).differentiableAt two_ne_zero
  refine jetLinearization_eq_zero (fun μ l κ τ hs => ?_) ?_ (sum_covDeriv_curvature hA hΦ h ν)
  · have c1 := covDeriv_comm hA1 (hΦ τ) ν κ
    have c2 := covDeriv_comm hA1 (hΦ κ) ν τ
    have e := covDeriv_curvature_sub hA hΦ h ν hs
    rw [← covDeriv_curvature hA] at e
    rw [← sub_eq_zero] at c1 c2
    simp only [Ring.lie_def] at *
    linear_combination (norm := noncomm_ring) e - c1 + c2
  · have hd := covDeriv_eq_zero (A := A) (h.mono fun v hv => sum_covDeriv hv) ν
    rw [covDeriv_sum fun μ => differentiableAt_covDeriv hA1 (hΦ μ) μ] at hd
    exact (Finset.sum_congr rfl fun μ _ => by rw [← covDeriv_comm hA1 (hΦ μ)]; abel).trans hd

end FurtherNotions.NahmPole

end
