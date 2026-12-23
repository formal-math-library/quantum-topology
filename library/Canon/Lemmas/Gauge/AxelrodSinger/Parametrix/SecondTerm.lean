/-
The second term of the expansion of a parametrix is the closed form.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Parametrix.Expansion
import Canon.Lemmas.Gauge.AxelrodSinger.Parametrix.FirstOrder
import Canon.Lemmas.Gauge.AxelrodSinger.Symbol.Injective

/-!
# The second term of the expansion

At a centre where the symbol changes to first order by the commutator with a connection `Ω` less a
contraction with a symmetric `Γ`, and where the term of order zero is minus the symbol composed
with `Ω`, the second term of an expansion is `Ω z * E₀ z + DE₀ (Γ z z) / 2`: both solve the same
equation, and the Dirac operator is injective on symbols of their degree.

## Main results

* `Gauge.Symbol.IsSymbol.freeze`: a symbol at one parameter is a symbol of constant coefficients.
* `Gauge.AxelrodSinger.Parametrix.secondTerm_eq`: the closed form.
-/

open Set Filter Gauge.Symbol
open scoped ContDiff Topology Nat

noncomputable section

namespace Gauge.Symbol

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {U : Set Y} {g G : Y → Fin n → Fin n → ℝ} {y : Y}

/-- A metric at one parameter is a metric of constant coefficients. -/
theorem IsFrozenMetric.freeze (hg : IsFrozenMetric U g G) (hy : y ∈ U) :
    IsFrozenMetric (univ : Set Y) (fun _ => g y) fun _ => G y where
  isOpen := isOpen_univ
  smooth _ _ := contDiffOn_const
  smooth_inv _ _ := contDiffOn_const
  symm _ _ := hg.symm y hy
  symm_inv _ _ := hg.symm_inv y hy
  pos _ _ := hg.pos y hy
  inv _ _ := hg.inv y hy

/-- A polynomial symbol at one parameter is a polynomial symbol of constant coefficients. -/
theorem IsPolySymbol.freeze (hy : y ∈ U) {d : ℕ} {h : Y → EuclideanSpace ℝ (Fin n) → W}
    (hh : IsPolySymbol U d h) : IsPolySymbol (univ : Set Y) d fun _ z => h y z := by
  induction hh with
  | zero d => exact .zero d
  | const hc => exact .const contDiffOn_const
  | coord i _ ih => exact ih.coord i
  | add _ _ ih ih' => exact ih.add ih'
  | congr _ he ih => exact ih.congr fun _ _ z => he y hy z

/-- A symbol at one parameter is a symbol of constant coefficients. -/
theorem IsSymbol.freeze (hy : y ∈ U) {m : ℤ} {F : Y → EuclideanSpace ℝ (Fin n) → W}
    (hF : IsSymbol U g m F) : IsSymbol (univ : Set Y) (fun _ => g y) m fun _ z => F y z := by
  induction hF with
  | zero => exact .zero
  | term hh hN hm => exact .term (hh.freeze hy) hN hm
  | add _ _ ih ih' => exact ih.add ih'
  | congr _ he ih => exact ih.congr fun _ _ z hz => he y hy z hz

end Gauge.Symbol

namespace Gauge.AxelrodSinger.Parametrix

variable {W : Type*} [NormedRing W] [NormedAlgebra ℝ W]
  {U : Set (EuclideanSpace ℝ (Fin 3))} {g G : EuclideanSpace ℝ (Fin 3) → Fin 3 → Fin 3 → ℝ}
  {a : Fin 3 → EuclideanSpace ℝ (Fin 3) → W} {b : EuclideanSpace ℝ (Fin 3) → W}
  {E₀ E₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → W}

/-- **The second term in closed form.** -/
theorem secondTerm_eq (hg : IsFrozenMetric U g G) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hb : ContDiffOn ℝ ∞ b U)
    (hcl : ∀ y ∈ U, ∀ i j, a i y * a j y + a j y * a i y = (-2 * G y i j) • 1)
    (hE₀ : IsSymbol U g (-2) E₀) (hE₁ : IsSymbol U g (-1) E₁)
    (h0 : ∀ y ∈ U, ∀ z, z ≠ 0 →
      dirac (fun i y => ContinuousLinearMap.mul ℝ W (a i y)) E₀ y z = 0)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ U)
    (h1 : ∀ z, z ≠ 0 → dirac (fun i y => ContinuousLinearMap.mul ℝ W (a i y)) E₁ y z =
      -expansionTerm (fun i y => ContinuousLinearMap.mul ℝ W (a i y))
        (fun y => ContinuousLinearMap.mul ℝ W (b y)) 1 E₀ y z)
    {Ω : EuclideanSpace ℝ (Fin 3) →L[ℝ] W}
    {Γ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hΩa : ∀ i u, fderiv ℝ (a i) y u = Ω u * a i y - a i y * Ω u -
      ∑ m, Γ u (EuclideanSpace.single m 1) i • a m y)
    (hΩb : b y = -∑ i, a i y * Ω (EuclideanSpace.single i 1))
    (hΓ : ∀ v w, Γ v w = Γ w v) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) :
    E₁ y z = Ω z * E₀ y z + (1 / 2 : ℝ) • fderiv ℝ (E₀ y) z (Γ z z) := by
  set e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i 1
  set A : Fin 3 → EuclideanSpace ℝ (Fin 3) → W →L[ℝ] W := fun i _ =>
    ContinuousLinearMap.mul ℝ W (a i y)
  have hg' := hg.freeze hy
  have hS₀ := hE₀.freeze hy
  have hlin : IsPolySymbol (univ : Set (EuclideanSpace ℝ (Fin 3))) 1
      fun _ w => ContinuousLinearMap.mul ℝ W (Ω w) :=
    (IsPolySymbol.sum Finset.univ fun i _ => (IsPolySymbol.const
      (contDiffOn_const (c := ContinuousLinearMap.mul ℝ W (Ω (e i))))).coord i).congr
        fun _ _ w => by
      conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr w]
      simp [map_sum, e]
  have hquad : IsSymbol (univ : Set (EuclideanSpace ℝ (Fin 3))) (fun _ => g y) (-1)
      fun _ w => fderiv ℝ (E₀ y) w (Γ w w) :=
    (IsSymbol.sum Finset.univ fun i _ => IsSymbol.sum Finset.univ fun j _ =>
      ((hS₀.deriv_snd hg' (Γ (e i) (e j))).coord j).coord i).congr fun _ _ w _ => by
      conv_rhs =>
        arg 2
        rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr w]
      simp only [map_sum, map_smul, sum_apply, smul_apply, e,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
        OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      simp only [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hΓ]
  have hC : IsSymbol (univ : Set (EuclideanSpace ℝ (Fin 3))) (fun _ => g y) (-1)
      fun _ w => Ω w * E₀ y w + (1 / 2 : ℝ) • fderiv ℝ (E₀ y) w (Γ w w) :=
    ((hS₀.mapPoly hlin).congr fun _ _ w _ => rfl).add
      (hquad.smul (contDiffOn_const (c := (1 / 2 : ℝ))))
  refine IsSymbol.eq_of_dirac_eq (A := A) hg' (fun _ _ i j w => ?_) (by norm_num)
    (hE₁.freeze hy) hC (mem_univ y) (fun u hu => ?_) hz
  · show a i y * (a j y * w) + a j y * (a i y * w) = _
    rw [← mul_assoc, ← mul_assoc, ← add_mul, hcl y hy i j, smul_mul_assoc, one_mul]
  · have hF := sum_fderiv_firstOrder (a := fun i => ContinuousLinearMap.mul ℝ W (a i y))
      (a' := fun i => ContinuousLinearMap.mul ℝ W (fderiv ℝ (a i) y u))
      (b := ContinuousLinearMap.mul ℝ W (b y))
      (P := (ContinuousLinearMap.mul ℝ W).comp Ω) (Γ := Γ) (E₀ := E₀ y) (u := u)
      ((hE₀.contDiffAt_snd hg hy hu).of_le (WithTop.coe_le_coe.2 le_top))
      (eventually_of_mem (isOpen_ne.mem_nhds hu) fun w hw => h0 y hy w hw)
      (fun i => by
        ext w
        simp [hΩa i u, mul_assoc])
      (by
        ext w
        simp [hΩb, mul_assoc])
      hΓ
    rw [show dirac A (fun _ w => E₁ y w) y u =
      dirac (fun i y => ContinuousLinearMap.mul ℝ W (a i y)) E₁ y u from rfl, h1 u hu]
    simp only [expansionTerm, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, Nat.sub_self,
      Nat.factorial_zero, jet_clm_comp hg.isOpen (ha _) (ContinuousLinearMap.mul ℝ W) _ y hy,
      jet_clm_comp hg.isOpen hb (ContinuousLinearMap.mul ℝ W) _ y hy]
    exact (eq_neg_of_add_eq_zero_left hF).symm

end Gauge.AxelrodSinger.Parametrix

end
