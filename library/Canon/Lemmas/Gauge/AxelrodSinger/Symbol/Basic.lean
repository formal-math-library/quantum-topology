/-
Homogeneous symbols of a metric with constant coefficients depending on a parameter.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Symbol.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Algebra.Ring.Int.Parity

/-!
# Homogeneous symbols

Let `g y` be a family of inner products on `ℝⁿ`, smooth on an open set `U` of parameters, and
`r y z = √(g y z z)` its radius.  A symbol of degree `m` is, for `y ∈ U` and `z ≠ 0`, a finite sum
of products `r y z ^ N • h y z` with `N` odd and `h` a polynomial symbol of degree `m - N`.  The
expansion of the inverse of an elliptic operator with this principal symbol at the diagonal
consists of such symbols.

## Main definitions

* `Gauge.Symbol.IsFrozenMetric U g G`: smooth inner products `g` with inverse coefficients `G`.
* `Gauge.Symbol.radius g`: the radius `√(g y z z)`.
* `Gauge.Symbol.IsSymbol U g m F`: `F` is a symbol of degree `m`.

## Main results

* `Gauge.Symbol.IsSymbol.deriv_snd`, `Gauge.Symbol.IsSymbol.deriv_fst`: derivatives.
* `Gauge.Symbol.IsSymbol.contDiffOn`: smoothness off the origin.
* `Gauge.Symbol.IsSymbol.map_smul`: homogeneity.
* `Gauge.Symbol.IsSymbol.exists_norm_le`: the bound by `‖z‖ ^ m` on compact sets of parameters.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Gauge.Symbol

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- The functions `g y` are the coefficients of inner products on `ℝⁿ` that depend smoothly on
`y ∈ U`, and `G y` are the coefficients of their inverses. -/
structure IsFrozenMetric (U : Set Y) (g G : Y → Fin n → Fin n → ℝ) : Prop where
  /-- The parameters form an open set. -/
  isOpen : IsOpen U
  /-- The coefficients are smooth. -/
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) U
  /-- The coefficients of the inverse are smooth. -/
  smooth_inv : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) U
  /-- The form is symmetric. -/
  symm : ∀ y ∈ U, ∀ i j, g y i j = g y j i
  /-- The inverse is symmetric. -/
  symm_inv : ∀ y ∈ U, ∀ i j, G y i j = G y j i
  /-- The form is positive definite. -/
  pos : ∀ y ∈ U, ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → 0 < ∑ i, ∑ j, g y i j * z i * z j
  /-- The coefficients `G` invert `g`. -/
  inv : ∀ y ∈ U, ∀ i j, ∑ k, G y i k * g y k j = if i = j then 1 else 0

/-- The form `g y` on two vectors. -/
def pairing (g : Y → Fin n → Fin n → ℝ) (y : Y) (z w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, ∑ j, g y i j * z i * w j

/-- The radius `√(g y z z)`. -/
def radius (g : Y → Fin n → Fin n → ℝ) (y : Y) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  √(pairing g y z z)

/-- The map `F` is, for `y ∈ U` and `z ≠ 0`, a finite sum of products `r ^ N • h` of an odd power
of the radius and a polynomial symbol of degree `m - N`. -/
inductive IsSymbol (U : Set Y) (g : Y → Fin n → Fin n → ℝ) (m : ℤ) :
    (Y → EuclideanSpace ℝ (Fin n) → W) → Prop
  /-- The zero map has every degree. -/
  | zero : IsSymbol U g m (fun _ _ => 0)
  /-- An odd power of the radius times a polynomial symbol. -/
  | term {N : ℤ} {d : ℕ} {h : Y → EuclideanSpace ℝ (Fin n) → W} (hh : IsPolySymbol U d h)
      (hN : Odd N) (hm : (d : ℤ) + N = m) :
      IsSymbol U g m (fun y z => radius g y z ^ N • h y z)
  /-- Sums keep the degree. -/
  | add {F F' : Y → EuclideanSpace ℝ (Fin n) → W} (hF : IsSymbol U g m F)
      (hF' : IsSymbol U g m F') : IsSymbol U g m (fun y z => F y z + F' y z)
  /-- Only the values at `y ∈ U` and `z ≠ 0` matter. -/
  | congr {F F' : Y → EuclideanSpace ℝ (Fin n) → W} (hF : IsSymbol U g m F)
      (he : ∀ y ∈ U, ∀ z, z ≠ 0 → F y z = F' y z) : IsSymbol U g m F'

variable {U : Set Y} {g G : Y → Fin n → Fin n → ℝ}

namespace IsFrozenMetric

/-- The form is symmetric on vectors. -/
theorem pairing_comm (hg : IsFrozenMetric U g G) {y : Y} (hy : y ∈ U)
    (z w : EuclideanSpace ℝ (Fin n)) : pairing g y z w = pairing g y w z := by
  unfold pairing
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [hg.symm y hy j i]; ring

/-- The squared radius of a non-zero vector is positive. -/
theorem pairing_self_pos (hg : IsFrozenMetric U g G) {y : Y} (hy : y ∈ U)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) : 0 < pairing g y z z :=
  hg.pos y hy z hz

/-- The radius of a non-zero vector is positive. -/
theorem radius_pos (hg : IsFrozenMetric U g G) {y : Y} (hy : y ∈ U)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) : 0 < radius g y z :=
  Real.sqrt_pos.2 (hg.pairing_self_pos hy hz)

/-- The square of the radius. -/
theorem radius_sq (hg : IsFrozenMetric U g G) {y : Y} (hy : y ∈ U)
    (z : EuclideanSpace ℝ (Fin n)) : radius g y z ^ 2 = pairing g y z z := by
  refine Real.sq_sqrt ?_
  rcases eq_or_ne z 0 with rfl | hz
  · simp [pairing]
  · exact (hg.pairing_self_pos hy hz).le

/-- The derivative of the squared radius in the vector. -/
theorem hasFDerivAt_pairing_self (hg : IsFrozenMetric U g G) {y : Y} (hy : y ∈ U)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, (∀ v, L v = 2 * pairing g y z v) ∧
      HasFDerivAt (fun w => pairing g y w w) L z := by
  have h : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) => ∑ i, ∑ j, g y i j * w i * w j)
      (∑ i, ∑ j, ((g y i j * z i) • EuclideanSpace.proj (𝕜 := ℝ) j +
        z j • (g y i j • EuclideanSpace.proj (𝕜 := ℝ) i))) z :=
    HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul (g y i j)).mul
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  refine ⟨_, fun v => ?_, h⟩
  rw [two_mul]
  conv_rhs => arg 2; rw [hg.pairing_comm hy]
  simp only [pairing, sum_apply, add_apply, smul_apply,
    PiLp.proj_apply, smul_eq_mul, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring)

/-- The derivative of a power of the radius in the vector. -/
theorem fderiv_radius_zpow (hg : IsFrozenMetric U g G) {y : Y} (hy : y ∈ U)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) (N : ℤ) :
    DifferentiableAt ℝ (fun w => radius g y w ^ N) z ∧
      ∀ v, fderiv ℝ (fun w => radius g y w ^ N) z v =
        N * radius g y z ^ (N - 2) * pairing g y z v := by
  obtain ⟨L, hL, hq⟩ := hg.hasFDerivAt_pairing_self hy z
  have hr : HasFDerivAt (radius g y) ((1 / (2 * radius g y z)) • L) z :=
    hq.sqrt (hg.pairing_self_pos hy hz).ne'
  have h : HasFDerivAt (fun w => radius g y w ^ N)
      (((N : ℝ) * radius g y z ^ (N - 1)) • (1 / (2 * radius g y z)) • L) z :=
    (hasDerivAt_zpow N _ (Or.inl (hg.radius_pos hy hz).ne')).comp_hasFDerivAt z hr
  refine ⟨h.differentiableAt, fun v => ?_⟩
  rw [h.fderiv, show N - 1 = (N - 2) + 1 by ring, zpow_add_one₀ (hg.radius_pos hy hz).ne']
  simp only [smul_apply, smul_eq_mul, hL]
  field_simp [(hg.radius_pos hy hz).ne']

/-- The derivative of a power of the radius in the parameter. -/
theorem fderiv_radius_zpow_fst (hg : IsFrozenMetric U g G) {y : Y} (hy : y ∈ U)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) (N : ℤ) (u : Y) :
    DifferentiableAt ℝ (fun x => radius g x z ^ N) y ∧
      fderiv ℝ (fun x => radius g x z ^ N) y u =
        N * radius g y z ^ (N - 2) *
          (2⁻¹ * ∑ i, ∑ j, fderiv ℝ (fun x => g x i j) y u * z i * z j) := by
  have hd : ∀ i j, DifferentiableAt ℝ (fun x => g x i j) y := fun i j =>
    ((hg.smooth i j).contDiffAt (hg.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have hq : HasFDerivAt (fun x => pairing g x z z)
      (∑ i, ∑ j, z j • z i • fderiv ℝ (fun x => g x i j) y) y :=
    HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
      ((hd i j).hasFDerivAt.mul_const (z i)).mul_const (z j)
  have hr : HasFDerivAt (fun x => radius g x z)
      ((1 / (2 * radius g y z)) • ∑ i, ∑ j, z j • z i • fderiv ℝ (fun x => g x i j) y) y :=
    hq.sqrt (hg.pairing_self_pos hy hz).ne'
  have hpow : HasDerivAt (fun r : ℝ => r ^ N) ((N : ℝ) * radius g y z ^ (N - 1))
      (radius g y z) :=
    hasDerivAt_zpow N _ (Or.inl (hg.radius_pos hy hz).ne')
  have h : HasFDerivAt (fun x => radius g x z ^ N)
      (((N : ℝ) * radius g y z ^ (N - 1)) • (1 / (2 * radius g y z)) •
        ∑ i, ∑ j, z j • z i • fderiv ℝ (fun x => g x i j) y) y :=
    HasDerivAt.comp_hasFDerivAt (f := fun x => radius g x z)
      (h₂ := fun r : ℝ => r ^ N) y hpow hr
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv, show N - 1 = (N - 2) + 1 by ring, zpow_add_one₀ (hg.radius_pos hy hz).ne']
  simp only [smul_apply, smul_eq_mul, sum_apply]
  rw [show (∑ i, ∑ j, z j * (z i * fderiv ℝ (fun x => g x i j) y u)) =
      ∑ i, ∑ j, fderiv ℝ (fun x => g x i j) y u * z i * z j from
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring]
  field_simp [(hg.radius_pos hy hz).ne']

/-- The radius is smooth off the origin in both variables. -/
theorem contDiffOn_radius_zpow (hg : IsFrozenMetric U g G) (N : ℤ) :
    ContDiffOn ℝ ∞ (fun p : Y × EuclideanSpace ℝ (Fin n) => radius g p.1 p.2 ^ N)
      (U ×ˢ {0}ᶜ) := by
  intro p hp
  have hq : ContDiffWithinAt ℝ ∞ (fun p : Y × EuclideanSpace ℝ (Fin n) => pairing g p.1 p.2 p.2)
      (U ×ˢ {0}ᶜ) p := by
    refine ContDiffWithinAt.sum fun i _ => ContDiffWithinAt.sum fun j _ => ?_
    exact (((hg.smooth i j).comp contDiff_fst.contDiffOn fun q hq => hq.1) p hp).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd).contDiffWithinAt) |>.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd).contDiffWithinAt)
  have hr := hq.sqrt (hg.pairing_self_pos hp.1 hp.2).ne'
  cases N with
  | ofNat k => simp only [Int.ofNat_eq_natCast, zpow_natCast]; exact hr.pow k
  | negSucc k =>
    simp only [zpow_negSucc]
    exact (hr.pow (k + 1)).inv (pow_ne_zero _ (hg.radius_pos hp.1 hp.2).ne')

/-- Powers of the radius are homogeneous. -/
theorem radius_smul (hg : IsFrozenMetric U g G) {y : Y} (hy : y ∈ U) {t : ℝ} (ht : 0 ≤ t)
    (z : EuclideanSpace ℝ (Fin n)) : radius g y (t • z) = t * radius g y z := by
  refine (pow_left_inj₀ (Real.sqrt_nonneg _) (mul_nonneg ht (Real.sqrt_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow]
  change radius g y (t • z) ^ 2 = t ^ 2 * radius g y z ^ 2
  rw [hg.radius_sq hy, hg.radius_sq hy]
  simp only [pairing, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end IsFrozenMetric

namespace IsSymbol

variable {m : ℤ} {F F' : Y → EuclideanSpace ℝ (Fin n) → W}

/-- A smooth family of linear maps keeps symbols. -/
theorem mapL {A : Y → W →L[ℝ] W'} (hA : ContDiffOn ℝ ∞ A U) (hF : IsSymbol U g m F) :
    IsSymbol U g m (fun y z => A y (F y z)) := by
  induction hF with
  | zero => exact IsSymbol.zero.congr fun y _ z _ => by simp
  | term hh hN hm => exact (IsSymbol.term (hh.mapL hA) hN hm).congr fun y _ z _ => by simp
  | add _ _ ih ih' => exact (ih.add ih').congr fun y _ z _ => by simp
  | congr _ he ih => exact ih.congr fun y hy z hz => by simp [he y hy z hz]

/-- A smooth coefficient keeps the degree. -/
theorem smul {a : Y → ℝ} (ha : ContDiffOn ℝ ∞ a U) (hF : IsSymbol U g m F) :
    IsSymbol U g m (fun y z => a y • F y z) :=
  (hF.mapL (A := fun y => a y • ContinuousLinearMap.id ℝ W) (ha.smul contDiffOn_const)).congr
    fun y _ z _ => by simp

/-- The negative of a symbol. -/
theorem neg (hF : IsSymbol U g m F) : IsSymbol U g m (fun y z => -F y z) :=
  (hF.smul (contDiffOn_const (c := (-1 : ℝ)))).congr fun y _ z _ => by simp

/-- The difference of two symbols of one degree. -/
theorem sub (hF : IsSymbol U g m F) (hF' : IsSymbol U g m F') :
    IsSymbol U g m (fun y z => F y z - F' y z) :=
  (hF.add hF'.neg).congr fun y _ z _ => by simp [sub_eq_add_neg]

/-- A finite sum of symbols of one degree. -/
theorem sum {ι : Type*} (s : Finset ι) {F : ι → Y → EuclideanSpace ℝ (Fin n) → W}
    (hF : ∀ i ∈ s, IsSymbol U g m (F i)) :
    IsSymbol U g m (fun y z => ∑ i ∈ s, F i y z) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsSymbol.zero.congr fun y _ z _ => by simp
  | insert a t ha ih =>
    exact ((hF a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))).congr fun y _ z _ => by
        simp [Finset.sum_insert ha]

/-- A coordinate raises the degree by one. -/
theorem coord (i : Fin n) (hF : IsSymbol U g m F) :
    IsSymbol U g (m + 1) (fun y z => z i • F y z) := by
  induction hF with
  | zero => exact IsSymbol.zero.congr fun y _ z _ => by simp
  | @term N d h hh hN hm =>
    exact (IsSymbol.term (hh.coord i) hN (by push_cast; omega)).congr
      fun y _ z _ => smul_comm _ _ _
  | add _ _ ih ih' => exact (ih.add ih').congr fun y _ z _ => by simp
  | congr _ he ih => exact ih.congr fun y hy z hz => by simp [he y hy z hz]

/-- A polynomial family of linear maps of degree `d` raises the degree by `d`. -/
theorem mapPoly {d : ℕ} {B : Y → EuclideanSpace ℝ (Fin n) → W →L[ℝ] W'}
    (hB : IsPolySymbol U d B) (hF : IsSymbol U g m F) :
    IsSymbol U g (m + d) (fun y z => B y z (F y z)) := by
  induction hB with
  | zero d => exact IsSymbol.zero.congr fun y _ z _ => by simp
  | const hc => simpa using hF.mapL hc
  | @coord d B i _ ih =>
    rw [show m + ((d + 1 : ℕ) : ℤ) = m + d + 1 by push_cast; ring]
    exact (ih.coord i).congr fun y _ z _ => by simp
  | add _ _ ih ih' => exact (ih.add ih').congr fun y _ z _ => by simp
  | congr _ he ih => exact ih.congr fun y hy z _ => by rw [he y hy z]

/-- A symbol is smooth off the origin in both variables. -/
theorem contDiffOn (hg : IsFrozenMetric U g G) (hF : IsSymbol U g m F) :
    ContDiffOn ℝ ∞ (fun p : Y × EuclideanSpace ℝ (Fin n) => F p.1 p.2) (U ×ˢ {0}ᶜ) := by
  induction hF with
  | zero => exact contDiffOn_const
  | @term N d h hh _ _ =>
    exact (hg.contDiffOn_radius_zpow N).smul
      (hh.contDiffOn.mono (prod_mono subset_rfl (subset_univ _)))
  | add _ _ ih ih' => exact ih.add ih'
  | congr _ he ih => exact ih.congr fun p hp => (he p.1 hp.1 p.2 hp.2).symm

/-- A symbol is smooth in the vector off the origin. -/
theorem contDiffAt_snd (hg : IsFrozenMetric U g G) (hF : IsSymbol U g m F) {y : Y} (hy : y ∈ U)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (F y) z :=
  ((hF.contDiffOn hg).contDiffAt
    ((hg.isOpen.prod isOpen_compl_singleton).mem_nhds (mk_mem_prod hy hz))).comp z
      (contDiff_prodMk_right y).contDiffAt

/-- A symbol is differentiable in the vector off the origin. -/
theorem differentiableAt_snd (hg : IsFrozenMetric U g G) (hF : IsSymbol U g m F) {y : Y}
    (hy : y ∈ U) {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) : DifferentiableAt ℝ (F y) z :=
  (hF.contDiffAt_snd hg hy hz).differentiableAt (by simp)

/-- A symbol is differentiable in the parameter off the origin. -/
theorem differentiableAt_fst (hg : IsFrozenMetric U g G) (hF : IsSymbol U g m F) {y : Y}
    (hy : y ∈ U) {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    DifferentiableAt ℝ (fun x => F x z) y :=
  (((hF.contDiffOn hg).contDiffAt
    ((hg.isOpen.prod isOpen_compl_singleton).mem_nhds (mk_mem_prod hy hz))).comp y
      (contDiff_prodMk_left z).contDiffAt).differentiableAt (by simp)

/-- The derivative in the vector lowers the degree by one. -/
theorem deriv_snd (hg : IsFrozenMetric U g G) (hF : IsSymbol U g m F)
    (v : EuclideanSpace ℝ (Fin n)) :
    IsSymbol U g (m - 1) (fun y z => fderiv ℝ (F y) z v) := by
  induction hF with
  | zero => exact IsSymbol.zero.congr fun y _ z _ => by simp
  | @term N d h hh hN hm =>
    have hN2 : Odd (N - 2) := hN.sub_even even_two
    have hB : IsSymbol U g (m - 1)
        (fun y z => radius g y z ^ (N - 2) • ((N : ℝ) * pairing g y z v) • h y z) :=
      (IsSymbol.term ((hh.linear_smul (a := fun i y => ∑ j, g y i j * v j)
        fun i => ContDiffOn.sum fun j _ => (hg.smooth i j).mul contDiffOn_const).smul
          (contDiffOn_const (c := (N : ℝ)))) hN2 (by push_cast; omega)).congr fun y _ z _ => by
        simp only [smul_smul, pairing, Finset.sum_mul]
        congr 3
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have key : ∀ y ∈ U, ∀ z, z ≠ 0 →
        fderiv ℝ (fun w => radius g y w ^ N • h y w) z v =
          radius g y z ^ N • fderiv ℝ (h y) z v +
            radius g y z ^ (N - 2) • ((N : ℝ) * pairing g y z v) • h y z := fun y hy z hz => by
      rw [fderiv_fun_smul (hg.fderiv_radius_zpow hy hz N).1 (hh.differentiableAt_snd hy z)]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, (hg.fderiv_radius_zpow hy hz N).2 v, smul_smul]
      ring_nf
    cases d with
    | zero =>
      exact hB.congr fun y hy z hz => by
        rw [key y hy z hz, hh.fderiv_snd_eq_zero hy]
        simp
    | succ e =>
      exact ((IsSymbol.term (hh.deriv_snd v) hN (by push_cast at hm ⊢; omega)).add hB).congr
        fun y hy z hz => (key y hy z hz).symm
  | @add F F' hF hF' ih ih' =>
    exact (ih.add ih').congr fun y hy z hz => by
      rw [fderiv_fun_add (hF.differentiableAt_snd hg hy hz)
        (hF'.differentiableAt_snd hg hy hz)]
      rfl
  | @congr F F' _ he ih =>
    exact ih.congr fun y hy z hz => by
      rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem
        (isOpen_compl_singleton.mem_nhds hz) fun w hw => he y hy w hw)]

/-- The derivative in the parameter keeps the degree. -/
theorem deriv_fst (hg : IsFrozenMetric U g G) (hF : IsSymbol U g m F) (u : Y) :
    IsSymbol U g m (fun y z => fderiv ℝ (fun x => F x z) y u) := by
  induction hF with
  | zero => exact IsSymbol.zero.congr fun y _ z _ => by simp
  | @term N d h hh hN hm =>
    have hB : IsSymbol U g m (fun y z => radius g y z ^ (N - 2) • ((N : ℝ) *
        (2⁻¹ * ∑ i, ∑ j, fderiv ℝ (fun x => g x i j) y u * z i * z j)) • h y z) :=
      (IsSymbol.term ((hh.quadratic_smul (a := fun i j y => fderiv ℝ (fun x => g x i j) y u)
        fun i j => ((hg.smooth i j).fderiv_of_isOpen hg.isOpen (by simp)).clm_apply
          contDiffOn_const).smul (contDiffOn_const (c := (N : ℝ) * 2⁻¹)))
        (hN.sub_even even_two) (by push_cast; omega)).congr fun y _ z _ => by
        simp only [smul_smul, mul_assoc]
    exact ((IsSymbol.term (hh.deriv_fst hg.isOpen u) hN hm).add hB).congr fun y hy z hz => by
      rw [fderiv_fun_smul (hg.fderiv_radius_zpow_fst hy hz N u).1
        (hh.differentiableAt_fst hg.isOpen hy z)]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, (hg.fderiv_radius_zpow_fst hy hz N u).2, smul_smul]
      ring_nf
  | @add F F' hF hF' ih ih' =>
    exact (ih.add ih').congr fun y hy z hz => by
      rw [fderiv_fun_add (hF.differentiableAt_fst hg hy hz)
        (hF'.differentiableAt_fst hg hy hz)]
      rfl
  | @congr F F' _ he ih =>
    exact ih.congr fun y hy z hz => by
      rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem
        (hg.isOpen.mem_nhds hy) fun x hx => he x hx z hz)]

/-- A symbol is homogeneous of its degree. -/
theorem map_smul (hg : IsFrozenMetric U g G) (hF : IsSymbol U g m F) {y : Y} (hy : y ∈ U)
    {t : ℝ} (ht : 0 < t) {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    F y (t • z) = t ^ m • F y z := by
  induction hF with
  | zero => simp
  | @term N d h hh _ hm =>
    show radius g y (t • z) ^ N • h y (t • z) = t ^ m • radius g y z ^ N • h y z
    rw [hg.radius_smul hy ht.le, hh.map_smul hy, mul_zpow, smul_smul, smul_smul, ← hm,
      zpow_add₀ ht.ne', zpow_natCast]
    ring_nf
  | add _ _ ih ih' => simp only [ih, ih', smul_add]
  | congr _ he ih => rw [← he y hy z hz, ← he y hy (t • z) (smul_ne_zero ht.ne' hz), ih]

/-- On a compact set of parameters a symbol of degree `m` is bounded by `‖z‖ ^ m`. -/
theorem exists_norm_le (hg : IsFrozenMetric U g G) (hF : IsSymbol U g m F) {K : Set Y}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ z, z ≠ 0 → ‖F y z‖ ≤ C * ‖z‖ ^ m := by
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    |>.exists_bound_of_continuousOn ((hF.contDiffOn hg).continuousOn.mono fun p hp =>
      ⟨hKU hp.1, fun h => by simp [show p.2 = 0 from h] at hp⟩)
  refine ⟨max C 0, le_max_right _ _, fun y hy z hz => ?_⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : ‖F y (‖z‖⁻¹ • z)‖ ≤ C := hC (y, ‖z‖⁻¹ • z) ⟨hy, by simp [norm_smul, hz]⟩
  have h2 : F y z = ‖z‖ ^ m • F y (‖z‖⁻¹ • z) := by
    conv_lhs => rw [show z = ‖z‖ • ‖z‖⁻¹ • z by simp [smul_smul, hn.ne']]
    exact hF.map_smul hg (hKU hy) hn (smul_ne_zero (inv_ne_zero hn.ne') hz)
  rw [h2, norm_smul, Real.norm_of_nonneg (zpow_nonneg hn.le m), mul_comm]
  exact mul_le_mul_of_nonneg_right (h1.trans (le_max_left _ _)) (zpow_nonneg hn.le m)

end IsSymbol

end Gauge.Symbol
