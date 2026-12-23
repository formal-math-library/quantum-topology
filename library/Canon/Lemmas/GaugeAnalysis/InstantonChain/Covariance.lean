/-
Gauge covariance and linearity of the operators of the singular Floer complex.
-/
import Canon.InstantonFloer.Homology
import Canon.InstantonFloer.Orientation.TrajectorySign
import Canon.Lemmas.InstantonFloer.Admissible
import Canon.Lemmas.InstantonFloer.Gauge
import Canon.Lemmas.InstantonFloer.LeftInvariant
import Canon.Lemmas.InstantonFloer.SphereIntegral

/-!
# Gauge covariance of the operators `d/dt + K^s_B`

On an open subset `V` of the sphere a gauge transformation `g` with unit values carries the extended
Hessian of a connection `A`, of a gauge invariant perturbation, and the deformation of it by the
complex structure of a vector field, to those of `A^g`, by conjugation of the pairs that are smooth
on `V`.  Without perturbation these operators are linear on such pairs.

## Main results

* `GaugeAnalysis.InstantonChain.transitionOperator_gaugeConj`: the covariance of the operators of a path.
* `GaugeAnalysis.InstantonChain.transitionOperator_add_smul`: their linearity without perturbation.
-/

open scoped Quaternion ContDiff RealInnerProductSpace
open Metric SingularInstanton

noncomputable section

namespace GaugeAnalysis.InstantonChain

variable {U V : Set ℍ[ℝ]} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The pairs of a function and a 1-form that are smooth on `V`. -/
def IsSmoothPairOn (V : Set ℍ[ℝ]) (u : Pair) : Prop :=
  SmoothOn u.1 V ∧ ∀ a, SmoothOn (u.2 a) V

/-- Conjugation of a pair by a function: the value at one time of `gaugeConj`. -/
def conjPair (g : ℍ[ℝ] → ℍ[ℝ]) (u : Pair) : Pair :=
  (fun x => (g x)⁻¹ * u.1 x * g x, fun a x => (g x)⁻¹ * u.2 a x * g x)

/-- A point of `V` is a unit quaternion. -/
theorem norm_eq_one (hV : V = U ∩ sphere 0 1) {x : ℍ[ℝ]} (hx : x ∈ V) : ‖x‖ = 1 := by
  rw [hV] at hx
  exact mem_sphere_zero_iff_norm.1 hx.2

/-- A smooth function on `V` extended along rays is differentiable at the points of `V`. -/
theorem differentiableAt_radial (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {f : ℍ[ℝ] → F}
    (hf : SmoothOn f V) {x : ℍ[ℝ]} (hx : x ∈ V) :
    DifferentiableAt ℝ (fun y : ℍ[ℝ] => f (‖y‖⁻¹ • y)) x :=
  (hf.contDiffAt_radial hU hV hx).differentiableAt (by simp)

/-- The derivative along the frame of a sum of smooth functions. -/
theorem frameDeriv_add_smoothOn (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {f h : ℍ[ℝ] → F}
    (hf : SmoothOn f V) (hh : SmoothOn h V) (a : Fin 3) {x : ℍ[ℝ]} (hx : x ∈ V) :
    frameDeriv a (fun y => f y + h y) x = frameDeriv a f x + frameDeriv a h x := by
  have hx1 := norm_eq_one hV hx
  rw [← frameDeriv_radial a (fun y => f y + h y) hx1, ← frameDeriv_radial a f hx1,
    ← frameDeriv_radial a h hx1]
  exact frameDeriv_add a (differentiableAt_radial hU hV hf hx) (differentiableAt_radial hU hV hh hx)

/-- The derivative along the frame of a multiple of a smooth function. -/
theorem frameDeriv_smul_smoothOn (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) (c : ℝ) {f : ℍ[ℝ] → F}
    (hf : SmoothOn f V) (a : Fin 3) {x : ℍ[ℝ]} (hx : x ∈ V) :
    frameDeriv a (fun y => c • f y) x = c • frameDeriv a f x := by
  have hx1 := norm_eq_one hV hx
  have hd := differentiableAt_radial hU hV hf hx
  rw [← frameDeriv_radial a (fun y => c • f y) hx1, ← frameDeriv_radial a f hx1,
    frameDeriv_eq_of_hasFDerivAt a (hd.hasFDerivAt.fun_const_smul c),
    frameDeriv_eq_of_hasFDerivAt a hd.hasFDerivAt]
  simp

/-- Conjugation by a gauge transformation carries the covariant derivative of `A` to that of
`A^g`. -/
theorem covDeriv_conj (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {g : ℍ[ℝ] → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup V) {A B : Form} {v : ℍ[ℝ] → ℍ[ℝ]} (hv : SmoothOn v V) (a : Fin 3)
    {x : ℍ[ℝ]} (hx : x ∈ V) (h : B a x = gaugeTransform g A a x) :
    covDeriv B (fun y => (g y)⁻¹ * v y * g y) a x = (g x)⁻¹ * covDeriv A v a x * g x := by
  have hx1 := norm_eq_one hV hx
  have hfix : ‖x‖⁻¹ • x = x := by rw [hx1, inv_one, one_smul]
  have hg0 : g x ≠ 0 := fun e => by simpa [e] using hg.2 x hx
  have hG : ∀ w : ℍ[ℝ], g x * ((g x)⁻¹ * w) = w := fun w => by
    rw [← mul_assoc, mul_inv_cancel₀ hg0, one_mul]
  have hgd := differentiableAt_radial hU hV hg.1 hx
  have hvd := differentiableAt_radial hU hV hv hx
  have hg0' : (fun y : ℍ[ℝ] => g (‖y‖⁻¹ • y)) x ≠ 0 := by simpa only [hfix] using hg0
  have hid : DifferentiableAt ℝ (fun y => (g (‖y‖⁻¹ • y))⁻¹) x :=
    (differentiableAt_inv (𝕜 := ℝ) hg0').comp x hgd
  have e : frameDeriv a (fun y => (g y)⁻¹ * v y * g y) x =
      -((g x)⁻¹ * frameDeriv a g x * (g x)⁻¹) * v x * g x + (g x)⁻¹ * frameDeriv a v x * g x +
        (g x)⁻¹ * v x * frameDeriv a g x := by
    rw [← frameDeriv_radial a (fun y => (g y)⁻¹ * v y * g y) hx1,
      ← frameDeriv_radial a g hx1, ← frameDeriv_radial a v hx1,
      frameDeriv_mul a (g := fun y => (g (‖y‖⁻¹ • y))⁻¹ * v (‖y‖⁻¹ • y))
        (hid.mul hvd) hgd,
      frameDeriv_mul a hid hvd, frameDeriv_inv a hgd hg0']
    simp only [hfix, add_mul]
  rw [covDeriv, covDeriv, e, h, gaugeTransform, Ring.lie_def, Ring.lie_def]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, hG, neg_mul]
  abel

/-- The covariant derivative is additive on functions smooth on `V`. -/
theorem covDeriv_add (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) (A : Form) {f h : ℍ[ℝ] → ℍ[ℝ]}
    (hf : SmoothOn f V) (hh : SmoothOn h V) (a : Fin 3) {x : ℍ[ℝ]} (hx : x ∈ V) :
    covDeriv A (fun y => f y + h y) a x = covDeriv A f a x + covDeriv A h a x := by
  rw [covDeriv, frameDeriv_add_smoothOn hU hV hf hh a hx, covDeriv, covDeriv]
  simp only [Ring.lie_def, mul_add, add_mul]
  abel

/-- The covariant derivative is homogeneous on functions smooth on `V`. -/
theorem covDeriv_smul (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) (A : Form) (c : ℝ)
    {f : ℍ[ℝ] → ℍ[ℝ]} (hf : SmoothOn f V) (a : Fin 3) {x : ℍ[ℝ]} (hx : x ∈ V) :
    covDeriv A (fun y => c • f y) a x = c • covDeriv A f a x := by
  rw [covDeriv, frameDeriv_smul_smoothOn hU hV c hf a hx, covDeriv]
  simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub]

/-- The exterior covariant derivative of a 1-form through the covariant derivatives of its
components. -/
theorem covCurl_eq (A b : Form) (a : Fin 3) (x : ℍ[ℝ]) :
    covCurl A b a x = covDeriv A (b (a + 2)) (a + 1) x - covDeriv A (b (a + 1)) (a + 2) x -
      (2 : ℝ) • b a x := by
  simp only [covCurl, covDeriv]
  abel

/-- The divergence of a 2-form through the covariant derivatives of its components. -/
theorem covDiv_eq (A β : Form) (x : ℍ[ℝ]) : covDiv A β x = ∑ a, covDeriv A (β a) a x := rfl

/-- A determinant whose entries are smooth is smooth. -/
theorem contDiffWithinAt_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {y : E} {M : E → Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ∀ i j, ContDiffWithinAt ℝ ∞ (fun z => M z i j) S y) :
    ContDiffWithinAt ℝ ∞ (fun z => (M z).det) S y := by
  simp only [Matrix.det_apply]
  exact ContDiffWithinAt.sum fun σ _ =>
    (contDiffWithinAt_prod fun i _ => hM (σ i) i).const_smul _

/-- On a smooth metric the star of a smooth 1-form is smooth. -/
theorem smoothOn_starOne {G : Gram} (hG : ∀ a d, SmoothOn (fun y => G y a d) V)
    (hdet : ∀ x ∈ V, 0 < (G x).det) {b : Form} (hb : ∀ a, SmoothOn (b a) V) (a : Fin 3) :
    SmoothOn (starOne G b a) V := by
  intro y hy
  have hg : ∀ i j, ContDiffWithinAt ℝ ∞ (fun z => G (‖z‖⁻¹ • z) i j)
      {z | ‖z‖⁻¹ • z ∈ V} y := fun i j => hG i j y hy
  have hd : ContDiffWithinAt ℝ ∞ (fun z => (G (‖z‖⁻¹ • z)).det) {z | ‖z‖⁻¹ • z ∈ V} y :=
    contDiffWithinAt_det hg
  have hpos := hdet _ hy
  have hinv : ∀ i j, ContDiffWithinAt ℝ ∞ (fun z => (G (‖z‖⁻¹ • z))⁻¹ i j)
      {z | ‖z‖⁻¹ • z ∈ V} y := by
    intro i j
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    refine (hd.inv hpos.ne').mul ?_
    simp only [Matrix.adjugate_apply]
    refine contDiffWithinAt_det fun k l => ?_
    by_cases hk : k = j
    · simp only [hk, Matrix.updateRow_self]
      exact contDiffWithinAt_const
    · simp only [Matrix.updateRow_ne hk]
      exact hg k l
  show ContDiffWithinAt ℝ ∞ (fun z => starOne G b a (‖z‖⁻¹ • z)) _ y
  exact (hd.sqrt hpos.ne').smul (ContDiffWithinAt.sum fun d _ => (hinv a d).smul (hb d y hy))

/-- Conjugation commutes with the star of 1-forms. -/
theorem starOne_conj (G : Gram) (g : ℍ[ℝ] → ℍ[ℝ]) (b : Form) (a : Fin 3) (x : ℍ[ℝ]) :
    starOne G (fun d y => (g y)⁻¹ * b d y * g y) a x = (g x)⁻¹ * starOne G b a x * g x := by
  simp only [starOne, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

/-- Conjugation commutes with the star of 2-forms at a point. -/
theorem starTwo_conj (G : Gram) (g : ℍ[ℝ] → ℍ[ℝ]) {β β' : Form} (a : Fin 3) {x : ℍ[ℝ]}
    (h : ∀ d, β' d x = (g x)⁻¹ * β d x * g x) :
    starTwo G β' a x = (g x)⁻¹ * starTwo G β a x * g x := by
  simp only [starTwo, h, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

/-- The gauge covariance of the extended Hessian on pairs smooth on `V`. -/
theorem extendedHessian_conjPair (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {G : Gram}
    (hG : ∀ a d, SmoothOn (fun y => G y a d) V) (hdet : ∀ x ∈ V, 0 < (G x).det)
    {g : ℍ[ℝ] → ℍ[ℝ]} (hg : g ∈ gaugeGroup V) {A B : Form}
    (h : ∀ a, ∀ x ∈ V, B a x = gaugeTransform g A a x) {u : Pair} (hu : IsSmoothPairOn V u)
    {x : ℍ[ℝ]} (hx : x ∈ V) :
    (extendedHessian G B (conjPair g u)).1 x = (g x)⁻¹ * (extendedHessian G A u).1 x * g x ∧
      ∀ a, (extendedHessian G B (conjPair g u)).2 a x =
        (g x)⁻¹ * (extendedHessian G A u).2 a x * g x := by
  refine ⟨?_, fun a => ?_⟩
  · show (Real.sqrt (G x).det)⁻¹ • covDiv B (starOne G (conjPair g u).2) x =
      (g x)⁻¹ * ((Real.sqrt (G x).det)⁻¹ • covDiv A (starOne G u.2) x) * g x
    rw [covDiv_eq, covDiv_eq, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show starOne G (conjPair g u).2 a = fun y => (g y)⁻¹ * starOne G u.2 a y * g y from
      funext fun y => starOne_conj G g u.2 a y]
    exact covDeriv_conj hU hV hg (smoothOn_starOne hG hdet hu.2 a) a hx (h a x hx)
  · show starTwo G (covCurl B (conjPair g u).2) a x - covDeriv B (conjPair g u).1 a x =
      (g x)⁻¹ * (starTwo G (covCurl A u.2) a x - covDeriv A u.1 a x) * g x
    rw [mul_sub, sub_mul, show covDeriv B (conjPair g u).1 a x = _ from
      covDeriv_conj hU hV hg hu.1 a hx (h a x hx)]
    congr 1
    refine starTwo_conj G g a fun d => ?_
    rw [covCurl_eq, covCurl_eq]
    simp only [conjPair]
    rw [covDeriv_conj hU hV hg (hu.2 _) _ hx (h _ x hx),
      covDeriv_conj hU hV hg (hu.2 _) _ hx (h _ x hx)]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]

/-- A holonomy perturbation has one variation, which is carried by a gauge transformation to that
at the transformed connection; a missing one is carried to a missing one. -/
theorem variation_eq_conj (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {G : Gram} {A₀ : Form}
    {f : Form → ℝ} (hf : IsHolonomyPerturbation V G A₀ f) {g : ℍ[ℝ] → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup V) {A B : Form} (h : ∀ c, ∀ x ∈ V, B c x = gaugeTransform g A c x) :
    variation V f B = fun c x => star (g x) * variation V f A c x * g x := by
  have uniq : ∀ {C ν : Form}, IsVariation V f C ν → variation V f C = ν := by
    intro C ν hν
    have hex : ∃ μ, IsVariation V f C μ := ⟨ν, hν⟩
    rw [variation, dif_pos hex]
    have h' := Classical.choose_spec hex
    exact form_eq_of_forall_sphere_integral_eq hU hV h'.1 hν.1 h'.2.1 hν.2.1 h'.2.2.1 hν.2.2.1
      fun b hb1 hb2 hb3 => (h'.2.2.2 b hb1 hb2 hb3).unique (hν.2.2.2 b hb1 hb2 hb3)
  by_cases hex : ∃ ν, IsVariation V f A ν
  · obtain ⟨ν, hν⟩ := hex
    rw [uniq (hν.gaugeTransform hU hV hf hg h), uniq hν]
  · have hex' : ¬∃ ν, IsVariation V f B ν := by
      rintro ⟨ν, hν⟩
      exact hex ⟨_, hν.gaugeTransform hU hV hf (star_mem_gaugeGroup hg) fun c x hx => by
        rw [gaugeTransform_congr (h c x hx), gaugeTransform_star_gaugeTransform hU hV hg A c hx]⟩
    funext c x
    simp [variation, dif_neg hex, dif_neg hex']

/-- The derivative of a curve conjugated by a unit quaternion, also where it does not exist. -/
theorem deriv_conj {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (φ : ℝ → ℍ[ℝ]) (t : ℝ) :
    deriv (fun s => star q * φ s * q) t = star q * deriv φ t * q := by
  by_cases hd : DifferentiableAt ℝ φ t
  · exact ((hd.hasDerivAt.const_mul (star q)).mul_const q).deriv
  · rw [deriv_zero_of_not_differentiableAt hd, mul_zero, zero_mul,
      deriv_zero_of_not_differentiableAt]
    intro h
    refine hd (((h.const_mul q).mul_const (star q)).congr_of_eventuallyEq ?_)
    refine Filter.Eventually.of_forall fun s => ?_
    have h1 : q * star q = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq]
      simp
    show φ s = q * (star q * φ s * q) * star q
    rw [← mul_assoc q, ← mul_assoc q, h1, one_mul, mul_assoc, h1, mul_one]

/-- The inverse of a unit quaternion is its conjugate. -/
theorem inv_eq_star {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : q⁻¹ = star q := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq]
  simp

/-- The gauge covariance of the Hessian of a perturbed functional. -/
theorem perturbedHessian_conjPair (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {G : Gram}
    (hG : ∀ a d, SmoothOn (fun y => G y a d) V) (hdet : ∀ x ∈ V, 0 < (G x).det)
    {A₀ : Form} {f : Form → ℝ} (hf : IsHolonomyPerturbation V G A₀ f)
    {g : ℍ[ℝ] → ℍ[ℝ]} (hg : g ∈ gaugeGroup V) {A B : Form}
    (h : ∀ a, ∀ x ∈ V, B a x = gaugeTransform g A a x) {u : Pair} (hu : IsSmoothPairOn V u)
    {x : ℍ[ℝ]} (hx : x ∈ V) :
    (perturbedHessian V G f B (conjPair g u)).1 x =
        (g x)⁻¹ * (perturbedHessian V G f A u).1 x * g x ∧
      ∀ a, (perturbedHessian V G f B (conjPair g u)).2 a x =
        (g x)⁻¹ * (perturbedHessian V G f A u).2 a x * g x := by
  obtain ⟨h1, h2⟩ := extendedHessian_conjPair hU hV hG hdet hg h hu hx
  refine ⟨by simpa [perturbedHessian] using h1, fun a => ?_⟩
  have hline : ∀ s : ℝ, ∀ c, ∀ y ∈ V, (B + s • (conjPair g u).2) c y =
      gaugeTransform g (A + s • u.2) c y := fun s c y hy => by
    simp only [Pi.add_apply, Pi.smul_apply, conjPair, gaugeTransform, h c y hy, mul_add, add_mul,
      mul_smul_comm, smul_mul_assoc]
    abel
  show (extendedHessian G B (conjPair g u)).2 a x + starTwo G (fun c y =>
      deriv (fun s : ℝ => variation V f (B + s • (conjPair g u).2) c y) 0) a x =
    (g x)⁻¹ * ((extendedHessian G A u).2 a x + starTwo G (fun c y =>
      deriv (fun s : ℝ => variation V f (A + s • u.2) c y) 0) a x) * g x
  rw [mul_add, add_mul, h2 a]
  congr 1
  refine starTwo_conj G g a fun d => ?_
  rw [inv_eq_star (hg.2 x hx), ← deriv_conj (hg.2 x hx)]
  congr 1
  funext s
  rw [variation_eq_conj hU hV hf hg (hline s)]

/-- Conjugation commutes with the complex structure of a vector field. -/
theorem complexStructure_conjPair (G : Gram) (v : Fin 3 → ℍ[ℝ] → ℝ) (g : ℍ[ℝ] → ℍ[ℝ]) (u : Pair) :
    complexStructure G v (conjPair g u) = conjPair g (complexStructure G v u) := by
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp only [complexStructure, conjPair, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc]
  · show _ + _ = (g x)⁻¹ * (_ + _) * g x
    rw [mul_add, add_mul]
    congr 1
    · simp only [conjPair, mul_smul_comm, smul_mul_assoc]
    · refine starTwo_conj G g a fun d => ?_
      simp only [conjPair, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]

/-- The complex structure of a smooth field carries smooth pairs to smooth pairs. -/
theorem IsSmoothPairOn.complexStructure {G : Gram} (hG : ∀ a d, SmoothOn (fun y => G y a d) V)
    (hdet : ∀ x ∈ V, 0 < (G x).det) {v : Fin 3 → ℍ[ℝ] → ℝ} (hv : ∀ a, SmoothOn (v a) V)
    {u : Pair} (hu : IsSmoothPairOn V u) :
    IsSmoothPairOn V (SingularInstanton.complexStructure G v u) := by
  refine ⟨fun y hy => ?_, fun a y hy => ?_⟩
  · exact (ContDiffWithinAt.sum fun b _ => (hv b y hy).smul (hu.2 b y hy)).neg
  · have hg : ∀ i j, ContDiffWithinAt ℝ ∞ (fun z => G (‖z‖⁻¹ • z) i j)
        {z | ‖z‖⁻¹ • z ∈ V} y := fun i j => hG i j y hy
    have hd : ContDiffWithinAt ℝ ∞ (fun z => (G (‖z‖⁻¹ • z)).det) {z | ‖z‖⁻¹ • z ∈ V} y :=
      contDiffWithinAt_det hg
    have hflat : ∀ i, ContDiffWithinAt ℝ ∞
        (fun z => ∑ d, G (‖z‖⁻¹ • z) i d * v d (‖z‖⁻¹ • z)) {z | ‖z‖⁻¹ • z ∈ V} y := fun i =>
      ContDiffWithinAt.sum fun d _ => (hg i d).mul (hv d y hy)
    refine ((hflat a).smul (hu.1 y hy)).add (((hd.sqrt (hdet _ hy).ne').inv
      (Real.sqrt_ne_zero'.2 (hdet _ hy))).smul (ContDiffWithinAt.sum fun d _ =>
        (hg a d).smul (((hflat (d + 1)).smul (hu.2 (d + 2) y hy)).sub
          ((hflat (d + 2)).smul (hu.2 (d + 1) y hy)))))

/-- The gauge covariance of the operator of a path on smooth sections. -/
theorem transitionOperator_gaugeConj (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {G : Gram}
    (hG : ∀ a d, SmoothOn (fun y => G y a d) V) (hdet : ∀ x ∈ V, 0 < (G x).det)
    {A₀ : Form} {f : Form → ℝ} (hf : IsHolonomyPerturbation V G A₀ f)
    {v : Fin 3 → ℍ[ℝ] → ℝ} (hv : ∀ a, SmoothOn (v a) V)
    {g : ℍ[ℝ] → ℍ[ℝ]} (hg : g ∈ gaugeGroup V) {A B : ℝ → Form}
    (h : ∀ t a, ∀ x ∈ V, B t a x = gaugeTransform g (A t) a x) (s : ℝ → ℝ) {u : PairPath}
    (hu : ∀ t, IsSmoothPairOn V (u t)) : transitionOperator V G f v B s (gaugeConj g u) =
      gaugeConj g (transitionOperator V G f v A s u) := by
  classical
  funext t
  have hP := fun (w : Pair) (hw : IsSmoothPairOn V w) (x : ℍ[ℝ]) (hx : x ∈ V) =>
    perturbedHessian_conjPair hU hV hG hdet hf hg (h t) hw hx
  have hI : ∀ x ∈ V, ∀ w w' : Pair,
      (w'.1 x = (g x)⁻¹ * w.1 x * g x ∧ ∀ a, w'.2 a x = (g x)⁻¹ * w.2 a x * g x) →
      ((SingularInstanton.complexStructure G v w').1 x =
          (g x)⁻¹ * (SingularInstanton.complexStructure G v w).1 x * g x ∧
        ∀ a, (SingularInstanton.complexStructure G v w').2 a x =
          (g x)⁻¹ * (SingularInstanton.complexStructure G v w).2 a x * g x) := by
    intro x hx w w' hw
    refine ⟨?_, fun a => ?_⟩
    · simp only [SingularInstanton.complexStructure, hw.2, mul_neg, neg_mul, Finset.mul_sum,
        Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    · show _ + _ = (g x)⁻¹ * (_ + _) * g x
      rw [mul_add, add_mul]
      congr 1
      · simp only [hw.1, mul_smul_comm, smul_mul_assoc]
      · refine starTwo_conj G g a fun d => ?_
        simp only [hw.2, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  have hpt : ∀ x ∈ V,
      (timeDeriv (gaugeConj g u) t).1 x = (g x)⁻¹ * (timeDeriv u t).1 x * g x ∧
        ∀ a, (timeDeriv (gaugeConj g u) t).2 a x = (g x)⁻¹ * (timeDeriv u t).2 a x * g x := by
    intro x hx
    simp only [timeDeriv, gaugeConj, inv_eq_star (hg.2 x hx)]
    exact ⟨deriv_conj (hg.2 x hx) _ t, fun a => deriv_conj (hg.2 x hx) _ t⟩
  set K : Form → Pair → Pair := fun B w => (1 - s t / 2) • perturbedHessian V G f B w -
    (s t / 2) • SingularInstanton.complexStructure G v
      (perturbedHessian V G f B (SingularInstanton.complexStructure G v w)) with hKdef
  have hK : ∀ x ∈ V, (K (B t) (gaugeConj g u t)).1 x = (g x)⁻¹ * (K (A t) (u t)).1 x * g x ∧
      ∀ a, (K (B t) (gaugeConj g u t)).2 a x = (g x)⁻¹ * (K (A t) (u t)).2 a x * g x := by
    intro x hx
    have e : gaugeConj g u t = conjPair g (u t) := rfl
    obtain ⟨p1, p2⟩ := hP (u t) (hu t) x hx
    obtain ⟨q1, q2⟩ := hP _ ((hu t).complexStructure hG hdet hv) x hx
    obtain ⟨r1, r2⟩ := hI x hx _ _ ⟨q1, q2⟩
    rw [e]
    simp only [hKdef, complexStructure_conjPair, Prod.fst_sub, Prod.smul_fst, Prod.snd_sub,
      Prod.smul_snd, Pi.sub_apply, Pi.smul_apply]
    refine ⟨?_, fun a => ?_⟩
    · rw [p1, r1]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    · rw [p2, r2]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · show V.indicator (timeDeriv (gaugeConj g u) t + K (B t) (gaugeConj g u t)).1 x =
      (g x)⁻¹ * V.indicator (timeDeriv u t + K (A t) (u t)).1 x * g x
    by_cases hx : x ∈ V
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      simp only [Prod.fst_add, Pi.add_apply, (hpt x hx).1, (hK x hx).1, mul_add, add_mul]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero, zero_mul]
  · show V.indicator ((timeDeriv (gaugeConj g u) t + K (B t) (gaugeConj g u t)).2 a) x =
      (g x)⁻¹ * V.indicator ((timeDeriv u t + K (A t) (u t)).2 a) x * g x
    by_cases hx : x ∈ V
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      simp only [Prod.snd_add, Pi.add_apply, (hpt x hx).2, (hK x hx).2, mul_add, add_mul]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero, zero_mul]

/-- Without perturbation the Hessian is the extended Hessian. -/
theorem perturbedHessian_zero_perturbation (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) (G : Gram)
    (B : Form) (u : Pair) : perturbedHessian V G (fun _ => 0) B u = extendedHessian G B u := by
  have h : (fun (a : Fin 3) (x : ℍ[ℝ]) =>
      deriv (fun s : ℝ => variation V (fun _ => 0) (B + s • u.2) a x) 0) = (0 : Form) := by
    funext a x
    simp [variation_zero hU hV]
  rw [perturbedHessian, h, starTwo_zero]
  exact add_zero _

/-- The extended Hessian is linear on pairs smooth on `V`. -/
theorem extendedHessian_add_smul (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {G : Gram}
    (hG : ∀ a d, SmoothOn (fun y => G y a d) V) (hdet : ∀ x ∈ V, 0 < (G x).det) (B : Form)
    {u w : Pair} (hu : IsSmoothPairOn V u) (hw : IsSmoothPairOn V w) (c : ℝ) {x : ℍ[ℝ]}
    (hx : x ∈ V) :
    (extendedHessian G B (u + c • w)).1 x =
        (extendedHessian G B u).1 x + c • (extendedHessian G B w).1 x ∧
      ∀ a, (extendedHessian G B (u + c • w)).2 a x =
        (extendedHessian G B u).2 a x + c • (extendedHessian G B w).2 a x := by
  have key : ∀ {f h : ℍ[ℝ] → ℍ[ℝ]}, SmoothOn f V → SmoothOn h V → ∀ a,
      covDeriv B (fun y => f y + c • h y) a x = covDeriv B f a x + c • covDeriv B h a x := by
    intro f h hf hh a
    rw [covDeriv_add hU hV B hf (show SmoothOn (fun y => c • h y) V from ContDiffOn.const_smul c hh) a hx, covDeriv_smul hU hV B c hh a hx]
  refine ⟨?_, fun a => ?_⟩
  · show (Real.sqrt (G x).det)⁻¹ • covDiv B (starOne G (u.2 + c • w.2)) x =
      (Real.sqrt (G x).det)⁻¹ • covDiv B (starOne G u.2) x +
        c • ((Real.sqrt (G x).det)⁻¹ • covDiv B (starOne G w.2) x)
    rw [covDiv_eq, covDiv_eq, covDiv_eq, smul_comm c, ← smul_add, Finset.smul_sum (r := c),
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : starOne G (u.2 + c • w.2) a = fun y => starOne G u.2 a y + c • starOne G w.2 a y :=
      funext fun y => by
        simp only [starOne, Pi.add_apply, Pi.smul_apply, smul_add, Finset.sum_add_distrib,
          Finset.smul_sum, smul_smul]
        congr 1
        exact Finset.sum_congr rfl fun d _ => by ring_nf
    rw [e]
    exact key (smoothOn_starOne hG hdet hu.2 a) (smoothOn_starOne hG hdet hw.2 a) a
  · show starTwo G (covCurl B (u.2 + c • w.2)) a x - covDeriv B (u.1 + c • w.1) a x =
      starTwo G (covCurl B u.2) a x - covDeriv B u.1 a x +
        c • (starTwo G (covCurl B w.2) a x - covDeriv B w.1 a x)
    rw [show covDeriv B (u.1 + c • w.1) a x = _ from key hu.1 hw.1 a]
    have e : ∀ d, covCurl B (u.2 + c • w.2) d x = covCurl B u.2 d x + c • covCurl B w.2 d x := by
      intro d
      rw [covCurl_eq, covCurl_eq, covCurl_eq,
        show covDeriv B ((u.2 + c • w.2) (d + 2)) (d + 1) x = _ from key (hu.2 _) (hw.2 _) _,
        show covDeriv B ((u.2 + c • w.2) (d + 1)) (d + 2) x = _ from key (hu.2 _) (hw.2 _) _]
      simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_sub, smul_comm c (2 : ℝ)]
      abel
    simp only [starTwo, e, smul_add, Finset.sum_add_distrib, smul_sub, Finset.smul_sum, smul_smul]
    simp only [mul_comm c, mul_assoc]
    abel

/-- Without perturbation the operator of a path is linear on smooth sections. -/
theorem transitionOperator_add_smul (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {G : Gram}
    (hG : ∀ a d, SmoothOn (fun y => G y a d) V) (hdet : ∀ x ∈ V, 0 < (G x).det)
    {v : Fin 3 → ℍ[ℝ] → ℝ} (hv : ∀ a, SmoothOn (v a) V) (B : ℝ → Form) (s : ℝ → ℝ) {u w : PairPath}
    (hu : ∀ t, IsSmoothPairOn V (u t)) (hw : ∀ t, IsSmoothPairOn V (w t))
    (hut : ∀ t, ∀ x ∈ V, DifferentiableAt ℝ (fun s => (u s).1 x) t ∧
      ∀ a, DifferentiableAt ℝ (fun s => (u s).2 a x) t)
    (hwt : ∀ t, ∀ x ∈ V, DifferentiableAt ℝ (fun s => (w s).1 x) t ∧
      ∀ a, DifferentiableAt ℝ (fun s => (w s).2 a x) t) (c : ℝ) :
    transitionOperator V G (fun _ => 0) v B s (u + c • w) =
      transitionOperator V G (fun _ => 0) v B s u +
        c • transitionOperator V G (fun _ => 0) v B s w := by
  funext t
  have hI : ∀ (p q : Pair) (x : ℍ[ℝ]) (r : Pair),
      (r.1 x = p.1 x + c • q.1 x ∧ ∀ a, r.2 a x = p.2 a x + c • q.2 a x) →
      ((complexStructure G v r).1 x =
          (complexStructure G v p).1 x + c • (complexStructure G v q).1 x ∧
        ∀ a, (complexStructure G v r).2 a x =
          (complexStructure G v p).2 a x + c • (complexStructure G v q).2 a x) := by
    intro p q x r hr
    constructor
    · simp only [complexStructure, hr.2, Fin.sum_univ_three]
      module
    · intro a
      simp only [complexStructure, starTwo, hr.1, hr.2, Fin.sum_univ_three]
      module
  have hcs : complexStructure G v (u t + c • w t) =
      complexStructure G v (u t) + c • complexStructure G v (w t) :=
    Prod.ext (funext fun x => (hI (u t) (w t) x _ ⟨rfl, fun _ => rfl⟩).1)
      (funext fun a => funext fun x => (hI (u t) (w t) x _ ⟨rfl, fun _ => rfl⟩).2 a)
  have e : ∀ x ∈ V,
      (timeDeriv (u + c • w) t).1 x = (timeDeriv u t).1 x + c • (timeDeriv w t).1 x ∧
        ∀ a, (timeDeriv (u + c • w) t).2 a x =
          (timeDeriv u t).2 a x + c • (timeDeriv w t).2 a x := fun x hx =>
    ⟨((hut t x hx).1.hasDerivAt.add ((hwt t x hx).1.hasDerivAt.const_smul c)).deriv,
      fun a => (((hut t x hx).2 a).hasDerivAt.add
        (((hwt t x hx).2 a).hasDerivAt.const_smul c)).deriv⟩
  set K : Pair → Pair := fun w => (1 - s t / 2) • extendedHessian G (B t) w -
    (s t / 2) • complexStructure G v (extendedHessian G (B t) (complexStructure G v w)) with hKdef
  have hK : ∀ x ∈ V, (K (u t + c • w t)).1 x = (K (u t)).1 x + c • (K (w t)).1 x ∧
      ∀ a, (K (u t + c • w t)).2 a x = (K (u t)).2 a x + c • (K (w t)).2 a x := by
    intro x hx
    simp only [hKdef, hcs, Prod.fst_sub, Prod.smul_fst, Prod.snd_sub, Prod.smul_snd, Pi.sub_apply,
      Pi.smul_apply]
    obtain ⟨p1, p2⟩ := extendedHessian_add_smul hU hV hG hdet (B t) (hu t) (hw t) c hx
    obtain ⟨q1, q2⟩ := hI (extendedHessian G (B t) (complexStructure G v (u t)))
      (extendedHessian G (B t) (complexStructure G v (w t))) x
      (extendedHessian G (B t) (complexStructure G v (u t) + c • complexStructure G v (w t)))
      (extendedHessian_add_smul hU hV hG hdet (B t) ((hu t).complexStructure hG hdet hv)
        ((hw t).complexStructure hG hdet hv) c hx)
    refine ⟨?_, fun a => ?_⟩
    · rw [p1, q1]
      module
    · rw [p2, q2]
      module
  have hT : ∀ y : PairPath, transitionOperator V G (fun _ => 0) v B s y t =
      restrict V (timeDeriv y t + K (y t)) := fun y => by
    simp only [transitionOperator, perturbedHessian_zero_perturbation hU hV, hKdef]
  rw [hT, Pi.add_apply (transitionOperator V G _ v B s u), Pi.smul_apply, hT, hT]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · show V.indicator (timeDeriv (u + c • w) t + K (u t + c • w t)).1 x =
      V.indicator (timeDeriv u t + K (u t)).1 x + c • V.indicator (timeDeriv w t + K (w t)).1 x
    by_cases hx : x ∈ V
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      simp only [Prod.fst_add, Pi.add_apply, (e x hx).1, (hK x hx).1]
      module
    · simp [Set.indicator_of_notMem hx]
  · show V.indicator ((timeDeriv (u + c • w) t + K (u t + c • w t)).2 a) x =
      V.indicator ((timeDeriv u t + K (u t)).2 a) x +
        c • V.indicator ((timeDeriv w t + K (w t)).2 a) x
    by_cases hx : x ∈ V
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      simp only [Prod.snd_add, Pi.add_apply, (e x hx).2 a, (hK x hx).2 a]
      module
    · simp [Set.indicator_of_notMem hx]

end GaugeAnalysis.InstantonChain
