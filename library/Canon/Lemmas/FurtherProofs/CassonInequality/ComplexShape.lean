import Canon.Lemmas.AndersenKashaev.Parameter
import Canon.Lemmas.MeasurableRiemannMapping.ParameterLimit
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Damped
import Canon.Lemmas.FurtherProofs.CassonInequality.ComplexWeight
import Canon.Lemmas.FurtherProofs.CassonInequality.LaplaceTransform
import Canon.QuantumTeichmuller.KnotTriangulations

/-!
# Partition functions at complex angles

The integrand of the partition function of the Teichmüller TQFT is holomorphic in the dihedral
angles.  On a line of shapes the partition function is therefore the restriction of a holomorphic
function on a strip, and on the imaginary axis this function is bounded by the moduli of the weights
at the shape of the origin.

## Main definitions

* `FurtherProofs.CassonInequality.complexIntegrand`: the integrand at complex angles.
* `FurtherProofs.CassonInequality.shapeRate`: the rate at which its modulus changes.

## Main results

* `FurtherProofs.CassonInequality.exists_norm_le_of_hasPartitionValue`
-/

noncomputable section

open Complex Filter Finset MeasureTheory QuantumTeichmuller
open QuantumTeichmuller.OrderedTriangulation
open scoped Real ComplexConjugate Topology

namespace FurtherProofs.CassonInequality

variable {X : OrderedTriangulation} {b : ℂ} {Q : ℝ}

/-- The integrand of the partition function at the complex angles `α + z δ`. -/
def complexIntegrand (X : OrderedTriangulation) (b : ℂ) (Q : ℝ) (α δ : X.Tet → Fin 3 → ℝ) (z : ℂ)
    (x : X.Face → ℝ) : ℂ :=
  ∏ t, complexWeight b Q (X.sign t) ((α t 0 / π : ℝ) + z * (δ t 0 / π : ℝ))
    ((α t 2 / π : ℝ) + z * (δ t 2 / π : ℝ)) (X.shearVar x t) (x (X.face t 0))

/-- The rate at which the modulus of the integrand changes with an imaginary part of the angles. -/
def shapeRate (X : OrderedTriangulation) (α δ : X.Tet → Fin 3 → ℝ) : ℝ :=
  π / 4 * ∑ t, ((X.sign t : ℤ) : ℝ) * (α t 2 / π * (δ t 0 / π) - α t 0 / π * (δ t 2 / π) -
    (δ t 0 / π - δ t 2 / π) / 3)

/-- At a real parameter it is the integrand of a shape. -/
theorem complexIntegrand_ofReal (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) {α δ : X.Tet → Fin 3 → ℝ}
    {s : ℝ} {β : X.Shape} (hβ : β.angle = α + s • δ) (x : X.Face → ℝ) :
    complexIntegrand X b Q α δ s x = β.integrand b x := by
  rw [β.integrand_eq_prod hQ hb, complexIntegrand]
  refine prod_congr rfl fun t _ => ?_
  rw [← ofReal_mul, ← ofReal_mul, ← ofReal_add, ← ofReal_add, complexWeight_ofReal, hβ]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc, shearVar]

/-- The modulus of the integrand at complex angles. -/
theorem norm_complexIntegrand (α δ : X.Tet → Fin 3 → ℝ) (z : ℂ) (x : X.Face → ℝ) :
    ‖complexIntegrand X b Q α δ z x‖ =
      Real.exp (Q ^ 2 * (z.im * shapeRate X (α + z.re • δ) δ)) *
        ∏ t, ‖extWeight b Q (X.sign t) ((α + z.re • δ) t 0 / π) ((α + z.re • δ) t 2 / π)
          ((X.shearVar x t - ((X.sign t : ℤ) : ℝ) * (z.im * (δ t 0 / π) * (Q / 2)) : ℝ) : ℂ)
          (x (X.face t 0))‖ := by
  rw [complexIntegrand, norm_prod, shapeRate, mul_sum, mul_sum, mul_sum, Real.exp_sum,
    ← prod_mul_distrib]
  refine prod_congr rfl fun t _ => ?_
  have h : ∀ a d : ℝ, (a : ℂ) + z * d = ((a + z.re * d : ℝ) : ℂ) + ((z.im * d : ℝ) : ℂ) * I :=
    fun a d => by
      conv_lhs => rw [← re_add_im z]
      push_cast
      ring
  rw [h, h, norm_complexWeight]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc]
  congr 2
  ring

/-- A product of decaying factors decays in the norm. -/
theorem prod_one_add_rpow_le {ι : Type*} [Fintype ι] (v : ι → ℝ) (m : ℕ) :
    ∏ t, (1 + |v t|) ^ (-(m : ℝ)) ≤ (1 + ‖v‖) ^ (-(m : ℝ)) := by
  classical
  have h1 : ∀ s : Finset ι, 1 ≤ ∏ t ∈ s, (1 + |v t|) := fun s =>
    prod_induction _ (fun x : ℝ => 1 ≤ x) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
      fun t _ => by linarith [abs_nonneg (v t)]
  have h : 1 + ‖v‖ ≤ ∏ t, (1 + |v t|) := by
    rw [← le_sub_iff_add_le', pi_norm_le_iff_of_nonneg (sub_nonneg.2 (h1 _))]
    intro t
    rw [Real.norm_eq_abs, le_sub_iff_add_le', ← mul_prod_erase _ _ (mem_univ t)]
    exact le_mul_of_one_le_right (by positivity) (h1 _)
  rw [Real.finsetProd_rpow _ _ fun t _ => by positivity]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) h (by simp)

/-- **Peetre's inequality.** -/
theorem one_add_norm_sub_rpow_le {E : Type*} [SeminormedAddCommGroup E] (u c : E) (m : ℕ) :
    (1 + ‖u - c‖) ^ (-(m : ℝ)) ≤ (1 + ‖c‖) ^ m * (1 + ‖u‖) ^ (-(m : ℝ)) := by
  have h : 1 + ‖u‖ ≤ (1 + ‖c‖) * (1 + ‖u - c‖) := by
    have h := norm_add_le (u - c) c
    rw [sub_add_cancel] at h
    nlinarith [mul_nonneg (norm_nonneg c) (norm_nonneg (u - c))]
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast,
    Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (by positivity), ← mul_pow, mul_comm]
  exact pow_le_pow_left₀ (by positivity) h m

/-- The modulus of the integrand at complex angles decays with the weights at the real parts. -/
theorem norm_complexIntegrand_le (hQ : 0 < Q) {α δ : X.Tet → Fin 3 → ℝ} {z : ℂ} {N : X.Tet → ℝ}
    {m : ℕ} (hN : ∀ t, ∀ u x₀ : ℝ, ‖extWeight b Q (X.sign t) ((α + z.re • δ) t 0 / π)
      ((α + z.re • δ) t 2 / π) u x₀‖ ≤ N t * (1 + |u|) ^ (-(m : ℝ))) (x : X.Face → ℝ) :
    ‖complexIntegrand X b Q α δ z x‖ ≤
      Real.exp (Q ^ 2 * (z.im * shapeRate X (α + z.re • δ) δ)) * (∏ t, N t) *
        (1 + |z.im| * Q * ‖δ‖) ^ m * (1 + ‖X.shearVar x‖) ^ (-(m : ℝ)) := by
  have hN0 : ∀ t, 0 ≤ N t := fun t => by simpa using (norm_nonneg _).trans (hN t 0 0)
  set c : X.Tet → ℝ := fun t => ((X.sign t : ℤ) : ℝ) * (z.im * (δ t 0 / π) * (Q / 2))
  have hc : ‖c‖ ≤ |z.im| * Q * ‖δ‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun t => ?_
    have h1 : |δ t 0| ≤ ‖δ‖ := (norm_le_pi_norm (δ t) 0).trans (norm_le_pi_norm δ t)
    have h2 : |((X.sign t : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (X.sign t) with e | e <;> simp [e]
    simp only [c, Real.norm_eq_abs, abs_mul, h2, one_mul, abs_div, abs_of_pos hQ,
      abs_of_pos Real.pi_pos, abs_two]
    have h3 : |δ t 0| / π ≤ ‖δ‖ :=
      (div_le_self (abs_nonneg _) (by linarith [Real.two_le_pi])).trans h1
    calc |z.im| * (|δ t 0| / π) * (Q / 2) ≤ |z.im| * ‖δ‖ * Q := by
          gcongr
          linarith
      _ = _ := by ring
  rw [norm_complexIntegrand, mul_assoc (Real.exp _), mul_assoc (Real.exp _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc _ ≤ ∏ t, N t * (1 + |(X.shearVar x - c) t|) ^ (-(m : ℝ)) :=
        prod_le_prod (fun t _ => norm_nonneg _) fun t _ => hN t _ _
    _ ≤ (∏ t, N t) * ((1 + ‖c‖) ^ m * (1 + ‖X.shearVar x‖) ^ (-(m : ℝ))) := by
        rw [prod_mul_distrib]
        exact mul_le_mul_of_nonneg_left ((prod_one_add_rpow_le _ m).trans
          (one_add_norm_sub_rpow_le _ _ m)) (prod_nonneg fun t _ => hN0 t)
    _ ≤ _ := by
        rw [← mul_assoc]
        gcongr
        exact prod_nonneg fun t _ => hN0 t

/-- Damped integrals over the face variables are bounded by the decay alone and converge. -/
theorem exists_gaussianDamping_bound_and_limit (hX : X.IsNondegenerate) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (F : (X.Face → ℝ) → ℂ) (K : ℝ), Continuous F →
      (∀ v, ∀ n ∈ X.silentSpace, F (v + n) = F v * exp ((X.phaseForm n v : ℝ) * I)) →
      (∀ v, ‖F v‖ ≤ K * (1 + ‖X.decayForm v‖) ^ (-(X.decayExponent : ℝ))) →
      (∀ ε : ℝ, 0 < ε → ‖∫ x, F x * gaussianDamping ε x ∂X.constraintMeasure‖ ≤ B * K) ∧
        ∃ Z : ℂ, Tendsto (fun ε : ℝ => ∫ x, F x * gaussianDamping ε x ∂X.constraintMeasure)
          (𝓝[>] 0) (𝓝 Z) := by
  obtain ⟨⟨B, hB⟩, hlim⟩ := hX.exists_bound_and_limit
  refine ⟨|B|, abs_nonneg B, fun F K hF hn hK => ⟨fun ε hε => ?_, ?_⟩⟩
  · have h := (hB (EuclideanSpace ℝ X.Face) (dampingMap ε) 0 0 F K
      (fun n _ hn => eq_zero_of_dampingMap hε hn) hF (fun v n h => by rw [hn v n h]; simp) hK).2
    simp only [← gaussianDamping_eq hε.le] at h
    have hK0 : 0 ≤ K := by
      simpa using (norm_nonneg _).trans (hK 0)
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self B) hK0)
  · obtain ⟨Z, hZ⟩ := hlim F
    refine ⟨Z, (hZ ℝ (EuclideanSpace ℝ X.Face) (𝓝[>] 0) dampingMap (fun _ => 0) (fun _ => 0)
      (fun _ => F) K (eventually_mem_nhdsWithin.mono fun ε hε n _ hn => eq_zero_of_dampingMap hε hn)
      tendsto_dampingMap tendsto_const_nhds tendsto_const_nhds (.of_forall fun _ => hF)
      (.of_forall fun _ v n h => by rw [hn v n h]; simp) (.of_forall fun _ => hK)
      fun v => (hF.tendsto v).comp tendsto_snd).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [gaussianDamping_eq (le_of_lt hε)]

/-- The damping is integrable. -/
theorem integrable_gaussianDamping (hX : Function.Surjective X.faceForms) {ε : ℝ} (hε : 0 < ε) :
    Integrable (gaussianDamping (X := X) ε) X.constraintMeasure := by
  obtain ⟨ν, hν, hmap⟩ := exists_map_subtype_eq_constraintMeasure hX
  have h := DampedIntegral.integrable_damped ν
    (r := Module.finrank ℝ (LinearMap.ker X.faceForms) + 1) (lt_add_one _)
    (0 : LinearMap.ker X.faceForms →L[ℝ] ℝ)
    (dampingMap ε ∘ₗ (LinearMap.ker X.faceForms).subtype)
    (fun v _ h => Subtype.ext (eq_zero_of_dampingMap hε h)) 0 (F := fun _ => 1) continuous_const
    (K := 1) (fun v => by simp)
  rw [← hmap, integrable_map_measure (by
    exact (continuous_gaussianDamping ε).aestronglyMeasurable) measurable_subtype_coe.aemeasurable]
  refine h.re.congr (.of_forall fun v => ?_)
  simp only [one_mul]
  rw [Function.comp_apply, gaussianDamping_eq hε.le]
  exact ofReal_re _

/-- An exponential decays like any power. -/
theorem exists_exp_neg_le_rpow {d : ℝ} (hd : 0 < d) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x →
    Real.exp (-(d * x)) ≤ C * (1 + x) ^ (-(m : ℝ)) := by
  refine ⟨Real.exp d * m.factorial / d ^ m, by positivity, fun x hx => ?_⟩
  have h := Real.pow_div_factorial_le_exp (d * (1 + x)) (by positivity) m
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, div_div,
    le_div_iff₀ (by positivity)]
  calc Real.exp (-(d * x)) * (d ^ m * (1 + x) ^ m)
      ≤ Real.exp (-(d * x)) * (Real.exp (d * (1 + x)) * m.factorial) := by gcongr
    _ = _ := by
        rw [← mul_assoc, ← Real.exp_add]
        ring_nf

/-- Weights whose angles are bounded from below decay uniformly. -/
theorem exists_norm_extWeight_le (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) {μ : ℝ} (hμ : 0 < μ)
    (m : ℕ) : ∃ C : ℝ, ∀ (ε : ℤˣ) (a₁ a₃ : ℝ), μ ≤ a₁ → μ ≤ a₃ → a₁ + a₃ ≤ 1 - μ → ∀ u x₀ : ℝ,
      ‖extWeight b Q ε a₁ a₃ u x₀‖ ≤ C * (1 + |u|) ^ (-(m : ℝ)) := by
  obtain ⟨C₁, h1⟩ := exists_norm_extWeight_bounds hQ hb hμ
  obtain ⟨C₂, -, h2⟩ := exists_exp_neg_le_rpow (d := π * Q * μ) (by positivity) m
  refine ⟨Real.exp C₁ * C₂, fun ε a₁ a₃ ha₁ ha₃ ha u x₀ => ?_⟩
  refine (h1 ε a₁ a₃ ha₁ (by linarith) u x₀).2.trans ?_
  have h : weightRate Q a₁ a₃ u ≤ -(π * Q * μ * |u|) := by
    have e : -(π * Q * μ * |u|) = π * Q * -(μ * |u|) := by ring
    rw [weightRate, e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total u 0 with hu | hu
    · rw [max_eq_right hu, abs_of_nonpos hu]
      nlinarith
    · rw [max_eq_left hu, abs_of_nonneg hu]
      nlinarith
  rw [add_comm, Real.exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 h).trans (h2 _ (abs_nonneg u)))
    (Real.exp_pos _).le

/-- The integrand at complex angles gains the same phases as at real ones. -/
theorem complexIntegrand_add (α δ : X.Tet → Fin 3 → ℝ) (z : ℂ) (x : X.Face → ℝ) {n : X.Face → ℝ}
    (hn : X.shearVar n = 0) : complexIntegrand X b Q α δ z (x + n) =
      complexIntegrand X b Q α δ z x * exp ((X.phaseForm n x : ℝ) * I) := by
  rw [phaseForm_apply, mul_sum, ofReal_sum, sum_mul, exp_sum, complexIntegrand, complexIntegrand,
    ← prod_mul_distrib]
  refine prod_congr rfl fun t _ => ?_
  have h1 : X.shearVar (x + n) t = X.shearVar x t := by
    have := congrFun hn t
    simp only [shearVar, Pi.add_apply, Pi.zero_apply] at this ⊢
    linarith
  rw [h1, Pi.add_apply, complexWeight_add_right]

/-- The integrand at complex angles is continuous. -/
theorem continuous_complexIntegrand (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    {α δ : X.Tet → Fin 3 → ℝ} {z : ℂ} (h0 : ∀ t, 0 < (α + z.re • δ) t 0)
    (h1 : ∀ t, (α + z.re • δ) t 0 < π) : Continuous (complexIntegrand X b Q α δ z) := by
  refine continuous_finsetProd _ fun t _ => ?_
  have e : (((α t 0 / π : ℝ) : ℂ) + z * (δ t 0 / π : ℝ)).re = (α + z.re • δ) t 0 / π := by
    simp
    ring
  have h := continuous_complexWeight hQ hb (X.sign t) (a₁ := (α t 0 / π : ℝ) + z * (δ t 0 / π : ℝ))
    (a₃ := (α t 2 / π : ℝ) + z * (δ t 2 / π : ℝ)) (by rw [e]; exact div_pos (h0 t) Real.pi_pos)
    (by rw [e, div_lt_iff₀ Real.pi_pos]; linarith [h1 t, Real.pi_pos])
  exact h.comp (f := fun x : X.Face → ℝ => (X.shearVar x t, x (X.face t 0)))
    (by unfold shearVar; fun_prop)

/-- The integrand is holomorphic in the angles. -/
theorem differentiableAt_complexIntegrand (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    {α δ : X.Tet → Fin 3 → ℝ} {z : ℂ} (h0 : ∀ t, 0 < (α + z.re • δ) t 0)
    (h1 : ∀ t, (α + z.re • δ) t 0 < π) (x : X.Face → ℝ) :
    DifferentiableAt ℂ (fun z => complexIntegrand X b Q α δ z x) z := by
  unfold complexIntegrand
  refine DifferentiableAt.fun_finsetProd fun t _ => ?_
  have e : α t 0 / π + z.re * (δ t 0 / π) = (α + z.re • δ) t 0 / π := by
    simp
    ring
  exact differentiableAt_complexWeight hQ hb (X.sign t) _ _ _ _
    (by rw [e]; exact div_pos (h0 t) Real.pi_pos)
    (by rw [e, div_lt_iff₀ Real.pi_pos]; linarith [h1 t, Real.pi_pos]) _ _

/-- The variables in which the integrand of a closed triangulation decays. -/
theorem norm_decayForm_of_isClosed (hc : X.IsClosed) (x : X.Face → ℝ) :
    ‖X.decayForm x‖ = ‖X.shearVar x‖ := by
  have : IsEmpty X.BoundaryFace := ⟨fun s => hc s.1 s.2⟩
  rw [decayForm_apply, Prod.norm_def, Subsingleton.elim (X.boundaryValues x) 0, norm_zero,
    max_eq_left (norm_nonneg _)]

/-- On a line of shapes the angles are bounded from below near every point. -/
theorem exists_le_angle_nhds {α δ : X.Tet → Fin 3 → ℝ} {r : ℝ}
    (h : ∀ s : ℝ, |s| < r → ∃ β : X.Shape, β.angle = α + s • δ) {s₀ : ℝ} (hs₀ : |s₀| < r) :
    ∃ ρ μ : ℝ, 0 < ρ ∧ 0 < μ ∧ ∀ s : ℝ, |s - s₀| ≤ ρ → |s| < r ∧
      ∀ t j, μ * π ≤ (α + s • δ) t j := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hs₀
  set ρ := (r - |s₀|) / 2 with hρ
  have hρ0 : 0 < ρ := by linarith
  have hmem : ∀ s : ℝ, |s - s₀| ≤ ρ → |s| < r := fun s hs => by
    linarith [abs_sub_abs_le_abs_sub s s₀]
  obtain ⟨β, hβ⟩ := h (s₀ - ρ) (hmem _ (by simp [abs_of_pos hρ0]))
  obtain ⟨β', hβ'⟩ := h (s₀ + ρ) (hmem _ (by simp [abs_of_pos hρ0]))
  obtain ⟨μ, hμ0, hμ⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ t j, μ ≤ β.angle t j ∧ μ ≤ β'.angle t j := by
    rcases isEmpty_or_nonempty X.Tet with hE | hN
    · exact ⟨1, one_pos, fun t => isEmptyElim t⟩
    · obtain ⟨p, hp⟩ := Finite.exists_min fun p : X.Tet × Fin 3 =>
        min (β.angle p.1 p.2) (β'.angle p.1 p.2)
      exact ⟨_, lt_min (β.angle_pos p.1 p.2) (β'.angle_pos p.1 p.2), fun t j =>
        le_min_iff.1 (hp (t, j))⟩
  refine ⟨ρ, μ / π, hρ0, div_pos hμ0 Real.pi_pos, fun s hs => ⟨hmem s hs, fun t j => ?_⟩⟩
  obtain ⟨i1, i2⟩ := abs_le.1 hs
  obtain ⟨j1, j2⟩ := hμ t j
  rw [div_mul_cancel₀ _ Real.pi_ne_zero]
  rw [hβ] at j1
  rw [hβ'] at j2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at j1 j2 ⊢
  rcases le_total 0 (δ t j) with hd | hd <;> nlinarith

/-- Near every point of a tube over a line of shapes the integrand decays uniformly. -/
theorem exists_norm_complexIntegrand_le_nhds (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hc : X.IsClosed) {α δ : X.Tet → Fin 3 → ℝ} {r : ℝ}
    (h : ∀ s : ℝ, |s| < r → ∃ β : X.Shape, β.angle = α + s • δ) {z₀ : ℂ} (hz₀ : |z₀.re| < r) :
    ∃ ρ K : ℝ, 0 < ρ ∧ ∀ z ∈ Metric.ball z₀ ρ, |z.re| < r ∧
      (∀ t, 0 < (α + z.re • δ) t 0) ∧ (∀ t, (α + z.re • δ) t 0 < π) ∧
        ∀ x, ‖complexIntegrand X b Q α δ z x‖ ≤
          K * (1 + ‖X.decayForm x‖) ^ (-(X.decayExponent : ℝ)) := by
  obtain ⟨ρ, μ, hρ, hμ, hmem⟩ := exists_le_angle_nhds h hz₀
  obtain ⟨C, hC⟩ := exists_norm_extWeight_le hQ hb hμ X.decayExponent
  have hcont : Continuous fun z : ℂ => Real.exp (Q ^ 2 * (z.im * shapeRate X (α + z.re • δ) δ)) *
      (∏ _t : X.Tet, C) * (1 + |z.im| * Q * ‖δ‖) ^ X.decayExponent := by
    unfold shapeRate
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  obtain ⟨K, hK⟩ := (isCompact_closedBall z₀ ρ).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨ρ, K, hρ, fun z hz => ?_⟩
  have hz' : |z.re - z₀.re| ≤ ρ := by
    rw [← sub_re]
    exact (abs_re_le_norm _).trans (mem_ball_iff_norm.1 hz).le
  obtain ⟨hr, hang⟩ := hmem z.re hz'
  obtain ⟨β, hβ⟩ := h z.re hr
  have hpos : ∀ t j, 0 < (α + z.re • δ) t j := fun t j => hβ ▸ β.angle_pos t j
  have hsum : ∀ t, (α + z.re • δ) t 0 + (α + z.re • δ) t 1 + (α + z.re • δ) t 2 = π := fun t => by
    rw [← hβ, ← β.sum_angle t, Fin.sum_univ_three]
  refine ⟨hr, fun t => hpos t 0, fun t => by linarith [hsum t, hpos t 1, hpos t 2], fun x => ?_⟩
  rw [norm_decayForm_of_isClosed hc]
  refine (norm_complexIntegrand_le hQ (N := fun _ => C) (fun t u x₀ => hC _ _ _ ?_ ?_ ?_ u x₀)
    x).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (hK z (Metric.ball_subset_closedBall hz))) (by positivity))
  · rw [le_div_iff₀ Real.pi_pos]
    exact hang t 0
  · rw [le_div_iff₀ Real.pi_pos]
    exact hang t 2
  · rw [← add_div, div_le_iff₀ Real.pi_pos]
    linarith [hsum t, hang t 1]

/-- **Partition functions at complex angles.**  Let a holomorphic function on a strip have the
partition functions of a line of shapes as its values at real points.  On the imaginary axis it is
bounded by the weights of the shape at the origin, up to a power and the exponential of a linear
function. -/
theorem exists_norm_le_of_hasPartitionValue (hX : X.IsNondegenerate) (hc : X.IsClosed) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (b : ℂ) (Q : ℝ), 0 < Q → b + b⁻¹ = (Q : ℂ) →
      ∀ (α δ : X.Tet → Fin 3 → ℝ) (r : ℝ), 0 < r → ∀ G : ℂ → ℂ,
        DifferentiableOn ℂ G {z | |z.re| < r} →
        (∀ s : ℝ, |s| < r → ∃ β : X.Shape, β.angle = α + s • δ ∧ β.HasPartitionValue b (G s)) →
        ∀ N : X.Tet → ℝ, (∀ t, ∀ u x₀ : ℝ, ‖extWeight b Q (X.sign t) (α t 0 / π) (α t 2 / π) u x₀‖ ≤
          N t * (1 + |u|) ^ (-(X.decayExponent : ℝ))) →
        ∀ σ : ℝ, ‖G (σ * I)‖ ≤ B * (∏ t, N t) * (1 + |σ| * Q * ‖δ‖) ^ X.decayExponent *
          Real.exp (Q ^ 2 * (σ * shapeRate X α δ)) := by
  obtain ⟨B, hB0, hB⟩ := exists_gaussianDamping_bound_and_limit hX
  refine ⟨B, hB0, fun b Q hQ hb α δ r hr G hG hval N hN σ => ?_⟩
  have hline : ∀ s : ℝ, |s| < r → ∃ β : X.Shape, β.angle = α + s • δ := fun s hs =>
    (hval s hs).imp fun _ h => h.1
  set S : Set ℂ := {z | |z.re| < r}
  have hS : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  have hphase : ∀ (z : ℂ) (v : X.Face → ℝ), ∀ n ∈ X.silentSpace,
      complexIntegrand X b Q α δ z (v + n) =
        complexIntegrand X b Q α δ z v * exp ((X.phaseForm n v : ℝ) * I) := fun z v n hn =>
    complexIntegrand_add α δ z v (mem_silentSpace.1 hn).2.1
  set u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hu : Tendsto u atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n => by
      simp only [u, Set.mem_Ioi]; positivity⟩
  have hu0 : ∀ n, 0 < u n := fun n => by simp only [u]; positivity
  set F : ℕ → ℂ → ℂ := fun n z => ∫ x, complexIntegrand X b Q α δ z x * gaussianDamping (u n) x
    ∂X.constraintMeasure
  have hlim : ∀ z ∈ S, ∃ Z : ℂ, Tendsto (fun n => F n z) atTop (𝓝 Z) := fun z hz => by
    obtain ⟨ρ, K, hρ, h⟩ := exists_norm_complexIntegrand_le_nhds hQ hb hc hline hz
    obtain ⟨-, h0, h1, hK⟩ := h z (Metric.mem_ball_self hρ)
    obtain ⟨-, Z, hZ⟩ := hB _ K (continuous_complexIntegrand hQ hb h0 h1) (hphase z) hK
    exact ⟨Z, hZ.comp hu⟩
  choose! Z hZ using hlim
  have hbound : ∀ t ∈ S, ∃ ρ > 0, ∃ M : ℝ, ∀ n, ∀ s ∈ Metric.ball t ρ ∩ S, ‖F n s‖ ≤ M :=
    fun t ht => by
      obtain ⟨ρ, K, hρ, h⟩ := exists_norm_complexIntegrand_le_nhds hQ hb hc hline ht
      refine ⟨ρ, hρ, B * K, fun n s hs => ?_⟩
      obtain ⟨-, h0, h1, hK⟩ := h s hs.1
      exact (hB _ K (continuous_complexIntegrand hQ hb h0 h1) (hphase s) hK).1 _ (hu0 n)
  have hF : ∀ n, DifferentiableOn ℂ (F n) S := fun n t ht => by
    obtain ⟨ρ, K, hρ, h⟩ := exists_norm_complexIntegrand_le_nhds hQ hb hc hline ht
    refine (AndersenKashaev.differentiableAt_integral_of_dominated hρ
      (bound := fun x => |K| * gaussianDamping (u n) x) (fun z hz => ?_)
      ((integrable_gaussianDamping hX.1 (hu0 n)).const_mul _)
      fun x z hz => ?_).differentiableWithinAt
    · obtain ⟨-, h0, h1, -⟩ := h z hz
      exact ((continuous_complexIntegrand hQ hb h0 h1).mul (continuous_ofReal.comp
        (continuous_gaussianDamping _))).aestronglyMeasurable
    · obtain ⟨-, h0, h1, hK⟩ := h z hz
      refine ⟨(differentiableAt_complexIntegrand hQ hb h0 h1 x).mul_const _, ?_⟩
      have hg : 0 ≤ gaussianDamping (u n) x := (Real.exp_pos _).le
      rw [norm_mul, norm_real, Real.norm_of_nonneg hg]
      refine mul_le_mul_of_nonneg_right ((hK x).trans ?_) hg
      refine (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans
        (mul_le_of_le_one_right (abs_nonneg K) ?_)
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (X.decayForm x)])
        (by simp)
  have hZd := MeasurableRiemann.differentiableOn_of_tendsto_of_locally_bounded hS hF hbound hZ
  have hreal : ∀ s : ℝ, |s| < r → Z s = G s := fun s hs => by
    obtain ⟨β, hβ, -, -, -, hlim, -⟩ := hval s hs
    refine tendsto_nhds_unique (hZ s (by simpa [S] using hs)) ((hlim.comp hu).congr fun n => ?_)
    exact integral_congr_ae (.of_forall fun x => by
      simp only [complexIntegrand_ofReal hQ hb hβ])
  have heq : Set.EqOn Z G S := eqOn_strip hr hZd hG hreal
  have hσ : (σ * I : ℂ) ∈ S := by simpa [S] using hr
  have hσ0 : α + (σ * I : ℂ).re • δ = α := by simp
  obtain ⟨ρ, K, hρ, h⟩ := exists_norm_complexIntegrand_le_nhds hQ hb hc hline hσ
  obtain ⟨-, h0, h1, -⟩ := h _ (Metric.mem_ball_self hρ)
  rw [← heq hσ]
  refine le_of_tendsto (hZ _ hσ).norm (.of_forall fun n => ?_)
  refine ((hB _ (Real.exp (Q ^ 2 * (σ * shapeRate X α δ)) * (∏ t, N t) *
    (1 + |σ| * Q * ‖δ‖) ^ X.decayExponent) (continuous_complexIntegrand hQ hb h0 h1) (hphase _)
    fun x => ?_).1 _ (hu0 n)).trans (le_of_eq (by ring))
  rw [norm_decayForm_of_isClosed hc]
  have h := norm_complexIntegrand_le (b := b) hQ (α := α) (δ := δ) (z := σ * I) (N := N)
    (by rwa [hσ0]) x
  simpa [hσ0] using h

end FurtherProofs.CassonInequality

end
