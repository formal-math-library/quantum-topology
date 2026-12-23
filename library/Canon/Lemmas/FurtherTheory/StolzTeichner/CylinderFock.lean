import Canon.Lemmas.FurtherTheory.StolzTeichner.CircleFourier
import Canon.Lemmas.FurtherTheory.StolzTeichner.CylinderVacuum
import Canon.Lemmas.FurtherTheory.StolzTeichner.FockBasis
import Canon.Lemmas.FurtherTheory.StolzTeichner.FockOperators
import Canon.Lemmas.FurtherTheory.StolzTeichner.FockVacuum

/-!
# The Fock module of a cylinder

The Fock module of a cylinder over the point is a completed exterior algebra: the products of
different Fourier modes, applied to its vacuum, are a basis of a dense subspace.

## Main results

* `FurtherTheory.SuperCylinder.vacuum_ne_zero`: the vacuum is not zero.
* `FurtherTheory.SuperCylinder.linearIndependent_orderedProd`: the products of different Fourier
  modes, applied to the vacuum, are linearly independent.
* `FurtherTheory.SuperCylinder.dense_orderedProd`: their linear combinations are dense.
-/

open TopologicalSpace Set
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FurtherTheory

open CSManifold ModuleSheaf

namespace SuperCylinder

/-- The coefficients of spinors on the circle of length one are continuous functions on `ℝ ⧸ ℤ`. -/
theorem exists_addCircle :
    ∃ ρ : (circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).core.oddFunctions ⊤ →ₗ[ℂ]
        C(AddCircle (1 : ℝ), ℂ),
      @Continuous _ _ (((circle ⊤ 0).core.functionsTopology ⊤).induced Subtype.val) _ ρ ∧
        ∀ a (t : ℝ), HasCoefficient a.1 circleTheta (circlePoint t) (ρ a t) := by
  let θ : (circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).core.oddFunctions ⊤ :=
    ⟨circleTheta, parity_circleTheta⟩
  have hθ (y) : ∃ c ∈ (circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).atlas,
      (circle ⊤ 0).incl y ∈ c.domain ∧ ∃ r ≠ 0,
        HasCoefficient θ.1 ((circle ⊤ 0).incl.pullback c.domain c.coords.θ) y r := by
    obtain ⟨t, -, rfl⟩ := bijOn_circlePoint.surjOn (mem_univ y)
    obtain ⟨c, hc, ht⟩ := (circle ⊤ 0).exists_chart ((circle ⊤ 0).incl (circlePoint t))
    obtain ⟨v, -, -, h⟩ := exists_circlePoint hc ht
    exact ⟨c, hc, ht, 1, one_ne_zero, h _ _ (hasCoefficient_self (U := ⊤) trivial)⟩
  let κ : C(AddCircle (1 : ℝ), (circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).core.space) :=
    ⟨Function.Periodic.lift periodic_circlePoint, continuous_coinduced_dom.2 <|
      (continuous_cover.comp (continuous_const.prodMk Complex.continuous_ofReal)).subtype_mk _⟩
  let _ := ((circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).core.functionsTopology ⊤)
  exact (Collar.exists_coefficientMap isPoint_superDomain hθ).elim fun ρ hρ =>
    ⟨(ContinuousMap.compRightAlgHom ℂ ℂ κ).toLinearMap ∘ₗ ρ,
      (ContinuousMap.continuous_precomp κ).comp hρ.1, fun a t => hρ.2 a (circlePoint t)⟩

/-- The spinors on the circle of length one are represented by operators, and there is an operator
with which they commute up to multiplication of their Fourier coefficients by the powers of a
number. -/
theorem exists_isRepresentation_circle {q : ℂ} (hq : 1 ≤ ‖q‖) :
    ∃ (A : Type) (_ : CStarAlgebra A)
      (k : (circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).core.oddFunctions ⊤ →ₗ[ℂ] A) (w : A),
      w ≠ 0 ∧ (circle ⊤ 0).IsRepresentation k ∧ ∀ a b, (∀ f g : C(AddCircle (1 : ℝ), ℂ),
        (∀ t : ℝ, HasCoefficient a.1 circleTheta (circlePoint t) (f t)) →
          (∀ t : ℝ, HasCoefficient b.1 circleTheta (circlePoint t) (g t)) →
            ∀ n, fourierCoeff g n = q ^ n * fourierCoeff f n) → k a * w = w * k b := by
  obtain ⟨A, _, ψ, w, hw, hψ, hψw⟩ := exists_clifford_fourier hq
  let := ((circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).core.functionsTopology ⊤).induced
    (Subtype.val : (circle ⊤ 0).core.oddFunctions ⊤ → _)
  refine exists_addCircle.elim fun ρ hρ => ⟨A, _, ψ.toLinearMap ∘ₗ ρ, w, hw,
    ⟨ψ.continuous.comp hρ.1, fun a b z hz => (hψ _ _).trans (congrArg (· • 1) ?_)⟩,
      fun a b h => hψw _ _ (h _ _ (hρ.2 a) (hρ.2 b))⟩
  rw [hz.unique isPoint_superDomain (isPairing_circle (hρ.2 a) (hρ.2 b))]
  simpa [fourierCoeff] using fourierCoeff_eq_intervalIntegral (ρ a * ρ b) 0 0

/-- The spinors on the circle of length one are limits of linear combinations of the Fourier
modes. -/
theorem mem_closure_span_mode
    (a : (circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).core.oddFunctions ⊤) :
    a ∈ @closure _ (((circle ⊤ 0).core.functionsTopology ⊤).induced Subtype.val)
      (Submodule.span ℂ (range (mode (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0)) :
        Set ((circle ⊤ 0).core.oddFunctions ⊤)) := by
  let := (circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).core.functionsTopology ⊤
  refine (exists_tendsto_sum_mode a).elim fun c hc => mem_closure_of_tendsto (b := .atTop)
    (f := fun s : Finset ℤ => ∑ k ∈ s, c k • mode ⊤ 0 k) ?_ (.of_forall fun s => sum_mem fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  rw [nhds_induced, Filter.tendsto_comap_iff]
  exact hc.congr fun s => (map_sum (Submodule.subtype _) _ s).symm

variable {τ : EuclideanSpace ℝ (Fin 0) → ℂ}
  {hτ : ContDiffOn ℝ ∞ τ (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))}
  {h0 : ∀ s : (⊤ : Opens (EuclideanSpace ℝ (Fin 0))), 0 ≤ (τ s).im}

/-- The Fourier coefficients of the two boundary values of a harmonic spinor near the core of a
cylinder. -/
theorem fourierCoeff_boundary {U : Opens (cylinder 0 hτ h0).surface.total.space}
    (hU : (cylinder 0 hτ h0).core ⊆ U) {a} (ha : a ∈ harmonicSpinors (cylinder 0 hτ h0).surface U)
    {a₀ a₁ : (circle ⊤ 0).core.oddFunctions ⊤}
    (ha₀ : ((cylinder 0 hτ h0).incoming.comp (circle ⊤ 0).inclGerm).IsPullback a a₀.1)
    (ha₁ : ((cylinder 0 hτ h0).outgoing.comp (circle ⊤ 0).inclGerm).IsPullback a a₁.1)
    {f₀ f₁ : C(AddCircle (1 : ℝ), ℂ)}
    (h₀ : ∀ t : ℝ, HasCoefficient a₀.1 circleTheta (circlePoint t) (f₀ t))
    (h₁ : ∀ t : ℝ, HasCoefficient a₁.1 circleTheta (circlePoint t) (f₁ t)) (n : ℤ) :
    fourierCoeff f₀ n = wind (conj (τ 0)) ^ n * fourierCoeff f₁ n := by
  have hf (f : C(AddCircle (1 : ℝ), ℂ)) :
      fourierCoeff f n = ∫ t in (0 : ℝ)..1, f t * wind ((-n : ℤ) * t) := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, div_one, one_smul, zero_add]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [fourier_coe_apply, smul_eq_mul, mul_comm, wind]
    congr 2
    push_cast
    ring
  obtain ⟨hU₀, -⟩ := Collar.isPullback_comp_inclGerm.1 ha₀
  obtain ⟨hU₁, -⟩ := Collar.isPullback_comp_inclGerm.1 ha₁
  obtain ⟨_, hb₀⟩ := Collar.isPullback_comp_inclGerm.1 (isPullback_incoming hτ h0 (-n))
  obtain ⟨_, hb₁⟩ := Collar.isPullback_comp_inclGerm.1 (isPullback_outgoing hτ h0 (-n))
  have key := pairing_eq hU ha (restrict_mem_harmonicSpinors le_top (harmonicMode_mem ⊤ 0 (-n)))
    ha₀ ha₁ (b₀ := wind ((-n : ℤ) * conj (τ 0)) • mode ⊤ 0 (-n)) (b₁ := mode ⊤ 0 (-n))
    (Collar.isPullback_comp_inclGerm.2 ⟨hU₀, (Hom.onOpen_restrict' le_top hU₀ _).trans hb₀⟩)
    (Collar.isPullback_comp_inclGerm.2 ⟨hU₁, (Hom.onOpen_restrict' le_top hU₁ _).trans hb₁⟩)
    (isPairing_circle h₀ fun t => (hasCoefficient_mode (-n) t).smul _)
    (isPairing_circle h₁ (hasCoefficient_mode (-n)))
  have e : wind ((-n : ℤ) * conj (τ 0)) = (wind (conj (τ 0)) ^ n)⁻¹ := by
    rw [wind, wind, mul_left_comm, Complex.exp_int_mul, zpow_neg]
  simp only [mul_left_comm _ (wind ((-n : ℤ) * conj (τ 0))),
    intervalIntegral.integral_const_mul] at key
  rw [hf, hf, ← key, e, mul_inv_cancel_left₀ (zpow_ne_zero _ (wind_ne_zero _))]

variable {A₀ A₁ V : ModuleSheaf (superDomain 0 0 ⊤)} {m₀ : Bilinear A₀ A₀ A₀} {e₀ : A₀.sections ⊤}
  {j₀ : (circle ⊤ 0).core.oddFunctions ⊤ →ₗ[ℂ] A₀.sections ⊤} {m₁ : Bilinear A₁ A₁ A₁}
  {e₁ : A₁.sections ⊤} {j₁ : (circle ⊤ 0).core.oddFunctions ⊤ →ₗ[ℂ] A₁.sections ⊤}
  {l : Bilinear A₁ V V} {r : Bilinear V A₀ V}
  {v : ((cylinder 0 hτ h0).closedSpinors [⋀^Fin 0]→ₗ[ℂ] ℂ) →ₗ[ℂ] V.sections ⊤}

/-- The vacuum of a cylinder is not zero. -/
theorem vacuum_ne_zero (h : (cylinder 0 hτ h0).IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l r v) :
    v (.constOfIsEmpty ℂ _ _ 1) ≠ 0 := by
  have hq : 1 ≤ ‖wind (conj (τ 0))‖ := by
    rw [norm_wind, Complex.conj_im, mul_neg, neg_neg]
    exact Real.one_le_exp (mul_nonneg Real.two_pi_pos.le (h0 ⟨0, trivial⟩))
  exact (exists_isRepresentation_circle hq).elim fun A hA => hA.elim fun _ hA => hA.elim fun k hA =>
    hA.elim fun w hA => h.vacuum_ne_zero hA.2.1 hA.2.1 hA.1 fun _ _ h => h.elim fun _ h =>
      h.2.elim fun _ h' => hA.2.2 _ _ fun f g hf hg =>
        fourierCoeff_boundary h.1 h'.1 h'.2.2 h'.2.1 hg hf

/-- The products of different Fourier modes, in increasing order and applied to the vacuum of a
cylinder, are linearly independent. -/
theorem linearIndependent_orderedProd
    (h : (cylinder 0 hτ h0).IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l r v) :
    LinearIndependent ℂ fun s : Finset ℤ => CliffordAlgebra.orderedProd
      (fun n => l.app ⊤ (j₁ (mode ⊤ 0 n))) s (v (.constOfIsEmpty ℂ _ _ 1)) := by
  exact h.linearIndependent_orderedProd (vacuum_ne_zero h)
    (isVacuum_mode hτ h0 (h.2.2.2.2.1 _)) (σ := Neg.neg) fun i k => by
      simpa only [neg_add_eq_zero] using isPairing_mode (-i) k

/-- Linear combinations of the products of Fourier modes, applied to the vacuum of a cylinder, are
dense in its Fock module. -/
theorem dense_orderedProd (h : (cylinder 0 hτ h0).IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l r v) :
    Dense (Submodule.span ℂ (range fun s : Finset ℤ => CliffordAlgebra.orderedProd
      (fun n => l.app ⊤ (j₁ (mode ⊤ 0 n))) s (v (.constOfIsEmpty ℂ _ _ 1))) :
        Set (V.sections ⊤)) := by
  exact h.dense_orderedProd (fun i => wind_ne_zero _) (isVacuum_mode hτ h0 (h.2.2.2.2.1 _))
    mem_closure_span_mode mem_closure_span_mode

end SuperCylinder

end FurtherTheory

end
