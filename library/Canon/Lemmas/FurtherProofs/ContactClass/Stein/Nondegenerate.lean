/-
Generic combinations of peak functions with nondegenerate critical points.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.BoundaryPoint
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.ChartDerivative
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.GenericCombination

/-!
# Generic combinations with nondegenerate critical points

Off the walls of the charts the combinations of peak functions are holomorphic.  At each such point
two of the terms have independent differentials, so a small change of the coefficients makes the
critical points nondegenerate.

## Main definitions

* `FurtherProofs.ContactClass.Stein.complexDeriv f x`: the complex derivative on the model space.
* `FurtherProofs.ContactClass.Stein.offWalls A T`: the points off the walls.

## Main result

* `FurtherProofs.ContactClass.Stein.eventually_exists_nondegenerate`: the choice of coefficients.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter ContactOpenBook

noncomputable section

namespace FurtherProofs.ContactClass.Stein

/-- Two functionals with a nonzero determinant are independent. -/
theorem linearIndependent_of_det_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E →L[ℂ] ℂ} {v w : E} (h : f v * g w - f w * g v ≠ 0) :
    LinearIndependent ℂ ![f, g] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have hv : s * f v + t * g v = 0 := congr($hst v)
  have hw : s * f w + t * g w = 0 := congr($hst w)
  constructor
  · refine (mul_eq_zero.1 ?_).resolve_right h
    linear_combination g w * hv - g v * hw
  · refine (mul_eq_zero.1 ?_).resolve_right h
    linear_combination f v * hw - f w * hv

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V]

/-- The complex derivative of a function on a complex surface, on the model space. -/
def complexDeriv (f : V → ℂ) (x : V) : ℂ × ℂ →L[ℂ] ℂ :=
  mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) f x

/-- The complex derivative of a function given in a chart. -/
theorem exists_complexDeriv_eq {φ : OpenPartialHomeomorph V (ℂ × ℂ)}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ × ℂ) ω V) {x : V} (hx : x ∈ φ.source) :
    ∃ Λ : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ), ∀ {F : V → ℂ} {S : ℂ × ℂ → ℂ}, F =ᶠ[𝓝 x] S ∘ φ →
      DifferentiableAt ℂ S (φ x) → ∀ v, complexDeriv F x v = fderiv ℂ S (φ x) (Λ v) := by
  have he : φ.MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩
  refine ⟨he.mfderiv hx, fun {F S} h hS v => ?_⟩
  have h1 := (hS.mdifferentiableAt.hasMFDerivAt.comp x
    (he.mdifferentiableAt hx).hasMFDerivAt).mfderiv
  rw [complexDeriv, h.mfderiv_eq]
  refine (congr($h1 v) :).trans ?_
  rw [mfderiv_eq_fderiv]
  rfl

variable {ρ : V → ℝ} {c : ℝ} {A : PotentialAtlas ρ c} {N : Finset (ℂ × ℂ)} {R T : ℝ} {x : V}

/-- Two of the three terms at a point of the net have independent differentials. -/
theorem exists_linearIndependent_basicTerm (hR : R ≠ 0) (hT : 0 ≤ T) {i : Fin A.card} (a : N)
    (hx : x ∈ (A.chart i).source) (hx1 : ‖A.chart i x‖ ≤ 1) :
    ∃ m m' : Fin 3, LinearIndependent ℂ ![complexDeriv (basicTerm A R T (i, a) (Pi.single m 1)) x,
      complexDeriv (basicTerm A R T (i, a) (Pi.single m' 1)) x] := by
  obtain ⟨Λ, hΛ⟩ := exists_complexDeriv_eq (A.mem_maximalAtlas i) hx
  set b := A.chart i x with hb
  have hb4 : sqNorm b < 4 := (sqNorm_le b).trans_lt (by nlinarith [norm_nonneg b])
  set P : ℂ × ℂ → ℂ := peak (R ^ 2) (A.convexPart i) (A.pot i) a with hP
  have hPd : Differentiable ℂ P := differentiable_peak (A.differentiable_pot i) _
  have hP0 : P b ≠ 0 := Complex.exp_ne_zero _
  have key : ∀ (q : Fin 3 → ℂ) (v : ℂ × ℂ),
      complexDeriv (basicTerm A R T (i, a) q) x (Λ.symm v) =
        P b * (R * (q 1 * v.1 + q 2 * v.2)) +
          (q 0 + R * (q 1 * (b.1 - a.1.1) + q 2 * (b.2 - a.1.2))) * fderiv ℂ P b v := fun q v => by
    have h1 : HasFDerivAt (fun b : ℂ × ℂ => q 1 * (b.1 - a.1.1) + q 2 * (b.2 - a.1.2))
        (q 1 • ContinuousLinearMap.fst ℂ ℂ ℂ + q 2 • ContinuousLinearMap.snd ℂ ℂ ℂ) b :=
      ((hasFDerivAt_fst.sub_const _).const_mul (q 1)).add
        ((hasFDerivAt_snd.sub_const _).const_mul (q 2))
    have h2 : HasFDerivAt (peakTerm R (A.convexPart i) (A.pot i) a q) _ b :=
      hPd.differentiableAt.hasFDerivAt.mul ((h1.const_mul (R : ℂ)).const_add (q 0))
    rw [hΛ (F := basicTerm A R T (i, a) q) (spread_eventuallyEq hT hx hb4) h2.differentiableAt,
      Λ.apply_symm_apply, h2.fderiv]
    simp [mul_add]
  by_contra! h
  have h' : ∀ m m' : Fin 3, _ := fun m m' => not_not.1 (mt (linearIndependent_of_det_ne_zero
    (v := Λ.symm (1, 0)) (w := Λ.symm (0, 1))) (h m m'))
  have h01 := h' 0 1
  have h02 := h' 0 2
  have h12 := h' 1 2
  simp only [key] at h01 h02 h12
  have hPR : P b * (R : ℂ) ≠ 0 := mul_ne_zero hP0 (Complex.ofReal_ne_zero.2 hR)
  simp only [ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, mul_one, Fin.reduceEq,
    mul_zero, add_zero, Pi.single_eq_same, zero_mul, one_mul, zero_add, zero_ne_one] at h01 h02 h12
  have h1 : fderiv ℂ P b (0, 1) = 0 := (mul_eq_zero.1 (by linear_combination -h01)).resolve_left hPR
  have h2 : fderiv ℂ P b (1, 0) = 0 := (mul_eq_zero.1 (by linear_combination h02)).resolve_left hPR
  rw [h1, h2] at h12
  exact hPR (by simpa using h12)

/-- Where a function is holomorphic with a derivative that is not zero, it is regular. -/
theorem surjective_mfderiv_of_complexDeriv_ne_zero {F : V → ℂ}
    (hF : MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) F x) (h : complexDeriv F x ≠ 0) :
    Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F x) ∧
      Function.Surjective (mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) F x) := by
  have h1 : Function.Surjective (complexDeriv F x) :=
    LinearMap.surjective (f := (complexDeriv F x).toLinearMap) fun h0 =>
      h (ContinuousLinearMap.coe_injective h0)
  refine ⟨?_, h1⟩
  rw [(hasMFDerivAt_restrictScalars hF.hasMFDerivAt).mfderiv]
  exact h1

/-- Conversely, a regular point is no zero of the complex derivative. -/
theorem complexDeriv_ne_zero_of_surjective_mfderiv {F : V → ℂ}
    (hF : MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) F x)
    (h : Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F x)) : complexDeriv F x ≠ 0 := by
  intro h0
  rw [(hasMFDerivAt_restrictScalars hF.hasMFDerivAt).mfderiv] at h
  obtain ⟨v, hv⟩ := h (1 : ℂ)
  have h1 : complexDeriv F x v = 1 := hv
  rw [h0] at h1
  exact zero_ne_one h1

variable (A) in
/-- The points of the domain off the walls of the charts. -/
def offWalls (T : ℝ) : Set V :=
  {x | ρ x ≤ c ∧ ∀ j, x ∈ (A.chart j).source → 2 / T ≤ |sqNorm (A.chart j x) - 4|}

/-- The set of these points is compact. -/
theorem isCompact_offWalls (hρ : IsCompact {x | ρ x ≤ c}) : IsCompact (offWalls A T) := by
  have h : offWalls A T = {x | ρ x ≤ c} ∩ ⋂ j, {x | x ∈ (A.chart j).source ∧
      |sqNorm (A.chart j x) - 4| < 2 / T}ᶜ := by
    ext x
    simp [offWalls]
  rw [h]
  refine hρ.inter_right (isClosed_iInter fun j => isClosed_compl_iff.2 ?_)
  have h1 : IsOpen {b : ℂ × ℂ | |sqNorm b - 4| < 2 / T} :=
    isOpen_lt (contDiff_sqNorm.continuous.sub continuous_const).abs continuous_const
  exact (A.chart j).isOpen_inter_preimage h1

/-- The terms are holomorphic off the walls. -/
theorem eventually_mdifferentiableAt_basicTerm [T2Space V] (hT : 1 ≤ T) (hx : x ∈ offWalls A T)
    (p : Fin A.card × N) (q : Fin 3 → ℂ) :
    ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) (basicTerm A R T p q) y := by
  refine eventually_mdifferentiableAt_spread (A.mem_maximalAtlas p.1) (A.subset_target p.1) hT
    (differentiable_peakTerm (A.differentiable_pot p.1) R q) fun h => ?_
  have h1 := hx.2 p.1 h
  have hT0 : 0 < 1 / T := by positivity
  have h2 : 2 / T = 1 / T + 1 / T := by ring
  rcases le_abs.1 h1 with h3 | h3
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

variable (A) in
/-- **Generic functions with nondegenerate critical points.** -/
theorem eventually_exists_nondegenerate [T2Space V] [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V]
    (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ) (hcomp : IsCompact {x | ρ x ≤ c}) :
    ∀ᶠ ℓ : ℕ in atTop, ∃ F : V → ℂ, IsGeneric A ℓ F ∧ ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ F ∧
      ∀ x ∈ offWalls A (ℓ ^ 320), (∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) F y) ∧
        (complexDeriv F x = 0 → ∀ v : ℂ × ℂ, v ≠ 0 → ∃ w : ℂ × ℂ,
          fderiv ℂ (fderiv ℂ (F ∘ (chartAt (ℂ × ℂ) x).symm)) (chartAt (ℂ × ℂ) x x) v w ≠ 0) := by
  filter_upwards [eventually_exists_isGeneric A hρ, eventually_ge_atTop 1] with ℓ ⟨N, hN, q, hq⟩ hℓ
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hR0 : (ℓ : ℝ) ^ 40 ≠ 0 := by positivity
  have hT1 : 1 ≤ (ℓ : ℝ) ^ 320 := one_le_pow₀ hℓ1
  let B : (Fin A.card × N) × Fin 3 → V → ℂ := fun i =>
    basicTerm A (ℓ ^ 40) (ℓ ^ 320) i.1 (Pi.single i.2 1)
  have hcomb : ∀ c' : (Fin A.card × N) × Fin 3 → ℂ,
      combination A (ℓ ^ 40) (ℓ ^ 320) (fun p m => c' (p, m)) = fun y => ∑ i, c' i * B i y := by
    intro c'
    funext y
    rw [combination_eq_sum, Fintype.sum_prod_type fun i => c' i * B i y]
    exact Finset.sum_congr rfl fun p _ => basicTerm_eq_sum (A := A) p _
  have hcont : Continuous fun (c' : (Fin A.card × N) × Fin 3 → ℂ) (p : Fin A.card × N)
      (m : Fin 3) => c' (p, m) := by fun_prop
  have hhol : ∀ i, ∀ x ∈ offWalls A (ℓ ^ 320),
      ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) (B i) y :=
    fun i x hx => eventually_mdifferentiableAt_basicTerm hT1 hx i.1 _
  obtain ⟨ε, hε, hεq⟩ := Metric.eventually_nhds_iff.1
    ((hcont.tendsto fun i => q i.1 i.2).eventually hq)
  obtain ⟨c', hc', hnd⟩ := exists_nondegenerate_combination (V := V)
    (isCompact_offWalls (A := A) (T := ℓ ^ 320) hcomp) hhol (fun x hx => by
      obtain ⟨i, hi, hi1⟩ := A.exists_mem x hx.1
      obtain ⟨a, ha, -⟩ := hN.exists_near 0 (by simp)
      obtain ⟨m, m', hm⟩ := exists_linearIndependent_basicTerm (A := A) (T := ℓ ^ 320) hR0
        (zero_le_one.trans hT1) ⟨a, ha⟩ hi hi1
      exact ⟨((i, ⟨a, ha⟩), m), ((i, ⟨a, ha⟩), m'), hm⟩) (fun i => q i.1 i.2) hε
  have hF := hεq (y := c') (by rwa [dist_eq_norm])
  rw [hcomb] at hF
  refine ⟨_, hF, hcomb c' ▸ contMDiff_combination hT1 _, fun x hx => ⟨?_, hnd x hx⟩⟩
  filter_upwards [eventually_all.2 fun i => hhol i x hx] with y hy
  have h1 := MDifferentiableAt.sum (t := Finset.univ) fun i _ => (hy i).const_smul (c' i)
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  simp

end FurtherProofs.ContactClass.Stein
