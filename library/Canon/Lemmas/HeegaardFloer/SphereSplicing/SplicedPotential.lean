/-
The potential with which a map with a sphere spliced in is a splice.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.ReframePotential
import Canon.Lemmas.HeegaardFloer.SphereSplicing.Potentials
import Canon.Lemmas.HeegaardFloer.SphereSplicing.SphereSum
import Canon.Lemmas.HeegaardFloer.SphereSplicing.SpliceFrame

/-!
# The potential of a splice

Let the map of `r'` be that of `r` with a sphere spliced in at a node, and let a complex frame along
it continue that of `r`.  The potential which makes this frame holomorphic inside the disc, and is
that of `r` carried along by the change of frame outside, makes `r'` a splice.

## Main results

* `HeegaardFloer.SphereSplicing.holomorphicPotential_mul_eq`: the two potentials agree on the ring.
* `HeegaardFloer.SphereSplicing.exists_isSplice_of_map`: the representative is a splice.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open StripRep (distFrom)
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer.SphereSplicing

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ : Set X}
  {x y : X} {φ φ' : WhitneyClass Tα Tβ x y} {r r' : StripRep d X} {c : ℝ × ℝ} {ρ R ε σ : ℝ}
  {N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A frame along the map of a representative, in the coordinates of the latter. -/
theorem contDiffAt_coframe_mul (hr' : r'.IsOver φ') {g : ℝ × ℝ → X} {q : ℝ × ℝ}
    (hq : strip ∈ 𝓝 q) (hg : ∀ᶠ x in 𝓝 q, r'.map x = g x)
    (hN : ∀ w, g q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) w).source →
      ContDiffAt ℝ ∞ (fun q => chartDeriv w (g q) * N q) q) :
    ContDiffAt ℝ ∞ (fun q => r'.coframe q * N q) q := by
  have hqs := mem_of_mem_nhds hq
  have hgq := hg.self_of_nhds
  have hz : r'.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (r'.map q)).source := mem_extChartAt_source _
  obtain ⟨h1, h2⟩ := contDiffWithinAt_frameInChart hr' hqs hz
  have hu := frameInChart_inverse (hr'.2.1 q hqs) hz
  refine ((contDiffAt_inverse (h1.contDiffAt hq) hu).clm_mul
    (hN (r'.map q) (hgq ▸ hz))).congr_of_eventuallyEq ?_
  rw [nhdsWithin_eq_nhds.2 hq] at h2
  filter_upwards [hg, h2, hq] with x hx hxs hxq
  have hux := frameInChart_inverse (hr'.2.1 x hxq) hxs
  have h3 : r'.frameInChart (r'.map q) x * r'.coframe x = chartDeriv (r'.map q) (g x) := by
    rw [← hx]
    show chartDeriv (r'.map q) (r'.map x) * r'.frame x * r'.coframe x = _
    rw [mul_assoc, show r'.frame x * r'.coframe x = 1 from (hr'.2.1 x hxq).1, mul_one]
  rw [← h3, mul_assoc, ← mul_assoc, Ring.inverse_mul_cancel _ hux, one_mul]

/-- The derivative of the coordinate on the plane of the sphere. -/
theorem hasFDerivAt_zoom (c : ℝ × ℝ) (ε : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (zoom c ε) (ε⁻¹ • (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)) q := by
  refine (((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.sub_const
    (Complex.equivRealProd.symm c)).const_smul ε⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun x => ?_)
  show (Complex.equivRealProd.symm x - Complex.equivRealProd.symm c) / (ε : ℂ) =
    ε⁻¹ • (Complex.equivRealProd.symm x - Complex.equivRealProd.symm c)
  rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

/-- Composed with the coordinate on the plane. -/
theorem fderiv_comp_zoom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
    {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f (zoom c ε q)) :
    fderiv ℝ (fun x => f (zoom c ε x)) q (1, 0) = ε⁻¹ • fderiv ℝ f (zoom c ε q) 1 ∧
      fderiv ℝ (fun x => f (zoom c ε x)) q (0, 1) = ε⁻¹ • fderiv ℝ f (zoom c ε q) Complex.I := by
  have h : fderiv ℝ (fun x => f (zoom c ε x)) q = _ :=
    (hf.hasFDerivAt.comp q (hasFDerivAt_zoom c ε q)).fderiv
  have e1 : Complex.equivRealProdCLM.symm ((1 : ℝ), (0 : ℝ)) = 1 := by
    apply Complex.ext <;> simp
  have e2 : Complex.equivRealProdCLM.symm ((0 : ℝ), (1 : ℝ)) = Complex.I := by
    apply Complex.ext <;> simp
  constructor <;>
    simp only [h, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearEquiv.coe_coe, e1, e2,
      map_smul]

/-- The multiplication by a holomorphic function solves the equation. -/
theorem fderiv_firstScale_zoom [NeZero d] {P : ℂ → ℂ} {q : ℝ × ℝ}
    (hP : DifferentiableAt ℂ P (zoom c ε q)) :
    DifferentiableAt ℝ (fun x => firstScale d (P (zoom c ε x))) q ∧
      fderiv ℝ (fun x => firstScale d (P (zoom c ε x))) q (1, 0) +
        Gauge.mulI d * fderiv ℝ (fun x => firstScale d (P (zoom c ε x))) q (0, 1) = 0 := by
  have hP' : HasFDerivAt P ((fderiv ℂ P (zoom c ε q)).restrictScalars ℝ) (zoom c ε q) :=
    hP.hasFDerivAt.restrictScalars ℝ
  have hF : HasFDerivAt (fun w => firstScale d (P w))
      ((firstEntry d).comp ((fderiv ℂ P (zoom c ε q)).restrictScalars ℝ)) (zoom c ε q) :=
    ((firstEntry d).hasFDerivAt.comp (zoom c ε q) (hP'.sub_const 1)).const_add
      (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
  have hI : fderiv ℂ P (zoom c ε q) Complex.I = Complex.I * fderiv ℂ P (zoom c ε q) 1 := by
    conv_lhs => rw [← mul_one Complex.I, ← smul_eq_mul, map_smul, smul_eq_mul]
  obtain ⟨h1, h2⟩ := fderiv_comp_zoom (f := fun w => firstScale d (P w)) hF.differentiableAt
  refine ⟨(hF.comp q (hasFDerivAt_zoom c ε q)).differentiableAt, ?_⟩
  rw [h1, h2, hF.fderiv]
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  show ε⁻¹ • firstEntry d (fderiv ℂ P (zoom c ε q) 1) v k +
    Complex.I • ε⁻¹ • firstEntry d (fderiv ℂ P (zoom c ε q) Complex.I) v k = 0
  rw [hI]
  simp only [firstEntry_apply_val, Complex.real_smul, smul_eq_mul]
  split_ifs
  · linear_combination ((ε⁻¹ : ℝ) : ℂ) * fderiv ℂ P (zoom c ε q) 1 * v k * Complex.I_mul_I
  · simp

/-- The equation for a frame times a solution. -/
theorem derivative_mul_eq {A : Type*} [Ring A] {a c f e cs ct fs ft i : A} (he : e * c = 1)
    (hac : a * c = c * i) (hf : fs + i * ft = 0) :
    c * fs + cs * f + a * (c * ft + ct * f) = -(-((cs + a * ct) * e) * (c * f)) := by
  rw [neg_mul, neg_neg, mul_assoc _ e, ← mul_assoc e, he, one_mul, mul_add, ← mul_assoc a c, hac,
    eq_neg_of_add_eq_zero_left hf]
  noncomm_ring

/-- The potential of a frame is that of the frame times a solution, carried along. -/
theorem holomorphicPotential_mul_eq {A C F : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {q : ℝ × ℝ}
    (hC : DifferentiableAt ℝ C q) (hF : DifferentiableAt ℝ F q) (hCu : IsUnit (C q))
    (hAC : A q * C q = C q * Gauge.mulI d)
    (hFh : fderiv ℝ F q (1, 0) + Gauge.mulI d * fderiv ℝ F q (0, 1) = 0) :
    fderiv ℝ (fun x => C x * F x) q (1, 0) + A q * fderiv ℝ (fun x => C x * F x) q (0, 1) =
      -(holomorphicPotential A C q * (C q * F q)) := by
  have hd : ∀ v, fderiv ℝ (fun x => C x * F x) q v =
      C q * fderiv ℝ F q v + fderiv ℝ C q v * F q := fun v =>
    DFunLike.congr_fun (hC.hasFDerivAt.clm_comp hF.hasFDerivAt).fderiv v
  rw [hd, hd]
  exact derivative_mul_eq (Ring.inverse_mul_cancel _ hCu) hAC hFh

/-- A conjugate potential without a term of order zero. -/
theorem mul_sub_neg_mul_inverse {A : Type*} [Ring A] {g h p : A} (hg : IsUnit g) (hp : p = 0) :
    (g * p - -(h * g)) * Ring.inverse g = h := by
  rw [hp, mul_zero, zero_sub, neg_neg, mul_assoc, Ring.mul_inverse_cancel _ hg, mul_one]

/-- **A small sphere spliced in.**  A representative whose map is that of `r` with a sphere spliced
in is, with a suitable potential, a splice. -/
theorem exists_isSplice_of_map [NeZero d] {S : C(OnePoint ℂ, X)} {P : ℂ → ℂ} {R₁ : ℝ}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ) (hr' : r'.IsOver φ')
    (hc : IsNode J r c ρ) (hx₀ : ∀ z : ℂ, R₁ ≤ ‖z‖ → S z = r.map c) (hε : 0 < ε) (hσ : R₁ ≤ σ)
    (hσR : σ < R) (hR : R * ε < ρ) (hP : ∀ z, σ < ‖z‖ → P z ≠ 0 ∧ DifferentiableAt ℂ P z)
    (hN : ∀ q, distFrom c q < ρ → IsUnit (N q) ∧
      GLUB.flatPath J q.1 (S (zoom c ε q)) * N q = N q * Gauge.mulI d ∧
      ∀ w, S (zoom c ε q) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) w).source →
        ContDiffAt ℝ ∞ (fun q => chartDeriv w (S (zoom c ε q)) * N q) q)
    (hNP : ∀ q, σ * ε < distFrom c q → distFrom c q < ρ →
      N q * firstScale d (P (zoom c ε q)) = r.frame q)
    (hnear : ∀ q, distFrom c q < ρ → r'.map q = S (zoom c ε q))
    (hfar : ∀ q ∈ strip, ρ ≤ distFrom c q → r'.map q = r.map q) :
    ∃ B, (withPotential r' B).IsOver φ' ∧
      IsSplice J r (withPotential r' B) S P c ρ R ε fun q => r'.coframe q * N q := by
  classical
  have hi : ∀ q, distFrom c q ≤ ρ → q ∈ strip := fun q hq =>
    ⟨Ioo_subset_Icc_self (hc.interior q hq).1, mem_univ _⟩
  have hopen : ∀ q, distFrom c q < ρ → {q | distFrom c q < ρ} ∈ 𝓝 q := fun q hq =>
    (isOpen_lt (continuous_distFrom c) continuous_const).mem_nhds hq
  have hnhds : ∀ q, distFrom c q < ρ → strip ∈ 𝓝 q := fun q hq =>
    mem_of_superset (hopen q hq) fun x hx => hi x (le_of_lt hx)
  have hopen' : IsOpen {q | σ * ε < distFrom c q} :=
    isOpen_lt continuous_const (continuous_distFrom c)
  have hσε : σ * ε < ρ := (mul_lt_mul_of_pos_right hσR hε).trans hR
  have hz : ∀ q, σ * ε < distFrom c q → σ < ‖zoom c ε q‖ := fun q hq => by
    rwa [norm_zoom c q hε, lt_div_iff₀ hε]
  -- the maps agree off the sphere
  have hmap : ∀ q ∈ strip, σ * ε < distFrom c q → r'.map q = r.map q := fun q hq h => by
    rcases lt_or_ge (distFrom c q) ρ with hlt | hge
    · rw [hnear q hlt, hx₀ _ (hσ.trans (hz q h).le), hc.map_eq q hlt.le]
    · exact hfar q hq hge
  set A' := lead r' J with hA'd
  have hA' : ContDiffOn ℝ ∞ A' strip := ((hasUniformDerivBounds_coefficients hr' hJ).1.1 ()).of_le
    le_rfl
  set N' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q => r'.coframe q * N q with hN'
  set F : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q => firstScale d (P (zoom c ε q)) with hF
  set G := frameChange r r' 0 with hG
  have hGe : ∀ q, G q = r'.coframe q * r.frame q := fun q => by
    simp [hG, frameChange, ContinuousLinearMap.mul_def]
  have hN's : ∀ q, distFrom c q < ρ → ContDiffAt ℝ ∞ N' q := fun q hq =>
    contDiffAt_coframe_mul hr' (hnhds q hq) (g := fun q => S (zoom c ε q))
      (by filter_upwards [hopen q hq] with x hx using hnear x hx) (hN q hq).2.2
  have hco : ∀ q ∈ strip, IsUnit (r'.coframe q) := fun q hq =>
    ⟨⟨r'.coframe q, r'.frame q, (hr'.2.1 q hq).2, (hr'.2.1 q hq).1⟩, rfl⟩
  have hN'u : ∀ q, distFrom c q < ρ → IsUnit (N' q) := fun q hq =>
    (hco q (hi q hq.le)).mul (hN q hq).1
  have hN'J : ∀ q, distFrom c q < ρ → A' q * N' q = N' q * Gauge.mulI d := fun q hq => by
    have h1 : r'.frame q * r'.coframe q = 1 := (hr'.2.1 q (hi q hq.le)).1
    have h2 := (hN q hq).2.1
    rw [← hnear q hq] at h2
    show r'.coframe q * (GLUB.flatPath J q.1 (r'.map q) * r'.frame q) * (r'.coframe q * N q) = _
    rw [mul_assoc, mul_assoc, ← mul_assoc (r'.frame q), h1, one_mul, h2, ← mul_assoc]
  have hGN : ∀ q, σ * ε < distFrom c q → distFrom c q < ρ → G q = N' q * F q := fun q hq hqρ => by
    rw [hGe, ← hNP q hq hqρ, ← mul_assoc]
  have hGu : ∀ q ∈ strip, IsUnit (G q) := fun q hq => by
    rw [hGe]
    exact (hco q hq).mul ⟨⟨r.frame q, r.coframe q, (hr.2.1 q hq).1, (hr.2.1 q hq).2⟩, rfl⟩
  have hGs : ∀ q ∈ strip, σ * ε < distFrom c q → ContDiffWithinAt ℝ ∞ G strip q := fun q hq h =>
    contDiffWithinAt_frameChange hr hr' hq (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hopen'.mem_nhds h)]
        with x hx hx' using hmap x hx hx')
  -- the potential
  set K : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q => (G q * r.potential q -
    (fderivWithin ℝ G strip q (1, 0) + A' q * fderivWithin ℝ G strip q (0, 1))) *
      Ring.inverse (G q) with hK
  set B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    if distFrom c q < ρ then holomorphicPotential A' N' q else K q with hB
  have hBK : ∀ q ∈ strip, σ * ε < distFrom c q → B q = K q := fun q hq h => by
    by_cases hqρ : distFrom c q < ρ
    · obtain ⟨hF1, hF2⟩ := fderiv_firstScale_zoom (d := d) (hP _ (hz q h)).2
      have h1 := holomorphicPotential_mul_eq (A := A') ((hN's q hqρ).differentiableAt (by simp)) hF1
        (hN'u q hqρ) (hN'J q hqρ) hF2
      have h2 : G =ᶠ[𝓝 q] fun x => N' x * F x := by
        filter_upwards [hopen q hqρ, hopen'.mem_nhds h] with x hx hx' using hGN x hx' hx
      rw [← hGN q h hqρ] at h1
      have h3 : K q = (G q * r.potential q - -(holomorphicPotential A' N' q * G q)) *
          Ring.inverse (G q) := by
        simp only [hK]
        rw [fderivWithin_of_mem_nhds (hnhds q hqρ), h2.fderiv_eq, ← h1]
      rw [h3, mul_sub_neg_mul_inverse (hGu q hq) (hc.potential_eq q hqρ.le)]
      exact if_pos hqρ
    · exact if_neg hqρ
  have hBs : ContDiffOn ℝ ∞ B strip := fun q hq => by
    rcases lt_or_ge (distFrom c q) ρ with hqρ | hqρ
    · refine ((contDiffAt_holomorphicPotential (hA'.contDiffAt (hnhds q hqρ)) (hN's q hqρ)
        (hN'u q hqρ)).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hopen q hqρ] with x hx using if_pos hx
    · have h := hσε.trans_le hqρ
      have hd : ∀ v, ContDiffWithinAt ℝ ∞ (fun q => fderivWithin ℝ G strip q v) strip q := fun v =>
        ((hGs q hq h).fderivWithin_right uniqueDiffOn_strip le_rfl hq).clm_apply
          contDiffWithinAt_const
      refine (((((hGs q hq h).clm_mul (hr.2.2.2.1 q hq)).sub ((hd (1, 0)).add
        ((hA' q hq).clm_mul (hd (0, 1))))).clm_mul (contDiffWithinAt_inverse (hGs q hq h)
          (hGu q hq))).congr_of_eventuallyEq ?_ (hBK q hq h))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hopen'.mem_nhds h)]
        with x hx hx' using hBK x hx hx'
  have hlate : ∀ {τ : ℤˣ} {q : ℝ × ℝ}, |c.2| + ρ ≤ ((τ : ℤ) : ℝ) * q.2 → ρ ≤ distFrom c q :=
    fun {τ q} h => by
    have h1 : ((τ : ℤ) : ℝ) * q.2 ≤ |q.2| := by
      rcases Int.units_eq_one_or τ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
    have h2 := (dist_le_distFrom c q)
    have h3 : |q.2 - c.2| ≤ dist q c := by
      rw [← Real.dist_eq, Prod.dist_eq]
      exact le_max_right _ _
    have h4 := abs_sub_abs_le_abs_sub q.2 c.2
    linarith
  have hend : ∀ {z : X} {τ : ℤˣ}, r.HasEnd z τ → r'.HasEnd z τ → (withPotential r' B).HasEnd z τ :=
    fun {z τ} he he' => hasEnd_conjugate hJ hr hr' (M := G) (T := |c.2| + ρ) he he' fun q hq hqT =>
      ⟨hfar q hq (hlate hqT), hGe q, hBK q hq (hσε.trans_le (hlate hqT))⟩
  refine ⟨B, ⟨hr'.1, hr'.2.1, hr'.2.2.1, hBs, hr'.2.2.2.2.1, hend hr.2.2.2.2.2.1 hr'.2.2.2.2.2.1,
    hend hr.2.2.2.2.2.2 hr'.2.2.2.2.2.2⟩, ?_⟩
  exact {
    sphere_eq := fun z hz => hx₀ z ((hσ.trans hσR.le).trans hz)
    map_near := hnear
    map_far := hfar
    contDiffOn := fun q hq => (hN's q hq).contDiffWithinAt
    bijective := fun q hq => ContinuousLinearMap.isUnit_iff_bijective.1 (hN'u q hq)
    complexFrame := fun q hq w => DFunLike.congr_fun (hN'J q hq) w
    clutching := fun q hq hqρ w => by
      have h := hGN q ((mul_lt_mul_of_pos_right hσR hε).trans_le hq) hqρ
      rw [hGe] at h
      exact (DFunLike.congr_fun h w).symm
    operator_near := fun η hη q hq => by
      have hηd := (hη.differentiable (by simp)) (zoom c ε q)
      obtain ⟨h1, h2⟩ := fderiv_comp_zoom (c := c) (ε := ε) hηd
      have hηz : DifferentiableAt ℝ (fun x => η (zoom c ε x)) q :=
        (hηd.hasFDerivAt.comp q (hasFDerivAt_zoom c ε q)).differentiableAt
      have hd : ∀ v, fderivWithin ℝ (fun x => N' x (η (zoom c ε x))) strip q v =
          N' q (fderiv ℝ (fun x => η (zoom c ε x)) q v) + fderiv ℝ N' q v (η (zoom c ε q)) :=
        fun v => by
        rw [fderivWithin_of_mem_nhds (hnhds q hq)]
        exact DFunLike.congr_fun ((((hN's q hq).differentiableAt (by simp)).hasFDerivAt.clm_apply
          hηz.hasFDerivAt).fderiv) v
      have hBq : B q (N' q (η (zoom c ε q))) = -(fderiv ℝ N' q (1, 0) (η (zoom c ε q)) +
          A' q (fderiv ℝ N' q (0, 1) (η (zoom c ε q)))) := by
        rw [show B q = holomorphicPotential A' N' q from if_pos hq]
        have h3 := DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hN'u q hq)) (η (zoom c ε q))
        show -((fderiv ℝ N' q (1, 0) + A' q * fderiv ℝ N' q (0, 1)) (Ring.inverse (N' q)
          (N' q (η (zoom c ε q))))) = _
        rw [show Ring.inverse (N' q) (N' q (η (zoom c ε q))) = η (zoom c ε q) from h3]
        rfl
      have hAN : ∀ v, A' q (N' q v) = N' q (Complex.I • v) := fun v =>
        DFunLike.congr_fun (hN'J q hq) v
      rw [operator_eq_fieldOperator, fieldOperator_apply _ _ _ (hi q hq.le), hd, hd, h1, h2]
      show _ + A' q _ + B q _ = _
      rw [hBq, map_add, hAN, sphereOperator, map_add, smul_add, map_smul, smul_comm Complex.I ε⁻¹,
        map_smul]
      abel
    operator_far := fun ξ hξ q hq hqR => by
      have hqσ := (mul_lt_mul_of_pos_right hσR hε).trans hqR
      have hre : ∀ f : ℝ × ℝ → Fin d → ℂ, r.reframe (withPotential r' B) 0 f =
          fun x => G x (f x) := fun f => by
        funext x
        rw [hGe]
        simp [StripRep.reframe, withPotential, StripRep.coframe, ContinuousLinearMap.mul_def]
      have hd := fderivWithin_clm_apply (uniqueDiffOn_strip q hq)
        ((hGs q hq hqσ).differentiableWithinAt (by simp))
        ((hξ.1.2.1 q hq).differentiableWithinAt (by simp))
      have hAG : ∀ v, A' q (G q v) = G q (lead r J q v) := fun v => by
        have h := lead_mul_frameChange (c := 0) (J := J) hr hr' (by simpa using hmap q hq hqσ) hq
        simpa using DFunLike.congr_fun h v
      have hBq : B q (G q (ξ q)) = G q (r.potential q (ξ q)) -
          (fderivWithin ℝ G strip q (1, 0) (ξ q) +
            A' q (fderivWithin ℝ G strip q (0, 1) (ξ q))) := by
        rw [hBK q hq hqσ]
        have h3 := DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hGu q hq)) (ξ q)
        show (G q * r.potential q - (fderivWithin ℝ G strip q (1, 0) +
          A' q * fderivWithin ℝ G strip q (0, 1))) (Ring.inverse (G q) (G q (ξ q))) = _
        rw [show Ring.inverse (G q) (G q (ξ q)) = ξ q from h3]
        rfl
      rw [hre, hre, operator_eq_fieldOperator, operator_eq_fieldOperator,
        fieldOperator_apply _ _ _ hq]
      show _ + A' q _ + B q _ = G q (fieldOperator (lead r J) r.potential ξ q)
      rw [hBq, fieldOperator_apply _ _ _ hq, hd]
      show G q (fderivWithin ℝ ξ strip q (1, 0)) + fderivWithin ℝ G strip q (1, 0) (ξ q) +
        A' q (G q (fderivWithin ℝ ξ strip q (0, 1)) + fderivWithin ℝ G strip q (0, 1) (ξ q)) + _ = _
      rw [map_add, hAG, map_add, map_add]
      abel }

end HeegaardFloer.SphereSplicing
