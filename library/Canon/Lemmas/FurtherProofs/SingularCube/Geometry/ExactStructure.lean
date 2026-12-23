/-
Orbifold metrics and almost complex structures along a surface from a smooth structure that keeps
the equations of the surface.
-/
import Canon.Lemmas.InstantonFloer.SurfaceEquation
import Canon.Lemmas.InstantonFloer.TangentField
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Structures that keep the equations of a surface

A smooth field `J` of endomorphisms on `ℝ × S³` with square `-1` is an almost complex structure for
which the surface `S` is a complex curve, if near each point `S` has an equation `ζ` whose
differential is complex linear, `dζ ∘ J = i dζ`.  The sum of a smooth metric and a multiple of the
cone form `|dζ|² / (4 |ζ|)` is an orbifold metric along `S`.

## Main definitions and results

* `frameComponents`: the components of a vector in the frame.
* `isAlmostComplex_of_equation`: the almost complex structure.
* `surfaceConeForm`, `isOrbifoldMetricAlong_of_cone`: the orbifold metric.
-/

open Set Filter Topology SingularInstanton Matrix
open scoped Quaternion ContDiff RealInnerProductSpace ComplexConjugate

noncomputable section

namespace FurtherProofs.SingularCube

/-- The components in the frame `(∂/∂t, e₁, e₂, e₃)` of a vector at the point `x`. -/
def frameComponents (x : ℍ[ℝ]) (a : ℝ) (v : ℍ[ℝ]) : Fin 4 → ℝ :=
  vecCons a fun k => ⟪x * imUnit k, v⟫

/-- The components of the vector with given components. -/
theorem frameComponents_sum {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (c : Fin 4 → ℝ) :
    frameComponents x (c 0) (∑ k : Fin 3, c k.succ • (x * imUnit k)) = c := by
  ext μ
  refine Fin.cases rfl (fun k => ?_) μ
  rw [frameComponents, cons_val_succ, real_inner_comm]
  exact inner_sum_smul_mul_imUnit hx (fun k => c k.succ) k

/-- Components of sums. -/
theorem frameComponents_add (x : ℍ[ℝ]) (a b : ℝ) (v w : ℍ[ℝ]) :
    frameComponents x (a + b) (v + w) = frameComponents x a v + frameComponents x b w := by
  ext μ
  refine Fin.cases rfl (fun k => ?_) μ
  simp [frameComponents, inner_add_right]

/-- Components of multiples. -/
theorem frameComponents_smul (x : ℍ[ℝ]) (r a : ℝ) (v : ℍ[ℝ]) :
    frameComponents x (r * a) (r • v) = r • frameComponents x a v := by
  ext μ
  refine Fin.cases rfl (fun k => ?_) μ
  simp [frameComponents, inner_smul_right]

/-- Lifts of sums. -/
theorem liftVector_add (x : ℍ[ℝ]) (c d : Fin 4 → ℝ) (z w : ℂ) :
    liftVector x (c + d) (z + w) = liftVector x c z + liftVector x d w := by
  simp [liftVector, add_smul, Finset.sum_add_distrib]

/-- Lifts of multiples. -/
theorem liftVector_smul (x : ℍ[ℝ]) (r : ℝ) (c : Fin 4 → ℝ) (z : ℂ) :
    liftVector x (r • c) (r • z) = r • liftVector x c z := by
  simp [liftVector, Finset.smul_sum, smul_smul]

variable {S : Set (ℝ × ℍ[ℝ])} {J : Gram4}

/-- **Almost complex structures that keep the equations of the surface.** -/
theorem isAlmostComplex_of_equation (hS : ∀ p ∈ S, ‖p.2‖ = 1)
    (hJ : ∀ μ ν, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => J p.1 (‖p.2‖⁻¹ • p.2) μ ν) {p | p.2 ≠ 0})
    (hsq : ∀ t x, ‖x‖ = 1 → J t x * J t x = -1) (hpos : ∀ t x, ‖x‖ = 1 → IsPositive (J t x))
    (h : ∀ t₀ x₀, ‖x₀‖ = 1 → ∃ (U : Set (ℝ × ℍ[ℝ])) (ζ : ℝ → ℍ[ℝ] → ℂ), (t₀, x₀) ∈ U ∧
      IsSurfaceFunctionOn S U ζ ∧ ∀ t x, ‖x‖ = 1 → (t, x) ∈ U → ∀ c,
        surfaceDeriv ζ (t, x) ((J t x).mulVec c) = Complex.I * surfaceDeriv ζ (t, x) c) :
    IsAlmostComplex S J := by
  refine IsSurface.isAlmostComplex ⟨hS, fun t x hx => ?_⟩ hJ hsq hpos fun p hp => ?_
  · obtain ⟨U, ζ, hU, hζ, -⟩ := h t x hx
    exact ⟨U, ζ, hU, hζ⟩
  · obtain ⟨U, ζ, hU, hζ, h'⟩ := h p.1 p.2 (hS p hp)
    exact ⟨U, ζ, hU, hζ, fun c hc => (h' p.1 p.2 (hS p hp) hU c).trans (by rw [hc, mul_zero])⟩

/-- The differential of a function along the frame, by its coefficients. -/
theorem surfaceDeriv_eq_sum (ζ : ℝ → ℍ[ℝ] → ℂ) (p : ℝ × ℍ[ℝ]) (c : Fin 4 → ℝ) :
    surfaceDeriv ζ p c = ∑ μ, c μ • surfaceDeriv ζ p (Pi.single μ 1) := by
  have h (k : Fin 3) : surfaceDeriv ζ p (Pi.single k.succ 1) = frameDeriv k (ζ p.1) p.2 := by
    simp [surfaceDeriv, Pi.single_apply]
  rw [Fin.sum_univ_succ]
  simp_rw [h]
  simp [surfaceDeriv]

/-- The cone form `|dζ|² / (4 |ζ|)` of the function `ζ`. -/
def surfaceConeForm (ζ : ℝ → ℍ[ℝ] → ℂ) : Gram4 := fun t x => Matrix.of fun μ ν =>
  (surfaceDeriv ζ (t, x) (Pi.single μ 1) * conj (surfaceDeriv ζ (t, x) (Pi.single ν 1))).re /
    (4 * ‖ζ t x‖)

/-- The values of the cone form. -/
theorem sum_surfaceConeForm (ζ : ℝ → ℍ[ℝ] → ℂ) (t : ℝ) (x : ℍ[ℝ]) (c : Fin 4 → ℝ) :
    ∑ μ, ∑ ν, surfaceConeForm ζ t x μ ν * c μ * c ν =
      ‖surfaceDeriv ζ (t, x) c‖ ^ 2 / (4 * ‖ζ t x‖) := by
  have e : ((‖surfaceDeriv ζ (t, x) c‖ ^ 2 : ℝ) : ℂ) =
      surfaceDeriv ζ (t, x) c * conj (surfaceDeriv ζ (t, x) c) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have e1 : ‖surfaceDeriv ζ (t, x) c‖ ^ 2 = ∑ μ, ∑ ν, c μ * c ν *
      (surfaceDeriv ζ (t, x) (Pi.single μ 1) *
        conj (surfaceDeriv ζ (t, x) (Pi.single ν 1))).re := by
    have e2 := congrArg Complex.re e
    rw [Complex.ofReal_re] at e2
    rw [e2]
    simp_rw [surfaceDeriv_eq_sum ζ (t, x) c, map_sum, Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
    rw [mul_mul_mul_comm, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  rw [e1, Finset.sum_div]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [surfaceConeForm, Matrix.of_apply]
  ring

/-- The cone form is symmetric. -/
theorem isSymm_surfaceConeForm (ζ : ℝ → ℍ[ℝ] → ℂ) (t : ℝ) (x : ℍ[ℝ]) :
    (surfaceConeForm ζ t x).IsSymm := by
  ext μ ν
  simp only [surfaceConeForm, transpose_apply, Matrix.of_apply, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

/-- A surface has a smaller domain of its equation. -/
theorem _root_.SingularInstanton.IsSurfaceFunctionOn.inter {U V : Set (ℝ × ℍ[ℝ])}
    {ζ : ℝ → ℍ[ℝ] → ℂ} (h : IsSurfaceFunctionOn S U ζ) (hV : IsOpen V) :
    IsSurfaceFunctionOn S (U ∩ V) ζ :=
  ⟨h.1.inter hV, h.2.1.mono fun _ hp => ⟨hp.1, hp.2.1⟩, fun t x hx hp => h.2.2.1 t x hx hp.1,
    fun p hp => h.2.2.2 p ⟨hp.1, hp.2.1⟩⟩

/-- The composite with the projection to the sphere is smooth near the points of an open set. -/
theorem eventually_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (ℝ × ℍ[ℝ])} (hU : IsOpen U) {f : ℝ × ℍ[ℝ] → E} (hf : ContDiffOn ℝ ∞
      (fun p : ℝ × ℍ[ℝ] => f (p.1, ‖p.2‖⁻¹ • p.2)) {p | p.2 ≠ 0 ∧ (p.1, ‖p.2‖⁻¹ • p.2) ∈ U})
    {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (h : (t, x) ∈ U) :
    ∀ᶠ p in 𝓝 (t, x), ContDiffAt ℝ ∞ (fun p : ℝ × ℍ[ℝ] => f (p.1, ‖p.2‖⁻¹ • p.2)) p := by
  have h0 : IsOpen {p : ℝ × ℍ[ℝ] | p.2 ≠ 0} := isOpen_ne.preimage continuous_snd
  have hc : ContinuousOn (fun p : ℝ × ℍ[ℝ] => (p.1, ‖p.2‖⁻¹ • p.2)) {p | p.2 ≠ 0} :=
    continuousOn_fst.prodMk ((continuousOn_snd.norm.inv₀ fun p hp => norm_ne_zero_iff.2 hp).smul
      continuousOn_snd)
  have ho : IsOpen {p : ℝ × ℍ[ℝ] | p.2 ≠ 0 ∧ (p.1, ‖p.2‖⁻¹ • p.2) ∈ U} :=
    hc.isOpen_inter_preimage h0 hU
  have hx0 : x ≠ 0 := fun h0 => by simp [h0] at hx
  refine eventually_of_mem (ho.mem_nhds ⟨hx0, ?_⟩) fun p hp => hf.contDiffAt (ho.mem_nhds hp)
  simpa [hx] using h

/-- **Orbifold metrics** that are near each point the sum of a smooth metric and a multiple of the
cone form of an equation of the surface. -/
theorem isOrbifoldMetricAlong_of_cone {G : Gram4}
    (h : ∀ t₀ x₀, ‖x₀‖ = 1 → ∃ (U : Set (ℝ × ℍ[ℝ])) (ζ : ℝ → ℍ[ℝ] → ℂ) (M : Gram4)
      (κ : ℝ → ℍ[ℝ] → ℝ), (t₀, x₀) ∈ U ∧ IsSurfaceFunctionOn S U ζ ∧
      (∀ μ ν, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => M p.1 (‖p.2‖⁻¹ • p.2) μ ν)
        {p | p.2 ≠ 0 ∧ (p.1, ‖p.2‖⁻¹ • p.2) ∈ U}) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => κ p.1 (‖p.2‖⁻¹ • p.2))
        {p | p.2 ≠ 0 ∧ (p.1, ‖p.2‖⁻¹ • p.2) ∈ U} ∧
      ∀ t x, ‖x‖ = 1 → (t, x) ∈ U → (M t x).PosDef ∧ 0 ≤ κ t x ∧ ((t, x) ∈ S → 0 < κ t x) ∧
        ((t, x) ∉ S → G t x = M t x + κ t x • surfaceConeForm ζ t x)) :
    IsOrbifoldMetricAlong S G := by
  refine ⟨fun t x hx hS => ?_, fun t₀ x₀ hx₀ => ?_⟩
  · obtain ⟨U, ζ, M, κ, hU, _, _, _, hG⟩ := h t x hx
    obtain ⟨hM, _, _, e⟩ := hG t x hx hU
    rw [e hS]
    exact (isHermitian_iff_isSymm.1 hM.1).add ((isSymm_surfaceConeForm ζ t x).smul _)
  · obtain ⟨U, ζ, M, κ, hU, hζ, hM, hκ, hG⟩ := h t₀ x₀ hx₀
    have hM' (μ ν : Fin 4) := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt
      (eventually_contDiffAt (f := fun p => M p.1 p.2 μ ν) hζ.1 (hM μ ν) hx₀ hU)
    choose M' hM' hMe using hM'
    obtain ⟨κ', hκ', hκe⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt
      (eventually_contDiffAt (f := fun p => κ p.1 p.2) hζ.1 hκ hx₀ hU)
    obtain ⟨V, hVe, hV, hxV⟩ := eventually_nhds_iff.1
      ((eventually_all.2 fun μ => eventually_all.2 fun ν => hMe μ ν).and hκe)
    let C (q : (ℝ × ℍ[ℝ] × ℂ) × (ℝ × ℍ[ℝ] × ℂ)) : Fin 4 → ℝ :=
      frameComponents q.1.2.1 q.2.1 q.2.2.1
    let Q (q : (ℝ × ℍ[ℝ] × ℂ) × (ℝ × ℍ[ℝ] × ℂ)) : ℝ :=
      ∑ μ, ∑ ν, M' μ ν (q.1.1, q.1.2.1) * C q μ * C q ν + κ' (q.1.1, q.1.2.1) * ‖q.2.2.2‖ ^ 2
    have hval {t : ℝ} {x : ℍ[ℝ]} {w : ℂ} (hx : ‖x‖ = 1) (hV' : (t, x) ∈ V) (c : Fin 4 → ℝ)
        (z : ℂ) : Q ((t, x, w), liftVector x c z) =
          ∑ μ, ∑ ν, M t x μ ν * c μ * c ν + κ t x * ‖z‖ ^ 2 := by
      have e := hVe (t, x) hV'
      have e1 : C ((t, x, w), liftVector x c z) = c := frameComponents_sum hx c
      have e2 : (‖x‖⁻¹ • x) = x := by rw [hx, inv_one, one_smul]
      simp only [e2] at e
      simp only [Q, e1, e.1, e.2]
      rfl
    refine ⟨U ∩ V, ζ, Q, ⟨hU, hxV⟩, hζ.inter hV, ?_, fun p ξ r => ?_, ?_, ?_⟩
    · have hx : ContDiff ℝ ∞ fun q : (ℝ × ℍ[ℝ] × ℂ) × (ℝ × ℍ[ℝ] × ℂ) => q.1.2.1 := by fun_prop
      have hp : ContDiff ℝ ∞ fun q : (ℝ × ℍ[ℝ] × ℂ) × (ℝ × ℍ[ℝ] × ℂ) => (q.1.1, q.1.2.1) := by
        fun_prop
      have hC (μ : Fin 4) : ContDiff ℝ ∞ fun q => C q μ := by
        refine Fin.cases (contDiff_fst.comp contDiff_snd) (fun k => ?_) μ
        exact (hx.mul contDiff_const).inner ℝ (by fun_prop)
      refine (ContDiff.sum fun μ _ => ContDiff.sum fun ν _ =>
        (((hM' μ ν).comp hp).mul (hC μ)).mul (hC ν)).add ((hκ'.comp hp).mul ?_)
      exact ContDiff.norm_sq ℝ (by fun_prop)
    · have e : C (p, r • ξ) = r • C (p, ξ) := frameComponents_smul _ _ _ _
      have e1 : ‖(r • ξ).2.2‖ ^ 2 = r ^ 2 * ‖ξ.2.2‖ ^ 2 := by
        rw [Prod.smul_snd, Prod.smul_snd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      simp only [Q, e, e1, mul_add, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      congr 1
      · exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
      · ring
    · rintro t x w ⟨hx, ⟨hxU, hxV'⟩, hw⟩ hw0 c
      have hS : (t, x) ∉ S := fun hS => hw0 (by
        have e : w ^ 2 = 0 := hw.trans ((hζ.2.2.1 t x hx hxU).2 hS)
        exact pow_eq_zero_iff two_ne_zero |>.1 e)
      have hn : ‖ζ t x‖ = ‖w‖ ^ 2 := by rw [← norm_pow, hw]
      have hw1 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
      rw [hval hx hxV', (hG t x hx hxU).2.2.2 hS]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      congr 1
      have e := sum_surfaceConeForm ζ t x c
      rw [hn] at e
      have e1 : ‖surfaceDeriv ζ (t, x) c / (2 * w)‖ ^ 2 =
          ‖surfaceDeriv ζ (t, x) c‖ ^ 2 / (4 * ‖w‖ ^ 2) := by
        rw [norm_div, norm_mul, div_pow, mul_pow, Complex.norm_ofNat]
        norm_num
      rw [e1, ← e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν _ => by ring
    · rintro t x w ⟨hx, ⟨hxU, hxV'⟩, hw⟩ c z hz hne
      obtain ⟨hpd, hκ0, hκS, _⟩ := hG t x hx hxU
      rw [hval hx hxV']
      have e : ∑ μ, ∑ ν, M t x μ ν * c μ * c ν = star c ⬝ᵥ (M t x).mulVec c := by
        simp only [dotProduct, mulVec, Finset.mul_sum, star_trivial]
        exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
      rw [e]
      by_cases hc : c = 0
      · have hz0 : z ≠ 0 := hne.resolve_left (not_not.2 hc)
        have e1 : surfaceDeriv ζ (t, x) c = 0 := by simp [surfaceDeriv, hc]
        have hw0 : w = 0 := by
          rw [e1] at hz
          simpa [hz0] using hz
        have hS : (t, x) ∈ S := (hζ.2.2.1 t x hx hxU).1 (by rw [← hw, hw0]; simp)
        have := hκS hS
        have := norm_pos_iff.2 hz0
        rw [hc]
        simp only [mulVec_zero, dotProduct_zero, zero_add]
        positivity
      · exact add_pos_of_pos_of_nonneg (hpd.dotProduct_mulVec_pos hc) (by positivity)

end FurtherProofs.SingularCube
