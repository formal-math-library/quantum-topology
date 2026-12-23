import Canon.Gauge.KirkKlassen.NormalForm
import Canon.Lemmas.Gauge.KirkKlassen.TubeForms

/-!
# The normal form in a tube of a knot

The one-form `Gauge.tubeNormalForm T a b` of a tube `T` of a knot is given on the whole manifold.
Let `M` be a manifold with boundary that lies in it, with a collar of a boundary torus on which the
coordinates `x` and `y` are the angles of the tube, in turns, and the radius is between `1 / 2` and
`4 / 5`.  A connection on `M` is in normal form on that collar with the parameters `(-a, -b)`, in
the sense of `Gauge.Connection.IsInNormalForm`, exactly when it is there the pull-back of this form.
-/

open Set
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace Published2.Links.Gauge

open _root_.Gauge

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {K : Knot.Link (𝓡 3) Y 1} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- The coordinates in a tube of the point with the angles `x`, `y`, in turns, and the radius
`r`. -/
private noncomputable def tubePoint (u : (ℝ × ℝ) × ℝ) : ℝ × ℂ :=
  (-(2 * Real.pi * u.1.2), u.2 * Complex.exp (2 * Real.pi * u.1.1 * Complex.I))

private theorem hasFDerivAt_tubePoint (u : (ℝ × ℝ) × ℝ) :
    ∃ D : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ × ℂ, HasFDerivAt tubePoint D u ∧ ∀ v, D v =
      (-(2 * Real.pi * v.1.2), (v.2 + u.2 * (2 * Real.pi * v.1.1 * Complex.I)) *
        Complex.exp (2 * Real.pi * u.1.1 * Complex.I)) := by
  have h1 : HasFDerivAt (fun u : (ℝ × ℝ) × ℝ => (u.1.1 : ℂ))
      (Complex.ofRealCLM ∘L .fst ℝ ℝ ℝ ∘L .fst ℝ (ℝ × ℝ) ℝ) u :=
    (Complex.ofRealCLM ∘L .fst ℝ ℝ ℝ ∘L .fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun u : (ℝ × ℝ) × ℝ => (u.2 : ℂ))
      (Complex.ofRealCLM ∘L .snd ℝ (ℝ × ℝ) ℝ) u :=
    (Complex.ofRealCLM ∘L .snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt
  have h3 : HasFDerivAt (fun u : (ℝ × ℝ) × ℝ => u.1.2)
      (.snd ℝ ℝ ℝ ∘L .fst ℝ (ℝ × ℝ) ℝ) u :=
    (.snd ℝ ℝ ℝ ∘L .fst ℝ (ℝ × ℝ) ℝ : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ).hasFDerivAt
  refine ⟨_, ((h3.const_mul (2 * Real.pi)).neg).prodMk
    (h2.mul (((h1.const_mul (2 * Real.pi : ℂ)).mul_const Complex.I).cexp)), fun v => ?_⟩
  refine Prod.ext rfl ?_
  simp
  ring

variable [T2Space Y] [IsManifold (𝓡 3) ∞ Y]

/-- The form of a tube in the angles and the radius. -/
private theorem tubeNormalForm_tubePoint (T : Knot.Tube K) (a b : ℝ) {u : (ℝ × ℝ) × ℝ}
    (hu : u.2 ∈ Ico (1 / 2) (4 / 5)) (v : (ℝ × ℝ) × ℝ) :
    tubeNormalForm T a b (T 0 (tubePoint u)) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (tubePoint u)
        (-(2 * Real.pi * v.1.2), (v.2 + u.2 * (2 * Real.pi * v.1.1 * Complex.I)) *
          Complex.exp (2 * Real.pi * u.1.1 * Complex.I))] =
      (2 * Real.pi * Complex.I * (-a * v.1.1 + -b * v.1.2)) •
        Matrix.diagonal ![(1 : ℂ), -1] := by
  have hu0 : 0 < u.2 := lt_of_lt_of_le (by norm_num) hu.1
  have he : ‖Complex.exp (2 * Real.pi * u.1.1 * Complex.I)‖ = 1 := by
    rw [show 2 * Real.pi * (u.1.1 : ℂ) * Complex.I = ((2 * Real.pi * u.1.1 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hn : ‖(tubePoint u).2‖ = u.2 := by
    rw [tubePoint, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0.le, he, mul_one]
  have hw : turnWeight (Complex.normSq (tubePoint u).2) = 1 / u.2 ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, hn, turnWeight, Real.smoothTransition.one_of_one_le]
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [hu.1]
  have hi : (starRingEnd ℂ (tubePoint u).2 * ((v.2 + u.2 * (2 * Real.pi * v.1.1 * Complex.I)) *
      Complex.exp (2 * Real.pi * u.1.1 * Complex.I))).im = u.2 ^ 2 * (2 * Real.pi * v.1.1) := by
    rw [tubePoint, map_mul, Complex.conj_ofReal, mul_mul_mul_comm, mul_comm (starRingEnd ℂ _),
      Complex.mul_conj, Complex.normSq_eq_norm_sq, he]
    simp
    ring
  refine (tubeNormalForm_mfderiv T a b (hn.trans_lt hu.2) _).trans ?_
  rw [hw, hi, turnGenerator, ← Complex.coe_smul, smul_smul]
  congr 1
  have hu : (u.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu0.ne'
  push_cast
  field_simp
  ring

/-- The pull-back of the form of a tube to the coordinates of a collar. -/
private theorem pullback_tubeNormalForm_apply (T : Knot.Tube K) (a b : ℝ) {ι : M → Y}
    (hι : MDifferentiable (𝓡∂ 3) (𝓡 3) ι) {c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M}
    (hc : MDifferentiable (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (𝓡∂ 3) c) {ρ : Icc (0 : ℝ) 1 → ℝ}
    (hρ : MDifferentiable (𝓡∂ 1) 𝓘(ℝ, ℝ) ρ) (hρ' : ∀ r, ρ r ∈ Ico (1 / 2) (4 / 5))
    (h : ∀ p, ι (c p) = T 0 (tubePoint (p.1, ρ p.2))) (p : (ℝ × ℝ) × Icc (0 : ℝ) 1)
    (v : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 1)) :
    Manifold.pullback (𝓡∂ 3) (𝓡 3) ι (tubeNormalForm T a b) (c p)
        ![mfderiv (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (𝓡∂ 3) c p v] =
      (2 * Real.pi * Complex.I * (-a * v.1.1 + -b * v.1.2)) •
        Matrix.diagonal ![(1 : ℂ), -1] := by
  have hT : MDifferentiable 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) := by
    have h := (T.contMDiff 0).mdifferentiable (by simp)
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  obtain ⟨D, hD, hDv⟩ := hasFDerivAt_tubePoint (p.1, ρ p.2)
  have hf := hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡∂ 1) p
  have hg := (hρ p.2).hasMFDerivAt.comp p (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡∂ 1) p)
  have hfg : HasMFDerivAt (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, (ℝ × ℝ) × ℝ)
      (fun p : (ℝ × ℝ) × Icc (0 : ℝ) 1 => (p.1, ρ p.2)) p _ :=
    ⟨hf.1.prodMk hg.1, hf.2.prodMk hg.2⟩
  have h1 := (hT (tubePoint (p.1, ρ p.2))).hasMFDerivAt.comp p (hD.hasMFDerivAt.comp p hfg)
  have h2 := (hι (c p)).hasMFDerivAt.comp p (hc p).hasMFDerivAt
  rw [show ι ∘ c = T 0 ∘ tubePoint ∘ fun p => (p.1, ρ p.2) from funext h] at h2
  have h3 := congrArg
    (fun L : ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v)
    (hasMFDerivAt_unique h2 h1)
  have hpt : ∀ (y : Y) (w : EuclideanSpace ℝ (Fin 3)), ι (c p) = y →
      tubeNormalForm T a b (ι (c p)) ![w] = tubeNormalForm T a b y ![w] := by
    rintro _ w rfl
    rfl
  refine (congrArg (tubeNormalForm T a b (ι (c p)))
    (funext fun i => by rw [Subsingleton.elim i 0]; exact h3)).trans ((hpt _ _ (h p)).trans ?_)
  refine (congrArg (fun w : ℝ × ℂ => tubeNormalForm T a b (T 0 (tubePoint (p.1, ρ p.2)))
    ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (tubePoint (p.1, ρ p.2)) w]) (hDv _)).trans
    (tubeNormalForm_tubePoint T a b (hρ' p.2) _)

variable [IsManifold (𝓡∂ 3) ∞ M] {G : Submonoid (Matrix (Fin 2) (Fin 2) ℂ)}

/-- On a collar whose coordinates are the angles of a tube, in turns, and a function of the radius,
with the radius between `1 / 2` and `4 / 5`, a connection is in normal form with the parameters
`(-a, -b)` exactly when it is the pull-back of the form `tubeNormalForm T a b`. -/
theorem isInNormalForm_iff_pullback_tubeNormalForm (T : Knot.Tube K) (a b : ℝ)
    (A : Connection (𝓡∂ 3) M G) {ι : M → Y} (hι : MDifferentiable (𝓡∂ 3) (𝓡 3) ι)
    {c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M} (hc : IsTorusCollar (𝓡∂ 3) c) {ρ : Icc (0 : ℝ) 1 → ℝ}
    (hρ : MDifferentiable (𝓡∂ 1) 𝓘(ℝ, ℝ) ρ) (hρ' : ∀ r, ρ r ∈ Ico (1 / 2) (4 / 5))
    (h : ∀ x y r, ι (c ((x, y), r)) =
      T 0 (-(2 * Real.pi * y), ρ r * Complex.exp (2 * Real.pi * x * Complex.I))) :
    A.IsInNormalForm c (-a) (-b) ↔
      ∀ p, A (c p) = Manifold.pullback (𝓡∂ 3) (𝓡 3) ι (tubeNormalForm T a b) (c p) := by
  have key := pullback_tubeNormalForm_apply T a b hι (hc.1.mdifferentiable (by simp)) hρ hρ'
    fun p => h p.1.1 p.1.2 p.2
  refine ⟨fun hA p => ?_, fun hA => ⟨hc, fun p v => by rw [hA p]; exact key p v⟩⟩
  refine ContinuousAlternatingMap.ext fun w => ?_
  let D : ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (𝓡∂ 3) c p
  have hD : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D : ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))
      (by simp)).1 (hc.2.1 p)
  obtain ⟨v, hv⟩ := hD (w 0)
  rw [show w = ![mfderiv (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (𝓡∂ 3) c p v] from
    funext fun i => by rw [Subsingleton.elim i 0]; exact hv.symm]
  exact (hA.2 p v).trans (key p v).symm

end Published2.Links.Gauge
