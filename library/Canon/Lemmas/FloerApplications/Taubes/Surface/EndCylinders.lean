/-
The ends of a punctured surface are cylinders over the circle of length one.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.CircularEnds
import Canon.Lemmas.FloerApplications.Taubes.Surface.Coordinates
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Manifold.SphereBall

/-!
# The cylinders at the punctures

Far out, the end of a punctured surface at a puncture is a half of the cylinder over the circle of
length one, and the frame of the cylinder is the vector field of the surface, up to full turns.

## Main definition

* `FarFloer.Taubes.circularPoint ζ`: the point of the cylinder with the coordinate `ζ`.

## Main results

* `FarFloer.Taubes.isLocalDiffeomorphAt_endMap`: coordinates of ends are local diffeomorphisms.
* `FarFloer.Taubes.exists_circularCylinder`: the cylinder.
-/

universe u

open Complex EmbeddedContact Manifold Set
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace FarFloer.Taubes

/-- The point of the cylinder over the circle of length one with the coordinate `ζ = s + i t`. -/
def circularPoint (ζ : ℂ) : ℝ × Circle := (ζ.re, Circle.exp (2 * Real.pi * ζ.im))

theorem isLocalDiffeomorph_circularPoint :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ circularPoint := by
  let Φ : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯ ℝ × ℝ :=
    { toEquiv := equivRealProd
      contMDiff_toFun := reCLM.contMDiff.prodMk imCLM.contMDiff
      contMDiff_invFun := equivRealProdCLM.symm.contDiff.contMDiff.comp
        (contMDiff_fst.prodMk_space contMDiff_snd) }
  intro ζ
  exact IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (𝓡 1)) (ℝ × Circle) (Φ.isLocalDiffeomorph ζ)
    ((IsLocalDiffeomorph.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
      (isLocalDiffeomorph_circleExp_mul Real.two_pi_pos.ne')) (Φ ζ))

/-- The frame of the cylinder in this coordinate. -/
theorem mfderiv_circularPoint (ζ : ℂ) (i : Fin 2) :
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 1)) circularPoint ζ (![1, I] i : ℂ) =
      circleMetric.cylinder.frame i (circularPoint ζ) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun ζ : ℂ => 2 * Real.pi * ζ.im) ζ
      ((2 * Real.pi) • imCLM) := ((2 * Real.pi) • imCLM).hasMFDerivAt
  have h2 := ((reCLM.hasMFDerivAt (x := ζ)).prodMk
    ((mdifferentiableAt_circleExp (2 * Real.pi * ζ.im)).hasMFDerivAt.comp ζ h1)).mfderiv
  refine (congrArg (fun L : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 1) => L (![1, I] i)) h2).trans ?_
  have h3 (w : ℂ) := mfderiv_circleExp_apply (2 * Real.pi * ζ.im) (2 * Real.pi * w.im)
  fin_cases i
  · refine Prod.ext one_re ((h3 1).trans ?_)
    rw [one_im, mul_zero, zero_smul]
    rfl
  · refine Prod.ext I_re ((h3 I).trans ?_)
    rw [I_im, mul_one, ← circleRotationField_circleExp]
    rfl

/-- Points of the cylinder have one coordinate up to integral multiples of `i`. -/
theorem circularPoint_eq_iff {ζ ζ' : ℂ} :
    circularPoint ζ = circularPoint ζ' ↔ ∃ n : ℤ, ζ = ζ' + n * I := by
  simp only [circularPoint, Prod.mk.injEq, Circle.exp_eq_exp, ← exists_and_left]
  refine exists_congr fun n => ?_
  have h1 : 2 * Real.pi * ζ.im = 2 * Real.pi * ζ'.im + n * (2 * Real.pi) ↔ ζ.im = ζ'.im + n := by
    rw [mul_comm (n : ℝ), ← mul_add, mul_right_inj' Real.two_pi_pos.ne']
  rw [h1, Complex.ext_iff]
  simp

theorem circularPoint_surjective : Function.Surjective circularPoint := fun q =>
  ⟨⟨q.1, arg q.2 / (2 * Real.pi)⟩, Prod.ext rfl ((congrArg Circle.exp
    (mul_div_cancel₀ _ Real.two_pi_pos.ne')).trans (Circle.exp_arg q.2))⟩

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {p : v.Domain} {s : ℤˣ} {ζ : ℂ}

/-- The coordinate of an end is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_endMap [IsManifold 𝓘(ℂ) ω v.Domain]
    (h : chartAt ℂ p p + exp (-(2 * Real.pi * (s : ℤ) * ζ)) ∈ (chartAt ℂ p).target) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (endMap v p s) ζ := by
  have hc : (2 * Real.pi * (s : ℤ) : ℂ) ≠ 0 := by simp
  have h1 : HasDerivAt (fun ζ => chartAt ℂ p p + exp (-(2 * Real.pi * (s : ℤ) * ζ)))
      (-(2 * Real.pi * (s : ℤ)) * exp (-(2 * Real.pi * (s : ℤ) * ζ))) ζ :=
    ((((hasDerivAt_id ζ).const_mul (2 * Real.pi * (s : ℤ) : ℂ)).fun_neg.cexp).const_add
      _).congr_deriv (by simp; ring)
  rw [show endMap v p s = (chartAt ℂ p).symm ∘ fun ζ => chartAt ℂ p p +
    exp (-(2 * Real.pi * (s : ℤ) * ζ)) from funext (endMap_eq v p s)]
  exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) v.Domain
    (isLocalDiffeomorphAt_of_analyticAt (by fun_prop)
      (h1.deriv.trans_ne (mul_ne_zero (neg_ne_zero.2 hc) (exp_ne_zero _))))
    (isLocalDiffeomorphAt_chart_symm (IsManifold.chart_mem_maximalAtlas p) h)

/-- Points of an end have one coordinate up to integral multiples of `i`. -/
theorem endMap_eq_endMap_iff {ζ' : ℂ}
    (h : chartAt ℂ p p + exp (-(2 * Real.pi * (s : ℤ) * ζ)) ∈ (chartAt ℂ p).target)
    (h' : chartAt ℂ p p + exp (-(2 * Real.pi * (s : ℤ) * ζ')) ∈ (chartAt ℂ p).target) :
    endMap v p s ζ = endMap v p s ζ' ↔ ∃ n : ℤ, ζ = ζ' + n * I := by
  refine ⟨fun h0 => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := exists_endCoordinate_endMap h
    obtain ⟨m, hm⟩ := exists_endCoordinate_endMap h'
    rw [h0, hm] at hn
    exact ⟨n - m, by push_cast; linear_combination -hn⟩
  · rintro ⟨n, rfl⟩
    exact Function.Periodic.int_mul (endMap_add_I v p s) n _

/-- The derivative of a coordinate. -/
theorem IsCoordinate.mfderiv_eq {Ψ : ℂ → v.Domain} {b : ℂ → ℂ} {Ω : Set ℂ}
    (h : IsCoordinate v X Ψ b Ω) (hζ : ζ ∈ Ω) (i : Fin 2) :
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ ζ) (![1, I] i) =
      ![1, I] i * (conj (b ζ) * X (Ψ ζ)) := by
  set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ ζ
  have h1 : D 1 + I * D I = b ζ * (X (Ψ ζ) + I * (I * X (Ψ ζ))) := h.apply_deriv hζ (.id ℝ ℂ)
  have h2 : conj (D 1) + I * conj (D I) = b ζ * (conj (X (Ψ ζ)) + I * conj (I * X (Ψ ζ))) :=
    h.apply_deriv hζ conjCLE
  have h3 : D I = I * D 1 := by
    linear_combination -I * h1 + (D I - b ζ * I * X (Ψ ζ)) * I_sq
  rw [h3, map_mul, map_mul, conj_I] at h2
  have h4 : conj (D 1) = b ζ * conj (X (Ψ ζ)) := by
    linear_combination h2 / 2 + (conj (D 1) - b ζ * conj (X (Ψ ζ))) / 2 * I_sq
  have h5 : D 1 = conj (b ζ) * X (Ψ ζ) := by
    rw [← conj_conj (D 1), h4, map_mul, conj_conj]
  fin_cases i
  · exact h5.trans (one_mul _).symm
  · exact h3.trans (congrArg (I * ·) h5)

/-- **Cylinders in a surface** are given by maps `Ψ` with the period `i`. -/
theorem exists_openPartialHomeomorph_of_circularPoint [T1Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] {S : Set ℝ} (hS : IsOpen S) (hS' : S.Nonempty) {Ψ : ℂ → v.Domain}
    (hv : ∀ ζ, ζ.re ∈ S → Ψ ζ ∈ v.interior)
    (hΨ : ∀ ζ, ζ.re ∈ S → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ψ ζ)
    (h : ∀ ζ ζ', ζ.re ∈ S → ζ'.re ∈ S → (Ψ ζ = Ψ ζ' ↔ ∃ n : ℤ, ζ = ζ' + n * I)) :
    ∃ j : OpenPartialHomeomorph (ℝ × Circle) (surface v), (∀ q, q ∈ j.source ↔ q.1 ∈ S) ∧
      (∀ ζ : ℂ, ζ.re ∈ S → (j (circularPoint ζ) : v.Domain) = Ψ ζ) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ j j.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ j.symm j.target ∧
      ∀ i, ∀ ζ : ℂ, ζ.re ∈ S → mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) j (circularPoint ζ)
        (circleMetric.cylinder.frame i (circularPoint ζ)) =
          (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ ζ) (![1, I] i) := by
  obtain ⟨s, hs⟩ := hS'
  have hne : Nonempty (surface v) := ⟨⟨_, hv s hs⟩⟩
  have h3 (q : ℝ × Circle) : q.1 ∈ S → ∃ z : surface v, ∀ ζ, circularPoint ζ = q →
      (z : v.Domain) = Ψ ζ := fun hq => by
    obtain ⟨ζ, rfl⟩ := circularPoint_surjective q
    refine ⟨⟨_, hv ζ hq⟩, fun ζ' h' => ((h ζ' ζ ?_ hq).2 (circularPoint_eq_iff.1 h')).symm⟩
    exact mem_of_eq_of_mem (congrArg Prod.fst h') hq
  choose! J hJ using h3
  have h4 : IsOpen {q : ℝ × Circle | q.1 ∈ S} := hS.preimage continuous_fst
  have h5 : InjOn J {q : ℝ × Circle | q.1 ∈ S} := fun q hq q' hq' h5 => by
    obtain ⟨ζ, rfl⟩ := circularPoint_surjective q
    obtain ⟨ζ', rfl⟩ := circularPoint_surjective q'
    exact circularPoint_eq_iff.2 ((h ζ ζ' hq hq').1
      ((hJ _ hq ζ rfl).symm.trans ((congrArg Subtype.val h5).trans (hJ _ hq' ζ' rfl))))
  have h6 {ζ : ℂ} (hζ : ζ.re ∈ S) : (fun ζ => (J (circularPoint ζ) : v.Domain)) =ᶠ[𝓝 ζ] Ψ := by
    filter_upwards [(hS.preimage continuous_re).mem_nhds hζ] with ζ' hζ'
      using hJ (circularPoint ζ') hζ' ζ' rfl
  have h7 (q : ℝ × Circle) : q.1 ∈ S →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ J q := fun hq => by
    obtain ⟨ζ, rfl⟩ := circularPoint_surjective q
    have h7 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
        (fun ζ => (J (circularPoint ζ) : v.Domain)) ζ :=
      isLocalDiffeomorphAt_congr_of_eventuallyEq (hΨ ζ hq) (h6 hq).symm
    exact isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorph_circularPoint ζ)
      (.of_comp_left (Topology.IsInducing.subtypeVal.continuousAt_iff.2 h7.contMDiffAt.continuousAt)
        (isLocalDiffeomorph_subtype_val (surface v) _) h7)
  obtain ⟨j, hj, -, rfl, hj1, hj2⟩ := exists_openPartialHomeomorph_of_injOn h4 h5 h7
  refine ⟨j, fun q => by rw [hj]; rfl, fun ζ hζ => hJ _ hζ ζ rfl, hj1, hj2, fun i ζ hζ => ?_⟩
  rw [← mfderiv_circularPoint]
  have h8 := ((h7 _ hζ).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp ζ
    ((isLocalDiffeomorph_circularPoint ζ).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have h9 := (((contMDiff_subtype_val (I := 𝓘(ℝ, ℂ)) (n := ∞) (U := surface v)
    (j (circularPoint ζ))).mdifferentiableAt (by simp)).hasMFDerivAt.comp ζ h8).mfderiv
  rw [mfderiv_opens_subtype_val] at h9
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L (![1, I] i)) (h9.symm.trans (h6 hζ).mfderiv_eq)

/-- **The cylinder at a puncture.**  It begins at any late time, with any angle. -/
theorem exists_circularCylinder [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hX : IsSurfaceField v σ l X) (hp : p ∈ v.punctures) : ∃ R : ℝ, ∀ w : ℂ, R ≤ σ p * w.re →
      ∃ j : OpenPartialHomeomorph (ℝ × Circle) (surface v),
        (∀ q, q ∈ j.source ↔ 0 < ((σ p : ℤ) : ℝ) * q.1) ∧
        (∀ ζ : ℂ, 0 < σ p * ζ.re → (j (circularPoint ζ) : v.Domain) = endMap v p (σ p) (ζ + w)) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ j j.source ∧
        ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ j.symm j.target ∧
        ContinuousOn (fun z : surface v => endTurn v p (σ p) (l p) z) j.target ∧
        ∀ i, ∀ q ∈ j.source, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) j q
          (circleMetric.cylinder.frame i q) =
            (show ℂ from ![1, I] i * (conj (endTurn v p (σ p) (l p) (j q)) * X (j q))) := by
  obtain ⟨R₁, hR₁, -⟩ := exists_isCoordinate_end hX hp (.of_forall fun _ => trivial)
  obtain ⟨R₂, hR₂⟩ := exists_endMap (p := p) (P := fun _ => True) (σ p)
    (.of_forall fun _ => trivial)
  refine ⟨max R₁ R₂, fun w hw => ?_⟩
  have h0 {ζ : ℂ} (hζ : 0 < σ p * ζ.re) : max R₁ R₂ < σ p * (ζ + w).re := by
    rw [add_re, mul_add]
    linarith
  have h1 {ζ : ℂ} (hζ : 0 < σ p * ζ.re) := (le_max_left _ _).trans_lt (h0 hζ)
  have h2 {ζ : ℂ} (hζ : 0 < σ p * ζ.re) := (hR₂ _ ((le_max_right _ _).trans_lt (h0 hζ))).1
  have h3 (ζ : ℂ) (hζ : 0 < σ p * ζ.re) := IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) v.Domain
    (isLocalDiffeomorphAt_of_analyticAt (f := (· + w)) (z := ζ) (by fun_prop) (by simp))
      (isLocalDiffeomorphAt_endMap (h2 hζ))
  have h4 (ζ ζ' : ℂ) (hζ : 0 < σ p * ζ.re) (hζ' : 0 < σ p * ζ'.re) :
      endMap v p (σ p) (ζ + w) = endMap v p (σ p) (ζ' + w) ↔ ∃ n : ℤ, ζ = ζ' + n * I := by
    simp [endMap_eq_endMap_iff (h2 hζ) (h2 hζ'), add_right_comm _ w]
  obtain ⟨j, hj, hjΨ, hj1, hj2, hj3⟩ := exists_openPartialHomeomorph_of_circularPoint
    (S := {s | 0 < σ p * s}) (isOpen_lt continuous_const (continuous_const.mul continuous_id))
    ⟨(σ p : ℤ), by
      rw [mem_ofPred_eq, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
      exact one_pos⟩ (fun ζ hζ => hR₁.mem_interior (h1 hζ)) h3 h4
  refine ⟨j, hj, hjΨ, hj1, hj2, fun z hz => ?_, fun i q hq => ?_⟩
  · obtain ⟨q, hq, rfl⟩ : ∃ q ∈ j.source, j q = z := ⟨_, j.map_target hz, j.right_inv hz⟩
    obtain ⟨ζ, rfl⟩ := circularPoint_surjective q
    have h8 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (endTurn v p (σ p) (l p))
        (endMap v p (σ p) (ζ + w)) := by
      refine hR₁.contMDiffAt (h1 ((hj _).1 hq)) (ContDiffAt.congr_of_eventuallyEq
        (f := fun ζ : ℂ => exp (2 * Real.pi * l p * ζ.im * I)) ?_ ?_)
      · exact ContDiff.contDiffAt (((contDiff_const.mul (ofRealCLM.contDiff.comp
          imCLM.contDiff)).mul contDiff_const).cexp)
      · filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_re)).mem_nhds
          ((le_max_right _ _).trans_lt (h0 ((hj _).1 hq)))] with ζ' hζ'
          using endTurn_endMap (l p) (hR₂ ζ' hζ').1
    rw [← hjΨ ζ ((hj _).1 hq)] at h8
    exact (h8.continuousAt.comp continuousAt_subtype_val).continuousWithinAt
  · obtain ⟨ζ, rfl⟩ := circularPoint_surjective q
    have hζ : 0 < σ p * ζ.re := (hj _).1 hq
    have h5 := (((isLocalDiffeomorphAt_endMap (h2 hζ)).contMDiffAt.mdifferentiableAt
      (by simp)).hasMFDerivAt.comp ζ ((hasFDerivAt_id ζ).add_const w).hasMFDerivAt).mfderiv
    rw [hjΨ ζ hζ, endTurn_endMap (l p) (h2 hζ)]
    exact (hj3 i ζ hζ).trans ((congrArg (fun L : ℂ →L[ℝ] ℂ => L (![1, I] i)) h5).trans
      (hR₁.mfderiv_eq (h1 hζ) i))

end FarFloer.Taubes
