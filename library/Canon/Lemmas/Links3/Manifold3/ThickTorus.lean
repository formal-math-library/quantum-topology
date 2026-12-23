import Canon.Lemmas.Brouwer.FixedPoint
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Manifold3.Pi1Injective
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Thickened tori in the thickened torus and in the solid torus

The thickened torus `T² × ℝ` contains thickened tori one above the other; their fundamental groups
are that of the whole. The open solid torus `S¹ × ℂ` without its core is a thickened torus whose
fundamental group does not inject.

## Main definitions

* `Published3.ThickTorus.level σ`: a thickened torus in `T² × ℝ` whose last coordinate is `σ`.
* `Published3.ThickTorus.storey n`: a function `σ` that fills the storey with the number `n`.
* `Published3.ThickTorus.shell`: the product neighbourhood of the torus `|z| = 1` of the solid
  torus.
-/

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published3.ThickTorus

/-- A thickened torus in `T² × ℝ`, whose last coordinate is the function `σ`. -/
def level (σ : ℝ → ℝ) (p : (Circle × Circle) × ℝ) : (Circle × Circle) × ℝ := (p.1, σ p.2)

/-- The parametrisation is a local diffeomorphism if the derivative of `σ` has no zero. -/
theorem isLocalDiffeomorph_level {σ σ' : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hd : ∀ t, HasDerivAt σ (σ' t) t) (h0 : ∀ t, σ' t ≠ 0) :
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      (level σ) := by
  have h : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ σ := fun t =>
    isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (Filter.Eventually.of_forall fun _ => hσ.contDiffAt) (hd t).hasFDerivAt
      ⟨fun a b e => mul_right_cancel₀ (h0 t) e, fun b => ⟨b / σ' t, div_mul_cancel₀ b (h0 t)⟩⟩
  exact (Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞).isLocalDiffeomorph.prodMap h

/-- The core torus is a retract of `T² × ℝ`. -/
theorem isPi1Injective_level (σ : ℝ → ℝ) : Manifold3.IsPi1Injective (level σ '' {p | p.2 = 0}) := by
  refine Manifold3.isPi1Injective_of_retraction (fun p => (p.1, σ 0)) (by fun_prop)
    (fun p => ⟨(p.1, 0), rfl, rfl⟩) ?_
  rintro _ ⟨⟨x, t⟩, rfl, rfl⟩
  rfl

/-- The function with the values between `n - 1 / 2` and `n + 1 / 2`, times `π`. -/
def storey (n : ℤ) (t : ℝ) : ℝ := Real.pi * n + Real.arctan t

/-- The storeys are embedded and disjoint. -/
theorem storey_injective {m n : ℤ} {s t : ℝ} (h : storey m s = storey n t) : m = n ∧ s = t := by
  have hs := abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan s, Real.arctan_lt_pi_div_two s⟩
  have ht := abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t⟩
  have h1 : Real.pi * ((m : ℝ) - n) = Real.arctan t - Real.arctan s := by
    unfold storey at h
    linear_combination h
  have h2 : |(m : ℝ) - n| < 1 := by
    have h3 := (abs_sub (Real.arctan t) (Real.arctan s)).trans_lt (add_lt_add ht hs)
    rw [← h1, abs_mul, abs_of_pos Real.pi_pos, add_halves] at h3
    exact lt_of_mul_lt_mul_left (h3.trans_eq (mul_one _).symm) Real.pi_pos.le
  have h4 : m = n := by
    have h5 : |m - n| < 1 := by exact_mod_cast h2
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h5)
  subst h4
  exact ⟨rfl, Real.arctan_injective (add_left_cancel h)⟩

/-- The thickened torus of a storey is a local diffeomorphism. -/
theorem isLocalDiffeomorph_storey (n : ℤ) : IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
    (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ (level (storey n)) :=
  isLocalDiffeomorph_level (contDiff_const.add Real.contDiff_arctan)
    (fun t => (Real.hasDerivAt_arctan t).const_add _) fun t => by positivity

/-- A product neighbourhood of the torus `|z| = 1` in the open solid torus `S¹ × ℂ`. -/
def shell (p : (Circle × Circle) × ℝ) : Circle × ℂ := (p.1.1, Real.exp p.2 * (p.1.2 : ℂ))

/-- The parametrisation is injective. -/
theorem shell_injective : Function.Injective shell := by
  rintro ⟨⟨x, y⟩, t⟩ ⟨⟨x', y'⟩, t'⟩ h
  obtain rfl : x = x' := congrArg Prod.fst h
  have h1 : (Real.exp t * (y : ℂ) : ℂ) = Real.exp t' * (y' : ℂ) := congrArg Prod.snd h
  have h2 := congrArg norm h1
  rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le,
    Real.norm_of_nonneg (Real.exp_pos t').le] at h2
  obtain rfl := Real.exp_injective h2
  have h3 : y = y' := Subtype.ext
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero t)) h1)
  rw [h3]

/-- The map `(a, t) ↦ exp (t + a i)` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_exp : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
    fun p : ℝ × ℝ => Complex.exp (p.2 + p.1 * Complex.I) := by
  intro p
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Complex.exp (p.2 + p.1 * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)).cexp
  have hd : HasFDerivAt (fun p : ℝ × ℝ => (p.2 : ℂ) + p.1 * Complex.I)
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ) +
        (Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) p :=
    (Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_snd).add
      ((Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_fst).mul_const Complex.I)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  refine isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (Filter.Eventually.of_forall fun _ => hs.contDiffAt) hd.cexp ?_
  have key : ∀ v : ℝ × ℝ, (Complex.exp (p.2 + p.1 * Complex.I) •
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ) +
        (Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)))) v =
      Complex.exp (p.2 + p.1 * Complex.I) * ⟨v.2, v.1⟩ := fun v => by
    simp only [smul_apply, add_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply]
    congr 1
    apply Complex.ext <;> simp
  refine ⟨fun v w h => ?_, fun z => ⟨((z / Complex.exp (p.2 + p.1 * Complex.I)).im,
    (z / Complex.exp (p.2 + p.1 * Complex.I)).re), ?_⟩⟩
  · rw [key, key] at h
    have h' := mul_left_cancel₀ (Complex.exp_ne_zero _) h
    exact Prod.ext (congrArg Complex.im h') (congrArg Complex.re h')
  · rw [key, Complex.eta, mul_div_cancel₀ _ (Complex.exp_ne_zero _)]

/-- The parametrisation is a local diffeomorphism. -/
theorem isLocalDiffeomorph_shell :
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ shell := by
  have h1 : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      fun p : Circle × ℝ => (Real.exp p.2 * (p.1 : ℂ) : ℂ) := by
    rintro ⟨y, t⟩
    obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = y := ⟨_, Circle.exp_arg y⟩
    have h2 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
        (Prod.map Circle.exp id) (a, t) :=
      (isLocalDiffeomorph_circleExp a).prodMap
        ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t)
    refine isLocalDiffeomorphAt_of_comp_right (j := Prod.map Circle.exp id) (w := (a, t)) h2 ?_
    convert isLocalDiffeomorph_exp (a, t) using 1
    funext p
    simp [Complex.exp_add]
  let A : ((Circle × Circle) × ℝ) ≃ₘ^∞⟮((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ),
      (𝓡 1).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))⟯ (Circle × Circle × ℝ) :=
    { toEquiv := Equiv.prodAssoc _ _ _
      contMDiff_toFun := (contMDiff_fst.comp contMDiff_fst).prodMk
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
      contMDiff_invFun := (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp contMDiff_snd) }
  exact fun p => IsLocalDiffeomorphAt.comp ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)
    (A.isLocalDiffeomorph p) ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph.prodMap h1 _)

/-- The torus is compressible: the disc `|z| ≤ 1` has no filling in it. -/
theorem not_isPi1Injective_shell : ¬ Manifold3.IsPi1Injective (shell '' {p | p.2 = 0}) := by
  intro h
  have hmem : ∀ z : Circle × ℂ, z ∈ shell '' {p | p.2 = 0} ↔ ‖z.2‖ = 1 := fun z => by
    constructor
    · rintro ⟨p, hp, rfl⟩
      simp [shell, show p.2 = 0 from hp, Circle.norm_coe]
    · exact fun hz => ⟨((z.1, ⟨z.2, mem_sphere_zero_iff_norm.2 hz⟩), 0), rfl, by simp [shell]⟩
  let d : Metric.closedBall (0 : ℂ) 1 → Circle × ℂ := fun w => (1, w)
  have hd : Continuous d := by fun_prop
  obtain ⟨g, hg, hgS, hgd⟩ := h.isLoopContractible d (hd.isClosedEmbedding fun a b e =>
    Subtype.ext (congrArg Prod.snd e)).isEmbedding (Set.ext fun w => hmem _)
  classical
  let r : ℂ → ℂ := fun x => if hx : x ∈ Metric.closedBall (0 : ℂ) 1 then (g ⟨x, hx⟩).2 else 0
  refine Brouwer.not_exists_retraction (E := ℂ) (r := r) ?_ (fun x hx => ?_) fun x hx => ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun w => (g w).2) (by fun_prop) fun w => ?_
    simp [r, domRestrict_apply, mem_closedBall_zero_iff.1 w.2]
  · have hm : x ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hx
    simp only [r, dif_pos hm]
    exact (hmem _).1 (hgS (mem_range_self (f := g) ⟨x, hm⟩))
  · have hm : x ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hx.le
    simp only [r, dif_pos hm, hgd ⟨x, hm⟩ hx, d]

end Published3.ThickTorus
