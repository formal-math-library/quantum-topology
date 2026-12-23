/-
Moving closed curves in the plane: the singular moments are those of a family of plane curves.
-/
import Canon.Published3.Knot.GenericHomotopy
import Canon.Published3.Knot.MovingCurves
import Canon.Lemmas.Reidemeister.Smooth.EventTangency
import Canon.Lemmas.Reidemeister.Smooth.PlaneDet
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Moving closed curves in the plane

Closed curves that move in the plane are moving curves on a surface, and they are also a family of
closed plane curves.  Both notions have cusps, tangencies, triple points and general position.  They
agree, although the nondegeneracy of a tangency and of a triple point is stated in different ways:
for a family of plane curves a system of equations has an injective derivative, for moving curves
some vectors are linearly independent.

## Main results

* `Published3.MovingCurves.injective_fderiv_tangencyMap_iff`,
  `Published3.MovingCurves.injective_fderiv_triple_iff`: the two forms of nondegeneracy agree.
* `Published3.MovingCurves.isInGeneralPosition_iff_planeHomotopy`: the three singular moments and
  general position agree.
-/

open Reidemeister.Smooth Diagram
open scoped ContDiff Manifold

namespace Published3.MovingCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →L[ℝ] E →L[ℝ] ℝ}
  {γ₁ γ₂ γ₃ : ℝ → ℝ → E}

/-- The second component of the derivative of the tangency map. -/
theorem fderiv_tangencyMap_snd (hγ₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₁ p.1 p.2)
    (hγ₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₂ p.1 p.2) (e s t σ τ τ' : ℝ) :
    (fderiv ℝ (tangencyMap A γ₁ γ₂) (e, s, t) (σ, τ, τ')).2 =
      A (deriv (γ₁ e) s) (σ • timeDeriv (fun u => deriv (γ₂ u)) e t + τ' • deriv (deriv (γ₂ e)) t) +
      A (σ • timeDeriv (fun u => deriv (γ₁ u)) e s + τ • deriv (deriv (γ₁ e)) s)
        (deriv (γ₂ e) t) := by
  have h1 := contDiff_deriv_moving hγ₁
  have h2 := contDiff_deriv_moving hγ₂
  let P₁ : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let P₂ : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have d1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => deriv (γ₁ x.1) x.2.1)
      ((fderiv ℝ (fun p : ℝ × ℝ => deriv (γ₁ p.1) p.2) (e, s)).comp P₁) (e, s, t) :=
    (hasFDerivAt_moving (γ := fun u => deriv (γ₁ u)) h1 (P₁ (e, s, t))).comp (e, s, t)
      P₁.hasFDerivAt
  have d2 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => deriv (γ₂ x.1) x.2.2)
      ((fderiv ℝ (fun p : ℝ × ℝ => deriv (γ₂ p.1) p.2) (e, t)).comp P₂) (e, s, t) :=
    (hasFDerivAt_moving (γ := fun u => deriv (γ₂ u)) h2 (P₂ (e, s, t))).comp (e, s, t)
      P₂.hasFDerivAt
  have d3 : HasFDerivAt (diffMap γ₁ γ₂) (fderiv ℝ (diffMap γ₁ γ₂) (e, s, t)) (e, s, t) :=
    (((contDiff_diffMap hγ₁ hγ₂).differentiable (by simp)) _).hasFDerivAt
  have d4 : HasFDerivAt (tangencyMap A γ₁ γ₂) _ (e, s, t) :=
    d3.prodMk (A.hasFDerivAt_of_bilinear d1 d2)
  rw [d4.fderiv]
  have e1 : P₁ (σ, τ, τ') = (σ, τ) := rfl
  have e2 : P₂ (σ, τ, τ') = (σ, τ') := rfl
  simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, e1, e2]
  rw [fderiv_moving_apply' (γ := fun u => deriv (γ₁ u)) h1,
    fderiv_moving_apply' (γ := fun u => deriv (γ₂ u)) h2]

/-- The tangency map of two moving plane curves has an injective derivative at a tangency exactly
when the curves pass through each other and have a simple tangency. -/
theorem injective_fderiv_tangencyMap_iff (hA : IsAreaForm A)
    (hγ₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₁ p.1 p.2)
    (hγ₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₂ p.1 p.2) {e s t : ℝ} (h₁ : deriv (γ₁ e) s ≠ 0)
    (h0 : A (deriv (γ₁ e) s) (deriv (γ₂ e) t) = 0) :
    Function.Injective (fderiv ℝ (tangencyMap A γ₁ γ₂) (e, s, t)) ↔
      (∃ r : ℝ, deriv (γ₂ e) t = r • deriv (γ₁ e) s ∧ LinearIndependent ℝ
        ![deriv (γ₁ e) s, r ^ 2 • deriv (deriv (γ₁ e)) s - deriv (deriv (γ₂ e)) t]) ∧
      LinearIndependent ℝ ![deriv (γ₁ e) s, timeDeriv γ₁ e s - timeDeriv γ₂ e t] := by
  obtain ⟨r, hr⟩ := hA.exists_eq_smul h₁ h0
  have key : ∀ σ τ τ' : ℝ, fderiv ℝ (tangencyMap A γ₁ γ₂) (e, s, t) (σ, τ, τ') =
      (σ • (timeDeriv γ₁ e s - timeDeriv γ₂ e t) + (τ - τ' * r) • deriv (γ₁ e) s,
        σ * (A (deriv (γ₁ e) s) (timeDeriv (fun u => deriv (γ₂ u)) e t) -
          r * A (deriv (γ₁ e) s) (timeDeriv (fun u => deriv (γ₁ u)) e s)) +
        τ' * A (deriv (γ₁ e) s) (deriv (deriv (γ₂ e)) t) -
        τ * r * A (deriv (γ₁ e) s) (deriv (deriv (γ₁ e)) s)) := by
    intro σ τ τ'
    refine Prod.ext ?_ ?_
    · rw [fderiv_tangencyMap_fst hγ₁ hγ₂, fderiv_diffMap_apply hγ₁ hγ₂, hr]
      module
    · rw [fderiv_tangencyMap_snd hγ₁ hγ₂, hr]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      rw [hA.swap (timeDeriv (fun u => deriv (γ₁ u)) e s), hA.swap (deriv (deriv (γ₁ e)) s)]
      ring
  constructor
  · intro hinj
    rw [injective_iff_map_eq_zero] at hinj
    refine ⟨⟨r, hr, hA.apply_ne_zero_iff.1 fun h => ?_⟩, hA.apply_ne_zero_iff.1 fun h => ?_⟩
    · have := hinj (0, r, 1) (by
        rw [key]
        simp only [map_sub, map_smul, smul_eq_mul] at h
        refine Prod.ext (by simp) ?_
        change _ = (0 : ℝ)
        linear_combination -h)
      simp at this
    · obtain ⟨k, hk⟩ := hA.exists_eq_smul h₁ h
      set α := A (deriv (γ₁ e) s) (timeDeriv (fun u => deriv (γ₂ u)) e t) -
          r * A (deriv (γ₁ e) s) (timeDeriv (fun u => deriv (γ₁ u)) e s)
      set β := A (deriv (γ₁ e) s) (deriv (deriv (γ₁ e)) s)
      set δ := A (deriv (γ₁ e) s) (deriv (deriv (γ₂ e)) t)
      have h2 : ∀ σ τ' : ℝ, σ * (α + k * r * β) + τ' * (δ - r ^ 2 * β) = 0 →
          σ = 0 ∧ τ' = 0 := by
        intro σ τ' h3
        have := hinj (σ, τ' * r - σ * k, τ') (by
          rw [key, hk]
          refine Prod.ext ?_ ?_
          · change _ = (0 : E)
            module
          · change _ = (0 : ℝ)
            linear_combination h3)
        simp only [Prod.mk_eq_zero] at this
        exact ⟨this.1, this.2.2⟩
      have h3 := h2 (δ - r ^ 2 * β) (-(α + k * r * β)) (by ring)
      have h4 := h2 1 0 (by rw [neg_eq_zero.1 h3.2]; ring)
      exact one_ne_zero h4.1
  · rintro ⟨⟨r', hr', h2⟩, h3⟩
    obtain rfl : r' = r := by
      have := sub_eq_zero.2 (hr'.symm.trans hr)
      rw [← sub_smul] at this
      exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right h₁)
    rw [injective_iff_map_eq_zero]
    rintro ⟨σ, τ, τ'⟩ h
    rw [key, Prod.mk_eq_zero] at h
    obtain ⟨h4, h5⟩ := LinearIndependent.pair_iff.1 h3 (τ - τ' * r') σ (by rw [← h.1]; module)
    rw [← hA.apply_ne_zero_iff] at h2
    have h6 : τ' * A (deriv (γ₁ e) s)
        (r' ^ 2 • deriv (deriv (γ₁ e)) s - deriv (deriv (γ₂ e)) t) = 0 := by
      simp only [map_sub, map_smul, smul_eq_mul]
      have h7 := h.2
      rw [h5] at h7
      linear_combination -h7 - r' * A (deriv (γ₁ e) s) (deriv (deriv (γ₁ e)) s) * h4
    have h8 : τ' = 0 := (mul_eq_zero.1 h6).resolve_right h2
    subst h5 h8
    simpa using h4

/-- Three moving plane curves with a common point and pairwise independent velocities there: the
derivative of the system "the three points coincide" is injective exactly when no point of the plane
can follow all three branches. -/
theorem injective_fderiv_triple_iff
    (hγ₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₁ p.1 p.2)
    (hγ₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₂ p.1 p.2)
    (hγ₃ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₃ p.1 p.2) {e s t r : ℝ}
    (h₁ : deriv (γ₁ e) s ≠ 0) (h₂ : deriv (γ₂ e) t ≠ 0) (h₃ : deriv (γ₃ e) r ≠ 0)
    (h₁₂ : LinearIndependent ℝ ![deriv (γ₁ e) s, deriv (γ₂ e) t])
    (h₂₃ : LinearIndependent ℝ ![deriv (γ₂ e) t, deriv (γ₃ e) r]) :
    Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ × ℝ =>
      (γ₁ x.1 x.2.1 - γ₂ x.1 x.2.2.1, γ₂ x.1 x.2.2.1 - γ₃ x.1 x.2.2.2)) (e, s, t, r)) ↔
    ∀ u : E, LinearIndependent ℝ ![deriv (γ₁ e) s, timeDeriv γ₁ e s - u] ∨
      LinearIndependent ℝ ![deriv (γ₂ e) t, timeDeriv γ₂ e t - u] ∨
      LinearIndependent ℝ ![deriv (γ₃ e) r, timeDeriv γ₃ e r - u] := by
  let Q₁ : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))))
  let Q₂ : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))
  have d1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ × ℝ => diffMap γ₁ γ₂ (Q₁ x))
      ((fderiv ℝ (diffMap γ₁ γ₂) (e, s, t)).comp Q₁) (e, s, t, r) :=
    HasFDerivAt.comp (e, s, t, r) (f := Q₁) (g := diffMap γ₁ γ₂)
      (((contDiff_diffMap hγ₁ hγ₂).differentiable (by simp)) _).hasFDerivAt Q₁.hasFDerivAt
  have d2 : HasFDerivAt (fun x : ℝ × ℝ × ℝ × ℝ => diffMap γ₂ γ₃ (Q₂ x))
      ((fderiv ℝ (diffMap γ₂ γ₃) (e, t, r)).comp Q₂) (e, s, t, r) :=
    HasFDerivAt.comp (e, s, t, r) (f := Q₂) (g := diffMap γ₂ γ₃)
      (((contDiff_diffMap hγ₂ hγ₃).differentiable (by simp)) _).hasFDerivAt Q₂.hasFDerivAt
  have key : ∀ σ τ₁ τ₂ τ₃ : ℝ, fderiv ℝ (fun x : ℝ × ℝ × ℝ × ℝ =>
      (γ₁ x.1 x.2.1 - γ₂ x.1 x.2.2.1, γ₂ x.1 x.2.2.1 - γ₃ x.1 x.2.2.2)) (e, s, t, r)
        (σ, τ₁, τ₂, τ₃) = 0 ↔
      σ • timeDeriv γ₁ e s + τ₁ • deriv (γ₁ e) s = σ • timeDeriv γ₂ e t + τ₂ • deriv (γ₂ e) t ∧
      σ • timeDeriv γ₂ e t + τ₂ • deriv (γ₂ e) t = σ • timeDeriv γ₃ e r + τ₃ • deriv (γ₃ e) r := by
    intro σ τ₁ τ₂ τ₃
    have d3 : HasFDerivAt (fun x : ℝ × ℝ × ℝ × ℝ =>
        (γ₁ x.1 x.2.1 - γ₂ x.1 x.2.2.1, γ₂ x.1 x.2.2.1 - γ₃ x.1 x.2.2.2)) _ (e, s, t, r) :=
      d1.prodMk d2
    have e1 : Q₁ (σ, τ₁, τ₂, τ₃) = (σ, τ₁, τ₂) := rfl
    have e2 : Q₂ (σ, τ₁, τ₂, τ₃) = (σ, τ₂, τ₃) := rfl
    rw [d3.fderiv, ContinuousLinearMap.prod_apply, Prod.mk_eq_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, e1, e2, fderiv_diffMap_apply hγ₁ hγ₂,
      fderiv_diffMap_apply hγ₂ hγ₃]
    refine and_congr ?_ ?_ <;>
    · rw [← sub_eq_zero (a := _ + _)]
      refine Eq.congr ?_ rfl
      module
  have dep : ∀ {v w : E}, v ≠ 0 → (¬ LinearIndependent ℝ ![v, w] ↔ ∃ τ : ℝ, w = τ • v) := by
    intro v w hv
    rw [LinearIndependent.pair_iff' hv]
    push Not
    exact exists_congr fun _ => eq_comm
  rw [injective_iff_map_eq_zero]
  constructor
  · intro hinj u
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨τ₁, h1⟩, ⟨τ₂, h2⟩, τ₃, h3⟩ := And.imp (dep h₁).1 (And.imp (dep h₂).1 (dep h₃).1) hcon
    have := hinj (1, -τ₁, -τ₂, -τ₃) ((key _ _ _ _).2
      ⟨by linear_combination (norm := module) h1 - h2,
        by linear_combination (norm := module) h2 - h3⟩)
    simp at this
  · rintro hu ⟨σ, τ₁, τ₂, τ₃⟩ h
    obtain ⟨h4, h5⟩ := (key _ _ _ _).1 h
    by_cases hσ : σ = 0
    · subst hσ
      simp only [zero_smul, zero_add] at h4 h5
      obtain ⟨h6, h7⟩ := LinearIndependent.pair_iff.1 h₁₂ τ₁ (-τ₂) (by rw [h4]; module)
      obtain ⟨h8, h9⟩ := LinearIndependent.pair_iff.1 h₂₃ τ₂ (-τ₃) (by rw [h5]; module)
      rw [h6, h8, neg_eq_zero.1 h9]
      rfl
    · exfalso
      have h6 : ∀ (w v : E) (τ : ℝ), σ • w + τ • v = σ • timeDeriv γ₁ e s + τ₁ • deriv (γ₁ e) s →
          w - (timeDeriv γ₁ e s + (σ⁻¹ * τ₁) • deriv (γ₁ e) s) = (-(σ⁻¹ * τ)) • v := by
        intro w v τ h7
        have h8 := congrArg (σ⁻¹ • ·) h7
        simp only [smul_add, smul_smul, inv_mul_cancel₀ hσ, one_smul] at h8
        linear_combination (norm := module) h8
      rcases hu (timeDeriv γ₁ e s + (σ⁻¹ * τ₁) • deriv (γ₁ e) s) with h7 | h7 | h7
      · exact (dep h₁).2 ⟨_, h6 _ _ τ₁ rfl⟩ h7
      · exact (dep h₂).2 ⟨_, h6 _ _ τ₂ h4.symm⟩ h7
      · exact (dep h₃).2 ⟨_, h6 _ _ τ₃ (h4.trans h5).symm⟩ h7

section Closed

variable {n : ℕ} (c : MovingCurves (𝓡 2) (EuclideanSpace ℝ (Fin 2)) (Fin n))
  (hd : ∀ i, c.domain i = Set.Ico 0 (2 * Real.pi))
  (hp : ∀ t i, Function.Periodic (c.toFun t i) (2 * Real.pi))

include hd in
/-- Every parameter of a closed curve belongs to a point. -/
theorem exists_point (i : Fin n) (s : ℝ) : ∃ x : c.Point, SameParam x.1 i x.2 s := by
  have h1 : toIcoMod Real.two_pi_pos 0 s ∈ c.domain i := by
    rw [hd]
    simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 s
  refine ⟨⟨i, _, h1⟩, rfl, -toIcoDiv Real.two_pi_pos 0 s, ?_⟩
  change toIcoMod Real.two_pi_pos 0 s - s = _
  rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
  push_cast
  ring

include hd in
/-- Different points of a closed curve have different parameters. -/
theorem sameParam_iff {x y : c.Point} {i j : Fin n} {s u : ℝ} (hx : SameParam x.1 i x.2 s)
    (hy : SameParam y.1 j y.2 u) : SameParam i j s u ↔ x = y := by
  obtain ⟨rfl, a, ha⟩ := hx
  obtain ⟨rfl, b, hb⟩ := hy
  constructor
  · rintro ⟨hij, k, hk⟩
    obtain ⟨i, s', hs⟩ := x
    obtain ⟨j, u', hu⟩ := y
    obtain rfl : i = j := hij
    rw [hd] at hs hu
    change s' - s = _ at ha
    change u' - u = _ at hb
    have h1 := Real.two_pi_pos
    have h0 : s' - u' = ((a + k - b : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      linear_combination ha - hb + hk
    have h2 : ((a + k - b : ℤ) : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
      linarith [hs.2, hu.1]
    have h3 : (-1 : ℝ) * (2 * Real.pi) < ((a + k - b : ℤ) : ℝ) * (2 * Real.pi) := by
      linarith [hs.1, hu.2]
    have h4 : a + k - b < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h2 h1.le
    have h5 : -1 < a + k - b := by exact_mod_cast lt_of_mul_lt_mul_right h3 h1.le
    obtain rfl : s' = u' := by
      rw [show a + k - b = 0 by omega] at h0
      simpa [sub_eq_zero] using h0
    rfl
  · rintro rfl
    refine ⟨rfl, b - a, ?_⟩
    push_cast
    linear_combination hb - ha

variable {c}

include hp in
/-- The position of a point can be computed at each of its parameters. -/
theorem toFun_eq {x : c.Point} {i : Fin n} {s : ℝ} (hx : SameParam x.1 i x.2 s) (t : ℝ) :
    c.toFun t i s = c.pos t x := by
  obtain ⟨rfl, k, hk⟩ := hx
  rw [pos, sub_eq_iff_eq_add'.1 hk]
  exact ((hp t x.1).int_mul k s).symm

include hp in
/-- The partial derivatives at a point can be computed at each of its parameters. -/
theorem iteratedDeriv_eq {x : c.Point} {i : Fin n} {s : ℝ} (hx : SameParam x.1 i x.2 s)
    (k l : ℕ) (t : ℝ) :
    iteratedDeriv k (fun t' => iteratedDeriv l (c.toFun t' i) s) t = c.partialDeriv k l t x := by
  obtain ⟨rfl, m, hm⟩ := hx
  simp only [partialDeriv, extChartAt_model_space_eq_id]
  congr 1
  funext t'
  change _ = iteratedDeriv l (c.toFun t' x.1) x.2
  rw [sub_eq_iff_eq_add'.1 hm]
  have h1 : (fun u => c.toFun t' x.1 (u + m * (2 * Real.pi))) = c.toFun t' x.1 :=
    funext fun u => (hp t' x.1).int_mul m u
  have h2 := congrFun (iteratedDeriv_comp_add_const l (c.toFun t' x.1) (m * (2 * Real.pi))) s
  rw [h1] at h2
  exact h2

/-- Two vectors of the plane are independent if and only if their determinant does not vanish. -/
theorem planeDet_ne_zero_iff (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet u v ≠ 0 ↔ LinearIndependent ℝ ![u, v] := by
  rw [← planeDetL_apply, isAreaForm_planeDetL.apply_ne_zero_iff]

include hp in
/-- The tangent vector at a point can be computed at each of its parameters. -/
theorem deriv_eq {x : c.Point} {i : Fin n} {s : ℝ} (hx : SameParam x.1 i x.2 s) (t : ℝ) :
    deriv (c.toFun t i) s = c.partialDeriv 0 1 t x := by
  simpa only [iteratedDeriv_zero, iteratedDeriv_one] using iteratedDeriv_eq hp hx 0 1 t

/-- The motion is smooth in the time and the parameter together. -/
theorem contDiff_toFun (i : Fin n) : ContDiff ℝ ∞ fun p : ℝ × ℝ => c.toFun p.1 i p.2 := by
  have := c.contMDiff' i
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at this

include hd hp in
/-- Moving closed curves pass through a cusp at a point exactly when the family of plane curves has
a nondegenerate cusp at a parameter of the point. -/
theorem isCuspAt_iff_isCuspTime {x : c.Point} {i : Fin n} {s : ℝ} (hx : SameParam x.1 i x.2 s)
    (t : ℝ) :
    c.IsCuspAt t x ↔ IsCuspTime c.toFun t i s := by
  have hx2 : iteratedDeriv 2 (c.toFun t i) s = c.partialDeriv 0 2 t x := by
    simpa only [iteratedDeriv_zero] using iteratedDeriv_eq hp hx 0 2 t
  have hx3 : iteratedDeriv 3 (c.toFun t i) s = c.partialDeriv 0 3 t x := by
    simpa only [iteratedDeriv_zero] using iteratedDeriv_eq hp hx 0 3 t
  have hx4 : deriv (fun u => deriv (c.toFun u i) s) t = c.partialDeriv 1 1 t x := by
    simpa only [iteratedDeriv_one] using iteratedDeriv_eq hp hx 1 1 t
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, fun j u hu => ?_, fun j k u v huv hne => ?_, fun j k l u v w h1 h2 => ?_⟩
    · rw [deriv_eq hp hx]
      exact (h.tangent_eq_zero_iff x).2 rfl
    · rw [hx4, hx2, planeDet_ne_zero_iff]
      exact LinearIndependent.pair_symm_iff.1 h.unfolds
    · rw [hx2, hx3, planeDet_ne_zero_iff]
      exact h.semicubical
    · obtain ⟨y, hy⟩ := exists_point c hd j u
      rw [deriv_eq hp hy, h.tangent_eq_zero_iff] at hu
      exact (sameParam_iff c hd hx hy).2 hu.symm
    · obtain ⟨y, hy⟩ := exists_point c hd j u
      obtain ⟨z, hz⟩ := exists_point c hd k v
      rw [toFun_eq hp hy, toFun_eq hp hz] at huv
      rw [sameParam_iff c hd hy hz] at hne
      rw [deriv_eq hp hy, deriv_eq hp hz, planeDet_ne_zero_iff]
      exact h.transversal y z hne huv
    · obtain ⟨x', hx'⟩ := exists_point c hd j u
      obtain ⟨y, hy⟩ := exists_point c hd k v
      obtain ⟨z, hz⟩ := exists_point c hd l w
      rw [toFun_eq hp hx', toFun_eq hp hy] at h1
      rw [toFun_eq hp hy, toFun_eq hp hz] at h2
      rw [sameParam_iff c hd hx' hy, sameParam_iff c hd hy hz, sameParam_iff c hd hx' hz]
      exact h.hasNoTriplePoint x' y z h1 h2
  · intro h
    have h0 : ∀ y : c.Point, SameParam y.1 y.1 y.2 y.2 := fun y => ⟨rfl, 0, by simp⟩
    refine ⟨fun y => ⟨fun hy => ?_, ?_⟩, ?_, ?_, fun y z hne h1 => ?_, fun x' y z h1 h2 => ?_⟩
    · rw [← deriv_eq hp (h0 y)] at hy
      exact ((sameParam_iff c hd hx (h0 y)).1 (h.sameParam_of_deriv_eq_zero _ _ hy)).symm
    · rintro rfl
      rw [← deriv_eq hp hx, h.deriv_eq_zero]
    · have := h.planeDet_cusp
      rwa [hx2, hx3, planeDet_ne_zero_iff] at this
    · have := h.planeDet_time
      rw [hx4, hx2, planeDet_ne_zero_iff] at this
      exact LinearIndependent.pair_symm_iff.1 this
    · have := h.transversal y.1 z.1 y.2 z.2 h1
        (fun h2 => hne ((sameParam_iff c hd (h0 y) (h0 z)).1 h2))
      rwa [deriv_eq hp (h0 y), deriv_eq hp (h0 z), planeDet_ne_zero_iff] at this
    · have := h.no_triple x'.1 y.1 z.1 x'.2 y.2 z.2 h1 h2
      rwa [sameParam_iff c hd (h0 x') (h0 y), sameParam_iff c hd (h0 y) (h0 z),
        sameParam_iff c hd (h0 x') (h0 z)] at this

include hd hp in
/-- Moving closed curves pass through a tangency at two points exactly when the family of plane
curves has a nondegenerate tangency at parameters of the points. -/
theorem isTangencyAt_iff_isTangencyTime {x y : c.Point} {i j : Fin n} {s u : ℝ}
    (hx : SameParam x.1 i x.2 s)
    (hy : SameParam y.1 j y.2 u) (t : ℝ) :
    c.IsTangencyAt t x y ↔ IsTangencyTime c.toFun t i j s u := by
  have h0 : ∀ y : c.Point, SameParam y.1 y.1 y.2 y.2 := fun y => ⟨rfl, 0, by simp⟩
  have a2 : ∀ {x : c.Point} {i : Fin n} {s : ℝ}, SameParam x.1 i x.2 s →
      deriv (deriv (c.toFun t i)) s = c.partialDeriv 0 2 t x := fun {x i s} hx => by
    rw [← iteratedDeriv_eq hp hx 0 2 t, iteratedDeriv_zero, iteratedDeriv_succ, iteratedDeriv_one]
  have a1 : ∀ {x : c.Point} {i : Fin n} {s : ℝ}, SameParam x.1 i x.2 s →
      timeDeriv (fun u => c.toFun u i) t s = c.partialDeriv 1 0 t x := fun {x i s} hx => by
    simpa only [timeDeriv, iteratedDeriv_zero, iteratedDeriv_one] using iteratedDeriv_eq hp hx 1 0 t
  have key : deriv (c.toFun t i) s ≠ 0 →
      planeDet (deriv (c.toFun t i) s) (deriv (c.toFun t j) u) = 0 →
      (Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ =>
        (c.toFun x.1 i x.2.1 - c.toFun x.1 j x.2.2,
        planeDet (deriv (c.toFun x.1 i) x.2.1) (deriv (c.toFun x.1 j) x.2.2))) (t, s, u)) ↔
      (∃ r : ℝ, c.partialDeriv 0 1 t y = r • c.partialDeriv 0 1 t x ∧ LinearIndependent ℝ
        ![c.partialDeriv 0 1 t x, r ^ 2 • c.partialDeriv 0 2 t x - c.partialDeriv 0 2 t y]) ∧
      LinearIndependent ℝ
        ![c.partialDeriv 0 1 t x, c.partialDeriv 1 0 t x - c.partialDeriv 1 0 t y]) := by
    intro h1 h2
    have := injective_fderiv_tangencyMap_iff isAreaForm_planeDetL (γ₁ := fun u => c.toFun u i)
      (γ₂ := fun u => c.toFun u j) (contDiff_toFun i) (contDiff_toFun j) h1 (by simpa using h2)
    simp only [a2 hx, a2 hy, a1 hx, a1 hy, deriv_eq hp hx, deriv_eq hp hy] at this
    rw [← this]
    refine Eq.to_iff (congrArg (fun f => Function.Injective (fderiv ℝ f (t, s, u))) ?_)
    exact funext fun x => Prod.ext rfl (planeDetL_apply _ _).symm
  constructor
  · intro h
    obtain ⟨r, hr, -⟩ := h.simple
    have h1 : planeDet (deriv (c.toFun t i) s) (deriv (c.toFun t j) u) = 0 := by
      rw [deriv_eq hp hx, deriv_eq hp hy, hr, ← planeDetL_apply, map_smul,
        isAreaForm_planeDetL.self, smul_zero]
    have h2 : ∀ k v, deriv (c.toFun t k) v ≠ 0 := by
      intro k v
      obtain ⟨z, hz⟩ := exists_point c hd k v
      rw [deriv_eq hp hz]
      exact h.tangent_ne_zero z
    refine ⟨?_, ?_, h1, (key (h2 i s) h1).2 ⟨h.simple, h.passes⟩, h2,
      fun k l v w hvw hne h3 => ?_, fun j k l u v w h1 h2 => ?_⟩
    · rw [sameParam_iff c hd hx hy]
      exact h.ne
    · rw [toFun_eq hp hx, toFun_eq hp hy]
      exact h.pos_eq
    · obtain ⟨z, hz⟩ := exists_point c hd k v
      obtain ⟨z', hz'⟩ := exists_point c hd l w
      rw [toFun_eq hp hz, toFun_eq hp hz'] at hvw
      rw [sameParam_iff c hd hz hz'] at hne
      rw [sameParam_iff c hd hx hz, sameParam_iff c hd hy hz', sameParam_iff c hd hy hz,
        sameParam_iff c hd hx hz']
      by_contra h4
      refine (planeDet_ne_zero_iff _ _).2 (h.transversal z z' hne hvw fun h5 => h4 ?_)
        (by rwa [deriv_eq hp hz, deriv_eq hp hz'] at h3)
      rcases Sym2.eq_iff.1 h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩]
    · obtain ⟨x', hx'⟩ := exists_point c hd j u
      obtain ⟨y, hy⟩ := exists_point c hd k v
      obtain ⟨z, hz⟩ := exists_point c hd l w
      rw [toFun_eq hp hx', toFun_eq hp hy] at h1
      rw [toFun_eq hp hy, toFun_eq hp hz] at h2
      rw [sameParam_iff c hd hx' hy, sameParam_iff c hd hy hz, sameParam_iff c hd hx' hz]
      exact h.hasNoTriplePoint x' y z h1 h2
  · intro h
    obtain ⟨h1, h2⟩ := (key (h.deriv_ne_zero i s) h.planeDet_eq_zero).1 h.injective_fderiv
    refine ⟨?_, ?_, h1, h2, fun z => ?_, fun z w hne h3 h4 => ?_, fun x' y z h1 h2 => ?_⟩
    · exact fun h3 => h.not_sameParam ((sameParam_iff c hd hx hy).2 h3)
    · rw [← toFun_eq hp hx, ← toFun_eq hp hy, h.eq]
    · rw [← deriv_eq hp (h0 z)]
      exact h.deriv_ne_zero _ _
    · rw [← planeDet_ne_zero_iff, ← deriv_eq hp (h0 z), ← deriv_eq hp (h0 w)]
      intro h5
      refine h4 (Sym2.eq_iff.2 ?_)
      have := h.sameParam_of_planeDet_eq_zero z.1 w.1 z.2 w.2 h3
        (fun h2 => hne ((sameParam_iff c hd (h0 z) (h0 w)).1 h2)) h5
      rw [sameParam_iff c hd hx (h0 z), sameParam_iff c hd hy (h0 w), sameParam_iff c hd hy (h0 z),
        sameParam_iff c hd hx (h0 w)] at this
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩]
    · have := h.no_triple x'.1 y.1 z.1 x'.2 y.2 z.2 h1 h2
      rwa [sameParam_iff c hd (h0 x') (h0 y), sameParam_iff c hd (h0 y) (h0 z),
        sameParam_iff c hd (h0 x') (h0 z)] at this

include hd hp in
/-- Moving closed curves pass through a triple point exactly when the family of plane curves has a
nondegenerate triple point at parameters of the three points. -/
theorem isTripleAt_iff_isTripleTime {x y z : c.Point} {i j k : Fin n} {s u v : ℝ}
    (hx : SameParam x.1 i x.2 s)
    (hy : SameParam y.1 j y.2 u) (hz : SameParam z.1 k z.2 v) (t : ℝ) :
    c.IsTripleAt t x y z ↔ IsTripleTime c.toFun t i j k s u v := by
  have h0 : ∀ y : c.Point, SameParam y.1 y.1 y.2 y.2 := fun y => ⟨rfl, 0, by simp⟩
  have a1 : ∀ {x : c.Point} {i : Fin n} {s : ℝ}, SameParam x.1 i x.2 s →
      timeDeriv (fun u => c.toFun u i) t s = c.partialDeriv 1 0 t x := fun {x i s} hx => by
    simpa only [timeDeriv, iteratedDeriv_zero, iteratedDeriv_one] using iteratedDeriv_eq hp hx 1 0 t
  have key : (∀ w, c.partialDeriv 0 1 t w ≠ 0) →
      LinearIndependent ℝ ![c.partialDeriv 0 1 t x, c.partialDeriv 0 1 t y] →
      LinearIndependent ℝ ![c.partialDeriv 0 1 t y, c.partialDeriv 0 1 t z] →
      (Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ × ℝ => (c.toFun x.1 i x.2.1 -
        c.toFun x.1 j x.2.2.1, c.toFun x.1 j x.2.2.1 - c.toFun x.1 k x.2.2.2)) (t, s, u, v)) ↔
      ∀ u : EuclideanSpace ℝ (Fin 2), ∃ w ∈ ({x, y, z} : Set c.Point),
        LinearIndependent ℝ ![c.partialDeriv 0 1 t w, c.partialDeriv 1 0 t w - u]) := by
    intro h1 h2 h3
    have := injective_fderiv_triple_iff (γ₁ := fun u => c.toFun u i) (γ₂ := fun u => c.toFun u j)
      (γ₃ := fun u => c.toFun u k) (e := t) (s := s) (t := u) (r := v) (contDiff_toFun i)
      (contDiff_toFun j) (contDiff_toFun k)
    simp only [a1 hx, a1 hy, a1 hz, deriv_eq hp hx, deriv_eq hp hy, deriv_eq hp hz] at this
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    exact this (h1 x) (h1 y) (h1 z) h2 h3
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun l w => ?_, fun l m v w h1 h2 => ?_, fun l w h1 => ?_,
      fun l m o v w w' h1 h2 h3 h4 h5 => ?_⟩
    · rw [sameParam_iff c hd hx hy]
      exact h.ne.1
    · rw [sameParam_iff c hd hx hz]
      exact h.ne.2.2
    · rw [sameParam_iff c hd hy hz]
      exact h.ne.2.1
    · rw [toFun_eq hp hx, toFun_eq hp hy]
      exact h.pos_eq.1
    · rw [toFun_eq hp hy, toFun_eq hp hz]
      exact h.pos_eq.2
    · exact (key h.tangent_ne_zero (h.transversal x y h.ne.1 h.pos_eq.1)
        (h.transversal y z h.ne.2.1 h.pos_eq.2)).2 h.passes
    · obtain ⟨x', hx'⟩ := exists_point c hd l w
      rw [deriv_eq hp hx']
      exact h.tangent_ne_zero x'
    · obtain ⟨x', hx'⟩ := exists_point c hd l v
      obtain ⟨y', hy'⟩ := exists_point c hd m w
      rw [toFun_eq hp hx', toFun_eq hp hy'] at h1
      rw [sameParam_iff c hd hx' hy'] at h2
      rw [deriv_eq hp hx', deriv_eq hp hy', planeDet_ne_zero_iff]
      exact h.transversal x' y' h2 h1
    · obtain ⟨x', hx'⟩ := exists_point c hd l w
      rw [toFun_eq hp hx', toFun_eq hp hx] at h1
      rw [sameParam_iff c hd hx hx', sameParam_iff c hd hy hx', sameParam_iff c hd hz hx']
      by_contra hcon
      push Not at hcon
      have h2 := h.unique x y x' h.ne.1 hcon.2.1 hcon.1 h.pos_eq.1 (h.pos_eq.1.symm.trans h1.symm)
      have h3 : z ∈ ({x, y, x'} : Set c.Point) := by rw [h2]; simp
      rcases h3 with h3 | h3 | h3
      exacts [h.ne.2.2 h3.symm, h.ne.2.1 h3.symm, hcon.2.2 h3]
    · obtain ⟨x', hx'⟩ := exists_point c hd l v
      obtain ⟨y', hy'⟩ := exists_point c hd m w
      obtain ⟨z', hz'⟩ := exists_point c hd o w'
      rw [toFun_eq hp hx', toFun_eq hp hy'] at h1
      rw [toFun_eq hp hy', toFun_eq hp hz'] at h2
      rw [sameParam_iff c hd hx' hy'] at h3
      rw [sameParam_iff c hd hy' hz'] at h4
      rw [sameParam_iff c hd hx' hz'] at h5
      rw [toFun_eq hp hx', toFun_eq hp hx]
      have h6 : x' ∈ ({x, y, z} : Set c.Point) := by
        rw [← h.unique x' y' z' h3 h4 h5 h1 h2]; simp
      rcases h6 with h6 | h6 | h6
      exacts [h6 ▸ rfl, h6 ▸ h.pos_eq.1.symm, h6 ▸ (h.pos_eq.1.trans h.pos_eq.2).symm]
  · intro h
    have h1 : ∀ w, c.partialDeriv 0 1 t w ≠ 0 := fun w => by
      rw [← deriv_eq hp (h0 w)]
      exact h.deriv_ne_zero _ _
    have h2 : ∀ v w, v ≠ w → c.pos t v = c.pos t w →
        LinearIndependent ℝ ![c.partialDeriv 0 1 t v, c.partialDeriv 0 1 t w] := by
      intro v w hne h3
      rw [← planeDet_ne_zero_iff, ← deriv_eq hp (h0 v), ← deriv_eq hp (h0 w)]
      exact h.transversal v.1 w.1 v.2 w.2 h3
        (fun h2 => hne ((sameParam_iff c hd (h0 v) (h0 w)).1 h2))
    have h3 : x ≠ y := fun h3 => h.not_sameParam₁₂ ((sameParam_iff c hd hx hy).2 h3)
    have h4 : y ≠ z := fun h3 => h.not_sameParam₂₃ ((sameParam_iff c hd hy hz).2 h3)
    have h5 : x ≠ z := fun h3 => h.not_sameParam₁₃ ((sameParam_iff c hd hx hz).2 h3)
    have h6 : c.pos t x = c.pos t y := by rw [← toFun_eq hp hx, ← toFun_eq hp hy, h.eq₁₂]
    have h7 : c.pos t y = c.pos t z := by rw [← toFun_eq hp hy, ← toFun_eq hp hz, h.eq₂₃]
    refine ⟨⟨h3, h4, h5⟩, ⟨h6, h7⟩, (key h1 (h2 _ _ h3 h6) (h2 _ _ h4 h7)).1 h.injective_fderiv,
      h1, h2, fun x' y' z' hxy hyz hxz h8 h9 => ?_⟩
    have h10 : ∀ w : c.Point, c.pos t w = c.pos t x → w ∈ ({x, y, z} : Set c.Point) := by
      intro w hw
      have := h.sameParam_of_eq w.1 w.2 (by rw [toFun_eq hp hx]; exact hw)
      rw [sameParam_iff c hd hx (h0 w), sameParam_iff c hd hy (h0 w),
        sameParam_iff c hd hz (h0 w)] at this
      exact this.imp Eq.symm (Or.imp Eq.symm Eq.symm)
    have h11 : c.pos t x' = c.pos t x := by
      rw [← toFun_eq hp hx]
      exact h.eq_of_triple x'.1 y'.1 z'.1 x'.2 y'.2 z'.2 h8 h9
        (fun h => hxy ((sameParam_iff c hd (h0 x') (h0 y')).1 h))
        (fun h => hyz ((sameParam_iff c hd (h0 y') (h0 z')).1 h))
        (fun h => hxz ((sameParam_iff c hd (h0 x') (h0 z')).1 h))
    have h12 := h10 x' h11
    have h13 := h10 y' (h8.symm.trans h11)
    have h14 := h10 z' (h9.symm.trans (h8.symm.trans h11))
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro w (rfl | rfl | rfl)
      exacts [h12, h13, h14]
    · rw [Set.ncard_eq_three.2 ⟨x, y, z, h3, h5, h4, rfl⟩,
        Set.ncard_eq_three.2 ⟨x', y', z', hxy, hxz, hyz, rfl⟩]

include hd hp in
/-- Moving closed curves are generic at a time exactly when the plane curves are in general position
at this time. -/
theorem isGenericAt_iff_isGeneric (t : ℝ) :
    c.IsGenericAt t ↔ Reidemeister.IsGeneric (2 * Real.pi) (c.toFun t) := by
  have h0 : ∀ y : c.Point, SameParam y.1 y.1 y.2 y.2 := fun y => ⟨rfl, 0, by simp⟩
  constructor
  · intro h
    refine ⟨Real.two_pi_pos, fun i => ((contDiff_toFun i).comp
      (contDiff_const.prodMk contDiff_id)).of_le (by simp), hp t, fun i s => ?_,
      fun i j s u h1 => ?_, fun i j k s u v h1 h2 => ?_⟩
    · obtain ⟨x, hx⟩ := exists_point c hd i s
      rw [deriv_eq hp hx]
      exact h.tangent_ne_zero x
    · obtain ⟨h1, h2⟩ := h1
      obtain ⟨x, hx⟩ := exists_point c hd i s
      obtain ⟨y, hy⟩ := exists_point c hd j u
      rw [toFun_eq hp hx, toFun_eq hp hy] at h1
      rw [deriv_eq hp hx, deriv_eq hp hy, planeDet_ne_zero_iff]
      exact h.transversal x y (fun h3 => h2 ((sameParam_iff c hd hx hy).2 h3)) h1
    · obtain ⟨x, hx⟩ := exists_point c hd i s
      obtain ⟨y, hy⟩ := exists_point c hd j u
      obtain ⟨z, hz⟩ := exists_point c hd k v
      rw [toFun_eq hp hx, toFun_eq hp hy] at h1
      rw [toFun_eq hp hy, toFun_eq hp hz] at h2
      exact (h.hasNoTriplePoint x y z h1 h2).imp (sameParam_iff c hd hx hy).2
        (Or.imp (sameParam_iff c hd hy hz).2 (sameParam_iff c hd hx hz).2)
  · intro h
    refine ⟨fun x => ?_, fun x y hne h1 => ?_, fun x y z h1 h2 => ?_⟩
    · rw [← deriv_eq hp (h0 x)]
      exact h.deriv_ne_zero _ _
    · rw [← planeDet_ne_zero_iff, ← deriv_eq hp (h0 x), ← deriv_eq hp (h0 y)]
      exact h.transversal x.1 y.1 x.2 y.2
        ⟨h1, fun h2 => hne ((sameParam_iff c hd (h0 x) (h0 y)).1 h2)⟩
    · exact (h.no_triple x.1 y.1 z.1 x.2 y.2 z.2 h1 h2).imp (sameParam_iff c hd (h0 x) (h0 y)).1
        (Or.imp (sameParam_iff c hd (h0 y) (h0 z)).1 (sameParam_iff c hd (h0 x) (h0 z)).1)

include hp in
/-- Moving closed curves are a smooth family. -/
theorem isSmoothOn (U : Set ℝ) : PlaneHomotopy.IsSmoothOn c.toFun U := fun i =>
  ⟨(contDiff_toFun i).contDiffOn, fun u _ => hp u i⟩

include hd hp in
/-- The three events and general position for closed plane curves agree with those of
`Published3.PlaneHomotopy`. -/
theorem isInGeneralPosition_iff_planeHomotopy :
    (∀ t, ((∃ x, c.IsCuspAt t x) ↔ PlaneHomotopy.IsCuspAt c.toFun t) ∧
      ((∃ x y, c.IsTangencyAt t x y) ↔ PlaneHomotopy.IsTangencyAt c.toFun t) ∧
      ((∃ x y z, c.IsTripleAt t x y z) ↔ PlaneHomotopy.IsTripleAt c.toFun t)) ∧
      (c.IsInGeneralPosition ↔ PlaneHomotopy.IsInGeneralPosition c.toFun) := by
  have h0 : ∀ y : c.Point, SameParam y.1 y.1 y.2 y.2 := fun y => ⟨rfl, 0, by simp⟩
  have h1 : ∀ t, ((∃ x, c.IsCuspAt t x) ↔ PlaneHomotopy.IsCuspAt c.toFun t) ∧
      ((∃ x y, c.IsTangencyAt t x y) ↔ PlaneHomotopy.IsTangencyAt c.toFun t) ∧
      ((∃ x y z, c.IsTripleAt t x y z) ↔ PlaneHomotopy.IsTripleAt c.toFun t) := by
    refine fun t => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨x, h⟩
      exact ⟨⟨_, Filter.univ_mem, isSmoothOn hp _⟩, _, _,
        (isCuspAt_iff_isCuspTime hd hp (h0 x) t).1 h⟩
    · rintro ⟨-, i, s, h⟩
      obtain ⟨x, hx⟩ := exists_point c hd i s
      exact ⟨x, (isCuspAt_iff_isCuspTime hd hp hx t).2 h⟩
    · rintro ⟨x, y, h⟩
      exact ⟨⟨_, Filter.univ_mem, isSmoothOn hp _⟩, _, _, _, _,
        (isTangencyAt_iff_isTangencyTime hd hp (h0 x) (h0 y) t).1 h⟩
    · rintro ⟨-, i, j, s, u, h⟩
      obtain ⟨x, hx⟩ := exists_point c hd i s
      obtain ⟨y, hy⟩ := exists_point c hd j u
      exact ⟨x, y, (isTangencyAt_iff_isTangencyTime hd hp hx hy t).2 h⟩
    · rintro ⟨x, y, z, h⟩
      exact ⟨⟨_, Filter.univ_mem, isSmoothOn hp _⟩, _, _, _, _, _, _,
        (isTripleAt_iff_isTripleTime hd hp (h0 x) (h0 y) (h0 z) t).1 h⟩
    · rintro ⟨-, i, j, k, s, u, v, h⟩
      obtain ⟨x, hx⟩ := exists_point c hd i s
      obtain ⟨y, hy⟩ := exists_point c hd j u
      obtain ⟨z, hz⟩ := exists_point c hd k v
      exact ⟨x, y, z, (isTripleAt_iff_isTripleTime hd hp hx hy hz t).2 h⟩
  refine ⟨h1, ?_⟩
  simp only [IsInGeneralPosition, PlaneHomotopy.IsInGeneralPosition, isSmoothOn hp,
    true_and, isGenericAt_iff_isGeneric hd hp, (h1 _).1, (h1 _).2.1, (h1 _).2.2]

end Closed

end Published3.MovingCurves
