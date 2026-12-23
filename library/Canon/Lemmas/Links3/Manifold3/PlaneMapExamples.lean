/-
Maps `(x, y, z) ↦ (x, H (x, y) + z²)` of `ℝ³` to the plane.
-/
import Canon.Lemmas.Links3.Manifold3.PlaneMapForm
import Canon.Lemmas.Links3.Manifold3.PlaneMapGraph
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.ParametricMorse
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Families of functions of one variable as maps of space to the plane

A family `H` of functions of one variable gives the map `(x, y, z) ↦ (x, H (x, y) + z²)` of `ℝ³` to
the plane.  Its singular points are the critical points of the functions of the family.  A local
minimum with positive second derivative gives a definite fold point, a local maximum with negative
second derivative an indefinite one, and the birth of two critical points a cusp.

## Main results

* `Published3.PlaneMap.familyMap`: the map.
* `Published3.PlaneMap.mem_criticalSet_familyMap_iff`: its singular points.
-/

open Filter Set
open scoped Manifold ContDiff Topology

namespace Published3.PlaneMap

/-- The coordinates of `ℝ³`. -/
noncomputable def space : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.1, p.2.1, p.2.2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun c p => by ext i; fin_cases i <;> simp
      invFun := fun p => (p 0, p 1, p 2)
      left_inv := fun p => by simp
      right_inv := fun p => by ext i; fin_cases i <;> simp }

theorem space_apply (p : ℝ × ℝ × ℝ) : space p = !₂[p.1, p.2.1, p.2.2] := rfl

theorem isLocalDiffeomorphAt_space (p : ℝ × ℝ × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ space p :=
  space.toDiffeomorph.isLocalDiffeomorph p

/-- The map `(x, y, z) ↦ (x, H (x, y) + z²)` of `ℝ³` to the plane. -/
noncomputable def familyMap (H : ℝ × ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  (q 0, H (q 0, q 1) + q 2 ^ 2)

variable {H : ℝ × ℝ → ℝ} {q : EuclideanSpace ℝ (Fin 3)}

theorem familyMap_space (p : ℝ × ℝ × ℝ) : familyMap H (space p) =
    (p.1, H (p.1, p.2.1) + p.2.2 ^ 2) :=
  rfl

theorem contMDiff_familyMap (hH : ContDiff ℝ ∞ H) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ (familyMap H) := by
  have h : ∀ i, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q i := fun i =>
    contDiff_piLp_apply 2
  exact ((h 0).prodMk ((hH.comp ((h 0).prodMk (h 1))).add ((h 2).pow 2))).contMDiff

/-- **The singular points** are the critical points of the functions of the family. -/
theorem mem_criticalSet_familyMap_iff (hH : ContDiff ℝ ∞ H) {b : ℝ}
    (hb : HasDerivAt (fun t => H (q 0, t)) b (q 1)) :
    q ∈ Manifold.criticalSet (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (familyMap H) ↔ b = 0 ∧ q 2 = 0 := by
  have h1 := (eventually_mem_criticalSet_iff (F := familyMap H)
    (isLocalDiffeomorphAt_space (space.symm q))
    ((Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ∞).isLocalDiffeomorph _) rfl
    (G := fun p => (p.1, H (p.1, p.2.1) + p.2.2 ^ 2)) (by fun_prop)
    (Eventually.of_forall fun p => rfl)).self_of_nhds
  rw [space.apply_symm_apply] at h1
  have hb' : HasDerivAt (fun t => H (q 0, t) + q 2 ^ 2) b (q 1) := hb.add_const _
  have hc : HasDerivAt (fun t => H (q 0, q 1) + t ^ 2) (2 * q 2) (q 2) := by
    simpa using ((hasDerivAt_id (q 2)).pow 2).const_add (H (q 0, q 1))
  rw [h1, not_surjective_fderiv_iff (h := fun p => H (p.1, p.2.1) + p.2.2 ^ 2)
    ((by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => H (p.1, p.2.1) + p.2.2 ^ 2).differentiable
      (by simp) _) hb' hc]
  simp

/-- The Morse lemma for a family: near a critical point with nonvanishing second derivative the map
is `(s, v, w) ↦ (s, ψ s + (ε v² + w²) / 2)` in a parametrization, and `ε` is the sign of the second
derivative. -/
theorem exists_familyMap_eq (hH : ContDiff ℝ ∞ H) {H' : ℝ × ℝ → ℝ} {d : ℝ}
    (hH' : ∀ s t, HasDerivAt (fun t => H (s, t)) (H' (s, t)) t) (h1 : H' (q 0, q 1) = 0)
    (hd : HasDerivAt (fun t => H' (q 0, t)) d (q 1)) (hd0 : d ≠ 0) (hz : q 2 = 0) :
    ∃ (ε : ℝ) (κ : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (ψ : ℝ → ℝ), |ε| = 1 ∧ 0 < ε * d ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ κ (q 0, 0) ∧ κ (q 0, 0) = q ∧ ContDiff ℝ ∞ ψ ∧
      ∀ᶠ p in 𝓝 (q 0, (0 : ℝ × ℝ)),
        familyMap H (κ p) = (p.1, ψ p.1 + (ε * p.2.1 ^ 2 + p.2.2 ^ 2) / 2) := by
  have hf : ∀ p, fderiv ℝ H p (0, 1) = H' p := fun p => by
    have h2 : HasDerivAt (fun t : ℝ => (p.1, t)) (0, 1) p.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact ((hH.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 h2).unique (hH' p.1 p.2)
  have hf' : ContDiff ℝ ∞ H' := by
    have h2 : ContDiff ℝ ∞ fun p => fderiv ℝ H p (0, 1) :=
      (hH.fderiv_right (by simp)).clm_apply contDiff_const
    simpa only [hf] using h2
  have hf2 : fderiv ℝ H' (q 0, q 1) (0, 1) = d := by
    have h2 : HasDerivAt (fun t : ℝ => (q 0, t)) (0, 1) (q 1) :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact ((hf'.differentiable (by simp) (q 0, q 1)).hasFDerivAt.comp_hasDerivAt (q 1) h2).unique hd
  obtain ⟨ε, Y, hε, hY, hY0, hYd, -, he⟩ := ParametricMorse.exists_square hH (p₀ := q 0) (y₀ := q 1)
    (by rw [hf, h1]) (by simpa only [hf, hf2] using hd0)
  -- the sign
  have hYt : Tendsto (fun v => Y (q 0, v)) (𝓝 0) (𝓝 (q 1)) := by
    have h2 : Continuous fun v => Y (q 0, v) := hY.continuous.comp (by fun_prop)
    simpa [hY0] using h2.tendsto 0
  have hev : ∀ᶠ v in 𝓝 (0 : ℝ), H (q 0, Y (q 0, v)) = H (q 0, q 1) + ε * v ^ 2 / 2 := by
    have h2 : Tendsto (fun v : ℝ => (q 0, v)) (𝓝 0) (𝓝 (q 0, 0)) :=
      Continuous.tendsto (by fun_prop) 0
    filter_upwards [h2.eventually he] with v hv
    rw [hv, hY0]
  have hder : deriv (fun t => H (q 0, t)) = fun t => H' (q 0, t) := funext fun t => (hH' _ t).deriv
  have hsign : 0 < ε * d := by
    rcases (abs_eq zero_le_one).1 hε with rfl | rfl
    · rw [one_mul]
      by_contra hneg
      have h2 := isLocalMax_of_deriv_deriv_neg (f := fun t => H (q 0, t)) (x₀ := q 1)
        (by rw [hder, hd.deriv]; exact lt_of_le_of_ne (not_lt.1 hneg) hd0) (by rw [hder]; exact h1)
        (hH' _ _).continuousAt
      obtain ⟨v, ⟨hv1, hv2⟩, hv3⟩ := (((hYt.eventually h2).and hev).filter_mono
        nhdsWithin_le_nhds |>.and self_mem_nhdsWithin : ∀ᶠ v in 𝓝[≠] (0 : ℝ), _).exists
      simp only [hv2] at hv1
      have := sq_pos_of_ne_zero hv3
      linarith
    · by_contra hneg
      have h2 := isLocalMin_of_deriv_deriv_pos (f := fun t => H (q 0, t)) (x₀ := q 1)
        (by rw [hder, hd.deriv]; exact lt_of_le_of_ne (by linarith) hd0.symm)
          (by rw [hder]; exact h1)
        (hH' _ _).continuousAt
      obtain ⟨v, ⟨hv1, hv2⟩, hv3⟩ := (((hYt.eventually h2).and hev).filter_mono
        nhdsWithin_le_nhds |>.and self_mem_nhdsWithin : ∀ᶠ v in 𝓝[≠] (0 : ℝ), _).exists
      simp only [hv2] at hv1
      have := sq_pos_of_ne_zero hv3
      linarith
  -- the parametrization
  set r : ℝ := (√2)⁻¹ with hr
  have hr0 : r ≠ 0 := by positivity
  have hr2 : r ^ 2 = 1 / 2 := by
    rw [hr, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  let S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1, Y (p.1, p.2.1), r * p.2.2)
  have hSs : ContDiff ℝ ∞ S := by fun_prop
  have hS : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ S (q 0, 0) := by
    have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1))
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) (q 0, 0) :=
      ContinuousLinearMap.hasFDerivAt ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
    have h3 := (hY.differentiable (by simp) (q 0, 0)).hasFDerivAt.comp (q 0, (0 : ℝ × ℝ)) h2
    have h4 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => r * p.2.2) (r • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (q 0, (0 : ℝ × ℝ)) := by
      exact ContinuousLinearMap.hasFDerivAt (r • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
    have h5 : HasFDerivAt S _ (q 0, 0) := hasFDerivAt_fst.prodMk (h3.prodMk h4)
    refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (Eventually.of_forall fun p => hSs.contDiffAt) h5 ?_
    have hi : Function.Injective (ContinuousLinearMap.toLinearMap
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (((fderiv ℝ Y (q 0, 0)).comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))).prod
            (r • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ
              (ℝ × ℝ)))))) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have e1 : v.1 = 0 := congrArg (fun p => p.1) hv
      have e2 : fderiv ℝ Y (q 0, 0) (v.1, v.2.1) = 0 := congrArg (fun p => p.2.1) hv
      have e3 : r * v.2.2 = 0 := congrArg (fun p => p.2.2) hv
      have e4 : ((v.1, v.2.1) : ℝ × ℝ) = v.2.1 • (0, 1) := by simp [e1]
      rw [e4, map_smul, smul_eq_mul] at e2
      exact Prod.ext e1 (Prod.ext ((mul_eq_zero.1 e2).resolve_right hYd.ne')
        ((mul_eq_zero.1 e3).resolve_left hr0))
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  refine ⟨ε, space ∘ S, fun s => H (s, Y (s, 0)), hε, hsign,
    IsLocalDiffeomorphAt.comp (hf := hS) (hg := isLocalDiffeomorphAt_space _), ?_, by fun_prop, ?_⟩
  · ext i
    fin_cases i
    · rfl
    · exact hY0
    · simpa [S, space_apply] using hz.symm
  · have h2 : Tendsto (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) (𝓝 (q 0, 0)) (𝓝 (q 0, 0)) :=
      Continuous.tendsto (by fun_prop) _
    filter_upwards [h2.eventually he] with p hp
    refine Prod.ext rfl ?_
    show H (p.1, Y (p.1, p.2.1)) + (r * p.2.2) ^ 2 = _
    rw [hp, mul_pow, hr2]
    ring

/-- **A local minimum of a function of the family gives a definite fold point.** -/
theorem hasForm_familyMap_of_pos (hH : ContDiff ℝ ∞ H) {H' : ℝ × ℝ → ℝ} {d : ℝ}
    (hH' : ∀ s t, HasDerivAt (fun t => H (s, t)) (H' (s, t)) t) (h1 : H' (q 0, q 1) = 0)
    (hd : HasDerivAt (fun t => H' (q 0, t)) d (q 1)) (hd0 : 0 < d) (hz : q 2 = 0) :
    HasForm (familyMap H) q fun p => (p.1, p.2.1 ^ 2 + p.2.2 ^ 2) := by
  obtain ⟨ε, κ, ψ, hε, hεd, hκ, hκ0, hψ, he⟩ := exists_familyMap_eq hH hH' h1 hd hd0.ne' hz
  have hε1 : ε = 1 := by
    rcases (abs_eq zero_le_one).1 hε with h | h
    · exact h
    · rw [h] at hεd
      linarith
  have h := hasForm_of_graph (F := familyMap H) (Q := fun p => p.1 ^ 2 + p.2 ^ 2) (by simp) hκ
    (one_div_ne_zero two_ne_zero) hψ (he.mono fun p hp => by
      rw [hp, hε1]
      refine Prod.ext rfl ?_
      simp only
      ring)
  rwa [hκ0] at h

/-- **A local maximum of a function of the family gives an indefinite fold point.** -/
theorem hasForm_familyMap_of_neg (hH : ContDiff ℝ ∞ H) {H' : ℝ × ℝ → ℝ} {d : ℝ}
    (hH' : ∀ s t, HasDerivAt (fun t => H (s, t)) (H' (s, t)) t) (h1 : H' (q 0, q 1) = 0)
    (hd : HasDerivAt (fun t => H' (q 0, t)) d (q 1)) (hd0 : d < 0) (hz : q 2 = 0) :
    HasForm (familyMap H) q fun p => (p.1, p.2.1 * p.2.2) := by
  obtain ⟨ε, κ, ψ, hε, hεd, hκ, hκ0, hψ, he⟩ := exists_familyMap_eq hH hH' h1 hd hd0.ne hz
  have hε1 : ε = -1 := by
    rcases (abs_eq zero_le_one).1 hε with h | h
    · rw [h] at hεd
      linarith
    · exact h
  let L : (ℝ × ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ ℝ × ℝ × ℝ :=
    { toFun := fun p => (p.1, p.2.1 - p.2.2, p.2.1 + p.2.2)
      invFun := fun p => (p.1, (p.2.2 + p.2.1) / 2, (p.2.2 - p.2.1) / 2)
      left_inv := fun p => Prod.ext rfl (Prod.ext (by simp only; ring) (by simp only; ring))
      right_inv := fun p => Prod.ext rfl (Prod.ext (by simp only; ring) (by simp only; ring))
      contMDiff_toFun := (by fun_prop :
        ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1, p.2.1 - p.2.2, p.2.1 + p.2.2)).contMDiff
      contMDiff_invFun := (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        (p.1, (p.2.2 + p.2.1) / 2, (p.2.2 - p.2.1) / 2)).contMDiff }
  have hL : L (q 0, 0) = (q 0, 0) := Prod.ext rfl (Prod.ext (sub_self 0) (add_zero 0))
  have hLt : Tendsto L (𝓝 (q 0, 0)) (𝓝 (q 0, 0)) := by
    have h := L.continuous.tendsto (q 0, 0)
    rwa [hL] at h
  have hκL : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (κ ∘ L) (q 0, 0) := by
    rw [← hL] at hκ
    exact IsLocalDiffeomorphAt.comp (hf := L.isLocalDiffeomorph _) (hg := hκ)
  have h := hasForm_of_graph (F := familyMap H) (Q := fun p => p.1 * p.2) (by simp) hκL
    (two_ne_zero (α := ℝ)) hψ ((hLt.eventually he).mono fun p hp => by
      rw [Function.comp_apply, hp, hε1]
      refine Prod.ext rfl ?_
      show ψ p.1 + (-1 * (p.2.1 - p.2.2) ^ 2 + (p.2.1 + p.2.2) ^ 2) / 2 =
        ψ p.1 + 2 * (p.2.1 * p.2.2)
      ring)
  rwa [Function.comp_apply, hL, hκ0] at h

/-- **The birth of two critical points gives a cusp**: the family `(x, y) ↦ g(y)³ - 3 x g(y)`, for a
smooth function `g` with a regular zero at `y₀`. -/
theorem hasForm_familyMap_cusp {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {y₀ c : ℝ} (h0 : g y₀ = 0)
    (hc : HasDerivAt g c y₀) (hc0 : c ≠ 0) :
    HasForm (familyMap fun p => g p.2 ^ 3 - 3 * p.1 * g p.2) !₂[0, y₀, 0]
      fun p => (p.1, p.2.1 ^ 3 + p.1 * p.2.1 + p.2.2 ^ 2) := by
  let S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (-3 * p.1, g p.2.1, p.2.2)
  have hSs : ContDiff ℝ ∞ S := by fun_prop
  have hS0 : S (0, y₀, 0) = 0 := Prod.ext (mul_zero _) (Prod.ext h0 rfl)
  have hS : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ S (0, y₀, 0) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (0, y₀, 0) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => g p.2.1) (c • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (0, y₀, 0) :=
      HasDerivAt.comp_hasFDerivAt (0, y₀, 0) hc h1
    have h3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => -3 * p.1) ((-3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ
        (ℝ × ℝ)) (0, y₀, 0) := ((-3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt
    have h4 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (0, y₀, 0) :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (Eventually.of_forall fun p => hSs.contDiffAt) (h3.prodMk (h2.prodMk h4)) ⟨?_, fun v => ?_⟩
    · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have e1 : -3 * v.1 = 0 := congrArg (fun p => p.1) hv
      have e2 : c * v.2.1 = 0 := congrArg (fun p => p.2.1) hv
      have e3 : v.2.2 = 0 := congrArg (fun p => p.2.2) hv
      exact Prod.ext (by simpa using e1) (Prod.ext ((mul_eq_zero.1 e2).resolve_left hc0) e3)
    · exact ⟨(v.1 / -3, v.2.1 / c, v.2.2), Prod.ext (mul_div_cancel₀ _ (by norm_num))
        (Prod.ext (mul_div_cancel₀ _ hc0) rfl)⟩
  let η : (ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ ℝ × ℝ :=
    { toFun := fun p => (p.1 / -3, p.2)
      invFun := fun p => (-3 * p.1, p.2)
      left_inv := fun p => Prod.ext (mul_div_cancel₀ _ (by norm_num)) rfl
      right_inv := fun p => Prod.ext (mul_div_cancel_left₀ _ (by norm_num)) rfl
      contMDiff_toFun := (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 / -3, p.2)).contMDiff
      contMDiff_invFun := (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => (-3 * p.1, p.2)).contMDiff }
  obtain ⟨κ, h1, h2, h3⟩ := exists_parametrization
    (F := familyMap fun p => g p.2 ^ 3 - 3 * p.1 * g p.2)
    (R := fun p => η (p.1, p.2.1 ^ 3 + p.1 * p.2.1 + p.2.2 ^ 2))
    (isLocalDiffeomorphAt_space (0, y₀, 0)) hS (Eventually.of_forall fun p => by
      refine Prod.ext (mul_div_cancel_left₀ _ (by norm_num)).symm ?_
      show g p.2.1 ^ 3 - 3 * p.1 * g p.2.1 + p.2.2 ^ 2 =
        g p.2.1 ^ 3 + -3 * p.1 * g p.2.1 + p.2.2 ^ 2
      ring)
  rw [hS0] at h1 h2 h3
  have hη0 : η 0 = 0 := Prod.ext (zero_div _) rfl
  refine ⟨κ, η, h1, h2, η.isLocalDiffeomorph 0, hη0.trans ?_, h3⟩
  exact Prod.ext rfl (by simp [familyMap, h0])

/-- The family `y³ - 3 x y` at the points `(t², t, 0)`: definite folds for `t > 0`, indefinite folds
for `t < 0`, and a cusp for `t = 0`. -/
theorem hasForm_birth (t : ℝ) :
    (0 < t → HasForm (familyMap fun p => p.2 ^ 3 - 3 * p.1 * p.2) !₂[t ^ 2, t, 0]
      fun p => (p.1, p.2.1 ^ 2 + p.2.2 ^ 2)) ∧
    (t < 0 → HasForm (familyMap fun p => p.2 ^ 3 - 3 * p.1 * p.2) !₂[t ^ 2, t, 0]
      fun p => (p.1, p.2.1 * p.2.2)) ∧
    (t = 0 → HasForm (familyMap fun p => p.2 ^ 3 - 3 * p.1 * p.2) !₂[t ^ 2, t, 0]
      fun p => (p.1, p.2.1 ^ 3 + p.1 * p.2.1 + p.2.2 ^ 2)) := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 ^ 3 - 3 * p.1 * p.2 := by fun_prop
  have h1 : ∀ s t : ℝ, HasDerivAt (fun t => t ^ 3 - 3 * s * t)
      ((fun p : ℝ × ℝ => 3 * p.2 ^ 2 - 3 * p.1) (s, t)) t := fun s t => by
    simpa using (hasDerivAt_pow 3 t).fun_sub ((hasDerivAt_id t).const_mul (3 * s))
  have h2 : HasDerivAt (fun u : ℝ => 3 * u ^ 2 - 3 * t ^ 2) (6 * t) t := by
    refine (((hasDerivAt_pow 2 t).const_mul 3).sub_const (3 * t ^ 2)).congr_deriv ?_
    simp
    ring
  refine ⟨fun ht => hasForm_familyMap_of_pos (q := !₂[t ^ 2, t, 0])
    (H' := fun p => 3 * p.2 ^ 2 - 3 * p.1) hs h1 (by simp) h2 (by linarith) rfl, fun ht =>
    hasForm_familyMap_of_neg (q := !₂[t ^ 2, t, 0]) (H' := fun p => 3 * p.2 ^ 2 - 3 * p.1) hs h1
    (by simp) h2 (by linarith) rfl, ?_⟩
  rintro rfl
  rw [zero_pow two_ne_zero]
  exact hasForm_familyMap_cusp (g := fun t => t) contDiff_id rfl (hasDerivAt_id 0) one_ne_zero

/-- The singular points of the family `y³ - 3 x y` form the curve `(t², t, 0)`. -/
theorem singularPoints_birth :
    singularPoints (familyMap fun p => p.2 ^ 3 - 3 * p.1 * p.2) univ =
      range fun t : ℝ => (!₂[t ^ 2, t, 0] : EuclideanSpace ℝ (Fin 3)) := by
  ext q
  have h1 : HasDerivAt (fun t => t ^ 3 - 3 * q 0 * t) (3 * q 1 ^ 2 - 3 * q 0) (q 1) := by
    simpa using (hasDerivAt_pow 3 (q 1)).fun_sub ((hasDerivAt_id (q 1)).const_mul (3 * q 0))
  rw [singularPoints, univ_inter, mem_criticalSet_familyMap_iff
    (H := fun p => p.2 ^ 3 - 3 * p.1 * p.2)
    (by fun_prop) h1]
  constructor
  · rintro ⟨h2, h3⟩
    refine ⟨q 1, ?_⟩
    ext i
    fin_cases i
    · show q 1 ^ 2 = q 0
      linarith
    · rfl
    · exact h3.symm
  · rintro ⟨t, rfl⟩
    exact ⟨by simp, rfl⟩

/-- Three minima with the same value: the singular points with value `0` of the family
`(y (y² - 1))²`. -/
theorem mem_singularPoints_threeMinima_iff (q : EuclideanSpace ℝ (Fin 3)) :
    (q ∈ singularPoints (familyMap fun p => (p.2 * (p.2 ^ 2 - 1)) ^ 2) univ ∧
      familyMap (fun p => (p.2 * (p.2 ^ 2 - 1)) ^ 2) q = 0) ↔
      q = !₂[0, 0, 0] ∨ q = !₂[0, 1, 0] ∨ q = !₂[0, -1, 0] := by
  have h0 : HasDerivAt (fun t : ℝ => t * (t ^ 2 - 1)) (3 * q 1 ^ 2 - 1) (q 1) := by
    refine ((hasDerivAt_id (q 1)).fun_mul ((hasDerivAt_pow 2 (q 1)).sub_const 1)).congr_deriv ?_
    simp
    ring
  have h1 : HasDerivAt (fun t : ℝ => (t * (t ^ 2 - 1)) ^ 2)
      (2 * (q 1 * (q 1 ^ 2 - 1)) * (3 * q 1 ^ 2 - 1)) (q 1) := by
    simpa using h0.fun_pow 2
  rw [singularPoints, univ_inter, mem_criticalSet_familyMap_iff
    (H := fun p => (p.2 * (p.2 ^ 2 - 1)) ^ 2) (by fun_prop) h1]
  constructor
  · rintro ⟨⟨-, h3⟩, h4⟩
    have h5 : q 0 = 0 := congrArg Prod.fst h4
    have h6 : (q 1 * (q 1 ^ 2 - 1)) ^ 2 + q 2 ^ 2 = 0 := congrArg Prod.snd h4
    have h9 : ∀ r, q 1 = r → q = !₂[0, r, 0] := fun r hr => by
      ext i
      fin_cases i
      exacts [h5, hr, h3]
    rw [h3, zero_pow two_ne_zero, add_zero, sq_eq_zero_iff, mul_eq_zero, sub_eq_zero, sq,
      mul_self_eq_one_iff] at h6
    exact h6.imp (h9 0) (Or.imp (h9 1) (h9 (-1)))
  · rintro (rfl | rfl | rfl) <;> exact ⟨⟨by simp, rfl⟩, Prod.ext rfl (by simp [familyMap])⟩

/-- Two cusps with the same value: the singular points with value `0` of the family `g³ - 3 x g`,
for `g = y² - 1`. -/
theorem mem_singularPoints_twoCusps_iff (q : EuclideanSpace ℝ (Fin 3)) :
    (q ∈ singularPoints (familyMap fun p => (p.2 ^ 2 - 1) ^ 3 - 3 * p.1 * (p.2 ^ 2 - 1)) univ ∧
      familyMap (fun p => (p.2 ^ 2 - 1) ^ 3 - 3 * p.1 * (p.2 ^ 2 - 1)) q = 0) ↔
      q = !₂[0, 1, 0] ∨ q = !₂[0, -1, 0] := by
  have h0 : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * q 1) (q 1) := by
    simpa using (hasDerivAt_pow 2 (q 1)).sub_const 1
  have h1 : HasDerivAt (fun t : ℝ => (t ^ 2 - 1) ^ 3 - 3 * q 0 * (t ^ 2 - 1))
      (3 * (q 1 ^ 2 - 1) ^ 2 * (2 * q 1) - 3 * q 0 * (2 * q 1)) (q 1) := by
    simpa using (h0.fun_pow 3).fun_sub (h0.const_mul (3 * q 0))
  rw [singularPoints, univ_inter, mem_criticalSet_familyMap_iff
    (H := fun p => (p.2 ^ 2 - 1) ^ 3 - 3 * p.1 * (p.2 ^ 2 - 1)) (by fun_prop) h1]
  constructor
  · rintro ⟨⟨-, h3⟩, h4⟩
    have h5 : q 0 = 0 := congrArg Prod.fst h4
    have h6 : (q 1 ^ 2 - 1) ^ 3 - 3 * q 0 * (q 1 ^ 2 - 1) + q 2 ^ 2 = 0 := congrArg Prod.snd h4
    have h9 : ∀ r, q 1 = r → q = !₂[0, r, 0] := fun r hr => by
      ext i
      fin_cases i
      exacts [h5, hr, h3]
    rw [h3, h5, mul_zero, zero_mul, sub_zero, zero_pow two_ne_zero, add_zero,
      pow_eq_zero_iff three_ne_zero, sub_eq_zero, sq, mul_self_eq_one_iff] at h6
    exact h6.imp (h9 1) (h9 (-1))
  · rintro (rfl | rfl) <;> exact ⟨⟨by simp, rfl⟩, Prod.ext rfl (by simp [familyMap])⟩

/-- The map `(x, y, z) ↦ (x² + y² + z², 0)` has the differential `0` at the origin. -/
theorem mfderiv_normSq :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun q : EuclideanSpace ℝ (Fin 3) => (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2, (0 : ℝ))) 0 = 0 := by
  have h1 : ∀ i, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q i ^ 2)
      (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := fun i => by
    have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q i)
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    simpa using HasFDerivAt.pow h2 2
  have h2 := (((h1 0).fun_add (h1 1)).fun_add (h1 2)).prodMk (hasFDerivAt_const (0 : ℝ) 0)
  refine h2.hasMFDerivAt.mfderiv.trans (ContinuousLinearMap.ext fun v => Prod.ext ?_ rfl)
  show ((0 + 0 + 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) v = 0
  simp

end Published3.PlaneMap
