/-
Every link in the solid torus gives a satellite.
-/
import Canon.Published2.BraidSatellite
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Existence of satellites

## Main results

* `Published2.BraidSatellite.exists_isSatellite_iff`: the patterns that have a satellite are the
  links in the open solid torus.
* `Published2.BraidSatellite.exists_isSatellite`: in particular every closed braid of the solid
  torus has a satellite.
-/

open scoped Manifold ContDiff

namespace Published2.BraidSatellite

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {m : ℕ}

/-- The patterns that have a satellite are the links in the open solid torus: the families of smooth
curves that close up modulo `2π`, whose velocities do not vanish, and that neither meet themselves
nor each other. -/
theorem exists_isSatellite_iff {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)
    {Q : Fin m → ℝ → ℝ × ℂ} : (∃ S : Knot.Link (𝓡 3) M m, IsSatellite T Q S) ↔
      (∀ i, ContDiff ℝ ∞ (Q i)) ∧ (∀ i t, ‖(Q i t).2‖ < 1) ∧
      (∀ i t, ∃ k : ℤ, Q i (t + 2 * Real.pi) = Q i t + (k * (2 * Real.pi), 0)) ∧
      (∀ i t, deriv (Q i) t ≠ 0) ∧
      ∀ i j s t, (∃ k : ℤ, (Q i s).1 - (Q j t).1 = k * (2 * Real.pi)) → (Q i s).2 = (Q j t).2 →
        i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hT {p q : ℝ × ℂ} {k : ℤ} (h1 : p.1 - q.1 = k * (2 * Real.pi)) (h2 : p.2 = q.2) :
      T 0 p = T 0 q := by
    have h : Function.Periodic (fun θ => T 0 (θ, q.2)) (2 * Real.pi) :=
      fun θ => T.periodic 0 θ q.2
    rw [← Prod.mk.eta (p := p), h2, sub_eq_iff_eq_add'.1 h1]
    exact h.int_mul k q.1
  have hd {Q : ℝ → ℝ × ℂ} (hQ : ContDiff ℝ ∞ Q) (t : ℝ) :
      HasDerivAt (fun s => (Q s).1) (deriv Q t).1 t ∧
        HasDerivAt (fun s => (Q s).2) (deriv Q t).2 t :=
    have h := (hQ.differentiable (by simp) t).hasDerivAt
    ⟨(ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t h,
      (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t h⟩
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨hS.contDiff_pattern, hS.norm_place_lt_one, fun i t => ?_, fun i t h => ?_,
      fun i j s t ⟨k, hk⟩ h => S.injective ((hS.apply_eq i s).trans ((hT hk h).trans
        (hS.apply_eq j t).symm))⟩
    · have h := S.periodic i t
      rw [hS.apply_eq, hS.apply_eq] at h
      obtain ⟨-, h2, k, hk⟩ := T.injective h
      exact ⟨k, Prod.ext (sub_eq_iff_eq_add'.1 hk) (by simpa using h2)⟩
    · refine S.mfderiv_ne_zero i t ?_
      obtain ⟨h1, h2⟩ := hd (hS.contDiff_pattern i) t
      rw [h] at h1 h2
      have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (Q i) t 0 := by
        have h := h1.hasFDerivAt.hasMFDerivAt.prodMk h2.hasFDerivAt.hasMFDerivAt
        simp only [Prod.fst_zero, Prod.snd_zero, ContinuousLinearMap.toSpanSingleton_zero] at h
        exact h
      have h4 := ((T.contMDiff 0).mdifferentiable (by simp) (Q i t)).hasMFDerivAt.comp t h3
      rw [show S i = T 0 ∘ Q i from funext (hS.apply_eq i), h4.mfderiv]
      exact ContinuousLinearMap.comp_zero _
  · rintro ⟨hQ, hb, hper, hd', hinj⟩
    refine ⟨{
      isManifold := K.isManifold
      t2Space := K.t2Space
      toFun := fun i t => T 0 (Q i t)
      contMDiff' := fun i => Knot.Tube.contMDiff_comp_curve (T.contMDiff 0) (hQ i).fst (hQ i).snd
      periodic' := fun i t => ?_
      mfderiv_ne_zero' := fun i t =>
        Knot.Tube.mfderiv_comp_ne_zero (T.contMDiff 0) (hd (hQ i) t).1 (hd (hQ i) t).2
          (by
            by_contra! h
            exact hd' i t (Prod.ext h.1 h.2))
          (T.mfderiv_injective 0 _)
      injective' := fun i j s t h => ?_ }, hQ, hb, fun i t => rfl⟩
    · obtain ⟨k, hk⟩ := hper i t
      exact hT (k := k) (by simp [hk]) (by simp [hk])
    · obtain ⟨-, hz, k, hk⟩ := T.injective h
      exact hinj i j s t ⟨k, hk⟩ hz

/-- Every tube of a knot carries every closed braid of the solid torus to a satellite of the knot:
the component `i` of the braid runs `n i` times along the torus, at the place `w i t` of the disc at
the time `t`. -/
theorem exists_isSatellite {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K) {n : Fin m → ℕ}
    {w : Fin m → ℝ → ℂ} (hn : ∀ i, 0 < n i) (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (hper : ∀ i, Function.Periodic (w i) (2 * Real.pi)) (hb : ∀ i t, ‖w i t‖ < 1)
    (hinj : ∀ i j s t, (∃ k : ℤ, n i * s - n j * t = k * (2 * Real.pi)) → w i s = w j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ S : Knot.Link (𝓡 3) M m, IsSatellite T (fun i t => (n i * t, w i t)) S := by
  refine (exists_isSatellite_iff T).2 ⟨fun i => (contDiff_const.mul contDiff_id).prodMk (hw i), hb,
    fun i t => ⟨n i, ?_⟩, fun i t h => ?_, hinj⟩
  · simp [hper i t, mul_add]
  · have h1 : HasDerivAt (fun s : ℝ => ((n i * s, w i s) : ℝ × ℂ)) (n i, deriv (w i) t) t := by
      simpa using HasDerivAt.prodMk ((hasDerivAt_id t).const_mul (n i : ℝ))
        ((hw i).differentiable (by simp) t).hasDerivAt
    rw [h1.deriv] at h
    exact (hn i).ne' (by simpa using congrArg Prod.fst h)

end Published2.BraidSatellite
