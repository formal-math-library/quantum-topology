/-
General position of the seams of a foam by small shifts.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.LocalMove
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.RegularParameters
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# General position of seams

The seams of a foam are moved by subtracting small multiples of one function `β` from its gaps. For
almost all multiples they are in general position wherever `β` does not vanish.

## Main definitions

* `FoamCat.SpaceFoam.IsGenericAt`: the seams through a point are in general position.
* `FoamCat.SpaceFoam.shift`: the shifted gaps.

## Main results

* `FoamCat.SpaceFoam.ae_isGenericAt_shift`: general position.
-/

open Set Filter MeasureTheory
open scoped ContDiff

noncomputable section

namespace FoamCat.SpaceFoam

variable {N : ℕ} {g g' : ℕ → ℂ → ℝ} {β : ℂ → ℝ} {z : ℂ}

/-- The seams with the equations `g k = 0` are in general position at the point `z`: they are
smooth, two of them cross each other and no three of them meet. -/
structure IsGenericAt (g : ℕ → ℂ → ℝ) (z : ℂ) : Prop where
  seam : ∀ k, g k z = 0 → fderiv ℝ (g k) z ≠ 0
  vertex : ∀ k l, k < l → g k z = 0 → g l z = 0 → dx (g k) z * dt (g l) z ≠ dt (g k) z * dx (g l) z
  corner : ∀ k l m, k < l → l < m → g k z = 0 → g l z = 0 → g m z ≠ 0

/-- General position at a point depends on the values and the derivatives there. -/
theorem IsGenericAt.congr (h : IsGenericAt g z) (h0 : ∀ k, g' k z = g k z)
    (h1 : ∀ k, fderiv ℝ (g' k) z = fderiv ℝ (g k) z) : IsGenericAt g' z where
  seam k hk := by
    rw [h1]
    exact h.seam k (by rwa [← h0])
  vertex k l hkl hk hl := by
    rw [dx, dx, dt, dt, h1, h1]
    exact h.vertex k l hkl (by rwa [← h0]) (by rwa [← h0])
  corner k l m hkl hlm hk hl := by
    rw [h0]
    exact h.corner k l m hkl hlm (by rwa [← h0]) (by rwa [← h0])

/-- The multiple of `β` that is subtracted from the gap `k`. -/
def coeff (c : Fin N → ℝ) (k : ℕ) : ℝ :=
  if h : 0 < k ∧ k < N then c ⟨k, h.2⟩ else 0

/-- The gaps `g`, shifted by multiples of `β`. -/
def shift (c : Fin N → ℝ) (β : ℂ → ℝ) (g : ℕ → ℂ → ℝ) (k : ℕ) (z : ℂ) : ℝ :=
  g k z - coeff c k * β z

/-- A functional on the plane in coordinates. -/
theorem apply_eq_re_im (f : ℂ →L[ℝ] ℝ) (v : ℂ) : f v = v.re * f 1 + v.im * f Complex.I := by
  conv_lhs => rw [← Complex.re_add_im v]
  have h1 : (v.re : ℂ) = v.re • (1 : ℂ) := by simp
  have h2 : (v.im : ℂ) * Complex.I = v.im • Complex.I := by simp
  rw [map_add, h1, h2, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Two functionals on the plane are independent if some vector is seen by the second one only. -/
theorem mul_ne_mul_of_apply {f f' : ℂ →L[ℝ] ℝ} {v w : ℂ} (h₁ : f v = 1) (h₂ : f w = 0)
    (h₃ : f' w = 1) : f 1 * f' Complex.I ≠ f Complex.I * f' 1 := fun h => by
  rw [apply_eq_re_im] at h₁ h₂ h₃
  refine one_ne_zero (α := ℝ) ?_
  linear_combination (v.re * w.im - v.im * w.re) * h + (v.re * f' 1 + v.im * f' Complex.I) * h₂ -
    (w.re * f' 1 + w.im * f' Complex.I) * h₁ - h₃

/-- Finitely many shifted gaps have a common zero with independent derivatives only, for almost all
multiples. -/
theorem ae_surjective_shift {m : ℕ} {s : Fin m → Fin N} (hs : Function.Injective s)
    (hg : ∀ k, ContDiff ℝ ∞ (g k)) (hβ : ContDiff ℝ ∞ β) :
    ∀ᵐ c : Fin N → ℝ, ∀ z, β z ≠ 0 → (∀ i, g (s i) z - c (s i) * β z = 0) →
      Function.Surjective fun v i => fderiv ℝ (fun z => g (s i) z - c (s i) * β z) z v := by
  let F : (Fin N → ℝ) × ℂ → Fin m → ℝ := fun q i => g (s i) q.2 - q.1 (s i) * β q.2
  have hF : ContDiff ℝ ∞ F := contDiff_pi.2 fun i => ((hg (s i)).comp contDiff_snd).sub
    (((contDiff_apply ℝ ℝ (s i)).comp contDiff_fst).mul (hβ.comp contDiff_snd))
  have hU : IsOpen {q : (Fin N → ℝ) × ℂ | β q.2 ≠ 0} :=
    isOpen_ne_fun (hβ.continuous.comp continuous_snd) continuous_const
  have h := KnotContact.ae_surjective_fderiv (μ := volume) hU hF.contDiffOn fun q hq _ =>
    KnotContact.surjective_fderiv_of_line (hF.differentiable (by simp) q) fun v =>
      ⟨(Function.extend s (fun i => -(v i / β q.2)) 0, 0), fun ε => funext fun i => by
        have h1 : (q + ε • ((Function.extend s (fun i => -(v i / β q.2)) 0, 0) :
            (Fin N → ℝ) × ℂ)).2 = q.2 := by simp
        have hq' : β q.2 ≠ 0 := hq
        simp only [F, h1, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hs.extend_apply]
        field_simp
        ring⟩
  filter_upwards [h] with c hc z hz hz0
  have h1 := hc z hz (funext hz0)
  have h2 : HasFDerivAt (fun w => F (c, w))
      (ContinuousLinearMap.pi fun i => fderiv ℝ (fun z => g (s i) z - c (s i) * β z) z) z :=
    hasFDerivAt_pi.2 fun i => (((hg (s i)).sub (contDiff_const.mul hβ)).differentiable
      (by simp) z).hasFDerivAt
  rw [h2.fderiv] at h1
  exact h1

/-- **General position**: for almost all multiples the shifted seams are in general position
wherever `β` does not vanish. -/
theorem ae_isGenericAt_shift (hg : ∀ k, ContDiff ℝ ∞ (g k)) (hβ : ContDiff ℝ ∞ β)
    (h1 : ∀ k, k = 0 ∨ N ≤ k → ∀ z, g k z = 1) :
    ∀ᵐ c : Fin N → ℝ, ∀ z, β z ≠ 0 → IsGenericAt (shift c β g) z := by
  have hk : ∀ (c : Fin N → ℝ) k z, shift c β g k z = 0 → 0 < k ∧ k < N := fun c k z h => by
    by_contra hk
    rw [shift, coeff, dif_neg hk, zero_mul, sub_zero, h1 k (by omega)] at h
    exact one_ne_zero h
  have hcoe : ∀ (c : Fin N → ℝ) (k : ℕ) (hk : 0 < k ∧ k < N),
      shift c β g k = fun z => g k z - c ⟨k, hk.2⟩ * β z := fun c k hk => funext fun z => by
    rw [shift, coeff, dif_pos hk]
  have e : ∀ m : ℕ, ∀ᵐ c : Fin N → ℝ, ∀ (s : {s : Fin m → Fin N // StrictMono s}) (z : ℂ), β z ≠ 0 →
      (∀ i, shift c β g (s.1 i) z = 0) →
        Function.Surjective fun v i => fderiv ℝ (shift c β g (s.1 i)) z v := fun m =>
    ae_all_iff.2 fun s => (ae_surjective_shift s.2.injective hg hβ).mono fun c hc z hz h => by
      have h2 : ∀ i, shift c β g (s.1 i) = fun z => g (s.1 i) z - c (s.1 i) * β z := fun i => by
        rw [hcoe c (s.1 i) (hk c _ z (h i))]
      simp only [h2] at h ⊢
      exact hc z hz h
  filter_upwards [e 1, e 2, e 3] with c e1 e2 e3 z hz
  refine ⟨fun k h0 h => ?_, fun k l hkl h0 h0' h => ?_, fun k l m hkl hlm h0 h0' h0'' => ?_⟩
  · obtain ⟨v, hv⟩ := e1 ⟨![⟨k, (hk c k z h0).2⟩], by simp⟩ z hz (by simpa using h0) fun _ => 1
    have h2 := congrFun hv 0
    simp only [Matrix.cons_val_zero, h] at h2
    simp at h2
  · have hs := e2 ⟨![⟨k, (hk c k z h0).2⟩, ⟨l, (hk c l z h0').2⟩], by simpa⟩ z hz
      (by simpa [Fin.forall_fin_two] using ⟨h0, h0'⟩)
    obtain ⟨v, hv⟩ := hs ![1, 0]
    obtain ⟨w, hw⟩ := hs ![0, 1]
    exact mul_ne_mul_of_apply (congrFun hv 0) (congrFun hw 0) (congrFun hw 1) h
  · have hs := e3 ⟨![⟨k, (hk c k z h0).2⟩, ⟨l, (hk c l z h0').2⟩, ⟨m, (hk c m z h0'').2⟩],
      by simpa using ⟨hkl, hlm⟩⟩ z hz (by simpa [Fin.forall_fin_succ] using ⟨h0, h0', h0''⟩)
    have h2 := LinearMap.finrank_le_finrank_of_surjective (f := LinearMap.pi fun i : Fin 3 =>
      (fderiv ℝ (shift c β g (![k, l, m] i)) z).toLinearMap) (by
        intro y
        obtain ⟨v, hv⟩ := hs y
        refine ⟨v, funext fun i => ?_⟩
        have h3 := congrFun hv i
        fin_cases i <;> exact h3)
    rw [Module.finrank_fin_fun, Complex.finrank_real_complex] at h2
    omega

end FoamCat.SpaceFoam
