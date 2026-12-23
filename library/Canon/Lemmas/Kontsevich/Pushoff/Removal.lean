/-
The removal of a chord from the integral of a framed knot and its push-off.
-/
import Canon.Lemmas.Kontsevich.Pushoff.WordSum
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.Insertion
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The removal of a chord from the integral of a framed knot and its push-off

Removing one chord in all ways from the part of degree `m + 1` of the integral `Z(K, K_ε)` gives a
multiple of the part of degree `m`: the chord that is removed can join any point of `K` to any point
of `K_ε` of the same height, whatever the other chords are. The factor is `(4πi)⁻¹` times the sum of
the integrals of the signed forms of the pairs of edges (`Kontsevich.Pushoff.totalForm`), which is
half the linking number of the two knots.

## Main result

* `Kontsevich.Pushoff.map_term_succ`: the removal of a chord from the part of degree `m + 1`.
-/

open ChordDiagram MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace Pushoff

open Invariance

variable {m : ℕ} {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {ε : ℝ} {K' : Knot3}
  {M : Picture} {ζ : Fin M.c → ℝ → ℂ} {s : Fin (M.c + 1) → ℝ}

/-- **The removal of a chord from the preliminary framed integral.** Let `r` be a linear map that
sends every diagram of `m + 1` chords to the sum of the values of the linear map `ι` at the diagrams
in which one chord is removed. At the part of degree `m + 1` of `Z(K, K_ε)` the value of `r` is a
multiple of the value of `ι` at the part of degree `m`. -/
theorem map_term_succ (hP : M.PresentsBy K.toLink s)
    (hP' : Picture.PresentsBy { M with pos := ζ } K' s) (hK' : K' 0 = K.shiftPoint ε) {δ : ℝ}
    (hδ : 0 < δ) (hd : ∀ x y, δ ≤ ‖K.toFun 0 x - K' 0 y‖) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (r ι : Space ℂ 1 →ₗ[ℂ] V)
    (hr : ∀ e : Fin (m + 1) → Bool → Fin 1 × ℝ, r (Space.of ℂ (ofEndpoints e)) =
      ∑ i : Fin (m + 1), ι (Space.of ℂ (ofEndpoints fun j => e (i.succAbove j)))) :
    r (preliminaryFramedIntegral.term K ε (m + 1)) =
      ((4 * (Real.pi : ℂ) * Complex.I)⁻¹ * totalForm M ζ) •
        ι (preliminaryFramedIntegral.term K ε m) := by
  classical
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  have h0 := apply_term_eq (m := m) hP hP' hK' hδ hd (φ.comp ι)
  have h1 := apply_term_eq (m := m + 1) hP hP' hK' hδ hd (φ.comp r)
  rw [LinearMap.comp_apply] at h0 h1
  rw [map_sub, sub_eq_zero, map_smul, smul_eq_mul, h0, h1]
  -- the form and the sign of a pair of edges
  obtain ⟨f, hf⟩ : ∃ f : Fin M.c × Fin M.c → ℝ → ℂ, ∀ q,
      f q = {t | M.Alive q.1 t ∧ M.Alive q.2 t}.indicator (mixedForm M ζ q) := ⟨_, fun _ => rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin M.c × Fin M.c → ℂ, ∀ q, σ q =
      (((bif M.up q.1 then 1 else -1) * (bif M.up q.2 then 1 else -1) : ℤ) : ℂ) :=
    ⟨_, fun _ => rfl⟩
  have hfm : ∀ q : Fin M.c × Fin M.c, MeasurableSet {t | M.Alive q.1 t ∧ M.Alive q.2 t} := fun q =>
    (M.isOpen_alive q.1 q.2).measurableSet
  have hfi : ∀ q, Integrable (f q) := fun q => by
    rw [hf]
    exact (integrable_mixedForm hP hP' hδ hd q).integrable_indicator (hfm q)
  -- the chord that is removed takes all heights
  have key := Milnor.sum_integral_strictAnti_insert (d := m)
    (fun (q : Fin M.c × Fin M.c) t w' τ' => (σ q * f q t) * ((wordSign M.up w' : ℂ) *
      (mixedIntegrand M ζ w' τ' * (φ.comp ι) (Space.of ℂ (mixedDiagram K.toLink K' s w' τ')))))
    fun q w' => ((hfi q).const_mul _).mul_prod ((integrable_mixedIntegrand_mul hP hP' hδ hd w'
      fun D => (φ.comp ι) (Space.of ℂ D)).const_mul _)
  have hl : ∀ w : Fin (m + 1) → Fin M.c × Fin M.c, (wordSign M.up w : ℂ) *
      ∫ τ in {τ : Fin (m + 1) → ℝ | StrictAnti τ}, mixedIntegrand M ζ w τ *
        (φ.comp r) (Space.of ℂ (mixedDiagram K.toLink K' s w τ)) =
      ∫ τ in {τ : Fin (m + 1) → ℝ | StrictAnti τ}, ∑ i, (σ (w i) * f (w i) (τ i)) *
        ((wordSign M.up fun j => w (i.succAbove j) : ℂ) *
          (mixedIntegrand M ζ (fun j => w (i.succAbove j)) (fun j => τ (i.succAbove j)) *
            (φ.comp ι) (Space.of ℂ (mixedDiagram K.toLink K' s (fun j => w (i.succAbove j))
              fun j => τ (i.succAbove j))))) := by
    intro w
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_strictAnti (m + 1)) fun τ _ => ?_
    have h2 : r (Space.of ℂ (mixedDiagram K.toLink K' s w τ)) = ∑ i : Fin (m + 1), ι (Space.of ℂ
        (mixedDiagram K.toLink K' s (fun j => w (i.succAbove j)) fun j => τ (i.succAbove j))) :=
      hr fun j b => ((0 : Fin 1),
        bif b then edgeParam K' s (w j).2 (τ j) else edgeParam K.toLink s (w j).1 (τ j))
    simp only [LinearMap.comp_apply, h2, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : (wordSign M.up w : ℂ) = σ (w i) * (wordSign M.up fun j => w (i.succAbove j) : ℤ) := by
      rw [hσ, wordSign, Fin.prod_univ_succAbove _ i, Int.cast_mul]
      rfl
    have h4 : mixedIntegrand M ζ w τ = f (w i) (τ i) *
        mixedIntegrand M ζ (fun j => w (i.succAbove j)) fun j => τ (i.succAbove j) := by
      rw [hf, indicator_apply, mixedIntegrand, Fin.prod_univ_succAbove _ i]
      rfl
    rw [h3, h4]
    ring
  have h5 : totalForm M ζ = ∑ q, σ q * ∫ t, f q t := by
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hσ, hf, integral_indicator (hfm q)]
  rw [pow_succ, Finset.sum_congr rfl fun w _ => hl w, key]
  simp only [integral_const_mul, integral_mul_const]
  rw [h5, ← Finset.sum_mul_sum]
  ring

end Pushoff

end Kontsevich

end
