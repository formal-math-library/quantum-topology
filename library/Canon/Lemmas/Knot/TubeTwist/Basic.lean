/-
Definitions and first lemmas: twists of tubes and the preferred longitude.
-/
import Canon.Lemmas.Knot.MeridianHomology
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Twists of tubes and the preferred longitude: definitions and first lemmas

## Main definitions

* `Knot.Tube.twist`: the twist of a tube; `Knot.Tube.closedTube_twist`,
  `Knot.Tube.exterior_twist`: it has the same solid tori and the same exterior.
-/

open scoped Manifold ContDiff EuclideanSpace
open unitInterval Metric Set

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The twist `(t, w) ↦ (t, e^{ikt} w)` of `ℝ × ℂ`: the plane over the point `t` is rotated by
the angle `kt`. -/
noncomputable def twistMap (k : ℤ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, Complex.exp (k * p.1 * Complex.I) * p.2)

/-- The twist of `ℝ × ℂ` is a smooth map. -/
theorem contDiff_twistMap (k : ℤ) : ContDiff ℝ ∞ (twistMap k) := by
  refine contDiff_fst.prodMk (ContDiff.mul ?_ contDiff_snd)
  refine (Complex.contDiff_exp.restrict_scalars ℝ (𝕜' := ℂ)).comp ?_
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).mul contDiff_const

/-- The twist by `-k` undoes the twist by `k`. -/
theorem twistMap_neg_twistMap (k : ℤ) (p : ℝ × ℂ) : twistMap (-k) (twistMap k p) = p := by
  obtain ⟨t, w⟩ := p
  simp only [twistMap, ← mul_assoc, ← Complex.exp_add]
  have h : ((-k : ℤ) : ℂ) * (t : ℂ) * Complex.I + (k : ℂ) * (t : ℂ) * Complex.I = 0 := by
    push_cast
    ring
  rw [h, Complex.exp_zero, one_mul]

/-- The twist of `ℝ × ℂ` is smooth for the product manifold structure. -/
theorem contMDiff_twistMap (k : ℤ) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ (twistMap k) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact (contDiff_twistMap k).contMDiff

/-- The differential of the twist of `ℝ × ℂ` is injective. -/
theorem mfderiv_twistMap_injective (k : ℤ) (p : ℝ × ℂ) :
    Function.Injective
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (twistMap k) p) := by
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (twistMap k) p :=
    ((contMDiff_twistMap k).mdifferentiable (by simp)) _
  have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (twistMap (-k))
      (twistMap k p) := ((contMDiff_twistMap (-k)).mdifferentiable (by simp)) _
  have hcomp := mfderiv_comp p h2 h1
  have hid : twistMap (-k) ∘ twistMap k = id := funext (twistMap_neg_twistMap k)
  rw [hid, mfderiv_id] at hcomp
  intro v₁ v₂ hv
  exact (congrArg (fun A => A v₁) hcomp).trans
    ((congrArg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (twistMap (-k))
      (twistMap k p)) hv).trans (congrArg (fun A => A v₂) hcomp).symm)

/-- The twist of a tube: the tube `(t, w) ↦ T i (t, e^{i k_i t} w)` of the same link, for
integers `k_i`.  It has the same solid tori, the same core and the same meridians as `T`; its
parallel on the `i`-th boundary torus winds `k_i` more times around the component. -/
noncomputable def twist (T : Tube L) (k : Fin n → ℤ) : Tube L where
  toFun i p := T i (twistMap (k i) p)
  contMDiff' i := (T.contMDiff i).comp (contMDiff_twistMap (k i))
  periodic' i t w := by
    show T i (t + 2 * Real.pi, Complex.exp (k i * ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) * w) =
      T i (t, Complex.exp (k i * (t : ℂ) * Complex.I) * w)
    have h : (k i : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        k i * (t : ℂ) * Complex.I + k i * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [T.periodic, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  mfderiv_injective' i p := by
    have hfd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (twistMap (k i) p) :=
      ((T.contMDiff i).mdifferentiable (by simp)) _
    have hed : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
        (twistMap (k i)) p := ((contMDiff_twistMap (k i)).mdifferentiable (by simp)) _
    have hcomp : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i ∘ twistMap (k i)) p =
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (twistMap (k i) p)).comp
          (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (twistMap (k i)) p) :=
      mfderiv_comp p hfd hed
    intro v₁ v₂ hv
    have h1 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i ∘ twistMap (k i)) p v₁ =
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i ∘ twistMap (k i)) p v₂ := hv
    rw [hcomp] at h1
    exact mfderiv_twistMap_injective (k i) p (T.mfderiv_injective i _ h1)
  injective' i j s t w w' h := by
    change T i (s, Complex.exp (k i * (s : ℂ) * Complex.I) * w) =
      T j (t, Complex.exp (k j * (t : ℂ) * Complex.I) * w') at h
    obtain ⟨rfl, hw, m, hm⟩ := T.injective h
    refine ⟨rfl, ?_, m, hm⟩
    have hs : (k i : ℂ) * (s : ℂ) * Complex.I =
        k i * (t : ℂ) * Complex.I + (k i * m : ℤ) * (2 * Real.pi * Complex.I) := by
      have hs' : s = t + m * (2 * Real.pi) := by linarith
      rw [hs']
      push_cast
      ring
    rw [hs, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one] at hw
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hw
  core' i t := by
    change T i (t, Complex.exp (k i * (t : ℂ) * Complex.I) * 0) = L i t
    rw [mul_zero, T.core]

/-- The points of the twist of a tube. -/
theorem twist_apply (T : Tube L) (k : Fin n → ℤ) (i : Fin n) (t : ℝ) (w : ℂ) :
    T.twist k i (t, w) = T i (t, Complex.exp (k i * (t : ℂ) * Complex.I) * w) :=
  rfl

/-- A parallel of the twist of a tube by `k`, a loop `l` with `l s = T.twist k i (2πs, 1)`, is
the loop `s ↦ T i (2πs, e^{2πi k_i s})` on the boundary torus of the tube. -/
theorem eq_framingLoop_of_parallel_twist (T : Tube L) (k : Fin n → ℤ) (i : Fin n)
    {b : ↥(Set.range (L i))ᶜ} (hb : (b : M) = T i (0, 1)) (l : Path b b)
    (hl : ∀ s : I, (l s : M) = T.twist k i (2 * Real.pi * s, 1)) :
    l = T.framingLoop i hb 1 (k i) := by
  ext s
  rw [framingLoop_apply, hl, twist_apply]
  have h : (k i : ℂ) * ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * (((s : ℝ) * ((k i : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, mul_one, Int.cast_one, mul_one]

end Knot.Tube
