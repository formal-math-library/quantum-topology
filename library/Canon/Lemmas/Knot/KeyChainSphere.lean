/-
The key chain of Euclidean space in the 3-sphere.
-/
import Canon.Lemmas.Knot.KeyChainRound
import Canon.Lemmas.Knot.RingKeys

/-!
# The key chain in the 3-sphere

The key chain of `ℝ³` is isotopic to one that the inverse stereographic projection takes to the
great circle `z₂ = 0` and to circles `z₁ = c` of the 3-sphere.  A rotation of the sphere and motions
of the disc of the values `c` make it the key-chain link.

## Main results

* `Knot.exists_isotopicB_keyChain`.
-/

open Set Metric Manifold3.KeyChain Knot.KeyChainRound

noncomputable section

namespace Knot

/-- The great circle `z₂ = 0` with circles `z₁ = c j`, turned to the great circle `z₁ = 0` with the
circles `z₂ = - c j`. -/
theorem ambientIsotopic_ringKeys_exchange {ι : Type*} (c : ι → ℂ) :
    AmbientIsotopic ({p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | p.1 2 = 0 ∧ p.1 3 = 0} ∪
      {p | ∃ j, (⟨p.1 0, p.1 1⟩ : ℂ) = c j}) (ringKeys fun j => -c j) := by
  let Φ : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun p => sphereMk
      (Real.cos (p.1 * (Real.pi / 2)) * p.2.1 0 + Real.sin (p.1 * (Real.pi / 2)) * p.2.1 2)
      (Real.cos (p.1 * (Real.pi / 2)) * p.2.1 1 + Real.sin (p.1 * (Real.pi / 2)) * p.2.1 3)
      (Real.cos (p.1 * (Real.pi / 2)) * p.2.1 2 - Real.sin (p.1 * (Real.pi / 2)) * p.2.1 0)
      (Real.cos (p.1 * (Real.pi / 2)) * p.2.1 3 - Real.sin (p.1 * (Real.pi / 2)) * p.2.1 1) (by
        linear_combination sum_sq_apply_sphere p.2 +
          (p.2.1 0 ^ 2 + p.2.1 1 ^ 2 + p.2.1 2 ^ 2 + p.2.1 3 ^ 2) *
            Real.sin_sq_add_cos_sq (p.1 * (Real.pi / 2)))
  have hx : ∀ i : Fin 4, Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      p.2.1 i := fun i => (continuous_apply_sphere i).comp continuous_snd
  have hΦ : Continuous Φ := by
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have h3 := hx 3
    exact continuous_sphereMk (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) _
  have main := ambientIsotopic_image_of_flow (q := id) continuous_id Function.surjective_id
    (Φ := Φ) hΦ ?_ ?_ (fun t x y h => congrArg (fun z => Φ (t, z)) h)
    (S := {p | p.1 2 = 0 ∧ p.1 3 = 0} ∪ {p | ∃ j, (⟨p.1 0, p.1 1⟩ : ℂ) = c j})
    (S' := ringKeys fun j => -c j) ?_
  · simpa using main
  · intro x
    apply sphere_ext_apply <;> simp [Φ]
  · intro t x
    apply sphere_ext_apply <;> simp only [Φ, sphereMk_apply_zero, sphereMk_apply_one,
      sphereMk_apply_two, sphereMk_apply_three, neg_mul, Real.cos_neg, Real.sin_neg]
    · linear_combination x.1 0 * Real.sin_sq_add_cos_sq (t * (Real.pi / 2))
    · linear_combination x.1 1 * Real.sin_sq_add_cos_sq (t * (Real.pi / 2))
    · linear_combination x.1 2 * Real.sin_sq_add_cos_sq (t * (Real.pi / 2))
    · linear_combination x.1 3 * Real.sin_sq_add_cos_sq (t * (Real.pi / 2))
  · intro x
    simp [Φ, ringKeys, Complex.ext_iff]

/-- The round key chain in the sphere: the great circle `z₂ = 0` and circles `z₁ = c`. -/
theorem carrier_toSphere_roundChain (n : ℕ) : (roundChain n).toSphere.carrier =
    {p | p.1 2 = 0 ∧ p.1 3 = 0} ∪ {p | ∃ i, (⟨p.1 0, p.1 1⟩ : ℂ) = centre n i / 4} := by
  have hc : ∀ i, ‖centre n i‖ < 4 := fun i => by rw [norm_centre]; norm_num
  ext x
  have hs := sum_sq_apply_sphere x
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp only [Link.carrier, mem_iUnion, mem_range, Fin.exists_fin_succ, roundChain_toSphere_zero,
    roundChain_toSphere_succ, mem_union, mem_ofPred_eq]
  refine or_congr ⟨?_, fun ⟨h2, h3⟩ => ?_⟩ (exists_congr fun i => ⟨?_, fun h => ?_⟩)
  · rintro ⟨t, rfl⟩
    rw [coe_coSphereCoord (by simp)]
    simp [Manifold.swapPairs_apply, coordFun]
  · have h1 : ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ = 1 := by
      rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, hsq]
      simp only
      rw [h2, h3] at hs
      linarith
    refine ⟨Complex.arg ⟨x.1 0, x.1 1⟩, Subtype.ext ?_⟩
    have hcos := Complex.norm_mul_cos_arg ⟨x.1 0, x.1 1⟩
    have hsin := Complex.norm_mul_sin_arg ⟨x.1 0, x.1 1⟩
    rw [h1, one_mul] at hcos hsin
    rw [coe_coSphereCoord (by simp)]
    ext j
    fin_cases j <;> simp [Manifold.swapPairs_apply, coordFun, hcos, hsin, h2, h3]
  · rintro ⟨t, rfl⟩
    rw [coe_sphereCoord (hc i)]
    apply Complex.ext <;> simp [coordFun]
  · have h0 : x.1 0 = (centre n i).re / 4 := by simpa using congrArg Complex.re h
    have h1 : x.1 1 = (centre n i).im / 4 := by simpa using congrArg Complex.im h
    have hr : √(1 - ((centre n i).re ^ 2 + (centre n i).im ^ 2) / 16) =
        ‖(⟨x.1 2, x.1 3⟩ : ℂ)‖ := by
      rw [Real.sqrt_eq_iff_mul_self_eq (radicand_pos (hc i)).le (norm_nonneg _), ← sq, hsq]
      simp only
      rw [h0, h1] at hs
      linarith
    have hcos := Complex.norm_mul_cos_arg ⟨x.1 2, x.1 3⟩
    have hsin := Complex.norm_mul_sin_arg ⟨x.1 2, x.1 3⟩
    refine ⟨Complex.arg ⟨x.1 2, x.1 3⟩ - Real.pi / 2, Subtype.ext ?_⟩
    rw [coe_sphereCoord (hc i), sub_add_cancel]
    ext j
    fin_cases j <;> simp [coordFun, hr, hcos, hsin, h0, h1]

/-- **The key chain of `ℝ³` is the key-chain link of the 3-sphere**, up to isotopies in `ℝ³` and in
the sphere. -/
theorem exists_isotopicB_keyChain (n : ℕ) :
    ∃ L, (keyChain n).IsotopicB L ∧ AmbientIsotopic L.toSphere.carrier (keyChainLink n) := by
  refine ⟨roundChain n, isotopicB_roundChain n, ?_⟩
  rw [carrier_toSphere_roundChain]
  refine (ambientIsotopic_ringKeys_exchange _).trans (ambientIsotopic_ringKeys_keyChainLink
    (fun i j h => centre_injective n ?_) fun j => ?_)
  · simpa using h
  · rw [norm_neg, norm_div, norm_centre]
    norm_num

end Knot
