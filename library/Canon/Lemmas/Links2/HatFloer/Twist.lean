import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign

/-!
# The twist of a coherent system of orientations by signs of the generators

Signs of the points of intersection of two tori change a coherent system of orientations to another
one.

## Main results

* `Published2.HatFloer.twist o c`: the system `o` in which the signs of the disks from `x` to `y`
  are multiplied by `c x * c y`.
* `Published2.HatFloer.diskSign_twist`: the signs of the disks.
-/

open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace Published2.HatFloer

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}

/-- The system of orientations `o` with the signs of the disks from `x` to `y` multiplied by the
signs `c x` and `c y`. -/
def twist (o : CoherentOrientation 𝒥 Tα Tβ) (c : ↥(Tα ∩ Tβ) → ℤˣ) :
    CoherentOrientation 𝒥 Tα Tβ where
  sign x y φ J r b := ((c x * c y : ℤˣ) : ℤ) * o.sign φ J r b
  sign_eq_one_or x y φ J r b hJ hr hb := by
    rcases Int.units_eq_one_or (c x * c y) with h | h <;>
      rcases o.sign_eq_one_or φ J r b hJ hr hb with h' | h' <;> simp [h, h']
  sign_mul_relSign x y φ J r b b' hJ hr hb hb' := by
    rw [o.sign_mul_relSign φ J r b b' hJ hr hb hb', mul_assoc]
  sign_transport x y φ J r b b' σ h hJ hr hb hb' hσ := by
    rw [o.sign_transport φ J r b b' σ h hJ hr hb hb' hσ, mul_left_comm]
  sign_reframe x y φ J r q b hJ hr hq h h' hb := by
    rw [o.sign_reframe φ J r q b hJ hr hq h h' hb]
  sign_glue x y z φ φ' J r r' b b' R hJ hr hr' hs hs' hf hb hb' := by
    obtain ⟨T₀, hT⟩ := o.sign_glue φ φ' J r r' b b' R hJ hr hr' hs hs' hf hb hb'
    refine ⟨T₀, fun T h ψ hψ => ?_⟩
    have hy : ((c y : ℤˣ) : ℤ) * c y = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [hT T h ψ hψ]
    simp only [StripRep.gluingSign, Units.val_mul]
    split_ifs
    · linear_combination (-(c x * c z * (o.sign φ J r b * o.sign φ' J r' b')) : ℤ) * hy
    · linear_combination (-(c x * c z * ((-1) ^ (b.m * (b'.m + b'.n)) *
        (o.sign φ J r b * o.sign φ' J r' b'))) : ℤ) * hy
  sign_sphereSum x y φ φ' J r r' b n M p v Q hJ hr hr' h hQ hb hb' := by
    rw [o.sign_sphereSum φ φ' J r r' b n M p v Q hJ hr hr' h hQ hb hb']

/-- The signs of the disks are multiplied by the signs of their ends. -/
theorem diskSign_twist (o : CoherentOrientation 𝒥 Tα Tβ) (c : ↥(Tα ∩ Tβ) → ℤˣ)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) {x y : ↥(Tα ∩ Tβ)}
    (φ : WhitneyClass Tα Tβ (x : X) y) (O : Set C(Metric.closedBall (0 : ℂ) 1, X)) :
    (twist o c).diskSign J φ O = ((c x * c y : ℤˣ) : ℤ) * o.diskSign J φ O := by
  by_cases h : ∃ ε, o.HasDiskSign J φ O ε
  · obtain ⟨ε, h⟩ := h
    obtain ⟨hJ, hO, u, hu, r, b, hr, hm, hl, h0, h1, hb, hv, rfl⟩ := id h
    rw [FloerAnalysis.Orientation.diskSign_eq o h]
    exact FloerAnalysis.Orientation.diskSign_eq (twist o c)
      ⟨hJ, hO, u, hu, r, b, hr, hm, hl, h0, h1, hb, hv, rfl⟩
  · have h' : ∀ ε, ¬ (twist o c).HasDiskSign J φ O ε :=
      fun ε ⟨hJ, hO, u, hu, r, b, hr, hm, hl, h0, h1, hb, hv, _⟩ =>
        h ⟨_, hJ, hO, u, hu, r, b, hr, hm, hl, h0, h1, hb, hv, rfl⟩
    simp [CoherentOrientation.diskSign, h', not_exists.1 h]

end Published2.HatFloer
