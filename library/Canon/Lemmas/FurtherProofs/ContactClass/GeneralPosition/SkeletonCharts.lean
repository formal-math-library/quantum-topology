/-
The skeleton of the disc with bands in the charts.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.FurtherProofs.ContactClass.BandedSkeleton

/-!
# The skeleton in the charts

The skeleton of the disc with bands, the middles of the bands and the zeros of the Liouville form in
the charts, and a function whose Hamiltonian field turns the disc and moves along the middles of the
bands.

## Main definitions

* `ContactClass.BandedPlane.centres`: the zeros of the Liouville form.

## Main results

* `ContactClass.BandedPlane.exists_turn`: the function.
-/

open Set Function Complex FarFloer.Contact.BandedDisc
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace ContactClass.BandedPlane

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] (B : BandedPlane e Y)

/-- The middle of the disc and the middles of the bands, where the Liouville form is zero. -/
def centres : Set Y := insert (B.disc 0) (range fun i => B.strip i 0)

variable {ζ z : ℂ} {i : Fin d}

/-- A point of the disc that lies in a band does not lie on its middle arc. -/
theorem disc_ne_strip (hζ : normSq ζ < 5) (hz : z ∈ band d) (h : z.im = 0) :
    B.disc ζ ≠ B.strip i z := fun h1 => ((B.disc_eq_strip_iff ζ hζ i z hz).1 h1).1 h

/-- The middle of a band. -/
theorem zero_mem_band (i : Fin d) : (0 : ℂ) ∈ band d := by
  have : (0 : ℝ) < d := by exact_mod_cast Fin.pos i
  simp only [band, mem_ofPred_eq, zero_re, zero_im, abs_zero, zero_lt_one, and_true]
  positivity

/-- The zeros of the Liouville form in the disc. -/
theorem disc_mem_centres (hζ : normSq ζ < 5) : B.disc ζ ∈ B.centres ↔ ζ = 0 := by
  refine ⟨?_, fun h => h ▸ mem_insert _ _⟩
  rintro (h | ⟨i, h⟩)
  · exact B.injOn_disc hζ (by simp) h
  · exact absurd h.symm (B.disc_ne_strip hζ (zero_mem_band i) zero_im)

/-- The zeros of the Liouville form in the bands. -/
theorem strip_mem_centres (hz : z ∈ band d) : B.strip i z ∈ B.centres ↔ z = 0 := by
  refine ⟨?_, fun h => h ▸ mem_insert_of_mem _ ⟨i, rfl⟩⟩
  rintro (h | ⟨j, h⟩)
  · have h1 := ((B.disc_eq_strip_iff 0 (by simp) i z hz).1 h.symm).2
    unfold gluePoint at h1
    split_ifs at h1 <;> exact absurd h1 (exp_ne_zero _)
  · exact ((B.eq_of_strip_eq j i 0 (zero_mem_band j) z hz h).2).symm

/-- The disc does not meet the middles of the bands. -/
theorem disc_notMem_cocores (hζ : normSq ζ < 5) : B.disc ζ ∉ B.cocores := fun h => by
  obtain ⟨i, w, hw, h⟩ := mem_iUnion.1 h
  exact B.disc_ne_strip hζ hw.1 hw.2 h.symm

/-- The middles of the bands. -/
theorem strip_mem_cocores (hz : z ∈ band d) : B.strip i z ∈ B.cocores ↔ z.im = 0 := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, z, ⟨hz, h⟩, rfl⟩⟩
  obtain ⟨j, w, hw, h⟩ := mem_iUnion.1 h
  rw [← (B.eq_of_strip_eq j i w hw.1 z hz h).2]
  exact hw.2

/-- On the radii to the bands the power of the coordinate is a positive number. -/
theorem pow_eq_of_eq_norm_mul {j : Fin (2 * d)} (h : ζ = ‖ζ‖ * exp ((π * j / d : ℝ) * I)) :
    ζ ^ (2 * d) = (normSq ζ ^ d : ℝ) := by
  have hd : (d : ℂ) ≠ 0 := by
    have := j.2
    exact_mod_cast (by omega : d ≠ 0)
  conv_lhs => rw [h]
  rw [mul_pow, ← exp_nat_mul, show ((2 * d : ℕ) : ℂ) * ((π * j / d : ℝ) * I) =
    (j : ℕ) * (2 * π * I) by push_cast; field_simp, exp_nat_mul_two_pi_mul_I, mul_one,
    normSq_eq_norm_sq, pow_mul]
  push_cast
  rfl

/-- The function that grows along the Liouville field is zero on the skeleton. -/
theorem growth_eq_zero {V : Y → ℝ} (hV₁ : ∀ ζ, normSq ζ < 5 → V (B.disc ζ) = discGrowth d ζ)
    (hV₂ : ∀ i, ∀ z ∈ band d, V (B.strip i z) = bandGrowth d z) {y : Y} (hy : y ∈ B.skeleton) :
    V y = 0 := by
  rcases hy with ⟨ζ, ⟨hζ, rfl | ⟨j, hj⟩⟩, rfl⟩ | hy
  · rw [hV₁ _ hζ]
    simp [discGrowth]
  · have hd : d ≠ 0 := by
      have := j.2
      omega
    rw [hV₁ _ hζ, discGrowth, lobes, if_neg hd, pow_eq_of_eq_norm_mul hj, ofReal_re, sub_zero,
      sub_self, mul_zero, mul_zero]
  · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hy
    rw [hV₂ i z hz.1, bandGrowth, hz.2]
    simp

/-- On the skeleton a power of the coordinate of the disc is real. -/
theorem exists_pow_im_eq_zero :
    ∃ n ≠ 0, ∀ ζ, normSq ζ < 5 → B.disc ζ ∈ B.skeleton → (ζ ^ n).im = 0 := by
  obtain ⟨V, hV₁, hV₂⟩ := B.exists_growth
  have h1 : ∀ ζ, normSq ζ < 5 → B.disc ζ ∈ B.skeleton →
      ζ = 0 ∨ ∃ j : Fin (2 * d), ζ = ‖ζ‖ * exp ((π * j / d : ℝ) * I) := fun ζ hζ h =>
    eq_zero_or_exists_of_discGrowth_nonpos hζ (hV₁ ζ hζ ▸ (B.growth_eq_zero hV₁ hV₂ h).le)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, one_ne_zero, fun ζ hζ h => ?_⟩
    rcases h1 ζ hζ h with rfl | ⟨j, -⟩
    · simp
    · exact j.elim0
  · refine ⟨2 * d, by omega, fun ζ hζ h => ?_⟩
    rcases h1 ζ hζ h with rfl | ⟨j, hj⟩
    · simp [hd.ne']
    · rw [pow_eq_of_eq_norm_mul hj, ofReal_im]

/-- The skeleton in the bands. -/
theorem re_eq_zero_of_strip_mem_skeleton (hz : z ∈ band d) (h : B.strip i z ∈ B.skeleton) :
    z.re = 0 := by
  obtain ⟨V, hV₁, hV₂⟩ := B.exists_growth
  have h1 := (hV₂ i z hz).symm.trans (B.growth_eq_zero hV₁ hV₂ h)
  have h2 := abs_lt.1 hz.2
  exact eq_zero_of_one_le_cos (Fin.pos i) hz.1 (sub_nonpos.1
    ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (by nlinarith))).le)

/-- **The function that turns the disc.**  Its Hamiltonian field turns the disc and moves the points
of the bands along the middle arcs. -/
theorem exists_turn : ∃ H : Y → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ H ∧
    (∀ ζ, normSq ζ < 5 → H (B.disc ζ) = (5 - normSq ζ) ^ 2) ∧
      ∀ i, ∀ z ∈ band d, H (B.strip i z) = z.im ^ 2 := by
  classical
  let H : Y → ℝ := fun y => if y ∈ B.disc '' {ζ | normSq ζ < 5} then
    (5 - normSq (invFunOn B.disc {ζ | normSq ζ < 5} y)) ^ 2 else 0
  have h1 : ∀ ζ ∈ {ζ | normSq ζ < 5}, H (B.disc ζ) = (5 - normSq ζ) ^ 2 := fun ζ hζ =>
    (if_pos (mem_image_of_mem _ hζ)).trans (by rw [B.injOn_disc.leftInvOn_invFunOn hζ])
  have h2 : ∀ i, ∀ z ∈ band d, H (B.strip i z) = z.im ^ 2 := fun i z hz => by
    have hz' := abs_lt.1 hz.2
    by_cases h0 : z.im = 0
    · refine (if_neg ?_).trans (by rw [h0]; simp)
      rintro ⟨ζ, hζ, h⟩
      exact B.disc_ne_strip hζ hz h0 h
    · have hg := normSq_gluePoint_lt e i hz h0
      rw [← (B.disc_eq_strip_iff _ hg i z hz).2 ⟨h0, rfl⟩, h1 _ hg]
      unfold gluePoint
      split_ifs
      · rw [normSq_endMap (by linarith)]
        ring
      · rw [normSq_endMap (by simp only [neg_im]; linarith), neg_im]
        ring
  refine ⟨H, fun y => ?_, h1, h2⟩
  rcases B.exists_eq y with ⟨ζ, hζ, rfl⟩ | ⟨i, z, hz, rfl⟩
  · refine (B.isLocalDiffeomorphAt_disc ζ hζ).contMDiffAt_comp_iff.1
      ((((contDiff_const (c := (5 : ℝ))).sub ((reCLM.contDiff.mul reCLM.contDiff).add
        (imCLM.contDiff.mul imCLM.contDiff))).pow 2).contMDiff.contMDiffAt.congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_lt continuous_normSq continuous_const).mem_nhds hζ] with w hw using
      h1 w hw
  · refine (B.isLocalDiffeomorphAt_strip i z hz).contMDiffAt_comp_iff.1
      ((imCLM.contDiff.pow 2).contMDiff.contMDiffAt.congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_band d).mem_nhds hz] with w hw using h2 i w hw

end ContactClass.BandedPlane
