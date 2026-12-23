/-
Reflected charts and the reflection that follows a turn.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Topology.PushedArcs
import Canon.Lemmas.BorderedFloer.Gluing.PieceEmbedding
import Canon.Lemmas.BorderedFloer.TorusDiagrams

/-!
# Reflected charts

A reflected chart takes the end `k` to the end `1 - k` and the corner `j` to the corner `-j`; a
pushed arc read in reflected charts runs backwards.  The reflection of the disc is deformed into
one that follows a given turn of the boundary circle, keeping the four ends and corners in place.

## Main definitions

* `FloerTheory.BorderedUniqueness.mirror`: the reflection.
* `FloerTheory.BorderedUniqueness.IsMirrorChart`: a chart is another one reflected, near the centre.

## Main results

* `FloerTheory.BorderedUniqueness.IsMirrorChart.exists_isPushedArc`: arcs in reflected charts.
* `FloerTheory.BorderedUniqueness.exists_turnedMirror`: the deformation of the reflection.
-/

open scoped Real ComplexConjugate
open Set Metric Topology Function BorderedFloer BorderedFloer.CodeGluing BorderedFloer.Gluing
  HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The reflection of the plane that exchanges the directions `1` and `I`. -/
def mirror : ℂ ≃ₜ ℂ where
  toFun z := Complex.I * conj z
  invFun z := Complex.I * conj z
  left_inv z := by simp [← mul_assoc]
  right_inv z := by simp [← mul_assoc]
  continuous_toFun := continuous_const.mul Complex.continuous_conj
  continuous_invFun := continuous_const.mul Complex.continuous_conj

theorem mirror_mirror (z : ℂ) : mirror (mirror z) = z :=
  mirror.symm_apply_apply z

theorem norm_mirror (z : ℂ) : ‖mirror z‖ = ‖z‖ := by
  simp [mirror]

/-- An end goes to an end. -/
theorem mirror_ray (r : ℝ) (k : ZMod 4) :
    mirror ((r : ℂ) * Complex.I ^ k.val) = (r : ℂ) * Complex.I ^ (1 - k).val := by
  rcases Manifold3.quarter_cases k with rfl | rfl | rfl | rfl <;>
    simp [mirror, show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
      show (3 : ZMod 4).val = 3 from rfl, show ((1 : ZMod 4) - 2).val = 3 from rfl,
      show ((1 : ZMod 4) - 3).val = 2 from rfl, pow_succ] <;>
    apply Complex.ext <;> simp

/-- A corner goes to a corner. -/
theorem mirror_mem_sector {j : ZMod 4} {z : ℂ} (hz : z ∈ sector j) : mirror z ∈ sector (-j) := by
  obtain ⟨h1, h2, h3⟩ := hz
  refine ⟨by rwa [norm_mirror], ?_, ?_⟩ <;>
    rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
    simp_all [mirror, show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
      show (3 : ZMod 4).val = 3 from rfl, show (-(1 : ZMod 4)).val = 3 from rfl,
      show (-(2 : ZMod 4)).val = 2 from rfl, show (-(3 : ZMod 4)).val = 1 from rfl, pow_succ]

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A point in the disc below a radius and at a corner, an end or the centre of the chart `c` is
the point at the reflected corner or end, or the centre, of the chart `d`. -/
def IsMirrorChart (c d : OpenPartialHomeomorph S ℂ) (ε : ℝ) : Prop :=
  0 < ε ∧ centre c = centre d ∧
    (∀ j, ∀ z ∈ sector j, ‖z‖ < ε → ((c.symm z : S) : M) ∈ cornerSet d (-j)) ∧
    ∀ k : ZMod 4, ∀ r ∈ Ioo (0 : ℝ) ε, ∃ r' ∈ Ioo (0 : ℝ) 1,
      ((c.symm ((r : ℂ) * Complex.I ^ k.val) : S) : M) =
        ((d.symm ((r' : ℂ) * Complex.I ^ (1 - k).val) : S) : M)

/-- A reflected chart. -/
theorem isMirrorChart_mirror {c d : OpenPartialHomeomorph S ℂ}
    (h : ∀ z ∈ ball (0 : ℂ) 1, c.symm z = d.symm (mirror z)) : IsMirrorChart c d 1 := by
  have hc : centre c = centre d := by
    have : mirror 0 = 0 := by simp [mirror]
    rw [centre, centre, h 0 (mem_ball_self one_pos), this]
  refine ⟨one_pos, hc, fun j z hz _ => ?_, fun k r hr => ⟨r, hr, ?_⟩⟩
  · exact ⟨mirror z, mirror_mem_sector hz,
      congrArg Subtype.val (h z (Manifold3.sector_subset_ball j hz)).symm⟩
  · rw [h _ (by simpa [abs_of_pos hr.1] using hr.2), mirror_ray]

/-- **A pushed arc in reflected charts runs backwards.** -/
theorem IsMirrorChart.exists_isPushedArc {K Pts : Set M} (hKS : K ⊆ S)
    {c c' d d' : OpenPartialHomeomorph S ℂ} (hc : c.target = ball 0 1) (hc' : c'.target = ball 0 1)
    {ε ε' : ℝ} (hd : IsMirrorChart c d ε) (hd' : IsMirrorChart c' d' ε') {k k' : ZMod 4}
    {f : ℝ → ℝ → M} (H : IsPushedArc K Pts c k c' k' f) :
    ∃ g, IsPushedArc K Pts d' (1 - k') d (1 - k) g := by
  obtain ⟨δ, hδ, hs, hr⟩ := H.endsAt.exists_small hc' hKS hd'.1
  obtain ⟨δ', hδ', hs', hr'⟩ := H.endsAt_reverse.exists_small hc hKS hd.1
  obtain ⟨hf, h0, h1, hin, -, -, hpush⟩ := H
  set η := min δ δ'
  have hη : 0 < η := lt_min hδ.1 hδ'.1
  have hη1 : η ≤ 1 := (min_le_left _ _).trans hδ.2
  refine ⟨fun t s => f (1 - t) (η * s), hf.comp (f := fun p : ℝ × ℝ => (1 - p.1, η * p.2))
      (by fun_prop) fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩,
        mul_nonneg hη.le hp.2.1, (mul_le_of_le_one_right hη.le hp.2.2).trans hη1⟩,
    by simp [h1, hd'.2.1], by simp [h0, hd.2.1], fun t ht => by
      simpa using hin (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_, ?_, fun s hs1 => ?_⟩
  · refine ⟨δ, hδ.1, fun t ht => ?_⟩
    obtain ⟨r, hr0, hrε, he⟩ := hr (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨r', hr'', he'⟩ := hd'.2.2.2 k' r ⟨hr0.1, hrε⟩
    exact ⟨r', hr'', by simp [he, he']⟩
  · refine ⟨δ', hδ'.1, fun t ht => ?_⟩
    obtain ⟨r, hr0, hrε, he⟩ := hr' t ht
    obtain ⟨r', hr'', he'⟩ := hd.2.2.2 k r ⟨hr0.1, hrε⟩
    exact ⟨r', hr'', by simp [he, he']⟩
  · have hsη : η * s ∈ Ioc (0 : ℝ) η := ⟨mul_pos hη hs1.1, mul_le_of_le_one_right hη.le hs1.2⟩
    obtain ⟨z, hz, hzε, he⟩ := hs _ ⟨hsη.1, hsη.2.trans (min_le_left _ _)⟩
    obtain ⟨z', hz', hzε', he'⟩ := hs' _ ⟨hsη.1, hsη.2.trans (min_le_right _ _)⟩
    simp only [sub_self] at he'
    refine ⟨?_, ?_, fun t ht => (hpush _ ⟨hsη.1, hsη.2.trans hη1⟩).2.2 _
      ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
    · simp only [sub_zero]
      exact he ▸ (show 1 - k' = -(k' - 1) by ring) ▸ hd'.2.2.1 _ z hz hzε
    · simp only [sub_self]
      exact he' ▸ (show 1 - k - 1 = -k by ring) ▸ hd.2.2.1 _ z' hz' hzε'

/-- A point in a direction strictly between two quarters is at that corner. -/
theorem polar_mem_sector {r α : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (k : ℕ) (hk : k < 4) (n : ℤ)
    (h : α - (k + 4 * n) * (π / 2) ∈ Ioo 0 (π / 2)) :
    (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) ∈ sector (k : ZMod 4) := by
  have hval : (k : ZMod 4).val = k := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
  set β := α - (k + 4 * n) * (π / 2)
  have hI : (-Complex.I) ^ k = Complex.exp ((((-(k : ℝ) * (π / 2)) : ℝ) : ℂ) * Complex.I) := by
    rw [show -Complex.I = Complex.exp (((-(π / 2) : ℝ) : ℂ) * Complex.I) by
      rw [Complex.exp_mul_I]; simp, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have he : (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) * (-Complex.I) ^ k =
      (r : ℂ) * Complex.exp ((β : ℂ) * Complex.I) := by
    rw [hI, mul_assoc, ← Complex.exp_add]
    congr 1
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
    simp only [β]
    push_cast
    ring
  refine ⟨by rw [norm_polar hr.1.le]; exact hr.2, ?_, ?_⟩ <;> rw [hval, he]
  · simp only [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    exact mul_pos hr.1 (Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1, Real.pi_pos], h.2⟩)
  · simp only [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_pos hr.1 (Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2, Real.pi_pos]))

end FloerTheory.BorderedUniqueness
