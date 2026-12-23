import Canon.Lemmas.Hyperbolic.PicardDomain
import Canon.Published3.Hyperbolic.PicardDomain

/-!
# The fundamental domain of the Picard group, in the proofs and in the official version

The half Picard set of the proofs is the official fundamental domain of the Picard group, and the
open half Picard set is its interior.

## Main results

* `Published3.Links.PicardHalfSet.halfSet_eq`
* `Published3.Links.PicardHalfSet.halfSetInterior_eq`
-/

open Hyperbolic UpperHalfSpace Filter Topology

namespace Published3.Links.PicardHalfSet

/-- **The half Picard set** is the official fundamental domain of the Picard group. -/
theorem halfSet_eq : Picard.halfSet = Hyperbolic.picardDomain :=
  Set.ext fun _ => ⟨fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩,
    fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩⟩

/-- A curve through an interior point of a set has points of the set just before it and just after
it. -/
theorem exists_lt_and_exists_gt {S : Set UpperHalfSpace} {p : UpperHalfSpace} (hp : p ∈ interior S)
    {γ : ℝ → UpperHalfSpace} (hγ : Continuous γ) {s : ℝ} (h : γ s = p) :
    (∃ u < s, γ u ∈ S) ∧ ∃ u > s, γ u ∈ S := by
  have h' : ∀ᶠ u in 𝓝 s, γ u ∈ S :=
    hγ.continuousAt.eventually (by rw [h]; exact mem_interior_iff_mem_nhds.1 hp)
  have h₁ := ((h'.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio s))).exists
  have h₂ := ((h'.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi s))).exists
  exact ⟨h₁.imp fun _ h => ⟨h.2, h.1⟩, h₂.imp fun _ h => ⟨h.2, h.1⟩⟩

/-- A curve whose two coordinates are continuous is continuous. -/
theorem continuous_mk {z : ℝ → ℂ} {t : ℝ → ℝ} (hz : Continuous z) (ht : Continuous t)
    (h : ∀ s, 0 < t s) : Continuous fun s => mk (z s) (t s) (h s) :=
  isOpenEmbedding_coords.isInducing.continuous_iff.2 (hz.prodMk ht)

/-- **The open half Picard set** is the interior of the official fundamental domain of the Picard
group. -/
theorem halfSetInterior_eq : Picard.halfSetInterior = interior Hyperbolic.picardDomain := by
  refine (interior_maximal (fun p hp => ?_) Picard.isOpen_halfSetInterior).antisymm fun p hp => ?_
  · exact ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩
  obtain ⟨⟨a, ha, ha', -⟩, b, hb, hb', -⟩ := exists_lt_and_exists_gt hp (s := p.z.re)
    (continuous_mk (z := fun s => s + p.z.im * Complex.I) (by fun_prop) continuous_const
      fun _ => p.t_pos) (UpperHalfSpace.ext (Complex.re_add_im _) rfl)
  obtain ⟨⟨c, hc, -, hc', -⟩, d, hd, -, -, hd', -⟩ := exists_lt_and_exists_gt hp (s := p.z.im)
    (continuous_mk (z := fun s => p.z.re + s * Complex.I) (by fun_prop) continuous_const
      fun _ => p.t_pos) (UpperHalfSpace.ext (Complex.re_add_im _) rfl)
  obtain ⟨⟨e, he, -, -, -, he'⟩, -⟩ := exists_lt_and_exists_gt hp (s := 0)
    (continuous_mk (z := fun _ => p.z) (t := fun s => p.t * Real.exp s) continuous_const
      (by fun_prop) fun s => mul_pos p.t_pos (Real.exp_pos s)) (UpperHalfSpace.ext rfl (by simp))
  have h1 := abs_le.1 ha'
  have h2 := abs_le.1 hb'
  have h3 : (p.t * Real.exp e) ^ 2 < p.t ^ 2 := pow_lt_pow_left₀
    (mul_lt_of_lt_one_right p.t_pos (Real.exp_lt_one_iff.2 he))
      (mul_pos p.t_pos (Real.exp_pos e)).le two_ne_zero
  simp only [mk_z, mk_t, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im] at h1 h2 hc' hd' he'
  refine ⟨abs_lt.2 ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

end Published3.Links.PicardHalfSet
