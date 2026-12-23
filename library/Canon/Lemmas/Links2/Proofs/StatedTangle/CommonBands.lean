/-
Bands common to several stated tangles.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.CommonStrips
import Canon.Lemmas.Links2.Proofs.StatedTangle.Existence

/-!
# Bands common to several stated tangles

Stated tangles which agree outside a part of the thickened surface have bands of every small width
which agree there: the bands consist of the same strips across the common points.

## Main definitions and results

* `Published2.Links.StatedTangle.sweep`: the points of strips of a given width.
* `Published2.Links.StatedTangle.exists_commonBands`: bands made of common strips.
* `Published2.Links.StatedTangle.bandSystemSet_eq_sweep`,
  `Published2.Links.StatedTangle.bandEnds_eq_sweep`: their points and their ends.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

variable {F : Type*}

/-- The points of the strips of half width `w` across the points of a set. -/
def sweep (R : F × ℝ → ℝ → F × ℝ) (w : ℝ) (A : Set (F × ℝ)) : Set (F × ℝ) :=
  {x | ∃ z ∈ A, ∃ s, |s| ≤ w ∧ R z s = x}

variable [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

section Sets

variable {β : Canon.Skein.StatedTangle F} {R : F × ℝ → ℝ → F × ℝ} {w : ℝ}
  {c : Fin β.numLoops → ℝ × ℝ → F × ℝ} {a : Fin β.numArcs → ℝ × ℝ → F × ℝ}

/-- The points of bands made of strips. -/
theorem bandSystemSet_eq_sweep (hw : 0 < w)
    (hc : ∀ k t s, c k (t, s) = R (β.loop k t).proj (w * s))
    (ha : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, a k (t, s) = R (β.arc k t).proj (w * s)) :
    bandSystemSet c a = sweep R w (Bundle.TotalSpace.proj '' β.support) := by
  have hs : ∀ {s : ℝ}, |s| ≤ 1 → |w * s| ≤ w := fun {s} h => by
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le h
  have hs' : ∀ {s : ℝ}, |s| ≤ w → |s / w| ≤ 1 ∧ w * (s / w) = s := fun {s} h =>
    ⟨by rwa [abs_div, abs_of_pos hw, div_le_one hw], mul_div_cancel₀ s hw.ne'⟩
  ext x
  constructor
  · rintro (⟨k, t, s, h, rfl⟩ | h)
    · exact ⟨_, ⟨_, .inl (mem_iUnion.2 ⟨k, t, rfl⟩), rfl⟩, _, hs h, (hc k t s).symm⟩
    · obtain ⟨k, ⟨t, s⟩, ⟨ht, h'⟩, rfl⟩ := mem_iUnion.1 h
      exact ⟨_, ⟨_, .inr (mem_iUnion.2 ⟨k, t, ht, rfl⟩), rfl⟩, _, hs (abs_le.2 h'),
        (ha k t ht s).symm⟩
  · rintro ⟨_, ⟨z, hz | hz, rfl⟩, s, h, rfl⟩
    · obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hz
      exact .inl ⟨k, t, s / w, (hs' h).1, by rw [hc, (hs' h).2]⟩
    · obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hz
      exact .inr (mem_iUnion.2 ⟨k, (t, s / w), ⟨ht, abs_le.1 (hs' h).1⟩,
        by rw [ha k t ht, (hs' h).2]⟩)

/-- The ends of bands made of strips. -/
theorem bandEnds_eq_sweep (hw : 0 < w)
    (ha : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, a k (t, s) = R (β.arc k t).proj (w * s)) (l : ℤˣ) :
    bandEnds a (fun j b => β.state (j, b)) l = sweep R w {z | (z, l) ∈ β.statedEnds} := by
  have hs : ∀ {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → |w * s| ≤ w := fun {s} h => by
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le (abs_le.2 h)
  ext x
  constructor
  · rintro ⟨j, s, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨_, ⟨(j, false), rfl⟩, _, hs h, (ha j 0 (left_mem_Icc.2 zero_le_one) s).symm⟩
    · exact ⟨_, ⟨(j, true), rfl⟩, _, hs h, (ha j 1 (right_mem_Icc.2 zero_le_one) s).symm⟩
  · rintro ⟨_, ⟨⟨j, b⟩, e⟩, s, h, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    have h' : s / w ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by rwa [abs_div, abs_of_pos hw, div_le_one hw])
    refine ⟨j, s / w, h', ?_⟩
    cases b
    · exact .inl ⟨rfl, by rw [ha j 0 (left_mem_Icc.2 zero_le_one), mul_div_cancel₀ s hw.ne']; rfl⟩
    · exact .inr ⟨rfl, by rw [ha j 1 (right_mem_Icc.2 zero_le_one), mul_div_cancel₀ s hw.ne']; rfl⟩

end Sets

/-- **Bands common to several tangles.** -/
theorem exists_commonBands [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F) {ι : Type*} [Finite ι]
    (β : ι → Canon.Skein.StatedTangle F) {W : Set (F × ℝ)} (hW : IsClosed W)
    (hup : ∀ i, ∀ p ∈ (β i).support, p.proj ∈ W → ∃ k > (0 : ℝ), p.vector = (0, k))
    (hcom : ∀ i, ∀ p ∈ (β i).support, ∀ j, ∀ q ∈ (β j).support, p.proj = q.proj →
      p.vector = q.vector) :
    ∃ (U : Set (F × ℝ)) (R : F × ℝ → ℝ → F × ℝ), IsOpen U ∧
      (∀ i, ∀ p ∈ (β i).support, p.proj ∈ U) ∧
      ContinuousOn (fun q : (F × ℝ) × ℝ => R q.1 q.2) (U ×ˢ univ) ∧
      (∀ z, R z 0 = z) ∧ (∀ z ∈ U, z ∈ W → ∀ s, R z s = (z.1, z.2 + s)) ∧
      ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ i, ∃ (c : Fin (β i).numLoops → ℝ × ℝ → F × ℝ)
        (a : Fin (β i).numArcs → ℝ × ℝ → F × ℝ)
        (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a),
        IsBandsOf (β i) (StatedTangle.ofParam hp fun j b => (β i).state (j, b)) ∧
        (∀ k t s, c k (t, s) = R ((β i).loop k t).proj (w * s)) ∧
        ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, a k (t, s) = R ((β i).arc k t).proj (w * s) := by
  obtain ⟨U, R, hU, hs, hR, hR0, hRW, h⟩ := exists_commonStrips o (fun i => (β i).toTangle) hW hup
    hcom
  refine ⟨U, R, hU, hs, hR, hR0, hRW, eventually_all.2 fun i => ?_⟩
  obtain ⟨c, a, hg, hc, ha, hl, hr⟩ := h i
  obtain ⟨w₀, hw₀, hp⟩ := hg.isTangleGermFamily_const.exists_pos_forall_isTangleParam_thinBand
  filter_upwards [Ioc_mem_nhdsGT hw₀] with w hw
  have hp' := hp 0 (left_mem_Icc.2 zero_le_one) w hw.1 hw.2
  exact ⟨_, _, hp', isBandsOf_thinBand hg hl hr hw.1 hp', fun k t s => by rw [thinBand_apply, hc],
    fun k t ht s => by rw [thinBand_apply, ha k t ht]⟩

end Published2.Links.StatedTangle
