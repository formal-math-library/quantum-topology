/-
Framed arcs of a punctured surface are strips of links.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.EndRow
import Canon.Published2.RogerYang.FramedArc

/-!
# Framed arcs as strips of links

The proofs on the arcs and links of a punctured surface work with strips of any length whose core
lies over the punctured surface between its ends.  The official framed arcs are the embedded strips
of length one with upright ends over the punctures.

## Main results

* `Published2.Links.RogerYang.isFramedArc_iff`
* `Published2.Links.RogerYang.isLinkStrip_iff_scale`
-/

open scoped Manifold
open Set Skein Skein.RogerYang.Classical

namespace Published2.Links.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {U : Type*} {ι : U → Sbar} {V : Set Sbar}

/-- **Framed arcs** are the strips of links of length one that are embedded, lie over a puncture at
their two ends only, and have upright ends.  The image of `ι` is the punctured surface. -/
theorem isFramedArc_iff (hι : range ι = Vᶜ) {a : ℝ × ℝ → Sbar × ℝ} :
    Published2.RogerYang.IsFramedArc V a ↔
      IsLinkStrip ι a 1 ∧ InjOn a bandRect ∧
        (∀ p ∈ bandRect, (a p).1 ∈ V ↔ p.1 = 0 ∨ p.1 = 1) ∧
        ∀ t ∈ ({0, 1} : Set ℝ), (∀ s ∈ Icc (-1 : ℝ) 1, (a (t, s)).1 = (a (t, 0)).1) ∧
          StrictMonoOn (fun s => (a (t, s)).2) (Icc (-1) 1) := by
  constructor
  · rintro ⟨-, -, h3, h4, h5, h6, h7, h8, -⟩
    refine ⟨⟨⟨one_pos, h3 0, h4 0, mapsTo_univ _ _, fun x _ t _ h => ?_⟩, fun x hx => ?_⟩,
      fun p hp p' hp' h => (h5 0 0 p hp p' hp' h).2, h6 0, fun t ht => ⟨h7 0 t ht, h8 0 t ht⟩⟩
    · simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
    · rw [hι]
      exact fun h => ((h6 0 (x, 0) ⟨Ioo_subset_Icc_self hx, by simp⟩).1 h).elim hx.1.ne' hx.2.ne
  · rintro ⟨h, h5, h6, h7⟩
    refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩, fun p ⟨i, _⟩ => i.elim0, fun _ => h.isStrip.contMDiffOn,
      fun _ => h.isStrip.injective_mfderivWithin,
      fun _ _ p hp p' hp' e => ⟨Subsingleton.elim _ _, h5 hp hp' e⟩, fun _ => h6,
      fun _ t ht => (h7 t ht).1, fun _ t ht => (h7 t ht).2,
      disjoint_left.2 fun p ⟨i, _⟩ => i.elim0⟩

/-- **Strips of other lengths** are those of length one, read at a constant speed. -/
theorem isLinkStrip_iff_scale {S : ℝ × ℝ → Sbar × ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsLinkStrip ι S ℓ ↔ IsLinkStrip ι (fun q => S (ℓ * q.1, q.2)) 1 := by
  refine ⟨fun h => h.scale hℓ (mul_one ℓ), fun h => ?_⟩
  simpa [mul_inv_cancel_left₀ hℓ.ne'] using h.scale (inv_pos.2 hℓ) (inv_mul_cancel₀ hℓ.ne')

end Published2.Links.RogerYang
