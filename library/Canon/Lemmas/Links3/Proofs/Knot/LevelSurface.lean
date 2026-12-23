import Canon.Lemmas.Knot.LevelSurface
import Canon.Published3.Knot.HalfSpaceSurface

/-!
# Surfaces under a level

The surfaces of the proofs over a knot of Euclidean space, below the height `1`, are the official
surfaces in the half-space whose heights are positive. This is no restriction, as a stretching of
the heights makes them positive.

## Main results

* `Published3.Links.LevelSurface.isLevelSurface_iff`: the comparison.
* `Published3.Links.LevelSurface.exists_isLevelSurface`: the stretching.
-/

open scoped Manifold ContDiff

namespace Published3.Links.LevelSurface

variable {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
  {k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A surface of the proofs over a knot is an official surface in the half-space with positive
heights. -/
theorem isLevelSurface_iff :
    Knot.IsLevelSurface S k ↔ IsHalfSpaceSurface k S ∧ ∀ x ∈ S, 0 < x.2 := by
  constructor
  · refine fun h => ⟨⟨h.isCompact, fun p hp => ?_, fun x => ?_⟩, h.pos⟩
    · obtain ⟨φ, hφ, hpφ⟩ := h.chart p hp
      exact ⟨φ, hpφ, hφ.contDiffOn, hφ.contDiffOn_symm, hφ.image_le, hφ.image_inter⟩
    · have := Set.ext_iff.1 h.top (x, 1)
      simpa [Knot.Link.carrier] using this
  · rintro ⟨h, hpos⟩
    refine ⟨h.isCompact, fun p hp => ?_, hpos, ?_⟩
    · obtain ⟨φ, hpφ, h1, h2, h3, h4⟩ := h.exists_chart p hp
      exact ⟨φ, ⟨h1, h2, h3, h4⟩, hpφ⟩
    · ext ⟨x, t⟩
      constructor
      · rintro ⟨hx, rfl : t = 1⟩
        simpa [Knot.Link.carrier] using (h.mem_top_iff x).1 hx
      · rintro ⟨s, hs⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
        exact ⟨(h.mem_top_iff _).2 (Set.mem_iUnion.2 ⟨0, s, rfl⟩), rfl⟩

/-- **Every official surface** that a knot bounds in the half-space becomes a surface of the proofs
when its distances from the boundary are divided by a large number `c`. -/
theorem exists_isLevelSurface (h : IsHalfSpaceSurface k S) :
    ∃ c : ℝ, 0 < c ∧ Knot.IsLevelSurface
      ((fun x : EuclideanSpace ℝ (Fin 3) × ℝ => (x.1, c * x.2 + (1 - c))) ⁻¹' S) k := by
  obtain ⟨m, hm⟩ := (h.isCompact.image continuous_snd).bddBelow
  have hm' : ∀ x ∈ S, m ≤ x.2 := fun x hx => hm ⟨x, hx, rfl⟩
  set c := 2 + |m|
  have hc : 0 < c := by positivity
  let e : EuclideanSpace ℝ (Fin 3) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) × ℝ :=
    (Homeomorph.refl _).prodCongr (affineHomeomorph c (1 - c) hc.ne')
  have he : ContDiff ℝ ∞ e := by
    change ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) × ℝ => (x.1, c * x.2 + (1 - c))
    fun_prop
  have he' : ContDiff ℝ ∞ e.symm := by
    change ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) × ℝ => (x.1, (x.2 - (1 - c)) / c)
    fun_prop
  have hle : ∀ x, (e x).2 ≤ 1 ↔ x.2 ≤ 1 := fun x => by
    change c * x.2 + (1 - c) ≤ 1 ↔ _
    constructor <;> intro h <;> nlinarith
  have himage : ∀ (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3) × ℝ)
      (EuclideanSpace ℝ (Fin 4))) A, e.transOpenPartialHomeomorph φ '' (e ⁻¹' A) = φ '' A :=
    fun φ A => (Set.image_comp φ e _).trans (by rw [Set.image_preimage_eq _ e.surjective])
  refine ⟨c, hc, isLevelSurface_iff.2 ⟨⟨?_, fun p hp => ?_, fun x => ?_⟩, fun x hx => ?_⟩⟩
  · exact e.isCompact_preimage.2 h.isCompact
  · obtain ⟨φ, hpφ, h1, h2, h3, h4⟩ := h.exists_chart (e p) hp
    refine ⟨e.transOpenPartialHomeomorph φ, hpφ, h1.comp he.contDiffOn fun x hx => hx,
      he'.comp_contDiffOn h2, ?_, ?_⟩
    · refine Eq.trans ?_ ((himage φ _).trans h3)
      exact congrArg _ (Set.ext fun x => and_congr_right fun _ => (hle x).symm)
    · exact (himage φ (φ.source ∩ S)).trans h4
  · rw [← h.mem_top_iff]
    simp
  · have h1 : m ≤ c * x.2 + (1 - c) := hm' _ hx
    have h2 := neg_abs_le m
    exact pos_of_mul_pos_right (by linarith : 0 < c * x.2) hc.le

end Published3.Links.LevelSurface
