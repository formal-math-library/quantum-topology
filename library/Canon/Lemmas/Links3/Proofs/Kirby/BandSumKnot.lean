import Canon.Lemmas.Kirby.BandSumChart

/-!
# The band sum read off a chart of the band

For a band whose two vertical lines parametrize the knots `K₁` and `K₂`, the knot
`Kirby.bandSumKnot` is one band sum of `K₁` and `K₂`.  The official notion `Kirby.IsBandSum` is a
relation, since a band sum may cross the band in any way; for such a band it holds exactly for the
knots that have the same points as `Kirby.bandSumKnot` outside the part of the band between the two
knots.

## Main results

* `Published3.Links.BandSumKnot.isBandSum_iff_carrier_sdiff`: the two notions agree.
-/

open scoped Manifold ContDiff
open Kirby Real

namespace Published3.Links.BandSumKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {b : ℝ × ℝ → M} {K₁ K₂ K : Knot.Link I M 1} {c : ℝ}

/-- The part of the band strictly between the two knots. -/
def strip (b : ℝ × ℝ → M) : Set M := b '' {p | p ∈ Set.Icc (0 : ℝ × ℝ) 1 ∧ 0 < p.1 ∧ p.1 < 1}

/-- The open edges of the band on the two knots. -/
def openEdges (b : ℝ × ℝ → M) : Set M := b '' {p | (p.1 = 0 ∨ p.1 = 1) ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1}

/-- A knot is a band sum exactly when its points outside the strip between the two knots are those
of the two knots without the open edges of the band. -/
theorem isBandSum_iff (hb : IsBand b K₁ K₂) (hdisj : Disjoint K₁.carrier K₂.carrier) :
    IsBandSum b K₁ K₂ K ↔
      K.carrier \ strip b = (K₁.carrier ∪ K₂.carrier) \ openEdges b := by
  have hstrip : ∀ x ∈ K₁.carrier ∪ K₂.carrier, x ∉ strip b := by
    rintro x hx ⟨p, ⟨hp, h0, h1⟩, rfl⟩
    exact hx.elim (fun h => h0.ne' ((hb.2.2.2.1 p hp).1 h)) fun h => h1.ne ((hb.2.2.2.2 p hp).1 h)
  have hedge : ∀ p : ℝ × ℝ, (p.1 = 0 ∨ p.1 = 1) → p.2 ∈ Set.Ioo (0 : ℝ) 1 →
      p ∈ Set.Icc (0 : ℝ × ℝ) 1 := fun p hp hp' =>
    mem_unitSquare.2 ⟨by rcases hp with h | h <;> rw [h] <;> norm_num, hp'.1.le, hp'.2.le⟩
  constructor
  · rintro ⟨-, -, hsub, h₁, h₂, hav⟩
    refine Set.Subset.antisymm (fun x hx => ⟨?_, Set.disjoint_left.1 hav hx.1⟩) fun x hx =>
      ⟨?_, hstrip x hx.1⟩
    · rcases hsub hx.1 with (h | ⟨p, hp, rfl⟩) | h
      · exact Or.inl h
      · have hp' := (mem_unitSquare.1 hp).1
        rcases hp'.1.eq_or_lt with h0 | h0
        · exact Or.inl ((hb.2.2.2.1 p hp).2 h0.symm)
        rcases hp'.2.eq_or_lt with h1 | h1
        · exact Or.inr ((hb.2.2.2.2 p hp).2 h1)
        · exact absurd ⟨p, ⟨hp, h0, h1⟩, rfl⟩ hx.2
      · exact Or.inr h
    · refine hx.1.elim (fun h => h₁ ⟨h, fun hm => hx.2 ?_⟩) fun h => h₂ ⟨h, fun hm => hx.2 ?_⟩
      · obtain ⟨p, hp, rfl⟩ := hm
        exact ⟨p, ⟨Or.inl hp.1, hp.2⟩, rfl⟩
      · obtain ⟨p, hp, rfl⟩ := hm
        exact ⟨p, ⟨Or.inr hp.1, hp.2⟩, rfl⟩
  · intro h
    have hsub : ∀ x ∈ K₁.carrier ∪ K₂.carrier, x ∉ openEdges b → x ∈ K.carrier := fun x hx hx' =>
      (h.symm.subset ⟨hx, hx'⟩).1
    refine ⟨hb, hdisj, fun x hx => ?_, fun x hx => hsub x (Or.inl hx.1) ?_,
      fun x hx => hsub x (Or.inr hx.1) ?_, Set.disjoint_left.2 ?_⟩
    · by_cases hs : x ∈ strip b
      · obtain ⟨p, hp, rfl⟩ := hs
        exact Or.inl (Or.inr ⟨p, hp.1, rfl⟩)
      · exact (h.subset ⟨hx, hs⟩).1.elim (fun h => Or.inl (Or.inl h)) Or.inr
    · rintro ⟨p, ⟨hp | hp, hp'⟩, rfl⟩
      · exact hx.2 ⟨p, ⟨hp, hp'⟩, rfl⟩
      · exact Set.disjoint_left.1 hdisj hx.1
          ((hb.2.2.2.2 p (hedge p (Or.inr hp) hp')).2 hp)
    · rintro ⟨p, ⟨hp | hp, hp'⟩, rfl⟩
      · exact Set.disjoint_left.1 hdisj ((hb.2.2.2.1 p (hedge p (Or.inl hp) hp')).2 hp) hx.1
      · exact hx.2 ⟨p, ⟨hp, hp'⟩, rfl⟩
    · rintro x hx ⟨p, ⟨hp, hp'⟩, rfl⟩
      have hK : b p ∈ K₁.carrier ∪ K₂.carrier :=
        hp.imp (hb.2.2.2.1 p (hedge p hp hp')).2 (hb.2.2.2.2 p (hedge p hp hp')).2
      exact (h.subset ⟨hx, hstrip _ hK⟩).2 ⟨p, ⟨hp, hp'⟩, rfl⟩

/-- **The two notions agree.**  For a band whose two vertical lines parametrize the two knots, a
knot is a band sum exactly when it has the same points as the knot read off the band outside the
strip of the band between the two knots; so the knot read off the band is a band sum, and any other
one differs from it only in how it crosses the band. -/
theorem isBandSum_iff_carrier_sdiff (hb : IsBand b K₁ K₂) (hdisj : Disjoint K₁.carrier K₂.carrier)
    (h₀ : ∀ y, b (0, y) = K₁ 0 (π * y)) (h₁ : ∀ y, b (1, y) = K₂ 0 (c - π * y)) :
    IsBandSum b K₁ K₂ K ↔
      K.carrier \ strip b = (bandSumKnot b K₁ K₂ c hb hdisj h₀ h₁).carrier \ strip b := by
  rw [isBandSum_iff hb hdisj,
    (isBandSum_iff hb hdisj).1 (isBandSum_bandSumKnot hb hdisj h₀ h₁)]

end Published3.Links.BandSumKnot
