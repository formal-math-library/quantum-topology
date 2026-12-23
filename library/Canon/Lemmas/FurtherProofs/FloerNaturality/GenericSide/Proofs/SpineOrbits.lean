/-
The spines of an ordered function are finitely many orbits.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Anchors
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Opposite
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Morse.Rechart.LinearIndex

/-!
# The orbits of the spines

A point whose orbit does not cross the level zero tends forwards to a zero of index at most one or
backwards to one of index at least two. The orbits which do so are the zero and the two branches, so
the spines consist of finitely many orbits.

## Main results

* `FurtherProofs.FloerNaturality.exists_finite_orbits`: the orbits of the spines.
-/

noncomputable section

open FurtherProofs.DInvariant
open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

open Canon HandleCalculus FurtherTheory.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {f : M → ℝ} {X : M → E3} {φ : ℝ → M → M}

/-- The spines are invariant. -/
theorem flow_mem_spines (hφ : IsFlowOf φ X) {x : M} (hx : x ∈ spines φ f) (s : ℝ) :
    φ s x ∈ spines φ f := fun ⟨t, ht⟩ => hx ⟨t + s, by rwa [hφ.map_add]⟩

/-- The low critical points are the linear zeros of index at most one. -/
theorem isLowCritical_iff (hf : IsMorseFunction (𝓡 3) f) (hX : IsPseudoGradient f X) {p : M} {i : ℕ}
    (hi : IsLinearZero X p i) : IsLowCritical f p ↔ i ≤ 1 := by
  obtain ⟨k, A, hk, hik, hA⟩ := exists_index_eq hf hX hi
  rw [isLowCritical_iff_le_one (isCriticalPoint_of_field_eq_zero hX hi.field_eq_zero) hk hA, hik]

variable [T2Space M]

/-- The orbits which tend forwards to a zero of index at most one, or backwards to one of index at
least two, are finitely many. -/
theorem exists_finite_ends (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))) (hφ : IsFlowOf φ X) {p : M} {i : ℕ}
    (hi : IsLinearZero X p i) : ∃ F : Set M, F.Finite ∧ ∀ x,
      i ≤ 1 ∧ Tendsto (fun t => φ t x) atTop (𝓝 p) ∨
        1 < i ∧ Tendsto (fun t => φ t x) atBot (𝓝 p) → ∃ a ∈ F, ∃ t, φ t a = x := by
  obtain ⟨e, he⟩ := hi.exists_chart
  obtain ⟨r, hr0, hr⟩ := exists_coordBox_subset (e.open_target.mem_nhds
    (he.map_center ▸ e.map_source he.mem_source))
  set ax : ℝ → Fin 3 → M := fun σ l => e.symm ((σ * r) • EuclideanSpace.single l 1)
  refine ⟨{p, ax 1 0, ax (-1) 0, ax 1 2, ax (-1) 2}, toFinite _, fun x hx => ?_⟩
  have hback : ∀ {t : ℝ}, φ t x ∈ ({p, ax 1 0, ax (-1) 0, ax 1 2, ax (-1) 2} : Set M) →
      ∃ a ∈ ({p, ax 1 0, ax (-1) 0, ax 1 2, ax (-1) 2} : Set M), ∃ t, φ t a = x :=
    fun {t} ht => ⟨φ t x, ht, -t, hφ.neg_apply t x⟩
  by_cases hxp : x = p
  · exact hback (t := 0) (by rw [hφ.map_zero]; exact .inl hxp)
  rcases hx with ⟨hi, hlim⟩ | ⟨hi, hlim⟩
  · obtain ⟨t, σ, hσ, ht⟩ := he.exists_flow_eq_axis hφ hX (d := 1) (.inl rfl) hr0 hr (l₀ := 0)
      (fun l hl => if_neg fun hlt => hl (Fin.ext (by simp; omega))) hxp (by simpa using hlim)
    refine hback (t := t) (ht ▸ ?_)
    rcases hσ with rfl | rfl
    exacts [.inr (.inl rfl), .inr (.inr (.inl rfl))]
  · obtain ⟨t, σ, hσ, ht⟩ := he.exists_flow_eq_axis hφ hX (d := -1) (.inr rfl) hr0 hr (l₀ := 2)
      (fun l hl => if_pos (by
        have : (l : ℕ) ≠ 2 := fun h => hl (Fin.ext h)
        omega)) hxp (by simpa [comp_def] using hlim.comp tendsto_neg_atTop_atBot)
    refine hback (t := t) (ht ▸ ?_)
    rcases hσ with rfl | rfl
    exacts [.inr (.inr (.inr (.inl rfl))), .inr (.inr (.inr (.inr rfl)))]

variable [CompactSpace M]

/-- The orbits of a pseudo-gradient of a Morse function tend forwards to critical points. -/
theorem exists_tendsto_atTop (hf : IsMorseFunction (𝓡 3) f) (hX : IsPseudoGradient f X)
    (hφ : IsFlowOf φ X) (x : M) :
    ∃ p, IsCriticalPoint (𝓡 3) f p ∧ Tendsto (fun t => φ t x) atTop (𝓝 p) :=
  exists_tendsto_atTop_of_strictMono hφ.continuous hφ.map_add hf.1.continuous
    hf.finite_setOf_isCriticalPoint (fun _ hp => hX.flow_eq_self hφ hp)
    (fun _ hy => hX.strictMono_height hφ hf.1 hy) x

/-- The orbits of a pseudo-gradient of a Morse function tend backwards to critical points. -/
theorem exists_tendsto_atBot (hf : IsMorseFunction (𝓡 3) f) (hX : IsPseudoGradient f X)
    (hφ : IsFlowOf φ X) (x : M) :
    ∃ p, IsCriticalPoint (𝓡 3) f p ∧ Tendsto (fun t => φ t x) atBot (𝓝 p) := by
  obtain ⟨p, hp, hlim⟩ := exists_tendsto_atTop hf.neg hX.opposite hφ.reverse x
  exact ⟨p, isCriticalPoint_neg_iff.1 hp, by
    simpa [comp_def] using hlim.comp tendsto_neg_atBot_atTop⟩

/-- **The spines are finitely many orbits**, when the zeros of the field are linear. -/
theorem exists_finite_orbits (h : IsOrdered f X)
    (hz : ∀ p, IsCriticalPoint (𝓡 3) f p → ∃ i, IsLinearZero X p i) (hφ : IsFlowOf φ X) :
    ∃ F : Set M, F.Finite ∧ ∀ x ∈ spines φ f, ∃ a ∈ F, ∃ t, φ t a = x := by
  have hP := h.splitting.pseudoGradient
  choose! i hi using hz
  choose! F hF hFx using fun p hp => exists_finite_ends hP.contMDiff_field hφ (hi p hp)
  have hlow : ∀ p, IsCriticalPoint (𝓡 3) f p → (f p < 0 ↔ i p ≤ 1) := fun p hp =>
    (h.splitting.neg_iff p hp).trans (isLowCritical_iff h.morse hP (hi p hp))
  refine ⟨⋃ p ∈ {p | IsCriticalPoint (𝓡 3) f p}, F p,
    h.morse.finite_setOf_isCriticalPoint.biUnion hF, fun x hx => ?_⟩
  obtain ⟨b, hb, hlimb⟩ := exists_tendsto_atTop h.morse hP hφ x
  obtain ⟨a, ha, hlima⟩ := exists_tendsto_atBot h.morse hP hφ x
  have hnot := (h.splitting.cut.mem_crossed_iff hφ (hP.eq_zero a ha) (hP.eq_zero b hb) hlima
    hlimb).not.1 hx
  by_cases hb0 : f b < 0
  · obtain ⟨y, hy, ht⟩ := hFx b hb x (.inl ⟨(hlow b hb).1 hb0, hlimb⟩)
    exact ⟨y, mem_biUnion (show b ∈ {p | IsCriticalPoint (𝓡 3) f p} from hb) hy, ht⟩
  · have ha0 : ¬f a < 0 := fun ha0 => hnot ⟨ha0, lt_of_le_of_ne (not_lt.1 hb0)
      (h.splitting.cut.ne_zero_of_field_eq_zero (hP.eq_zero b hb)).symm⟩
    obtain ⟨y, hy, ht⟩ := hFx a ha x (.inr ⟨not_le.1 ((hlow a ha).not.1 ha0), hlima⟩)
    exact ⟨y, mem_biUnion (show a ∈ {p | IsCriticalPoint (𝓡 3) f p} from ha) hy, ht⟩

end FurtherProofs.FloerNaturality

end
