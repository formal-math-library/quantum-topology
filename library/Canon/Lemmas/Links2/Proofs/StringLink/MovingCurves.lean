import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Events.Base
import Canon.Published2.HomotopicLinks

/-!
# Moving curves in the slab

`Canon.SlabTangle.IsMovingCurves δ Φ` is about a smooth family of systems of curves in the slab
`0 ≤ z ≤ 1` that are vertical near their ends.  The curves may cross, so for the times from `0` to
`1` this is a homotopy of arcs relative to the end points, `Published2.HomotopicLinks.IsHomotopy`.
-/

open Set
open scoped ContDiff unitInterval

namespace Published2.Links.StringLink

/-- The ends in the slab of `n` vertical strands. -/
def slabEnds (n : ℕ) (p : Fin n × Bool) : {x : EuclideanSpace ℝ (Fin 3) // x 2 ∈ Icc (0 : ℝ) 1} :=
  ⟨!₂[(p.1 : ℝ) + 1, 0, if p.2 then 1 else 0], by cases p.2 <;> simp⟩

/-- **Moving curves are the smooth families of curves, vertical near their ends, that are for the
times from `0` to `1` a homotopy of arcs of the slab relative to the end points, with the inner
points of the arcs inside the slab.** -/
theorem isMovingCurves_iff {n : ℕ} {δ : ℝ} {Φ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} :
    Canon.SlabTangle.IsMovingCurves δ Φ ↔
      0 < δ ∧ (∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Φ q.1 i q.2) ∧
      (∀ u, Canon.SlabTangle.IsVertical δ (Φ u)) ∧
      ∃ h, HomotopicLinks.IsHomotopy (c := 0) (slabEnds n) h ∧
        ∀ (s : I) (i : Fin n) (t : I), (h s (.inl (i, t)) : EuclideanSpace ℝ (Fin 3)) = Φ s i t ∧
          (t ∈ Ioo (0 : I) 1 → Φ s i t 2 ∈ Ioo (0 : ℝ) 1) := by
  constructor
  · intro hΦ
    have hend (s : ℝ) (i : Fin n) {t : ℝ} (ht : t = 0 ∨ t = 1) :
        Φ s i t = !₂[(i : ℝ) + 1, 0, t] := by
      refine hΦ.vertical s i t (ht.imp ?_ ?_) <;> rintro rfl <;> linarith [hΦ.pos]
    have hmem (s : I) (i : Fin n) (t : I) : Φ s i t 2 ∈ Icc (0 : ℝ) 1 := by
      by_cases ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1
      · simp [hend s i ht]
      · rw [not_or] at ht
        exact Ioo_subset_Icc_self
          (hΦ.mem_slab s s.2 i t ⟨t.2.1.lt_of_ne' ht.1, t.2.2.lt_of_ne ht.2⟩)
    refine ⟨hΦ.pos, hΦ.contDiff, hΦ.vertical,
      fun s => Sum.elim (fun p => ⟨Φ s p.1 p.2, hmem s p.1 p.2⟩) fun p => p.1.elim0,
      ⟨?_, fun s i => ?_, fun s i => ?_, fun s i => i.elim0⟩,
      fun s i t => ⟨rfl, fun ht => hΦ.mem_slab s s.2 i t ht⟩⟩
    · have h : Continuous fun q : Fin n × I × I => Φ q.2.1 q.1 q.2.2 :=
        continuous_prod_of_discrete_left.2 fun i => (hΦ.contDiff i).continuous.comp
          (by fun_prop : Continuous fun q : I × I => ((q.1 : ℝ), (q.2 : ℝ)))
      have he := (Homeomorph.sumEmpty (Fin n × I) (Fin 0 × ℝ)).continuous
      refine continuous_induced_rng.2 ((h.comp
        (((continuous_fst.comp he).comp continuous_snd).prodMk
          (continuous_fst.prodMk ((continuous_snd.comp he).comp continuous_snd)))).congr ?_)
      rintro ⟨s, p | p⟩
      exacts [rfl, p.1.elim0]
    · exact Subtype.ext (by simpa [slabEnds] using hend s i (.inl rfl))
    · exact Subtype.ext (by simpa [slabEnds] using hend s i (.inr rfl))
  · rintro ⟨hδ, hsm, hv, h, -, hh⟩
    exact ⟨hδ, hsm, hv, fun u hu i t ht => (hh ⟨u, hu⟩ i ⟨t, Ioo_subset_Icc_self ht⟩).2 ht⟩

end Published2.Links.StringLink
