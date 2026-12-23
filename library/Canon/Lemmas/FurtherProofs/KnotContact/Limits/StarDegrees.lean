/-
The degrees of limits of two levels.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.EndDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Unique

/-!
# Degrees of limits of two levels

Let the cylinders have degrees, and let each disc that is no cylinder have a top of larger degree
than its other ends together.  Then each broken puncture of a limit of two levels costs a degree.
So limits of rigid discs do not break, and limits of discs with one parameter break at most once,
into rigid discs.

## Main results

* `KnotContact.Compactness.StarLimit.sum_lt`, `KnotContact.Compactness.StarLimit.sum_lower_lt`: the
  degrees of the two levels.
* `KnotContact.Compactness.StarLimit.broken_eq_empty`: limits of rigid discs.
* `KnotContact.Compactness.StarLimit.broken_eq_empty_or`: limits of discs with one parameter.
-/

open Set

noncomputable section

namespace KnotContact.Compactness.StarLimit

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {k : ℕ}
  {T : ℕ → Target} {a : ℕ → Fin k → ℝ} {u : ℕ → ℂ → Phase} {c : ι} {e : Fin k → ι} {deg : ι → ℤ}
  (s : StarLimit 𝒯 L R V T a u c e)

/-- At a puncture that is not broken the degree stays. -/
theorem sum_eq_of_notMem (deg : ι → ℤ) {i : Fin s.arity} (hi : i ∉ s.broken) :
    ∑ j with s.source j = i, deg (e j) = deg (s.chord i) := by
  obtain ⟨j, rfl, hj⟩ := s.tendstoStar.existsUnique i hi
  rw [s.chord_source j hi, Finset.sum_eq_single_of_mem j (by simp) fun j' h h' => ?_]
  exact (h' (hj j' (Finset.mem_filter.1 h).2)).elim

/-- A lower disc with its punctures numbered. -/
theorem exists_equiv {i : Fin s.arity} (hi : i ∈ s.broken) :
    ∃ (m : ℕ) (σ : Fin m ≃ {j // s.source j = i}),
      IsEndDisc (s.lowerTarget i) L R V (fun j => s.lowerPoint (σ j)) (s.chord i)
        (fun j => e (σ j)) (s.lower i) ∧
      (m = 1 → ∑ j, V.action (e (σ j)) < V.action (s.chord i)) ∧
      ∀ deg : ι → ℤ, ∑ j, deg (e (σ j)) = ∑ j with s.source j = i, deg (e j) := by
  let σ := (Fintype.equivFin {j // s.source j = i}).symm
  refine ⟨_, σ, (s.isEndDisc_lower i hi).2.comp_equiv σ, fun hm => ?_, fun deg => ?_⟩
  · obtain ⟨j, hj⟩ := Fintype.card_eq_one_iff.1 hm
    rw [Equiv.sum_comp σ fun j => V.action (e j),
      Fintype.sum_eq_single j fun j' hj' => (hj' (hj j')).elim]
    exact s.action_lt_lower i hi j fun j' =>
      ⟨fun h2 => congrArg Subtype.val (hj ⟨j', h2⟩), fun h2 => h2 ▸ j.2⟩
  · rw [Equiv.sum_comp σ fun j => deg (e j), ← Finset.sum_subtype
      (Finset.univ.filter fun j => s.source j = i) (by simp) fun j => deg (e j)]

/-- If each lower disc costs a degree, the degrees of the cylinders at the upper disc are at least
those of the discs. -/
theorem sum_le_of_lt
    (h2 : ∀ i ∈ s.broken, ∑ j with s.source j = i, deg (e j) < deg (s.chord i)) (i : Fin s.arity) :
    ∑ j with s.source j = i, deg (e j) ≤ deg (s.chord i) := by
  by_cases hi : i ∈ s.broken
  · exact (h2 i hi).le
  · exact (s.sum_eq_of_notMem deg hi).le

/-- **If each disc of the limit costs a degree**, and the degrees differ by at most two, the limit
breaks at most once, into rigid discs. -/
theorem broken_eq_empty_or_of_lt (h1 : ∑ i, deg (s.chord i) < deg c)
    (h2 : ∀ i ∈ s.broken, ∑ j with s.source j = i, deg (e j) < deg (s.chord i))
    (hr : deg c ≤ ∑ i, deg (e i) + 2) :
    s.broken = ∅ ∨ ∃ i, s.broken = {i} ∧ deg c = ∑ i, deg (s.chord i) + 1 ∧
      deg (s.chord i) = ∑ j with s.source j = i, deg (e j) + 1 := by
  refine s.broken.eq_empty_or_nonempty.imp_right fun ⟨i, hi⟩ => ⟨i, ?_⟩
  have h0 := h2 i hi
  have h3 : ∀ i' ∈ s.broken, i' = i := fun i' hi' => by
    by_contra hne
    have h3 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => show
        ∑ j with s.source j = l, deg (e j) + (if l = i then 1 else 0) + (if l = i' then 1 else 0) ≤
          deg (s.chord l) by
      split_ifs with h3 h4 h4
      · exact (hne (h4.symm.trans h3)).elim
      · rw [h3, add_zero]
        exact h0
      · rw [h4, add_zero]
        exact h2 i' hi'
      · simpa using s.sum_le_of_lt h2 l
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_fiberwise] at h3
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at h3
    linarith
  have h4 : ∑ l, (∑ j with s.source j = l, deg (e j) + if l = i then
      deg (s.chord i) - ∑ j with s.source j = i, deg (e j) else 0) = ∑ l, deg (s.chord l) :=
    Finset.sum_congr rfl fun l _ => by
      split_ifs with h4
      · rw [h4, add_sub_cancel]
      · rw [add_zero, s.sum_eq_of_notMem deg fun h5 => h4 (h3 l h5)]
  rw [Finset.sum_add_distrib, Finset.sum_fiberwise, Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
    at h4
  exact ⟨Subset.antisymm h3 (singleton_subset_iff.2 hi), by omega, by omega⟩

variable (h : IsSetting 𝒯 L R V) (hdeg : ∀ T ∈ 𝒯, ∀ (m : ℕ) (b : Fin m → ℝ) (c : ι) (e : Fin m → ι)
    (w : ℂ → Phase), IsEndDisc T L R V b c e w → 0 < V.action c → (∀ i, 0 < V.action (e i)) →
      (m = 1 → ∑ i, V.action (e i) < V.action c) → ∑ i, deg (e i) < deg c)
  (he : ∀ i, 0 < V.action (e i))

include h hdeg he

/-- The degrees of the upper disc. -/
theorem sum_lt (hc : 0 < V.action c) : ∑ i, deg (s.chord i) < deg c :=
  hdeg _ s.mem_target _ _ _ _ _ s.isEndDisc hc (s.action_pos h he) s.action_lt

/-- The degrees of the lower discs. -/
theorem sum_lower_lt {i : Fin s.arity} (hi : i ∈ s.broken) :
    ∑ j with s.source j = i, deg (e j) < deg (s.chord i) := by
  obtain ⟨m, σ, hw, hm, hσ⟩ := s.exists_equiv hi
  exact hσ deg ▸ hdeg _ (s.isEndDisc_lower i hi).1 _ _ _ _ _ hw (s.action_pos h he i)
    (fun _ => he _) hm

/-- **Limits of rigid discs do not break.** -/
theorem broken_eq_empty (hc : 0 < V.action c) (hr : deg c ≤ ∑ i, deg (e i) + 1) :
    s.broken = ∅ := by
  refine eq_empty_of_forall_notMem fun i hi => ?_
  have h1 := Finset.sum_lt_sum (fun i _ => s.sum_le_of_lt (fun _ => s.sum_lower_lt h hdeg he) i)
    ⟨i, Finset.mem_univ i, s.sum_lower_lt h hdeg he hi⟩
  rw [Finset.sum_fiberwise] at h1
  linarith [s.sum_lt h hdeg he hc]

/-- **Limits of discs with one parameter** break at most once, into rigid discs. -/
theorem broken_eq_empty_or (hc : 0 < V.action c) (hr : deg c ≤ ∑ i, deg (e i) + 2) :
    s.broken = ∅ ∨ ∃ i, s.broken = {i} ∧ deg c = ∑ i, deg (s.chord i) + 1 ∧
      deg (s.chord i) = ∑ j with s.source j = i, deg (e j) + 1 :=
  s.broken_eq_empty_or_of_lt (s.sum_lt h hdeg he hc) (fun _ => s.sum_lower_lt h hdeg he) hr

end KnotContact.Compactness.StarLimit

end
