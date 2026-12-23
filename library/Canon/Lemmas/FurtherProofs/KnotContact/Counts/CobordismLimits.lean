/-
The degrees of limits of the discs of a generic cobordism.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.CobordismDegrees
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.StarDegrees

/-!
# Degrees of limits of the discs of a cobordism

A limit of discs of a cobordism has two levels.  Its upper disc is a disc of the cobordism, and then
the lower discs lie in the lower end, or it lies in the upper end, and then there are discs of the
cobordism at all its punctures.  The degrees tell how many levels there are.

## Main results

* `KnotContact.Cobordism.IsCountDegree.broken_eq_empty`: limits of rigid discs.
* `KnotContact.Cobordism.IsCountDegree.broken_eq_empty_or`: limits of discs with one parameter.
-/

open Set

noncomputable section

namespace KnotContact

open Compactness

/-- The degrees of the cylinders of a limit change only at its broken punctures. -/
theorem Compactness.StarLimit.sum_sub_sum {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ}
    {V : Cylinders ι} {k : ℕ} {T : ℕ → Target} {a : ℕ → Fin k → ℝ} {u : ℕ → ℂ → Phase} {c : ι}
    {e : Fin k → ι} (s : StarLimit 𝒯 L R V T a u c e) (deg : ι → ℤ) {i : Fin s.arity}
    (hi : s.broken ⊆ {i}) : ∑ l, deg (s.chord l) - ∑ j, deg (e j) =
      deg (s.chord i) - ∑ j with s.source j = i, deg (e j) := by
  rw [← Finset.sum_fiberwise Finset.univ s.source fun j => deg (e j), ← Finset.sum_sub_distrib]
  exact Fintype.sum_eq_single i fun l hl =>
    sub_eq_zero.2 (s.sum_eq_of_notMem deg fun h => hl (hi h)).symm

namespace Cobordism.IsCountDegree

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {X Y : Type} {M₁ : CountData K₁ p₁ X} {M₀ : CountData K₀ p₀ Y}
  {f : Phase → ℝ} {κ R : ℝ} {deg : Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool ⊕
    Chord (conormalCone K₁ ∪ fibreCone p₁) × Bool → ℤ} {k : ℕ} {T : ℕ → Target}
  {a : ℕ → Fin k → ℝ} {u : ℕ → ℂ → Phase} {c} {e : Fin k → _}
  (hd : C.IsCountDegree M₁ M₀ f κ R deg)
  (hS : IsSetting (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
    (cobordismCylinders C κ))
  (s : StarLimit (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
    (cobordismCylinders C κ) T a u c e)
  (he : ∀ i, 0 < (cobordismCylinders C κ).action (e i))

include hd hS he

/-- The two sorts of lower discs. -/
theorem levels_lower {i : Fin s.arity} (hi : i ∈ s.broken) :
    ((∀ j, s.source j = i → (e j ∈ range Sum.inr ↔ s.chord i ∈ range Sum.inr)) ∧
        ∑ j with s.source j = i, deg (e j) < deg (s.chord i)) ∨
      (s.chord i ∈ range Sum.inr ∧ ∑ j with s.source j = i, deg (e j) ≤ deg (s.chord i)) ∧
        ∃ r > 0, (s.lowerTarget i).IsSame (Target.scale ⟨C.acs, f⟩ r) := by
  obtain ⟨hT, hw⟩ := s.isEndDisc_lower i hi
  let σ := (Fintype.equivFin {j // s.source j = i}).symm
  have h1 := hd.levels _ hT _ _ _ _ _ (hw.comp_equiv σ) (s.action_pos hS he i) (fun _ => he _)
      fun hm => by
    obtain ⟨j, hj⟩ := Fintype.card_eq_one_iff.1 hm
    rw [Equiv.sum_comp σ fun j => (cobordismCylinders C κ).action (e j),
      Fintype.sum_eq_single j fun j' hj' => (hj' (hj j')).elim]
    exact s.action_lt_lower i hi j fun j' =>
      ⟨fun h2 => congrArg Subtype.val (hj ⟨j', h2⟩), fun h2 => h2 ▸ j.2⟩
  rw [Equiv.sum_comp σ fun j => deg (e j),
    ← Finset.sum_subtype (Finset.univ.filter fun j => s.source j = i) (by simp) fun j => deg (e j)]
    at h1
  refine h1.imp (fun h2 => ⟨fun j hj => ?_, h2.1.2⟩) fun h2 => ⟨⟨h2.1.1, h2.1.2.2⟩, h2.2⟩
  simpa [σ] using h2.1.1 (σ.symm ⟨j, hj⟩)

variable (hcA : c ∈ range Sum.inr) (heA : ∀ i, e i ∉ range Sum.inr)
  (hc : 0 < (cobordismCylinders C κ).action c)

include hcA heA hc

/-- **Limits of discs with one parameter** break at most once, into a rigid disc of the cobordism
and one of the lower end, or at all punctures of a rigid disc of the upper end, into rigid discs of
the cobordism. -/
theorem broken_eq_empty_or (hr : deg c ≤ ∑ i, deg (e i) + 1) :
    (∃ r > 0, s.target.IsSame (Target.scale ⟨C.acs, f⟩ r)) ∧ (∀ i, s.chord i ∉ range Sum.inr) ∧
        (s.broken = ∅ ∨ ∃ i, s.broken = {i} ∧ deg c = ∑ i, deg (s.chord i) ∧
          deg (s.chord i) = ∑ j with s.source j = i, deg (e j) + 1) ∨
      s.target.IsSame (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ) ∧
        (∀ i, s.chord i ∈ range Sum.inr) ∧ deg c = ∑ i, deg (s.chord i) + 1 ∧ ∀ i, i ∈ s.broken ∧
          (∃ r > 0, (s.lowerTarget i).IsSame (Target.scale ⟨C.acs, f⟩ r)) ∧
            deg (s.chord i) = ∑ j with s.source j = i, deg (e j) := by
  have hsum : ∑ i, (deg (s.chord i) - ∑ j with s.source j = i, deg (e j)) =
      ∑ i, deg (s.chord i) - ∑ j, deg (e j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_fiberwise]
  obtain ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨-, h1, h2⟩, h3⟩ := hd.levels _ s.mem_target _ _ _ _ _ s.isEndDisc hc
    (s.action_pos hS he) s.action_lt
  · have h4 (i) : i ∈ s.broken := by
      by_contra hi
      obtain ⟨j, rfl, -⟩ := s.tendstoStar.existsUnique i hi
      exact heA j (s.chord_source j hi ▸ (h1 _).2 hcA)
    have h5 (i) := hd.levels_lower hS s he (h4 i)
    have h6 (i) : 0 ≤ deg (s.chord i) - ∑ j with s.source j = i, deg (e j) :=
      sub_nonneg.2 ((h5 i).elim (fun h => h.2.le) fun h => h.1.2)
    have h7 (i) : deg (s.chord i) - ∑ j with s.source j = i, deg (e j) = 0 :=
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => h6 i).1
        (le_antisymm (by linarith) (Finset.sum_nonneg fun i _ => h6 i))) i (Finset.mem_univ i)
    refine .inr ⟨h3 hcA, fun i => (h1 i).2 hcA, ?_, fun i => ⟨h4 i, ?_, sub_eq_zero.1 (h7 i)⟩⟩
    · rw [Finset.sum_congr rfl fun i _ => h7 i, Finset.sum_const_zero] at hsum
      omega
    · exact ((h5 i).resolve_left fun h => by linarith [h7 i, h.2]).2
  · refine .inl ⟨h3, h1, s.broken.eq_empty_or_nonempty.imp_right fun ⟨i, hi⟩ => ⟨i, ?_⟩⟩
    have h4 (i) (hi : i ∈ s.broken) : ∑ j with s.source j = i, deg (e j) < deg (s.chord i) :=
      ((hd.levels_lower hS s he hi).resolve_right fun h => h1 i h.1.1).2
    have h5 (i) : 0 ≤ deg (s.chord i) - ∑ j with s.source j = i, deg (e j) := by
      by_cases hi : i ∈ s.broken
      · exact (sub_pos.2 (h4 i hi)).le
      · exact (sub_eq_zero.2 (s.sum_eq_of_notMem deg hi).symm).ge
    have h6 : ∀ i' ∈ s.broken, i' = i := fun i' hi' => by
      by_contra h6
      have h7 := Finset.add_le_sum (fun i _ => h5 i) (Finset.mem_univ i) (Finset.mem_univ i')
        (Ne.symm h6)
      linarith [h4 i hi, h4 i' hi']
    have h7 := s.sum_sub_sum deg h6
    have h8 := h4 i hi
    exact ⟨Subset.antisymm h6 (singleton_subset_iff.2 hi), by omega, by omega⟩

/-- **Limits of rigid discs** do not break. -/
theorem broken_eq_empty (hr : deg c ≤ ∑ i, deg (e i)) :
    s.broken = ∅ ∧ ∃ r > 0, s.target.IsSame (Target.scale ⟨C.acs, f⟩ r) := by
  obtain ⟨h1, -, h2 | ⟨i, h2, h3, h4⟩⟩ | ⟨-, -, h2, h3⟩ :=
    hd.broken_eq_empty_or hS s he hcA heA hc (by omega)
  · exact ⟨h2, h1⟩
  · have h5 := s.sum_sub_sum deg h2.subset
    omega
  · rw [Finset.sum_congr rfl fun i _ => (h3 i).2.2, Finset.sum_fiberwise] at h2
    omega

end Cobordism.IsCountDegree

end KnotContact

end
