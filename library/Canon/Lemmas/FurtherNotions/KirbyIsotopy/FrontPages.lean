/-
The pages of the front boundary of a relative 2-handlebody.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Map

/-!
# The pages of the front boundary

In the front boundary after 1-handles are attached the tube of a handle is filled by parallel
spheres.  The page of radius `c` is the union of these spheres, one for each handle, at the distance
`c` from the centre of the foot `false`.  Pages of different radii are disjoint, and every point of
the front boundary has a neighbourhood that misses the pages of some interval of radii.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Region.pages R J`: the union of the pages of the radii `c ∈ J`.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.disjoint_pages`: pages of different radii are disjoint.
* `FurtherNotions.RelativeHandlebody.Region.isClosed_pages`: the pages of a closed interval of radii are
  a closed set.
* `FurtherNotions.RelativeHandlebody.Region.exists_nhds_disjoint_pages`: small sets miss many pages.
-/

open Set Function Metric Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Region

variable (R : Region)

/-- The points of the tubes of the 1-handles at the distances `c ∈ J` from the centres of the feet
`false`. -/
def pages (J : Set ℝ) : Set R.Front :=
  {x | ∃ φ ∈ R.feet, ∃ v, ‖v‖ ∈ J ∧ ∃ p : R.outside, R.toFront p = x ∧
    ((p : Space) = φ false v ∨ (p : Space) = φ true (invert v))}

variable {R}

/-- A point of the front boundary lies on a page when one of its two pictures does. -/
theorem mem_pages_iff {J : Set ℝ} (hJ : J ⊆ Ioo (1 / 2) 2) {p : R.outside} :
    R.toFront p ∈ R.pages J ↔ ∃ φ ∈ R.feet, ∃ v, ‖v‖ ∈ J ∧
      ((p : Space) = φ false v ∨ (p : Space) = φ true (invert v)) := by
  refine ⟨?_, fun ⟨φ, hφ, v, hv, h⟩ => ⟨φ, hφ, v, hv, p, rfl, h⟩⟩
  rintro ⟨φ, hφ, v, hv, q, hqp, h⟩
  refine ⟨φ, hφ, v, hv, ?_⟩
  have hvs : v ∈ shell := hJ hv
  obtain e | ⟨ψ, hψ, b, w, hw, e, e'⟩ := toFront_eq_toFront_iff.1 hqp
  · rwa [← e]
  · obtain h | h := h
    · obtain ⟨rfl, rfl, rfl⟩ := R.isFeet.injective φ hφ ψ hψ false b v
        (mem_closedBall_of_mem_shell hvs) w (mem_closedBall_of_mem_shell hw) (h.symm.trans e)
      exact Or.inr e'
    · obtain ⟨rfl, rfl, rfl⟩ := R.isFeet.injective φ hφ ψ hψ true b (invert v)
        (mem_closedBall_of_mem_shell (invert_mem_shell hvs)) w (mem_closedBall_of_mem_shell hw)
        (h.symm.trans e)
      exact Or.inl (by rw [e', invert_invert]; rfl)

/-- Spheres of different radii are disjoint. -/
theorem disjoint_pages {J J' : Set ℝ} (hJ : J ⊆ Ioo (1 / 2) 2) (hJ' : J' ⊆ Ioo (1 / 2) 2)
    (h : Disjoint J J') : Disjoint (R.pages J) (R.pages J') := by
  refine disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨p, rfl⟩ := R.surjective_toFront x
  obtain ⟨φ, hφ, v, hv, e⟩ := (mem_pages_iff hJ).1 hx
  obtain ⟨ψ, hψ, w, hw, e'⟩ := (mem_pages_iff hJ').1 hx'
  have hv' : v ∈ shell := hJ hv
  have hw' : w ∈ shell := hJ' hw
  have key : v = w := by
    rcases e with e | e <;> rcases e' with e' | e'
    · exact (R.isFeet.injective φ hφ ψ hψ _ _ v (mem_closedBall_of_mem_shell hv') w
        (mem_closedBall_of_mem_shell hw') (e.symm.trans e')).2.2
    · simpa using (R.isFeet.injective φ hφ ψ hψ _ _ v (mem_closedBall_of_mem_shell hv') _
        (mem_closedBall_of_mem_shell (invert_mem_shell hw')) (e.symm.trans e')).2.1
    · simpa using (R.isFeet.injective φ hφ ψ hψ _ _ _ (mem_closedBall_of_mem_shell
        (invert_mem_shell hv')) w (mem_closedBall_of_mem_shell hw') (e.symm.trans e')).2.1
    · have := (R.isFeet.injective φ hφ ψ hψ _ _ _ (mem_closedBall_of_mem_shell
        (invert_mem_shell hv')) _ (mem_closedBall_of_mem_shell (invert_mem_shell hw'))
        (e.symm.trans e')).2.2
      rw [← invert_invert v, this, invert_invert]
  exact disjoint_left.1 h hv (key ▸ hw)

/-- The union of the pages of a closed interval is closed. -/
theorem isClosed_pages {a b : ℝ} (ha : 1 / 2 < a) (hb : b < 2) : IsClosed (R.pages (Icc a b)) := by
  have hJ : Icc a b ⊆ Ioo (1 / 2) 2 := Icc_subset_Ioo ha hb
  rw [← isOpenQuotientMap_toFront.isQuotientMap.isClosed_preimage]
  have hK : IsCompact {v : Space | ‖v‖ ∈ Icc a b} :=
    (isCompact_closedBall (0 : Space) b).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) fun v hv => mem_closedBall_zero_iff.2 hv.2
  have e : R.toFront ⁻¹' R.pages (Icc a b) = Subtype.val ⁻¹' ⋃ φ ∈ R.feet,
      (φ false '' {v | ‖v‖ ∈ Icc a b} ∪ (φ true ∘ invert) '' {v | ‖v‖ ∈ Icc a b}) := by
    ext p
    rw [mem_preimage, mem_pages_iff hJ]
    simp only [mem_preimage, mem_iUnion, exists_prop, mem_union, mem_image, mem_ofPred_eq,
      comp_apply]
    refine exists_congr fun φ => and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨v, hv, e | e⟩
      exacts [Or.inl ⟨v, hv, e.symm⟩, Or.inr ⟨v, hv, e.symm⟩]
    · rintro (⟨v, hv, e⟩ | ⟨v, hv, e⟩)
      exacts [⟨v, hv, Or.inl e.symm⟩, ⟨v, hv, Or.inr e.symm⟩]
  rw [e]
  refine (R.isFeet.finite.isClosed_biUnion fun φ hφ => ?_).preimage continuous_subtype_val
  refine ((hK.image (R.isFeet.contDiff φ hφ false).continuous).isClosed).union
    (hK.image_of_continuousOn ?_).isClosed
  refine (R.isFeet.contDiff φ hφ true).continuous.comp_continuousOn fun v hv => ?_
  exact (contDiffAt_invert (ne_zero_of_mem_shell (hJ hv))).continuousAt.continuousWithinAt

/-- Every point of the front boundary has a neighbourhood that misses the pages of some interval of
radii. -/
theorem exists_nhds_disjoint_pages (x : R.Front) :
    ∃ U ∈ 𝓝 x, ∃ a b : ℝ, 1 / 2 ≤ a ∧ a < b ∧ b ≤ 2 ∧ ∀ c ∈ Ioo a b, Disjoint U (R.pages {c}) := by
  have key : ∀ a b : ℝ, 1 / 2 < a → a < b → b < 2 → x ∉ R.pages (Icc a b) →
      ∃ U ∈ 𝓝 x, ∃ a b : ℝ, 1 / 2 ≤ a ∧ a < b ∧ b ≤ 2 ∧
        ∀ c ∈ Ioo a b, Disjoint U (R.pages {c}) := fun a b ha hab hb hx =>
    ⟨_, (isClosed_pages ha hb).isOpen_compl.mem_nhds hx, a, b, ha.le, hab, hb.le, fun c hc =>
      disjoint_left.2 fun y hy ⟨φ, hφ, v, hv, p, hp, h⟩ => hy ⟨φ, hφ, v, by
        rw [mem_singleton_iff.1 hv]
        exact Ioo_subset_Icc_self hc, p, hp, h⟩⟩
  by_cases hx : x ∈ R.pages (Icc 1 (5 / 4))
  · refine key (3 / 2) (7 / 4) (by norm_num) (by norm_num) (by norm_num) fun hx' => ?_
    refine disjoint_left.1 (disjoint_pages ?_ ?_ ?_) hx hx'
    · exact Icc_subset_Ioo (by norm_num) (by norm_num)
    · exact Icc_subset_Ioo (by norm_num) (by norm_num)
    · exact disjoint_left.2 fun y hy hy' => by linarith [hy.2, hy'.1]
  · exact key 1 (5 / 4) (by norm_num) (by norm_num) (by norm_num) hx

end FurtherNotions.RelativeHandlebody.Region

end
