/-
The completed skein of the solid torus is graded by winding numbers.
-/
import Canon.Lemmas.Homfly.AnnulusMulLaws
import Canon.Lemmas.FurtherProofs.SkeinCount.WindingGrading

/-!
# The grading of the completed skein by winding numbers

The projections of the skein of the solid torus to its parts of one winding number keep the order in
`z`, so they exist on the completion. Every element is the sum of its parts, with finitely many
parts up to each order.

## Main definitions and results

* `SkeinCount.completedProj k`: the projection of the completed skein.
* `SkeinCount.completedProj_of_mem`: its values on the parts.
* `SkeinCount.exists_finset_completedProj`: every element is the sum of its parts.
-/

noncomputable section

namespace SkeinCount

open Set Homfly

section Skein

variable {R : Type*} [CommRing R] {x v : Rˣ} {z : R}

/-- An element of the skein is the sum of finitely many parts of one winding number. -/
theorem exists_finset_windingProj (y : ClosedSkein Annulus.region x v z) :
    ∃ s : Finset ℤ, (∀ k ∉ s, windingProj x v z k y = 0) ∧ ∀ t, s ⊆ t →
      ∑ k ∈ t, windingProj x v z k y = y := by
  classical
  induction y using ClosedSkein.induction_mk with
  | zero => exact ⟨∅, by simp, by simp⟩
  | add a b ha hb =>
    obtain ⟨s, hs, hs'⟩ := ha
    obtain ⟨t, ht, ht'⟩ := hb
    refine ⟨s ∪ t, fun k hk => ?_, fun u hu => ?_⟩
    · rw [Finset.notMem_union] at hk
      rw [map_add, hs k hk.1, ht k hk.2, add_zero]
    · simp only [map_add, Finset.sum_add_distrib]
      rw [hs' u (Finset.union_subset_left hu), ht' u (Finset.union_subset_right hu)]
  | smul c D =>
    obtain ⟨l, hl⟩ := exists_hasWinding D
    refine ⟨{l}, fun k hk => ?_, fun t ht => ?_⟩
    · rw [map_smul, windingProj_mk_of_ne x v z hl fun h => hk (by simp [h]), smul_zero]
    · rw [Finset.sum_eq_single_of_mem l (ht (Finset.mem_singleton_self l)) fun k _ hk => by
        rw [map_smul, windingProj_mk_of_ne x v z hl (Ne.symm hk), smul_zero], map_smul,
        windingProj_mk x v z hl]

end Skein

/-- The projection to one winding number on the skein of curve counts. -/
abbrev countProj (k : ℤ) : CountSkein Annulus.region →ₗ[Scalars] CountSkein Annulus.region :=
  windingProj 1 framingVar⁻¹ _ k

/-- The projections keep the order in `z`. -/
theorem countProj_mem_orderSubgroup {k N : ℤ} {y : CountSkein Annulus.region}
    (h : y ∈ orderSubgroup Annulus.region N) : countProj k y ∈ orderSubgroup Annulus.region N := by
  refine AddSubgroup.closure_induction (fun y hy => ?_) ?_ (fun a b _ _ ha hb => ?_)
    (fun a _ ha => ?_) h
  · obtain ⟨D, c, hc, rfl⟩ := hy
    obtain ⟨l, hl⟩ := exists_hasWinding D
    rw [map_smul]
    by_cases h : l = k
    · subst h
      rw [windingProj_mk _ _ _ hl]
      exact AddSubgroup.subset_closure ⟨D, c, hc, rfl⟩
    · rw [windingProj_mk_of_ne _ _ _ hl h, smul_zero]
      exact zero_mem _
  · rw [map_zero]
    exact zero_mem _
  · rw [map_add]
    exact add_mem ha hb
  · rw [map_neg]
    exact neg_mem ha

/-- An additive map of the skein which keeps the order in `z` on the completion. -/
def completedMap {F : Set ℂ} (f : CountSkein F →+ CountSkein F)
    (hf : ∀ N, orderSubgroup F N ≤ (orderSubgroup F N).comap f) :
    CompletedSkein F →+ CompletedSkein F where
  toFun x := ⟨fun N => QuotientAddGroup.map _ _ f (hf N) (x.1 N), fun M N h y hy => by
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (x.1 N)
    beta_reduce at hy ⊢
    rw [← ha, QuotientAddGroup.map_mk] at hy
    rw [x.2 M N h a ha.symm, QuotientAddGroup.map_mk]
    exact QuotientAddGroup.eq.2 (orderSubgroup_antitone F h (QuotientAddGroup.eq.1 hy))⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

/-- The value of the map on the completion at one order. -/
theorem completedMap_apply {F : Set ℂ} {f : CountSkein F →+ CountSkein F}
    {hf : ∀ N, orderSubgroup F N ≤ (orderSubgroup F N).comap f} {x : CompletedSkein F} {N : ℤ}
    {y : CountSkein F} (h : x.1 N = (y : CountSkein F)) :
    (completedMap f hf x).1 N = (f y : CountSkein F) := by
  show QuotientAddGroup.map _ _ _ _ (x.1 N) = _
  rw [h]
  rfl

/-- **The projection of the completed skein to its part of winding number `k`.** -/
def completedProj (k : ℤ) : CompletedSkein Annulus.region →+ CompletedSkein Annulus.region :=
  completedMap (countProj k).toAddMonoidHom fun _ _ => countProj_mem_orderSubgroup

/-- The projection of an element at one order. -/
theorem completedProj_apply {k N : ℤ} {x : CompletedSkein Annulus.region}
    {y : CountSkein Annulus.region} (h : x.1 N = (y : CountSkein Annulus.region)) :
    (completedProj k x).1 N = (countProj k y : CountSkein Annulus.region) :=
  completedMap_apply h

/-- The projection to one winding number has values there. -/
theorem completedProj_mem (k : ℤ) (x : CompletedSkein Annulus.region) :
    completedProj k x ∈ windingPart k := fun N => by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (x.1 N)
  refine ⟨countProj k y, ?_, completedProj_apply hy.symm⟩
  clear hy
  induction y using ClosedSkein.induction_mk with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | smul c D =>
    obtain ⟨l, hl⟩ := exists_hasWinding D
    rw [map_smul]
    by_cases h : l = k
    · subst h
      rw [windingProj_mk _ _ _ hl]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, hl, rfl⟩)
    · rw [windingProj_mk_of_ne _ _ _ hl h, smul_zero]
      exact zero_mem _

/-- On the combinations of links with one winding number the projections are the identity and
zero. -/
theorem countProj_of_mem_span {k l : ℤ} {y : CountSkein Annulus.region}
    (hy : y ∈ Submodule.span Scalars {y | ∃ D, HasWinding D l ∧ y = linkClass D}) :
    countProj k y = if l = k then y else 0 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, hD, rfl⟩ := hy
    split_ifs with h
    · subst h
      exact windingProj_mk _ _ _ hD
    · exact windingProj_mk_of_ne _ _ _ hD h
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb]; split_ifs <;> simp
  | smul c a _ ha => rw [map_smul, ha]; split_ifs <;> simp

/-- The projections on the parts of one winding number. -/
theorem completedProj_of_mem {k l : ℤ} {x : CompletedSkein Annulus.region}
    (hx : x ∈ windingPart l) : completedProj k x = if l = k then x else 0 := by
  refine Subtype.ext (funext fun N => ?_)
  obtain ⟨y, hy, hxy⟩ := hx N
  rw [completedProj_apply hxy, countProj_of_mem_span hy]
  split_ifs
  exacts [hxy.symm, rfl]

/-- **Every element of the completed skein is the sum of its parts**, which are finitely many up to
each order in `z`. -/
theorem exists_finset_completedProj (x : CompletedSkein Annulus.region) (N : ℤ) :
    ∃ s : Finset ℤ, (∀ k ∉ s, (completedProj k x).1 N = 0) ∧
      x.1 N = ∑ k ∈ s, (completedProj k x).1 N := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (x.1 N)
  obtain ⟨s, hs, hs'⟩ := exists_finset_windingProj y
  refine ⟨s, fun k hk => ?_, ?_⟩
  · rw [completedProj_apply hy.symm, countProj, hs k hk]
    rfl
  · simp only [completedProj_apply hy.symm]
    rw [← hy]
    conv_lhs => rw [← hs' s subset_rfl]
    exact map_sum (QuotientAddGroup.mk' (orderSubgroup Annulus.region N)) _ _

end SkeinCount
