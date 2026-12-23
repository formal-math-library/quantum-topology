import Canon.Lemmas.GarsideBaxter.Polyhedron.IntervalCover

/-!
# Intervals and graded maps in isomorphic Coxeter groups

A Coxeter system identifies the group with that of its matrix, preserving reflection lengths and
intervals; so a graded map of an interval of the latter gives one of the former.

* `GarsideBaxter.reflectionLength_mulEquiv`: the lengths agree.
* `GarsideBaxter.mulEquiv_mem_reflectionInterval_iff`: the intervals agree.
* `GarsideBaxter.mulEquiv_image_reflectionInterval`: as sets.
* `GarsideBaxter.Polyhedron.IsGradedMap.comp_mulEquiv`: the graded map.
-/

open CoxeterSystem

namespace GarsideBaxter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Reflections correspond. -/
theorem isReflection_mulEquiv_iff {t : W} :
    M.toCoxeterSystem.IsReflection (cs.mulEquiv t) ↔ cs.IsReflection t := by
  have hs : ∀ i, cs.mulEquiv (cs.simple i) = M.toCoxeterSystem.simple i := fun i =>
    cs.mulEquiv.apply_symm_apply _
  constructor
  · rintro ⟨u, i, h⟩
    refine ⟨cs.mulEquiv.symm u, i, cs.mulEquiv.injective ?_⟩
    simp [h, hs]
  · rintro ⟨u, i, rfl⟩
    exact ⟨cs.mulEquiv u, i, by simp [hs]⟩

/-- Reflection lengths correspond. -/
theorem reflectionLength_mulEquiv (u : W) :
    reflectionLength M.toCoxeterSystem (cs.mulEquiv u) = reflectionLength cs u := by
  refine le_antisymm ?_ ?_
  · obtain ⟨L, hL, hr, rfl⟩ := exists_minimal_reflection_word cs u
    rw [map_list_prod, ← hL, ← List.length_map (f := cs.mulEquiv)]
    refine reflectionLength_prod_le _ fun t ht => ?_
    obtain ⟨r, hr', rfl⟩ := List.mem_map.1 ht
    exact (isReflection_mulEquiv_iff cs).2 (hr r hr')
  · obtain ⟨L, hL, hr, hu⟩ := exists_minimal_reflection_word M.toCoxeterSystem (cs.mulEquiv u)
    have : (L.map cs.mulEquiv.symm).prod = u := by
      rw [← map_list_prod, hu, MulEquiv.symm_apply_apply]
    refine (congrArg _ this).ge.trans ?_
    rw [← hL, ← List.length_map (f := cs.mulEquiv.symm)]
    refine reflectionLength_prod_le _ fun t ht => ?_
    obtain ⟨r, hr', rfl⟩ := List.mem_map.1 ht
    exact (isReflection_mulEquiv_iff cs).1 (by simpa using hr r hr')

/-- Intervals correspond. -/
theorem mulEquiv_mem_reflectionInterval_iff {w u : W} :
    cs.mulEquiv u ∈ reflectionInterval M.toCoxeterSystem (cs.mulEquiv w) ↔
      u ∈ reflectionInterval cs w := by
  simp only [mem_reflectionInterval, ← map_inv, ← map_mul, reflectionLength_mulEquiv]

/-- The image of an interval is the corresponding one. -/
theorem mulEquiv_image_reflectionInterval (w : W) :
    cs.mulEquiv '' reflectionInterval cs w =
      reflectionInterval M.toCoxeterSystem (cs.mulEquiv w) := by
  ext u
  obtain ⟨v, rfl⟩ := cs.mulEquiv.surjective u
  rw [cs.mulEquiv.injective.mem_set_image, mulEquiv_mem_reflectionInterval_iff]

/-- A graded map of the corresponding interval gives one of the interval. -/
theorem Polyhedron.IsGradedMap.comp_mulEquiv {G : Type*} [Group G] {w : W} {φ : M.Group → G}
    {deg : G → ℤ} (h : IsGradedMap M.toCoxeterSystem (cs.mulEquiv w) φ deg) :
    IsGradedMap cs w (φ ∘ cs.mulEquiv) deg where
  map_mul a ha b hb hab hl := by
    simp only [Function.comp_apply]
    rw [_root_.map_mul cs.mulEquiv]
    refine h.map_mul _ ((mulEquiv_mem_reflectionInterval_iff cs).2 ha) _
      ((mulEquiv_mem_reflectionInterval_iff cs).2 hb) ?_ ?_
    · rw [← _root_.map_mul cs.mulEquiv]; exact (mulEquiv_mem_reflectionInterval_iff cs).2 hab
    · rw [← _root_.map_mul cs.mulEquiv]; simpa only [reflectionLength_mulEquiv] using hl
  injOn a ha b hb he := cs.mulEquiv.injective <|
    h.injOn ((mulEquiv_mem_reflectionInterval_iff cs).2 ha)
      ((mulEquiv_mem_reflectionInterval_iff cs).2 hb) he
  deg_mul := h.deg_mul
  deg_map a ha := by
    rw [Function.comp_apply, h.deg_map _ ((mulEquiv_mem_reflectionInterval_iff cs).2 ha),
      reflectionLength_mulEquiv]

end GarsideBaxter
