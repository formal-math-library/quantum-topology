import Canon.Lemmas.FactorizationHomology.DiscLikeUnion

/-!
# Intersections of disc-like sets

The disc-like sets of ⊗-excision, the finite disjoint unions of intervals `[-1, a)`, `(a, b)` and
`(b, 1]`, are closed under intersections, and every finite subset of `[-1, 1]` lies in one.

## Main results

* `FurtherTheory.GluedHomology.isDiscLike_inter`
* `FurtherTheory.GluedHomology.exists_isDiscLike_of_finite`
-/

open Set FactorizationHomology FactorizationHomology.IsExcisive

namespace FurtherTheory.GluedHomology

/-- The intersection of two basic subintervals of `[-1, 1]` is empty or a basic subinterval. -/
theorem isCollarInterval_inter {I J : Set ℝ} (h : IsCollarInterval I) (h' : IsCollarInterval J)
    (hne : (I ∩ J).Nonempty) : IsCollarInterval (I ∩ J) := by
  have key : ∀ {I}, IsCollarInterval I ↔ ∃ l r, l < r ∧ l < 1 ∧ -1 < r ∧ (-1 ≤ l ∨ r ≤ 1) ∧
      I = Icc (-1) 1 ∩ Ioo l r := fun {I} => by
    constructor
    · rintro (⟨a, ha, ha', rfl⟩ | ⟨a, b, ha, hab, hb, rfl⟩ | ⟨b, hb, hb', rfl⟩)
      · exact ⟨-2, a, by linarith, by norm_num, ha, Or.inr ha', by ext; grind⟩
      · exact ⟨a, b, hab, by linarith, by linarith, Or.inl ha, by ext; grind⟩
      · exact ⟨b, 2, by linarith, hb', by norm_num, Or.inl hb, by ext; grind⟩
    · rintro ⟨l, r, h₁, h₂, h₃, h₄, rfl⟩
      rcases lt_or_ge l (-1) with hl | hl
      · exact Or.inl ⟨r, h₃, by grind, by ext; grind⟩
      rcases le_or_gt r 1 with hr | hr
      · exact Or.inr (Or.inl ⟨l, r, hl, h₁, hr, by ext; grind⟩)
      · exact Or.inr (Or.inr ⟨l, hl, h₂, by ext; grind⟩)
  obtain ⟨l, r, h₁, h₂, h₃, h₄, rfl⟩ := key.1 h
  obtain ⟨l', r', h₁', h₂', h₃', h₄', rfl⟩ := key.1 h'
  obtain ⟨x, hx⟩ := hne
  exact key.2 ⟨max l l', min r r', by grind, by grind, by grind, by grind, by ext; grind⟩

/-- The intersection of two disc-like sets is disc-like. -/
theorem isDiscLike_inter {U U' : Set ℝ} (h : IsDiscLike U) (h' : IsDiscLike U') :
    IsDiscLike (U ∩ U') := by
  obtain ⟨k, I, hI, hd, rfl⟩ := h
  obtain ⟨k', J, hJ, hd', rfl⟩ := h'
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin {p : Fin k × Fin k' // (I p.1 ∩ J p.2).Nonempty}
  refine ⟨m, fun i => I (e.symm i).1.1 ∩ J (e.symm i).1.2,
    fun i => isCollarInterval_inter (hI _) (hJ _) (e.symm i).2,
    fun i j hij => disjoint_left.2 fun x hx hy => hij (e.symm.injective (Subtype.ext (Prod.ext
      (hd.eq (not_disjoint_iff.2 ⟨x, hx.1, hy.1⟩)) (hd'.eq (not_disjoint_iff.2 ⟨x, hx.2, hy.2⟩))))),
    ext fun x => ⟨fun ⟨hx, hx'⟩ => ?_, fun hx => ?_⟩⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
    refine mem_iUnion.2 ⟨e ⟨(i, j), x, hi, hj⟩, ?_⟩
    rw [e.symm_apply_apply]
    exact ⟨hi, hj⟩
  · obtain ⟨i, hi, hi'⟩ := mem_iUnion.1 hx
    exact ⟨mem_iUnion.2 ⟨_, hi⟩, mem_iUnion.2 ⟨_, hi'⟩⟩

/-- A finite subset of a space with a function to `[-1, 1]` lies over a disc-like set: the interval
without a point. -/
theorem exists_isDiscLike_of_finite {M : Type*} {f : M → ℝ} (hf : ∀ x, f x ∈ Icc (-1 : ℝ) 1)
    {S : Set M} (hS : S.Finite) : ∃ U, IsDiscLike U ∧ S ⊆ f ⁻¹' U := by
  obtain ⟨a, ha, haS⟩ := (Ioo_infinite (show (-1 : ℝ) < 1 by norm_num)).exists_notMem_finite
    (hS.image f)
  refine ⟨_, isDiscLike_Ico_union_Ioc_of_le ha.1 le_rfl ha.2, fun x hx => ?_⟩
  have := hf x
  have : f x ≠ a := fun h => haS ⟨x, hx, h⟩
  simp only [mem_preimage]
  grind

end FurtherTheory.GluedHomology
