/-
Homology classes at a level of the knot filtration: the proofs and the official notion.
-/
import Canon.Lemmas.FloerAnalysis.ALG.GradedClass
import Canon.Published2.KnotFiltration.LevelInclusion

/-!
# Homology classes at a level of a filtered complex

The proofs say that a filtered complex has a class of degree `e` at the level `m` when some cycle of
this degree and level is not a boundary.  Officially the map induced on homology by the inclusion of
the level is not zero in this degree.  The two agree for every filtered complex.
-/

open GridConcordance

namespace Published2.Links.KnotFiltration

/-- A homogeneous boundary is the boundary of a homogeneous chain. -/
theorem mem_map_of_mem_range (C : FilteredComplex) {e : ℤ} {v : C.Generator →₀ ZMod 2}
    (hv : v ∈ C.grading e) (hr : v ∈ LinearMap.range C.d) : v ∈ (C.grading (e + 1)).map C.d := by
  classical
  obtain ⟨u, rfl⟩ := hr
  refine ⟨u.filter fun x => C.maslov x = e + 1, ?_, ?_⟩
  · rw [SetLike.mem_coe, FilteredComplex.grading, Finsupp.mem_supported, Finsupp.support_filter]
    exact fun x hx => (Finset.mem_filter.1 hx).2
  · rw [← FloerAnalysis.filter_maslov_d, add_sub_cancel_right]
    exact (Finsupp.filter_eq_self_iff _ _).2 fun y hy =>
      (Finsupp.mem_supported _ _).1 hv (Finsupp.mem_support_iff.2 hy)

/-- The official map kills the class of a cycle of a level exactly when the cycle is the boundary of
a chain of the next degree. -/
theorem levelInclusion_mk_eq_zero_iff (C : FilteredComplex) {e m : ℤ} {v : C.Generator →₀ ZMod 2}
    (hv : v ∈ (C.grading e ⊓ LinearMap.ker C.d) ⊓ C.filtration m) :
    KnotFiltration.levelInclusion C m e (Submodule.Quotient.mk ⟨v, hv⟩) = 0 ↔
      v ∈ (C.grading (e + 1)).map C.d :=
  Submodule.Quotient.mk_eq_zero _

/-- **Classes at a level.**  In the sense of the proofs a filtered complex has a class of degree `e`
at the level `m` exactly when the official map from the homology of this level to the homology of
the complex is not zero in degree `e`. -/
theorem hasClass_iff_levelInclusion_ne_zero (C : FilteredComplex) (e m : ℤ) :
    FloerAnalysis.HasClass C e m ↔ KnotFiltration.levelInclusion C m e ≠ 0 := by
  constructor
  · rintro ⟨v, hv, hm, hd, hr⟩ h0
    exact hr (LinearMap.map_le_range ((levelInclusion_mk_eq_zero_iff C ⟨⟨hv, hd⟩, hm⟩).1
      (LinearMap.congr_fun h0 _)))
  · intro h
    by_contra hno
    refine h (LinearMap.ext fun z => ?_)
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    refine (levelInclusion_mk_eq_zero_iff C hv).2 (mem_map_of_mem_range C hv.1.1 ?_)
    by_contra hr
    exact hno ⟨v, hv.1.1, hv.2, hv.1.2, hr⟩

end Published2.Links.KnotFiltration
