/-
Quasi-isomorphisms of complexes graded modulo eight as chain maps with induced isomorphisms.
-/
import Canon.InstantonFloer.Closed.Continuation

/-!
# Quasi-isomorphisms of graded instanton complexes

A chain map that keeps degrees is a graded quasi-isomorphism exactly when the map that it induces
on the homology is an isomorphism in each degree.

## Main results

* `InstantonFloer.Closed.isGradedQuasiIso_iff_addEquiv`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace InstantonFloer.Closed

section Algebra

variable {C C' : Type*} [AddCommGroup C] [AddCommGroup C'] {E : C →ₗ[ℤ] C}
  {deg : ZMod 8 → Submodule ℤ C} {E' : C' →ₗ[ℤ] C'} {deg' : ZMod 8 → Submodule ℤ C'}
  {φ : C →ₗ[ℤ] C'}

/-- A map of graded modules with endomorphisms is a quasi-isomorphism exactly when it commutes with
them, keeps degrees and induces isomorphisms of the homology. -/
theorem isDegreeQuasiIso_iff_addEquiv : IsDegreeQuasiIso E deg E' deg' φ ↔
    φ ∘ₗ E = E' ∘ₗ φ ∧ ∀ j, (deg j).map φ ≤ deg' j ∧
      ∃ f : degreeHomology E deg j ≃+ degreeHomology E' deg' j,
        ∀ (x : (deg j ⊓ E.ker : Submodule ℤ C).toAddSubgroup)
          (y : (deg' j ⊓ E'.ker : Submodule ℤ C').toAddSubgroup), (y : C') = φ x →
            f (QuotientAddGroup.mk x) = QuotientAddGroup.mk y := by
  refine and_congr_right fun hc => ⟨fun hφ j => ?_, fun hφ j => ?_⟩
  · obtain ⟨hmap, hsurj, hinj⟩ := hφ j
    let Z := (deg j ⊓ E.ker : Submodule ℤ C).toAddSubgroup
    let Z' := (deg' j ⊓ E'.ker : Submodule ℤ C').toAddSubgroup
    let q := QuotientAddGroup.mk' (((deg' (j + 1)).map E').toAddSubgroup.addSubgroupOf Z')
    let g : Z →+ Z' := (φ.toAddMonoidHom.comp Z.subtype).codRestrict _ fun x =>
      ⟨hmap ⟨x, x.2.1, rfl⟩, (LinearMap.congr_fun hc x).symm.trans
        (by simp [show E x = 0 from x.2.2])⟩
    have hker : (q.comp g).ker = ((deg (j + 1)).map E).toAddSubgroup.addSubgroupOf Z := by
      ext x
      refine (QuotientAddGroup.eq_zero_iff (g x)).trans ⟨hinj x.1 x.2.1 x.2.2, ?_⟩
      rintro ⟨w, hw, hwe⟩
      exact ⟨φ w, (hφ (j + 1)).1 ⟨w, hw, rfl⟩,
        (LinearMap.congr_fun hc w).symm.trans (congrArg φ hwe)⟩
    have hqg : Function.Surjective (q.comp g) := fun z => by
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
      obtain ⟨x, hx, hx0, hb⟩ := hsurj y.1 y.2.1 y.2.2
      exact ⟨⟨x, hx, hx0⟩, QuotientAddGroup.eq_iff_sub_mem.2 hb⟩
    exact ⟨hmap, (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective (q.comp g) hqg),
      fun x y hy => congrArg q (Subtype.ext hy.symm)⟩
  · obtain ⟨hmap, f, hf⟩ := hφ j
    have hmem : ∀ x ∈ deg j, E x = 0 → φ x ∈ deg' j ⊓ E'.ker := fun x hx hx0 =>
      ⟨hmap ⟨x, hx, rfl⟩, (LinearMap.congr_fun hc x).symm.trans (by simp [hx0])⟩
    refine ⟨hmap, fun y hy hy0 => ?_, fun x hx hx0 hb => ?_⟩
    · obtain ⟨z, hz⟩ := f.surjective (QuotientAddGroup.mk (s := _) ⟨y, hy, hy0⟩)
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      rw [hf x ⟨φ x, hmem x x.2.1 x.2.2⟩ rfl] at hz
      exact ⟨x, x.2.1, x.2.2, QuotientAddGroup.eq_iff_sub_mem.1 hz⟩
    · refine (QuotientAddGroup.eq_zero_iff (⟨x, hx, hx0⟩ :
        (deg j ⊓ E.ker : Submodule ℤ C).toAddSubgroup)).1 (f.injective ?_)
      exact (hf ⟨x, hx, hx0⟩ ⟨φ x, hmem x hx hx0⟩ rfl).trans
        (((QuotientAddGroup.eq_zero_iff _).2 hb).trans f.map_zero.symm)

end Algebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M]
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **A graded quasi-isomorphism is a chain map of degree zero that induces isomorphisms of the
homology**: in each degree `j` the map sending the class of a cycle `x` to that of `φ x` is an
isomorphism. -/
theorem isGradedQuasiIso_iff_addEquiv {d : OrientationData P π} {d' : OrientationData P' π'}
    {φ : (IrreducibleCriticalClass P π →₀ ℤ) →ₗ[ℤ] (IrreducibleCriticalClass P' π' →₀ ℤ)} :
    IsGradedQuasiIso d d' φ ↔ φ ∘ₗ differential d = differential d' ∘ₗ φ ∧
      ∀ j, (degreePart d j).map φ ≤ degreePart d' j ∧
        ∃ f : gradedHomology d j ≃+ gradedHomology d' j,
          ∀ (x : (degreePart d j ⊓ (differential d).ker).toAddSubgroup)
            (y : (degreePart d' j ⊓ (differential d').ker).toAddSubgroup), y.1 = φ x →
              f (QuotientAddGroup.mk x) = QuotientAddGroup.mk y :=
  isDegreeQuasiIso_iff_addEquiv

end InstantonFloer.Closed

end
