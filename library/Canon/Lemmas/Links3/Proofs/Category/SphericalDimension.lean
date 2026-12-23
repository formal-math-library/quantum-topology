import Canon.Bridge.Proofs.StateSum.Category
import Canon.Bridge.Proofs.TensorCat.Pivotal
import Canon.Other.Proofs.Category.SphericalDimension

/-!
# The dimension of a spherical category

Some proofs use the dimension `Canon.sphericalDim` of a spherical category, the sum of the squares
of the dimensions of the simple objects, where an object is simple if it has no proper subobjects.
The official dimension `CategoryTheory.IsAdditiveSpherical.categoryDim` sums over the objects whose
endomorphisms are the scalars. In a semisimple spherical category these are the same objects, so on
the finite semisimple spherical categories, for which the official notion is meant, the two
dimensions agree.

## Main results

* `Published3.Links.SphericalDimension.isSimpleObject_iff_simple`: the simple objects.
* `Published3.Links.SphericalDimension.sphericalDim_eq_categoryDim`: the dimension.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.SphericalDimension

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]

/-- In a non-degenerate category a nonzero morphism out of an object whose endomorphisms are the
scalars has a left inverse. -/
theorem exists_comp_eq_id (h : IsNonDegenerate C) {S X : C} (hS : IsSimpleObject k S) {f : S ⟶ X}
    (hf : f ≠ 0) : ∃ g : X ⟶ S, f ≫ g = 𝟙 S := by
  by_contra! hg
  refine hf ((h S X).1 f fun g => ?_)
  obtain ⟨a, ha⟩ := hS.exists_smul_id_eq (f ≫ g)
  have h0 : a = 0 := by
    by_contra h0
    apply hg (a⁻¹ • g)
    rw [Linear.comp_smul, ← ha, smul_smul, inv_mul_cancel₀ h0, one_smul]
  rw [← ha, h0, zero_smul]
  simp [PivotalCategoryB.leftTrace]

/-- In a non-degenerate category a nonzero morphism into an object whose endomorphisms are the
scalars has a right inverse. -/
theorem exists_comp_eq_id' (h : IsNonDegenerate C) {S X : C} (hS : IsSimpleObject k S) {f : X ⟶ S}
    (hf : f ≠ 0) : ∃ g : S ⟶ X, g ≫ f = 𝟙 S := by
  by_contra! hg
  refine hf ((h S X).2 f fun g => ?_)
  obtain ⟨a, ha⟩ := hS.exists_smul_id_eq (g ≫ f)
  have h0 : a = 0 := by
    by_contra h0
    apply hg (a⁻¹ • g)
    rw [Linear.smul_comp, ← ha, smul_smul, inv_mul_cancel₀ h0, one_smul]
  rw [← ha, h0, zero_smul]
  simp [PivotalCategoryB.leftTrace]

variable [MonoidalLinear k C]

/-- In a semisimple spherical category the endomorphisms of an object are the scalars exactly when
the object is simple: every monomorphism into it is zero or an isomorphism, but not both. -/
theorem isSimpleObject_iff_simple (h : IsSemisimpleSpherical k C) (X : C) :
    IsSimpleObject k X ↔ Simple X := by
  have key {Y : C} (hY : IsSimpleObject k Y) : Simple Y := by
    refine ⟨fun {Z} f hf => ⟨fun hi h0 => hY.id_ne_zero ?_, fun h0 => ?_⟩⟩
    · obtain ⟨g, -, hg⟩ := hi.out
      rw [← hg, h0, Limits.comp_zero]
    · obtain ⟨g, hg⟩ := exists_comp_eq_id' h.2.1 hY h0
      exact ⟨g, by rw [← cancel_mono f, Category.assoc, hg, Category.comp_id, Category.id_comp], hg⟩
  refine ⟨key, fun hX => ?_⟩
  obtain ⟨J, hJ⟩ := h.2.2
  obtain ⟨n, a, ha⟩ := hJ.exists_sum_comp_eq_id X
  obtain ⟨m, hm⟩ : ∃ m, (a m).2.2 ≠ 0 := by
    by_contra! h0
    exact id_nonzero X (ha.symm.trans (Finset.sum_eq_zero fun m _ => by
      rw [h0 m, Limits.comp_zero]))
  have hS := hJ.isSimpleObject (a m).1
  obtain ⟨g, hg⟩ := exists_comp_eq_id h.2.1 hS hm
  have : Mono (a m).2.2 := mono_of_mono_fac hg
  have := isIso_of_mono_of_nonzero hm
  exact hS.of_iso (asIso (a m).2.2)

/-- **The dimension of a spherical category.** Let `C` be a finite semisimple spherical category,
with the same pivotal isomorphisms in both versions. Then the conditions under which
`Canon.sphericalDim` is defined hold, and it is the official dimension of the category. -/
theorem sphericalDim_eq_categoryDim [IsAdditiveSpherical k C] [Canon.PivotalCategory C]
    (hp : ∀ X : C, Canon.PivotalCategory.pivotalIso X = PivotalCategoryB.pivotalIso X)
    (h : IsFiniteSemisimpleSpherical k C) :
    ∃ (_ : Canon.HasScalarEnd_o k (𝟙_ C)) (_ : Finite (Canon.SimpleClass C))
      (_ : Canon.IsSpherical C),
      Canon.sphericalDim k C = IsAdditiveSpherical.categoryDim k C := by
  classical
  have h1 : Canon.HasScalarEnd_o k (𝟙_ C) :=
    TensorCat.hasScalarEnd_other k IsAdditiveSpherical.algebraMap_bijective
  have hs (s : Canon.SimpleClass C) : IsSimpleObject k s.rep :=
    (isSimpleObject_iff_simple h.1 s.rep).2 inferInstance
  have hi (s t : Canon.SimpleClass C) (e : Nonempty (s.rep ≅ t.rep)) : s = t := by
    rw [← Quotient.out_eq s, ← Quotient.out_eq t]
    exact Quotient.sound e
  have hc (X : C) (hX : IsSimpleObject k X) : ∃ s : Canon.SimpleClass C, Nonempty (X ≅ s.rep) := by
    have := (isSimpleObject_iff_simple h.1 X).1 hX
    exact ⟨Canon.SimpleClass.mk X, (Quotient.exact (Quotient.out_eq (Canon.SimpleClass.mk X))).map
      Iso.symm⟩
  have h2 : Finite (Canon.SimpleClass C) := h.finite hs hi
  have h3 : Canon.IsSpherical C := (IsAdditiveSpherical.toOther (k := k) hp).toIsSpherical
  refine ⟨h1, h2, h3, ?_⟩
  have : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
  rw [IsAdditiveSpherical.categoryDim_eq_other hp
    (h.1.isSplittingFamily hs hi hc).toOtherComplete, Canon.sphericalDim]
  exact Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl

end Published3.Links.SphericalDimension
