/-
The labels of a point do not depend on the drawing of its sphere.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.RegionRibbon
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Drawing
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Retriangulation
import Canon.Lemmas.FurtherNotions.RTDefect.MarkOrder

/-!
# The labels of a point

The sphere around a point can be drawn in many ways: with another triangulation, with other points
of the walls at the rows, with other orientations of them and with another circle through them. The
labels of the point do not depend on this: they are the states of the sphere, which come from all
its vertices.

## Main results

* `FurtherNotions.RTDefect.nonempty_linearEquiv_labels`: two drawings of a sphere have isomorphic spaces
  of labels.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.StratifiedComplex
  DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v

namespace FurtherNotions.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- For two drawings of a sphere the spaces of labels are isomorphic. -/
theorem nonempty_linearEquiv_labels [∀ i, RightRigidCategory (C i)] (hθ : ∀ i, IsRibbon (θ i))
    {d d' : EquatorialSphere P E} (h : Class.mk d.sphere = Class.mk d'.sphere)
    {L : Submodule k (orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true))}
    (hL : ∀ f, f ∈ L ↔ ∃ x : d.Label, x.hom = f)
    {L' : Submodule k (orderedTensor (d'.obj false) ⟶ orderedTensor (d'.obj true))}
    (hL' : ∀ f, f ∈ L' ↔ ∃ x : d'.Label, x.hom = f) : Nonempty (L ≃ₗ[k] L') := by
  have hR : d.regions = d'.regions := Finset.ext fun i => (d.mem_regions i).trans
    (Iff.trans ⟨exists_label_of_equivalent (class_mk_eq_mk_iff.1 h),
      exists_label_of_equivalent (class_mk_eq_mk_iff.1 h.symm)⟩ (d'.mem_regions i).symm)
  let _ (I : Finset ι) : LeftRigidCategory (regionProduct E I).carrier :=
    BraidedCategory.leftRigidCategoryOfRightRigidCategory
  have hI (I : Finset ι) : IsRibbon (regionProduct E I).twist :=
    isRibbon_regionProduct _ fun _ => hθ _
  have key {I I' : Finset ι} (hI : I = I') {S} {X : Type v} [AddCommGroup X] [Module k X]
      (h : IsStateSpace (P := P) (E := E) S I X) : IsStateSpace S I' X := hI ▸ h
  have hS := isDefectSphere_sphere d
  refine (key hR (isStateSpace_of_class_eq (hI _) hS (fun s w hw => ?_) h
    (isStateSpace_drawing (hI _) hL))).nonempty_linearEquiv (hI _) (isDefectSphere_sphere d')
      (isStateSpace_drawing (hI _) hL')
  exact ⟨(d.mem_regions _).2 (exists_regions_of_wall P E hS.1 ⟨s, hw⟩ (.inl rfl)),
    (d.mem_regions _).2 (exists_regions_of_wall P E hS.1 ⟨s, hw⟩ (.inr rfl))⟩

end FurtherNotions.RTDefect

end
