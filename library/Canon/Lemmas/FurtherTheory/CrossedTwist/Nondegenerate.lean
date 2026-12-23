/-
Extensions of a category with trivial Müger centre have non-degenerate equivariantizations.
-/
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.GCrossed.Nondegenerate.Criterion
import Canon.TensorCat.Gauging.EquivariantBraiding
import Canon.TensorCat.Picard.CrossedExtension

/-!
# Non-degeneracy of braided `G`-crossed extensions

* `FurtherTheory.CrossedTwist.hasTrivialMugerCenter_component_one`: the trivial component of an
  extension of a category with trivial Müger centre has trivial Müger centre.
* `FurtherTheory.CrossedTwist.hasTrivialMugerCenter_equivariant`: for `G` finite so does the
  equivariantization of the extension.
-/

noncomputable section

namespace FurtherTheory.CrossedTwist

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w w' v u

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]

/-- **The trivial component** of an extension of a category with trivial Müger centre has trivial
Müger centre. -/
theorem hasTrivialMugerCenter_component_one (E : BraidedGCrossedExtension k G C)
    (hC : HasTrivialMugerCenter C) :
    letI := E.total.crossed.trivialComponentBraided
    HasTrivialMugerCenter (E.total.crossed.grading.component 1).FullSubcategory := by
  let := E.total.crossed.trivialComponentBraided
  have := E.total.isFusion
  have := E.isEquivalence
  have : E.emb.Additive := E.isTensorFunctor.1
  let _ : E.emb.Braided := { braided := E.map_braiding }
  refine (E.total.crossed.hasTrivialMugerCenter_component_iff fun _ _ => rfl).2 fun Z hZ ht => ?_
  obtain ⟨b, ⟨e⟩⟩ : ∃ b, Nonempty (E.emb.obj b ≅ ⟨Z, hZ⟩) := ⟨_, ⟨E.emb.objObjPreimageIso ⟨Z, hZ⟩⟩⟩
  have hb : mugerCenter C b := fun Y _ => by
    refine Centralize.of_map E.emb (Centralize.of_iso_left e.symm ?_)
    exact ObjectProperty.hom_ext _ (ht (E.emb.obj Y).obj (E.emb.obj Y).property)
  obtain ⟨n, B, ⟨hB⟩, ⟨f⟩⟩ := hC b hb
  let F : C ⥤ E.total.carrier := E.emb ⋙ (E.total.crossed.grading.component 1).ι
  have htot : ∑ j, F.map (f.hom ≫ B.π j) ≫ F.map (B.ι j ≫ f.inv) = 𝟙 (F.obj b) := by
    have : ∑ j, (f.hom ≫ B.π j) ≫ (B.ι j ≫ f.inv) = 𝟙 b := by
      simp only [Category.assoc, ← Preadditive.comp_sum]
      simp only [← Category.assoc (B.π _), ← Preadditive.sum_comp, IsBilimit.total hB]
      simp
    rw [← F.map_id b, ← this, F.map_sum]
    exact Finset.sum_congr rfl fun j _ => (F.map_comp _ _).symm
  exact (IsUnitSum.of_total (fun j => F.map (B.ι j ≫ f.inv)) (fun j => F.map (f.hom ≫ B.π j)) htot
    fun _ => (isUnitSum_tensorUnit k).of_iso
      (((E.total.crossed.grading.component 1).ι).mapIso (Functor.Monoidal.εIso E.emb))).of_iso
    (((E.total.crossed.grading.component 1).ι).mapIso e)

/-- **The source's extensions are non-degenerate**: for `G` finite, the equivariantization of an
extension of a category with trivial Müger centre has trivial Müger centre. -/
theorem hasTrivialMugerCenter_equivariant [IsAlgClosed k] [CharZero k] [Finite G]
    (E : BraidedGCrossedExtension k G C) (hC : HasTrivialMugerCenter C)
    (b : BraidedCategory (Equivariant E.total.crossed.action))
    (hb : E.total.crossed.IsEquivariantBraiding b) :
    letI := b
    HasTrivialMugerCenter (Equivariant E.total.crossed.action) := by
  let := b
  let := E.total.crossed.trivialComponentBraided
  have := E.total.isFusion
  exact (E.total.crossed.hasTrivialMugerCenter_equivariant_iff hb fun _ _ => rfl).2
    ⟨E.isFaithful, hasTrivialMugerCenter_component_one E hC⟩

end FurtherTheory.CrossedTwist

end
