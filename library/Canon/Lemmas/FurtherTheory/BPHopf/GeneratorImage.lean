import Canon.FurtherTheory.BobtchevaPiergallini
import Canon.Lemmas.CategoryTheory.BPHopf.Transfer
import Canon.Lemmas.FurtherNotions.BobtchevaPiergallini

/-!
# The functor of Bobtcheva and Piergallini by its values

A braided monoidal functor from the free category on a BP Hopf algebra to 4-dimensional
2-handlebodies is the functor of Bobtcheva and Piergallini exactly when it sends the generating
object to the solid torus and each structure morphism to its handle.

## Main results

* `FurtherTheory.isBobtchevaPiergallini_iff_exists_hasStructureMaps`: this characterisation.
-/

open CategoryTheory MonoidalCategory Functor Kirby HandlebodyCat FreeBPHopfCat
open FurtherNotions.BobtchevaPiergallini

namespace FurtherTheory

/-- **The functor of Bobtcheva and Piergallini by its values.** It is the braided monoidal functor
that sends the generating BP Hopf algebra to the solid torus, with the handles of the Kirby tangles
for structure morphisms. -/
theorem isBobtchevaPiergallini_iff_exists_hasStructureMaps (Φ : FreeBPHopfCat ⥤ HandlebodyCat)
    [Φ.Braided] :
    IsBobtchevaPiergallini Φ ↔ ∃ H : BPHopfObj one,
      H.HasStructureMaps mulHandle unitHandle comulHandle counitHandle antipodeHandle ribbonHandle
        integralHandle cointegralHandle ∧ bpHopfObj.IsMappedTo Φ H := by
  refine ⟨fun ⟨e, _⟩ => ?_, fun ⟨_, hH, h⟩ =>
    exists_iso_evalFunctor (structureHandle_eq hH) structureHandle_relation h⟩
  have hε : LaxMonoidal.ε Φ ≫ e.hom.app (𝟙_ _) = 𝟙 _ := NatTrans.IsMonoidal.unit
  have hη : OplaxMonoidal.η Φ = e.hom.app (𝟙_ _) :=
    ((Category.comp_id _).symm.trans (congrArg (OplaxMonoidal.η Φ ≫ ·) hε.symm)).trans
      (Monoidal.η_ε_assoc Φ (e.hom.app (𝟙_ _)))
  have hμ : LaxMonoidal.μ Φ gen gen ≫ e.hom.app (gen ⊗ gen) =
      (e.hom.app gen ⊗ₘ e.hom.app gen) :=
    (NatTrans.IsMonoidal.tensor _ _).trans (Category.comp_id _)
  have hδ : OplaxMonoidal.δ Φ gen gen ≫ (e.hom.app gen ⊗ₘ e.hom.app gen) =
      e.hom.app (gen ⊗ gen) :=
    (congrArg (OplaxMonoidal.δ Φ gen gen ≫ ·) hμ.symm).trans
      (Monoidal.δ_μ_assoc Φ gen gen (e.hom.app (gen ⊗ gen)))
  refine BPHopfObj.exists_hasStructureMaps_of_iso Φ (H := bpHopfObj)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (e.app gen) ?_ ?_ ?_ ?_ (e.hom.naturality _)
    (e.hom.naturality _) ?_ ?_ <;> simp only [Iso.app_hom, hη, hδ]
  · rw [e.hom.naturality, reassoc_of% hμ]; rfl
  · rw [e.hom.naturality, reassoc_of% hε]; exact Category.id_comp _
  · exact e.hom.naturality _
  · exact e.hom.naturality _
  · exact e.hom.naturality _
  · rw [e.hom.naturality, reassoc_of% hε]; exact Category.id_comp _

end FurtherTheory
