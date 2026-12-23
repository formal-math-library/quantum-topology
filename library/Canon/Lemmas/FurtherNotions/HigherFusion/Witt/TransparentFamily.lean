import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.MoritaSimplex
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Dominant
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Generated
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.CentreAtObject

/-!
# Transparent endomorphisms pass the 1-morphisms of a Morita simplex

## Main results

* `FurtherNotions.MugerFibre.exists_transparent_family`: a transparent endomorphism of the unit of one
  object passes all 1-morphisms to another one.
-/

universe w u

open CategoryTheory MonoidalCategory Bicategory HigherFusion LinearTwoCat TensorCat
open FurtherProofs.MultifusionClassification ShortProofs.HigherFusion.WittBimodule
open Functor.LaxMonoidal (μ)

namespace FurtherNotions.MugerFibre

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {o : ι}

/-- The right action preserves centralizing pairs. -/
theorem centralize_centralRight {j : ι} {z a : D.EndUnit o} (h : Centralize z a) (x : D.hom o j) :
    Centralize ((D.centralRight x).obj z) ((D.centralRight x).obj a) := by
  have h₁ : β_ z a ≪≫ β_ a z = Iso.refl _ := Iso.ext h
  have h₂ : (β_ a z).inv ≫ (β_ z a).inv = 𝟙 _ := congrArg Iso.inv h₁
  rw [Centralize, ← cancel_mono (μ (D.centralRight x) z a), Category.assoc,
    ← D.centralRight_braided x a z, ← reassoc_of% D.centralRight_braided x z a, ← Functor.map_comp,
    h₂, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]

/-- A transparent endomorphism of the unit of `o` passes all 1-morphisms from `o` to `j`. -/
theorem exists_transparent_family (hD : IsMoritaSimplex D)
    (ho : FurtherProofs.Cells.IsDeterminedAt D o) {z : D.EndUnit o}
    (hz : mugerCenter (D.EndUnit o) z) (j : ι) : ∃ (b : D.EndUnit j)
      (ψ : ∀ w : D.hom o j, (D.actRight w).obj z ≅ (D.actLeft w).obj b),
      ∀ {w w' : D.hom o j} (f : w ⟶ w'),
        LegsComm (D.swapRight z f) (D.swapLeft b f) (ψ w).hom (ψ w').hom := by
  obtain ⟨x, y, hy⟩ := ho.exists_isCondensate o j
  obtain ⟨b, ⟨φ⟩⟩ : (D.centralLeft x).essImage ((D.centralRight x).obj z) := by
    rw [(hD.two_faithful x).2.2]
    rintro Y ⟨a, ⟨e⟩⟩
    exact (centralize_centralRight (hz a trivial) x).of_iso_right e
  obtain ⟨ψ, hψ, -⟩ := FurtherProofs.CentralExtension.exists_extension (B := D.hom o j)
    (Z := fun w => (D.actRight w).obj z) (Z' := fun w => (D.actLeft w).obj b)
    (fun f => D.swapRight z f) (fun f => D.swapLeft b f) (squareComm_swapRight z)
    (swapLeft_laws D b).1 (pasteNat_swapRight z) (swapLeft_laws D b).2 (ho.generates_single hy)
    (ν := fun _ => (DrinfeldCenter.forget _).mapIso φ.symm) fun _ _ c =>
      DrinfeldCenter.halfBraiding_comm φ.inv c
  exact ⟨b, ψ, fun f => hψ _ _ f⟩

end FurtherNotions.MugerFibre
