/-
Products of flux sectors.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.SectorData
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.TransportProduct

/-!
# Flux sectors multiply as their autoequivalences compose

* `FurtherTheory.SectorFamily.nonempty_product_iff`: a flux sector is the product of two others
  exactly when its autoequivalence is their composite.
-/

noncomputable section

namespace FurtherTheory.SectorFamily

open TensorCat CategoryTheory MonoidalCategory BraidedEquivalenceGroupoid IsCategoricalGroup
  FourthInvariant

open SemisimpleModuleCat (TransportData)

universe w t

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier]
  {ι : Type t} {F : Discrete ι ⥤ BraidedAutGroupoid k C.carrier} (S : SectorFamily F)

/-- **A flux sector is the product of two others exactly when its autoequivalence is their
composite.** -/
theorem nonempty_product_iff (i j l : ι) :
    Nonempty (@SemisimpleModuleCat.Product k _ C (reverseBraiding C.carrier) (S.module i)
        (S.module j) (S.module l)) ↔ Nonempty (F.obj ⟨i⟩ ⊗ F.obj ⟨j⟩ ≅ F.obj ⟨l⟩) := by
  obtain ⟨D⟩ := S.nonempty_revData
  have hC' := hasTrivialMugerCenter_reverseBraiding S.isNondegenerate.2
  constructor
  · rintro ⟨c⟩
    obtain ⟨ν, -⟩ := @TransportData.exists_tensors k _ C (reverseBraiding C.carrier) _ _ _
      (D.data i) (D.data j) (D.data l) c.1
    let v : revAut (F.obj ⟨i⟩ ⊗ F.obj ⟨j⟩) ⟶ revAut (F.obj ⟨l⟩) :=
      (inv (D.hom i) ⊗ₘ inv (D.hom j)) ≫ ν ≫ D.hom l
    exact ⟨(Groupoid.isoEquivHom _ _).symm ((reverseFunctor C).preimage v)⟩
  · rintro ⟨e⟩
    let v : revAut (F.obj ⟨i⟩) ⊗ revAut (F.obj ⟨j⟩) ⟶ revAut (F.obj ⟨l⟩) := revAutMap e.hom
    obtain ⟨c, -⟩ := @TransportData.exists_product_tensors k _ C (reverseBraiding C.carrier) _ _ _
      (D.data i) (D.data j) (D.data l) _ _ _ hC' (S.isInvertible i) (S.isInvertible j)
      (S.isInvertible l) ((D.hom i ⊗ₘ D.hom j) ≫ v ≫ inv (D.hom l))
    exact ⟨c⟩

end FurtherTheory.SectorFamily

end
