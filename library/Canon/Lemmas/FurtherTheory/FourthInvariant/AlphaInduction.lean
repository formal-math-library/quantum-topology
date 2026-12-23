/-
The invertible module categories that alpha-induction sends to a braided autoequivalence.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.SectorData

/-!
# The module categories of a braided autoequivalence

* `TensorCat.InducedAut.isEquivalent_iff`: the invertible module categories that alpha-induction
  sends to `F` are all equivalent, and they are a whole equivalence class.
-/

noncomputable section

namespace TensorCat.InducedAut

open CategoryTheory MonoidalCategory FurtherTheory FourthInvariant

open SemisimpleModuleCat (TransportData)

universe w

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [inst : BraidedCategory C.carrier] [IsFusion k C.carrier] {M M' : SemisimpleModuleCat k C}
  {F : BraidedAutGroupoid k C.carrier}

/-- **The invertible module categories of `F`** are those equivalent to one of them. -/
theorem isEquivalent_iff (s : InducedAut M F)
    (hM' : @SemisimpleModuleCat.IsInvertible k _ C (reverseBraiding C.carrier) _ M') :
    @SemisimpleModuleCat.IsEquivalent k _ C (reverseBraiding C.carrier) M M' ↔
      Nonempty (InducedAut M' F) := by
  let L : Discrete Unit ⥤ BraidedAutGroupoid k C.carrier := Discrete.functor fun _ => F
  let S : SectorFamily L := ⟨s.isNondegenerate, fun _ => M, fun _ => s⟩
  constructor
  · rintro ⟨H, hH, hH'⟩
    obtain ⟨D⟩ := S.nonempty_revData
    obtain ⟨d⟩ := @SemisimpleModuleCat.IsInvertible.exists_transportData k _ C
      (reverseBraiding C.carrier) _ _ _ (hasTrivialMugerCenter_reverseBraiding s.isNondegenerate.2)
      M' hM'
    obtain ⟨u, -⟩ := @TransportData.exists_names k _ C (reverseBraiding C.carrier) _ _ (D.data ()) d
      H hH'
    let f := inv u ≫ D.hom ()
    exact ⟨ofTwist s.isNondegenerate hM'
      (@TransportData.component k _ C (reverseBraiding C.carrier) _ _ _ f)
      (@TransportData.component_naturality k _ C (reverseBraiding C.carrier) _ _ _ f)
      (@TransportData.component_action k _ C (reverseBraiding C.carrier) _ _ _ f)
      (@TransportData.component_tensor k _ C (reverseBraiding C.carrier) _ _ _ f)⟩
  · rintro ⟨t⟩
    exact (S.isEquivalent_module_iff (L' := L) ⟨t.isNondegenerate, fun _ => M', fun _ => t⟩ ()
      ()).2 ⟨Iso.refl _⟩

end TensorCat.InducedAut

end
