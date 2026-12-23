/-
Invertible module categories are flux sectors.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.SectorData

/-!
# Every invertible module category is a flux sector

* `FurtherTheory.SectorFamily.exists_module_eq`: over a non-degenerate braided fusion category a
  family of invertible module categories is one of flux sectors, of some braided autoequivalences.
-/

noncomputable section

namespace FurtherTheory

open TensorCat CategoryTheory MonoidalCategory BraidedEquivalenceGroupoid IsCategoricalGroup
  FourthInvariant

open scoped MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

open SemisimpleModuleCat (TransportData)

universe w t

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [inst : BraidedCategory C.carrier] [IsFusion k C.carrier] {ι : Type t}

/-- **Invertible module categories are flux sectors** of some braided autoequivalences. -/
theorem SectorFamily.exists_module_eq (hC : HasTrivialMugerCenter C.carrier)
    {M : ι → SemisimpleModuleCat k C}
    (hM : ∀ i, @SemisimpleModuleCat.IsInvertible k _ C (reverseBraiding C.carrier) _ (M i)) :
    ∃ (F : Discrete ι ⥤ BraidedAutGroupoid k C.carrier) (S : SectorFamily F), S.module = M := by
  have hC' := hasTrivialMugerCenter_reverseBraiding hC
  have hex (i : ι) : ∃ (d : @TransportData k _ C (reverseBraiding C.carrier) (M i))
      (G : BraidedAutGroupoid k C.carrier),
      Nonempty (@TransportData.aut k _ C (reverseBraiding C.carrier) _ d ⟶ revAut G) := by
    obtain ⟨d⟩ := @SemisimpleModuleCat.IsInvertible.exists_transportData k _ C
      (reverseBraiding C.carrier) _ _ _ hC' (M i) (hM i)
    exact ⟨d, (reverseFunctor C).objPreimage _, ⟨((reverseFunctor C).objObjPreimageIso _).inv⟩⟩
  choose d G e using hex
  have f (i : ι) := (e i).some
  let := reverseBraiding C.carrier
  let tw (i) (b : C.carrier) (m : (M i).carrier) := TransportData.component (f i) b m
  have h₁ (i) {b b' : C.carrier} {m m' : (M i).carrier} (u : b ⟶ b') (v : m ⟶ m') :=
    TransportData.component_naturality (f i) u v
  have h₂ (i) := TransportData.component_action (f i)
  have h₃ (i) := TransportData.component_tensor (f i)
  let := inst
  exact ⟨Discrete.functor G, ⟨⟨inferInstance, hC⟩, M, fun i => InducedAut.ofTwist
    ⟨inferInstance, hC⟩ (hM i) (tw i) (fun {_ _ _ _} u v => h₁ i u v) (fun b a m => h₂ i b a m)
      fun b b' m => h₃ i b b' m⟩, rfl⟩

end FurtherTheory

end
