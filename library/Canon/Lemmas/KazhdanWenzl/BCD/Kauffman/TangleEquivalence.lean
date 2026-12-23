/-
Kauffman quotients are the completed Kauffman tangle category.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.QuotientDetermined
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.TangleQuotient

/-!
# Kauffman quotients and the tangle category

* `TubaWenzl.isKauffmanQuotient_iff`: the categories with a generating object that satisfies
  `TubaWenzl.IsKauffmanQuotient` are those equivalent to the completion of the Kauffman tangle
  category modulo its negligible morphisms.
-/

open CategoryTheory Idempotents MonoidalCategory
open FurtherNotions FurtherNotions.UndirectedTangleCat
open FurtherNotions.FramedTangleAlgebra (negligibleIdeal)

universe w

noncomputable section

namespace TubaWenzl

attribute [local instance] Mat_.instMonoidalCategoryStruct_canon
  Mat_.instMonoidalCategory_canon Karoubi.monoidalCategoryStruct Karoubi.monoidalCategory
  TensorCat.matCompletionLinear Karoubi.linear Mat_.embeddingFunctorMonoidal Mat_.embeddingBraided
  Mat_.embedding_linear Mat_.monoidalLinear_envelope Karoubi.toKaroubi_linear
  Karoubi.braidedCategory Karoubi.toKaroubiBraided Karoubi.monoidalLinear

variable {k : Type w} [Field k] {r : kˣ} {d z : k}

/-- **Kauffman quotients are the completed tangle category.** An object `V` of a linear braided
category `D` satisfies `TubaWenzl.IsKauffmanQuotient` exactly when `r - r⁻¹ = z (d - 1)` and `D` is
equivalent, as a linear braided category, to the idempotent completion with direct sums of the
category of framed tangles modulo Kauffman's relations and the negligible morphisms, by an
equivalence that takes one point to `V`. -/
theorem isKauffmanQuotient_iff {D : Type*} [Category D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D] {V : D} :
    IsKauffmanQuotient k V z r d ↔ (r : k) - (r : k)⁻¹ = z * (d - 1) ∧
      ∃ (F : Karoubi (Mat_ (negligibleIdeal r d (-z)).Quotient) ⥤ D) (_ : F.Braided)
        (_ : F.Additive), F.Linear k ∧ F.IsEquivalence ∧ Nonempty (F.obj
          ((Mat_.embedding (negligibleIdeal r d (-z)).Quotient ⋙ toKaroubi (Mat_ _)).obj
            ((tangleClass r d (-z)).obj point)) ≅ V) := by
  refine ⟨fun h => ⟨h.loop_relation, ?_⟩, ?_⟩
  · exact IsKauffmanQuotient.exists_linear_braided_equivalence
      (isKauffmanQuotient_tangles h.loop_relation) h
  · rintro ⟨h, F, _, _, _, _, ⟨i⟩⟩
    let E := Mat_.embedding (negligibleIdeal r d (-z)).Quotient ⋙ toKaroubi (Mat_ _)
    obtain ⟨G, e, hG⟩ : ∃ (G : _ ⥤ D) (_ : E ⋙ F ≅ G), G.obj ((tangleClass r d (-z)).obj point) =
        V := by
      classical
      have h Y : Nonempty ((E ⋙ F).obj Y ≅ if Y = (tangleClass r d (-z)).obj point then V else
          (E ⋙ F).obj Y) := by
        split_ifs with hY
        · exact ⟨(E ⋙ F).mapIso (eqToIso hY) ≪≫ i⟩
        · exact ⟨Iso.refl _⟩
      exact ⟨_, Functor.isoCopyObj _ _ fun Y => (h Y).some, if_pos rfl⟩
    let _ : G.Monoidal := Functor.Monoidal.transport e
    have := Functor.Monoidal.natTransIsMonoidal_of_transport e
    let _ : G.Braided := { braided := (Functor.LaxBraided.ofNatIso e).braided }
    have := Functor.additive_of_iso e
    have := Functor.linear_of_iso k e
    have := Functor.Full.of_iso e
    have := Functor.Faithful.of_iso e
    have : Limits.HasFiniteProducts D :=
      ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence F.inv⟩
    have := Limits.HasFiniteBiproducts.of_hasFiniteProducts (C := D)
    have := (isIdempotentComplete_iff_of_equivalence F.asEquivalence).1 inferInstance
    rw [← hG]
    refine isKauffmanQuotient_map_tangleClass G (fun Y => ?_) h
    obtain ⟨l, X, a, b, hab⟩ := Karoubi.generatesSummands_envelope (F.objPreimage Y)
    let j := F.objObjPreimageIso Y
    refine ⟨l, X, fun t => j.inv ≫ F.map (a t) ≫ e.hom.app _, fun t => e.inv.app _ ≫
      F.map (b t) ≫ j.hom, ?_⟩
    have h := congrArg (fun f => j.inv ≫ F.map f ≫ j.hom) hab
    simpa [F.map_sum, Preadditive.sum_comp, Preadditive.comp_sum] using h

end TubaWenzl
