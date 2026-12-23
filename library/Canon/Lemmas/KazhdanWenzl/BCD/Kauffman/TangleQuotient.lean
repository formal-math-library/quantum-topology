/-
Framed tangles modulo the negligible ones, as a Kauffman quotient.
-/
import Canon.Lemmas.ComparisonTheorems.TangleSkein.Category
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.Completed
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.FreeTangles
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.NegligibleIdeal
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.NegligibleRelations
import Canon.Lemmas.TensorCat.QuotientBraided

/-!
# The Kauffman tangle category modulo its negligible morphisms

The combinations of framed tangles without directions are the morphisms of a linear braided
category, and those that are negligible for the trace given by Kauffman's relations form a tensor
ideal of it.  The quotient by this ideal is the Kauffman tangle category modulo its negligible
morphisms, of Section 9 of Tuba and Wenzl.  Its idempotent completion with direct sums satisfies
`TubaWenzl.IsKauffmanQuotient`, with one point as the generating object, for all parameters.

## Main definitions

* `TubaWenzl.tangleClass`: the class of a framed tangle modulo the negligible combinations.

## Main results

* `TubaWenzl.tangleClass_relations`: the classes satisfy Kauffman's relations.
* `TubaWenzl.isKauffmanQuotient_tangles`: the completed quotient is a Kauffman quotient.
-/

open ComparisonTheorems.TangleSkein (singleFunctor)
open CategoryTheory MonoidalCategory
open FurtherNotions FurtherNotions.UndirectedTangle FurtherNotions.UndirectedTangleCat
open FurtherNotions.FramedTangleAlgebra (closureValue closureValue_single mem_negligible_iff negligible
  negligibleIdeal negligibleIdeal_hom)

universe w

noncomputable section

/-! ### Tangles without ends -/

namespace FurtherNotions.UndirectedTangle

/-- A tangle without ends is its own closure. -/
theorem closure_zero (x : UndirectedTangle 0 0) : closure x = x := by
  have h : ofRows (minRows 0) (isSliced_minRows 0) = strands 0 := ofRows_nil 0
  have h' : ofRows (maxRows 0) (isSliced_maxRows 0) = strands 0 := ofRows_nil 0
  have hx : tensor (strands 0) x = x :=
    (Category.comp_id _).symm.trans ((leftUnitor_naturality
      (X := 𝟙_ UndirectedTangleCat) (Y := 𝟙_ UndirectedTangleCat) x).trans (Category.id_comp _))
  rw [UndirectedTangle.closure, h, h', hx, comp_strands, strands_comp]

end FurtherNotions.UndirectedTangle

namespace TubaWenzl

variable {k : Type w} [Field k] (r : kˣ) (d z : k)

/-- The value of a composite of combinations of tangles without ends. -/
theorem closureValue_unit_comp (a b : 𝟙_ (FreeLinear k UndirectedTangleCat) ⟶ 𝟙_ _) :
    closureValue r d z (𝟙_ _) (a ≫ b) =
      closureValue r d z (𝟙_ _) b * closureValue r d z (𝟙_ _) a := by
  induction a using FreeLinear.hom_induction with
  | zero => simp
  | add f f' h h' => simp [h, h', mul_add]
  | smul c f h => simp [h]
  | hsingle f =>
    induction b using FreeLinear.hom_induction with
    | zero => simp
    | add f f' h h' => simp [h, h', add_mul]
    | smul c f h => simp [h]
    | hsingle g =>
      have h (x : UndirectedTangle 0 0) : closureValue r d z (𝟙_ _) (FreeLinear.single x) =
          FramedTangleAlgebra.mk r d z x :=
        (closureValue_single r d z (X := 𝟙_ _) x).trans (congrArg _ (closure_zero x))
      have hm (x y : UndirectedTangle 0 0) : FramedTangleAlgebra.mk r d z (comp x y) =
          FramedTangleAlgebra.mk r d z y * FramedTangleAlgebra.mk r d z x := map_mul _ y x
      rw [FreeLinear.single_comp_single, h g, h f, ← hm]
      exact h _

/-! ### The quotient -/

/-- A combination of tangles is zero in the quotient when the closures of its composites have the
value zero. -/
theorem tangleClass_eq_zero_iff {X Y : FreeLinear k UndirectedTangleCat} (a : X ⟶ Y) :
    (negligibleIdeal r d z).quotientFunctor.map a = 0 ↔ ∀ b, closureValue r d z X (a ≫ b) = 0 := by
  rw [TensorIdeal.quotientFunctor_map_eq_zero_iff, negligibleIdeal_hom, mem_negligible_iff]

/-- The class of a framed tangle modulo the negligible combinations. -/
def tangleClass : UndirectedTangleCat ⥤ (negligibleIdeal r d z).Quotient :=
  singleFunctor k UndirectedTangleCat ⋙ (negligibleIdeal r d z).quotientFunctor

instance : (tangleClass r d z).Braided :=
  inferInstanceAs (singleFunctor k UndirectedTangleCat ⋙
    (negligibleIdeal r d z).quotientFunctor).Braided

/-- The classes of tangles span the morphisms of the quotient. -/
theorem mem_span_tangleClass {X Y : UndirectedTangleCat}
    (f : (tangleClass r d z).obj X ⟶ (tangleClass r d z).obj Y) :
    f ∈ Submodule.span k (Set.range fun x : X ⟶ Y => (tangleClass r d z).map x) := by
  obtain ⟨a, rfl⟩ := (negligibleIdeal r d z).quotientFunctor_map_surjective
    (⟨X⟩ : FreeLinear k UndirectedTangleCat) ⟨Y⟩ f
  induction a using FreeLinear.hom_induction with
  | zero => rw [Functor.map_zero]; exact zero_mem _
  | add f g hf hg => rw [Functor.map_add]; exact add_mem hf hg
  | smul r f hf => rw [Functor.map_smul]; exact Submodule.smul_mem _ r hf
  | hsingle f => exact Submodule.subset_span ⟨f, rfl⟩

/-- The values of tangle diagrams span the morphisms between powers of the point. -/
theorem span_tangleValue_tangleClass (n m : ℕ) :
    Submodule.span k (Set.range fun T : { w // Diagram.IsSliced w n m } =>
      tangleValue (letI := exactPairing
        Functor.Monoidal.mapExactPairing (tangleClass r d z) point point) T.1 n m T.2) = ⊤ := by
  rw [range_tangleValue, eq_top_iff]
  rintro f -
  let e := Linear.homCongr k (BraidRep.tensorPowIso (tangleClass r d z) point n).symm
    (BraidRep.tensorPowIso (tangleClass r d z) point m).symm
  obtain ⟨g, rfl⟩ := e.surjective f
  have h := Submodule.mem_map_of_mem (f := e.toLinearMap) (mem_span_tangleClass r d z g)
  rw [Submodule.map_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  refine Eq.mp (congrArg _ ?_) ((isTangleValue x).mapPow (tangleClass r d z))
  simp [mapPow, e, Linear.homCongr_apply]

/-- A morphism out of the unit object that is not zero has a composite back to it that is not
zero. -/
theorem exists_comp_ne_zero {Y : (negligibleIdeal r d z).Quotient} (f : 𝟙_ _ ⟶ Y) (hf : f ≠ 0) :
    ∃ g : Y ⟶ 𝟙_ _, f ≫ g ≠ 0 := by
  obtain ⟨Y, rfl⟩ := (negligibleIdeal r d z).quotientFunctor_obj_surjective Y
  obtain ⟨a, rfl⟩ := (negligibleIdeal r d z).quotientFunctor_map_surjective (𝟙_ _) Y f
  obtain ⟨b, hb⟩ := not_forall.1 (mt (tangleClass_eq_zero_iff r d z a).2 hf)
  refine ⟨(negligibleIdeal r d z).quotientFunctor.map b, fun h => hb ?_⟩
  simpa using (tangleClass_eq_zero_iff r d z _).1 ((Functor.map_comp _ a b).trans h) (𝟙 _)

variable {r d z} in
/-- The endomorphisms of the unit object are the scalars. -/
theorem finrank_unit_quotient (h : (r : k)⁻¹ - r = z * (d - 1)) :
    Module.finrank k (𝟙_ (negligibleIdeal r d z).Quotient ⟶ 𝟙_ _) = 1 := by
  have hB := FramedTangleAlgebra.algebraMap_bijective (lam := r) (z := z) (δ := d)
    (by rw [Units.val_inv_eq_inv_val, h])
  have : Nontrivial (FramedTangleAlgebra k r d z 0) := hB.injective.nontrivial
  have h1 : closureValue r d z (𝟙_ _) (𝟙 _) = 1 :=
    (closureValue_single r d z (X := 𝟙_ _) (𝟙 _)).trans
      ((congrArg _ (closure_zero _)).trans (map_one (FramedTangleAlgebra.mk r d z)))
  refine (finrank_eq_one_iff_of_nonzero' (𝟙 (𝟙_ _)) fun h => ?_).2 fun f => ?_
  · have h := (tangleClass_eq_zero_iff r d z (𝟙 _)).1
      ((CategoryTheory.Functor.map_id _ _).trans h) (𝟙 _)
    rw [Category.comp_id] at h
    exact one_ne_zero (h1.symm.trans h)
  · obtain ⟨a, rfl⟩ := (negligibleIdeal r d z).quotientFunctor_map_surjective (𝟙_ _) (𝟙_ _) f
    obtain ⟨c, hc⟩ := hB.surjective (closureValue r d z (𝟙_ _) a)
    refine ⟨c, ?_⟩
    have h := (tangleClass_eq_zero_iff r d z (c • 𝟙 _ - a)).2 fun b => by
      rw [closureValue_unit_comp, map_sub, map_smul, h1, ← hc, Algebra.algebraMap_eq_smul_one,
        sub_self, mul_zero]
    rw [Functor.map_sub, Functor.map_smul, sub_eq_zero] at h
    exact h

/-! ### Kauffman's relations -/

/-- The crossing from the bottom left in front is the braiding of a point with itself. -/
theorem braiding_point_hom : (β_ point point).hom = crossing true :=
  (crossIso_hom (u := TangleB.FT.of [false]) (v := TangleB.FT.of [false]) rfl rfl).trans <|
    (congrArg (forget (u := TangleB.FT.of [false, false]) (v := TangleB.FT.of [false, false]) · _ _)
      (Homfly.crossing_true_eq_braiding false false).symm).trans
        (ofClass_eq_mk (TangleB.FramedHom.isClassOf_mk _ _) rfl rfl _)

/-- The opposite crossing is the inverse of the braiding of a point with itself. -/
theorem braiding_point_inv : (β_ point point).inv = crossing false :=
  (crossIso_inv (u := TangleB.FT.of [false]) (v := TangleB.FT.of [false]) rfl rfl).trans <|
    (congrArg (forget (u := TangleB.FT.of [false, false]) (v := TangleB.FT.of [false, false]) · _ _)
      (Homfly.crossing_false_eq_braiding false false).symm).trans
        (ofClass_eq_mk (TangleB.FramedHom.isClassOf_mk _ _) rfl rfl _)

/-- The classes of tangles satisfy the skein relation, the relation for curls and the relation for
free loops. -/
theorem tangleClass_relations :
    (tangleClass r d z).map (β_ point point).hom - (tangleClass r d z).map (β_ point point).inv =
      -z • (𝟙 _ - (tangleClass r d z).map
        (exactPairing.evaluation' ≫ exactPairing.coevaluation')) ∧
    (tangleClass r d z).map (exactPairing.coevaluation' ≫ (β_ point point).hom) =
      (r : k)⁻¹ • (tangleClass r d z).map exactPairing.coevaluation' ∧
    (tangleClass r d z).map (exactPairing.coevaluation' ≫ exactPairing.evaluation') = d • 𝟙 _ := by
  let q {m n : ℕ} : (UndirectedTangle m n →₀ k) →ₗ[k]
      ((tangleClass r d z).obj ⟨m⟩ ⟶ (tangleClass r d z).obj ⟨n⟩) :=
    (negligibleIdeal r d z).quotientFunctor.mapLinearMap k (X := ⟨⟨m⟩⟩) (Y := ⟨⟨n⟩⟩)
  have hq {m n : ℕ} {a b : UndirectedTangle m n →₀ k} (h : a - b ∈ negligible r d z m n) :
      q a = q b := by
    rw [← sub_eq_zero, ← map_sub]
    exact ((negligibleIdeal r d z).quotientFunctor_map_eq_zero_iff _).2
      (negligibleIdeal_hom r d z _ _ ▸ h)
  rw [braiding_point_hom, braiding_point_inv]
  refine ⟨?_, ?_, ?_⟩
  · have h := hq (FramedTangleAlgebra.skein_mem_negligible r d z)
    rw [map_sub, map_smul, map_sub] at h
    rw [neg_smul, ← smul_neg, neg_sub]
    exact h.trans (congrArg (fun t => z • (_ - t)) ((tangleClass r d z).map_id (point ⊗ point)))
  · have h := hq (FramedTangleAlgebra.curl_mem_negligible r d z)
    rw [map_smul, Units.val_inv_eq_inv_val] at h
    exact h
  · have h := hq (FramedTangleAlgebra.loop_mem_negligible r d z)
    rw [map_smul] at h
    exact h.trans (congrArg (d • ·) ((tangleClass r d z).map_id (𝟙_ _)))

/-! ### The completed quotient -/

variable {r d z}

/-- A category that is generated by the quotient of the tangle category under direct sums and direct
summands is a Kauffman quotient, with the image of the point as the generating object. -/
theorem isKauffmanQuotient_map_tangleClass {D : Type*} [Category D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D]
    [Limits.HasFiniteBiproducts D] [IsIdempotentComplete D]
    (F : (negligibleIdeal r d (-z)).Quotient ⥤ D) [F.Braided] [F.Additive] [F.Linear k] [F.Full]
    [F.Faithful] (hF : GeneratesSummands F.obj) (h : (r : k) - (r : k)⁻¹ = z * (d - 1)) :
    IsKauffmanQuotient k (F.obj ((tangleClass r d (-z)).obj point)) z r d := by
  obtain ⟨h1, h2, h3⟩ := tangleClass_relations r d (-z)
  obtain ⟨h1, h2, -, h3⟩ := mapExactPairing_relations (tangleClass r d (-z)) exactPairing
    r.ne_zero (neg_neg z ▸ h1) h2 h3
  refine isKauffmanQuotient_map F hF r.ne_zero h
    (finrank_unit_quotient (by rw [neg_mul, ← h, neg_sub])) _ h1 h2 h3
    (span_tangleValue_tangleClass r d (-z)) (exists_comp_ne_zero r d (-z)) fun Y => ?_
  obtain ⟨⟨Y⟩, rfl⟩ := (negligibleIdeal r d (-z)).quotientFunctor_obj_surjective Y
  exact ⟨Y.card, ⟨(tangleClass r d (-z)).mapIso (eqToIso Y.tensorPow_point_card.symm) ≪≫
    (BraidRep.tensorPowIso (tangleClass r d (-z)) point Y.card).symm⟩⟩

section Completion

open Idempotents

attribute [local instance] Mat_.instMonoidalCategoryStruct_canon
  Mat_.instMonoidalCategory_canon Karoubi.monoidalCategoryStruct Karoubi.monoidalCategory
  TensorCat.matCompletionLinear Karoubi.linear Mat_.embeddingFunctorMonoidal Mat_.embeddingBraided
  Mat_.embedding_linear Mat_.monoidalLinear_envelope Karoubi.toKaroubi_linear
  Karoubi.braidedCategory Karoubi.toKaroubiBraided Karoubi.monoidalLinear

/-- **The Kauffman tangle category.** Let `r - r⁻¹ = z (d - 1)`.  The idempotent completion, with
direct sums, of the category of framed tangles modulo Kauffman's relations and the negligible
morphisms is a Kauffman quotient, with one point as the generating object. -/
theorem isKauffmanQuotient_tangles (h : (r : k) - (r : k)⁻¹ = z * (d - 1)) :
    IsKauffmanQuotient k ((Mat_.embedding (negligibleIdeal r d (-z)).Quotient ⋙
      toKaroubi (Mat_ _)).obj ((tangleClass r d (-z)).obj point)) z r d :=
  isKauffmanQuotient_map_tangleClass _ Karoubi.generatesSummands_envelope h

end Completion

end TubaWenzl
