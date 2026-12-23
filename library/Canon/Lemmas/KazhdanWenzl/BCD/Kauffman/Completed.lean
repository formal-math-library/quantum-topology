/-
The completion of a category of tangles is a Kauffman quotient.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.CurlScalar
import Canon.Lemmas.KazhdanWenzl.BCD.Completion.Envelope
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.MappedTangle

/-!
# Completing a category of tangles

* `TubaWenzl.mapExactPairing_relations`: the Kauffman relations for the image of an object.
* `TubaWenzl.isKauffmanQuotient_map`: a fully faithful linear braided functor whose values
  generate carries the generating object of a category of tangles with nondegenerate composition
  to the generating object of a Kauffman quotient.
* `TubaWenzl.isKauffmanQuotient_completed`: in particular, into the idempotent completion of the
  additive completion.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory Limits Idempotents Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v v' u u'

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {X : C} {z r d : k}

/-- A linear braided functor carries combinations of tangles to combinations of tangles. -/
theorem mapPow_mem_span {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
    {p : ExactPairing X X} {n m : ℕ} {f : BraidRep.tensorPow X n ⟶ BraidRep.tensorPow X m}
    (hf : f ∈ Submodule.span k {f | IsTangleValue p n m f}) :
    mapPow F X f ∈ Submodule.span k {f | IsTangleValue
      (letI := p; Functor.Monoidal.mapExactPairing F X X) n m f} := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact Submodule.subset_span (hf.mapPow F)
  | zero => simp [mapPow]
  | add f g _ _ hf hg => simpa [mapPow, F.map_add] using add_mem hf hg
  | smul c f _ hf => simpa [mapPow, F.map_smul] using Submodule.smul_mem _ c hf

/-- A braided functor `F` carries a pairing of `X` to a pairing of `F.obj X`, which satisfies the
Kauffman relations if the images of the two sides of the relations for `X` agree. -/
theorem mapExactPairing_relations {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {X : C} {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] (p : ExactPairing X X) (hr : r ≠ 0)
    (hskein : F.map (β_ X X).hom - F.map (β_ X X).inv =
      z • (𝟙 _ - F.map (p.evaluation' ≫ p.coevaluation')))
    (hcup : F.map (p.coevaluation' ≫ (β_ X X).hom) = r⁻¹ • F.map p.coevaluation')
    (hloop : F.map (p.coevaluation' ≫ p.evaluation') = d • 𝟙 _) :
    let p' := letI := p; Functor.Monoidal.mapExactPairing F X X
    (β_ (F.obj X) (F.obj X)).hom - (β_ (F.obj X) (F.obj X)).inv =
      z • (𝟙 (F.obj X ⊗ F.obj X) - p'.evaluation' ≫ p'.coevaluation') ∧
    p'.coevaluation' ≫ (β_ (F.obj X) (F.obj X)).hom = r⁻¹ • p'.coevaluation' ∧
    (β_ (F.obj X) (F.obj X)).hom ≫ p'.evaluation' = r⁻¹ • p'.evaluation' ∧
    p'.coevaluation' ≫ p'.evaluation' = d • 𝟙 (𝟙_ D) := by
  have hβ : (β_ (F.obj X) (F.obj X)).hom = μ F X X ≫ F.map (β_ X X).hom ≫ δ F X X := by
    rw [Functor.LaxBraided.braided_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  have hβ' : (β_ (F.obj X) (F.obj X)).inv = μ F X X ≫ F.map (β_ X X).inv ≫ δ F X X := by
    refine ((Iso.comp_hom_eq_id _).1 ?_).symm
    rw [hβ, Category.assoc, Category.assoc, Functor.Monoidal.δ_μ_assoc, ← F.map_comp_assoc,
      Iso.inv_hom_id, F.map_id, Category.id_comp, Functor.Monoidal.μ_δ]
  have h : (ε F ≫ F.map p.coevaluation' ≫ δ F X X) ≫ (β_ (F.obj X) (F.obj X)).hom = r⁻¹ •
      (ε F ≫ F.map p.coevaluation' ≫ δ F X X) := by
    have h := congrArg (fun f => ε F ≫ f ≫ δ F X X) hcup
    rw [hβ]
    simpa using h
  refine ⟨?_, h, ?_, ?_⟩
  · change _ = z • (𝟙 _ - (μ F X X ≫ F.map p.evaluation' ≫ η F) ≫
      ε F ≫ F.map p.coevaluation' ≫ δ F X X)
    have h := congrArg (fun f => μ F X X ≫ f ≫ δ F X X) hskein
    rw [hβ, hβ']
    simpa [Preadditive.comp_sub, Preadditive.sub_comp] using h
  · let _ := p
    let _ := Functor.Monoidal.mapExactPairing F X X
    exact Curl.braiding_evaluation_eq_smul (inv_ne_zero hr) h
  · change (ε F ≫ F.map p.coevaluation' ≫ δ F X X) ≫ μ F X X ≫ F.map p.evaluation' ≫ η F =
      d • 𝟙 (𝟙_ D)
    have h := congrArg (fun f => ε F ≫ f ≫ η F) hloop
    simpa using h

/-- A fully faithful linear braided functor whose values generate carries the generating object of
a category of tangles with nondegenerate composition to the generating object of a Kauffman
quotient. -/
theorem isKauffmanQuotient_map {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D]
    [HasFiniteBiproducts D] [IsIdempotentComplete D] (F : C ⥤ D) [F.Braided] [F.Additive]
    [F.Linear k] [F.Full] [F.Faithful] (hF : GeneratesSummands F.obj)
    (hr : r ≠ 0) (hd : r - r⁻¹ = z * (d - 1)) (h1 : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1)
    (p : ExactPairing X X)
    (hskein : (β_ X X).hom - (β_ X X).inv = z • (𝟙 (X ⊗ X) - p.evaluation' ≫ p.coevaluation'))
    (hcup : p.coevaluation' ≫ (β_ X X).hom = r⁻¹ • p.coevaluation')
    (hloop : p.coevaluation' ≫ p.evaluation' = d • 𝟙 (𝟙_ C))
    (hspan : ∀ n m : ℕ, Submodule.span k (Set.range fun T : { w // Diagram.IsSliced w n m } =>
      tangleValue p T.1 n m T.2) = ⊤)
    (hnd : ∀ {Y : C} (f : 𝟙_ C ⟶ Y), f ≠ 0 → ∃ g : Y ⟶ 𝟙_ C, f ≫ g ≠ 0)
    (hX : ∀ Y : C, ∃ n, Nonempty (Y ≅ BraidRep.tensorPow X n)) :
    IsKauffmanQuotient k (F.obj X) z r d where
  kink_ne_zero := hr
  loop_relation := hd
  finrank_unit := by
    rw [← h1]
    exact ((LinearEquiv.ofBijective (F.mapLinearMap k) ⟨F.map_injective, F.map_surjective⟩).trans
      (Linear.homCongr k (Functor.Monoidal.εIso F).symm
        (Functor.Monoidal.εIso F).symm)).finrank_eq.symm
  exists_pairing := by
    obtain ⟨h1, h2, h3, h4⟩ := mapExactPairing_relations F p hr
      (by rw [← F.map_sub, hskein, F.map_smul, F.map_sub, F.map_id])
      (by rw [hcup, F.map_smul]) (by rw [hloop, F.map_smul, F.map_id])
    refine ⟨_, h1, h2, h3, h4, fun n m => ?_⟩
    rw [range_tangleValue]
    refine (Submodule.eq_top_iff').2 fun g => ?_
    obtain ⟨f, hf⟩ := F.map_surjective ((BraidRep.tensorPowIso F X n).inv ≫ g ≫
      (BraidRep.tensorPowIso F X m).hom)
    obtain rfl : mapPow F X f = g := by simp [mapPow, hf]
    refine mapPow_mem_span F ?_
    rw [← range_tangleValue, hspan]
    exact Submodule.mem_top
  hasFiniteBiproducts := inferInstance
  isIdempotentComplete := inferInstance
  exists_retract Y := by
    obtain ⟨l, e, i, π, h⟩ := hF Y
    choose n φ using hX
    let ψ (j) := F.mapIso (φ (e j)).some ≪≫ (BraidRep.tensorPowIso F X (n (e j))).symm
    exact ⟨l, fun j => n (e j), fun j => i j ≫ (ψ j).hom, fun j => (ψ j).inv ≫ π j,
      by simpa using h⟩
  nondegenerate {Y} f hf := by
    obtain ⟨l, e, i, π, h⟩ := hF Y
    obtain ⟨j, hj⟩ : ∃ j, f ≫ i j ≠ 0 := by
      by_contra! h0
      refine hf ?_
      rw [← Category.comp_id f, ← h, Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [← Category.assoc, h0, zero_comp]
    obtain ⟨g, hg⟩ := F.map_surjective (η F ≫ f ≫ i j)
    have hg0 : g ≠ 0 := by
      rintro rfl
      refine hj ?_
      rw [← cancel_epi (η F), ← hg, F.map_zero, comp_zero]
    obtain ⟨g', hg'⟩ := hnd g hg0
    refine ⟨i j ≫ F.map g' ≫ η F, fun h0 => hg' (F.map_injective ?_)⟩
    rw [F.map_comp, hg, F.map_zero, ← cancel_mono (η F), zero_comp]
    simpa using congrArg (fun t => η F ≫ t) h0

section Completion

attribute [local instance] Mat_.instMonoidalCategoryStruct_canon
  Mat_.instMonoidalCategory_canon Karoubi.monoidalCategoryStruct Karoubi.monoidalCategory
  TensorCat.matCompletionLinear Karoubi.linear Mat_.embeddingFunctorMonoidal Mat_.embeddingBraided
  Mat_.embedding_linear Mat_.monoidalLinear_envelope Karoubi.toKaroubi_linear
  Karoubi.braidedCategory Karoubi.toKaroubiBraided Karoubi.monoidalLinear

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **Completion.** Let `C` be a linear braided category whose objects are the tensor powers of an
object `X`, dual to itself, whose morphisms are combinations of tangle values that satisfy the
Kauffman relations, with scalar endomorphisms of the unit object and no negligible morphisms.  In
the idempotent completion of its additive completion `X` is the generating object of a Kauffman
quotient. -/
theorem isKauffmanQuotient_completed
    (hr : r ≠ 0) (hd : r - r⁻¹ = z * (d - 1)) (h1 : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1)
    (p : ExactPairing X X)
    (hskein : (β_ X X).hom - (β_ X X).inv = z • (𝟙 (X ⊗ X) - p.evaluation' ≫ p.coevaluation'))
    (hcup : p.coevaluation' ≫ (β_ X X).hom = r⁻¹ • p.coevaluation')
    (hloop : p.coevaluation' ≫ p.evaluation' = d • 𝟙 (𝟙_ C))
    (hspan : ∀ n m : ℕ, Submodule.span k (Set.range fun T : { w // Diagram.IsSliced w n m } =>
      tangleValue p T.1 n m T.2) = ⊤)
    (hnd : ∀ {Y : C} (f : 𝟙_ C ⟶ Y), f ≠ 0 → ∃ g : Y ⟶ 𝟙_ C, f ≫ g ≠ 0)
    (hX : ∀ Y : C, ∃ n, Nonempty (Y ≅ BraidRep.tensorPow X n)) :
    IsKauffmanQuotient k ((Mat_.embedding C ⋙ toKaroubi (Mat_ C)).obj X) z r d :=
  isKauffmanQuotient_map (Mat_.embedding C ⋙ toKaroubi (Mat_ C)) Karoubi.generatesSummands_envelope
    hr hd h1 p hskein hcup hloop hspan hnd hX

end Completion

end TubaWenzl
