import Canon.Lemmas.InfinityCat.BarRealization.Proofs.CocontinuousPowers
import Canon.Lemmas.InfinityCat.BarRealization.Proofs.FunctorSpaces

/-!
# Colimits of infinity-categories along cocontinuous functors

The colimits of infinity-categories of a class `Q` and cocontinuous functors, in terms of functors
out of the elements of the diagram.

## Main results

* `InfinityCat.BarRealization.isColimitCocone_iff_isEquivalenceBetween`
-/

universe w u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open MonoidalClosed (pre)

namespace InfinityCat.BarRealization

variable {K : SSet.{u}} {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {L T : CatObj.{u}}
  {Q : SSet.{u} → Prop}

/-- **Colimits along cocontinuous functors**, for a diagram on a shape over the shape. -/
theorem isColimitCocone_overDiagram_iff {C : Over K} (i : overElements p C ⟶ L.carrier)
    (hi : InvertsTransport (overDiagram p C) i)
    {B : SSet.uliftFunctor.{u + 1, u}.obj C.left ⟶
      (edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q) : SSet.{u + 1})}
    (hB : B ≫ (edgeSubcomplex _ _).ι = overDiagram p C)
    (hL : CoherentNerve.vertexOf (C := CatObj.{u}) L ∈
      (edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q)).obj (op ⦋0⦌))
    {c : SSet.uliftFunctor.{u + 1, u}.obj C.left ⊗ Δ[1] ⟶
      (edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q) : SSet.{u + 1})}
    (hc : c ≫ (edgeSubcomplex _ _).ι = mapCocone (overDiagram p C) i hi) :
    IsColimitCocone c ⟨_, hL⟩ ↔ ∀ T : CatObj.{u}, Q T.carrier →
      ∃ R : (functorSpace (cocontinuousMaps.{w} L.carrier T.carrier) : SSet.{u}) ⟶
          (functorSpace (cocontinuousOnValues.{w} (overDiagram p C) T.carrier) : SSet.{u}),
        R ≫ (functorSpace _).ι = (functorSpace _).ι ≫ (pre i).app T.carrier ∧
          HigherCat.IsWeakEquivalence R := by
  have : Quasicategory CatInfty.{u} :=
    SSet.simplicialNerve_isQuasicategory CatObj.{u} CatObj.kanComplex_sHom
  let D := edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q)
  let x : (D : SSet.{u + 1}) _⦋0⦌ := ⟨_, hL⟩
  have hp : ∀ k : C.left _⦋0⦌, Q (CatInfty.obj ((overDiagram p C).app _ ⟨k⟩)).obj := fun k =>
    mem_edgeSubcomplex_cocontinuousEdges_iff.1 (hB ▸ (B.app _ ⟨k⟩).2)
  have h₀' : ι₀ ≫ c ≫ D.ι = overDiagram p C := (congrArg (ι₀ ≫ ·) hc).trans (ι₀_mapCocone _ i hi)
  have h₁' : ι₁ ≫ c ≫ D.ι = SSet.const x.1 := (congrArg (ι₁ ≫ ·) hc).trans (ι₁_mapCocone _ i hi)
  have h₀ : ι₀ ≫ c = B := (cancel_mono D.ι).1
    ((Category.assoc _ _ _).trans (h₀'.trans hB.symm))
  have h₁ : ι₁ ≫ c = SSet.const x := (cancel_mono D.ι).1
    ((Category.assoc _ _ _).trans (h₁'.trans (const_comp _ _).symm))
  have h := isColimitCocone_edgeSubcomplex_iff cocontinuousEdges_comp cocontinuousEdges_of_constant
    hB x (compositeSlice i hi) (compositeSlice_forget i hi) c h₀ h₁ h₀' h₁'
    ((compositeSlice_app_coconeVertex i hi).trans
      (altSlice.obj_ext (congrArg (_ ≫ ·) hc.symm) rfl))
  have hL' := mem_edgeSubcomplex_cocontinuousEdges_iff.1 hL
  refine h.trans ⟨fun h T hT => ?_, fun h T => ?_⟩
  · exact (isEquivalenceBetween_compositeFibre_iff i hi hp hL' hT).1
      (h ⟨CoherentNerve.vertexOf (C := CatObj.{u}) T,
        mem_edgeSubcomplex_cocontinuousEdges_iff.2 hT⟩)
  · obtain ⟨T, hT⟩ := T
    obtain ⟨T', rfl⟩ : ∃ T' : CatObj.{u}, CoherentNerve.vertexOf (C := CatObj.{u}) T' = T :=
      ⟨CatInfty.obj T, coneSlice.vertex_ext rfl⟩
    have hT' := mem_edgeSubcomplex_cocontinuousEdges_iff.1 hT
    exact (isEquivalenceBetween_compositeFibre_iff i hi hp hL' hT').2 (h _ hT')

/-- **Colimits along cocontinuous functors.** Let `Q` be a class of cocomplete infinity-categories
that is closed under powers by simplices, and `i` a functor to `L` from the elements of a diagram of
such infinity-categories and cocontinuous functors that gives a cocone in this subcategory. This
cocone is a colimit there exactly when restriction along `i` is an equivalence, for every `E` in
`Q`, from the cocontinuous functors `L ⟶ E` to the functors out of the elements that invert the
transport edges and are cocontinuous on every value. -/
theorem isColimitCocone_iff_isEquivalenceBetween
    (hQ : ∀ E : SSet.{u}, Q E → ∃ _ : Quasicategory E, SSet.IsCocomplete.{w} E)
    (hQ' : ∀ E : SSet.{u}, Q E → ∀ q : ℕ, Q ((ihom Δ[q]).obj E))
    {B : SSet.uliftFunctor.{u + 1, u}.obj K ⟶
      (edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q) : SSet.{u + 1})}
    (i : catElements (B ≫ (edgeSubcomplex _ _).ι) ⟶ L.carrier)
    (hi : InvertsTransport (B ≫ (edgeSubcomplex _ _).ι) i)
    (hL : CoherentNerve.vertexOf (C := CatObj.{u}) L ∈
      (edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q)).obj (op ⦋0⦌))
    {c : SSet.uliftFunctor.{u + 1, u}.obj K ⊗ Δ[1] ⟶
      (edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q) : SSet.{u + 1})}
    (hc : c ≫ (edgeSubcomplex _ _).ι = mapCocone (B ≫ (edgeSubcomplex _ _).ι) i hi) :
    IsColimitCocone c ⟨_, hL⟩ ↔ ∀ E : SSet.{u}, Q E →
      IsEquivalenceBetween ((pre i).app E) (cocontinuousMaps.{w} L.carrier E)
        (cocontinuousOnValues.{w} (B ≫ (edgeSubcomplex _ _).ι) E) := by
  let ι := (edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q)).ι
  have key : ∀ q : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u},
      overDiagram (B ≫ ι) (Over.mk (𝟙 K)) = q → ∀ (i : catElements q ⟶ L.carrier)
        (hi : InvertsTransport q i), B ≫ ι = q → c ≫ ι = mapCocone q i hi →
          (IsColimitCocone c ⟨_, hL⟩ ↔ ∀ T : CatObj.{u}, Q T.carrier →
            ∃ R : (functorSpace (cocontinuousMaps.{w} L.carrier T.carrier) : SSet.{u}) ⟶
                (functorSpace (cocontinuousOnValues.{w} q T.carrier) : SSet.{u}),
              R ≫ (functorSpace _).ι = (functorSpace _).ι ≫ (pre i).app T.carrier ∧
                HigherCat.IsWeakEquivalence R) := by
    rintro _ rfl i hi hB hc
    exact isColimitCocone_overDiagram_iff i hi hB hL hc
  refine (key (B ≫ ι) ((congrArg (· ≫ B ≫ ι) (CategoryTheory.Functor.map_id _ _)).trans
    (Category.id_comp _)) i hi rfl hc).trans ⟨fun h E hE => ?_, fun h T hT => ?_⟩
  · obtain ⟨_, hEc⟩ := hQ E hE
    refine isEquivalenceBetween_pre_of_spaces fun q => ?_
    rw [← cocontinuousMaps_ihom hEc, ← cocontinuousOnValues_ihom hEc]
    exact h ⟨(ihom Δ[q]).obj E, inferInstance⟩ (hQ' E hE q)
  · exact exists_functorSpace_isWeakEquivalence (h _ hT)

end InfinityCat.BarRealization
