import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.IntervalImage
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.ThroughImage
import Canon.Lemmas.SatakeTheory.Tori.Scalars.FullTransports

/-!
# Algebras for a Cartesian structure over `Δⁿ`

Let `ϖ : Y ⟶ X` be a Cartesian structure on the `Δⁿ`-monoidal infinity-category `q`.  The values of
an algebra in `q`, a section that sends inert edges to coCartesian edges, form a monoid diagram
in `X`, and algebras are determined by these up to equivalence (Lurie, *Higher algebra*,
Proposition 2.4.2.5, for the `n`-fold simplex category).

## Main results

* `InfinityCat.IsCartesianFamily.isMonoidDiagram_comp`: the values of an algebra;
* `InfinityCat.IsCartesianFamily.exists_section`: every monoid diagram comes from an algebra;
* `InfinityCat.IsCartesianFamily.areNaturallyEquivalentOver`: algebras with equivalent values are
  equivalent.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  SatakeTheory
open MonoidalClosed (curry uncurry)

noncomputable section

namespace InfinityCat

open InertArrow

variable {n : ℕ} {Y X : SSet.{u}} {q : Y ⟶ nerve (DeltaN.{u} n)ᵒᵖ} {ϖ : Y ⟶ X}

/-- Maps to a coCartesian fibration are equivalent if their composites with a fibrewise fully
faithful map are. -/
theorem areNaturallyEquivalentOver_of_fibrewise {K B F S : SSet.{u}} [Quasicategory S] {p : B ⟶ S}
    {r : F ⟶ S} {b : B ⟶ F} (hbp : b ≫ r = p) (hr : IsCoCartesianFibration r)
    (hp : IsCoCartesianFibration p)
    (hb : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge r (b.app _ e))
    (hff : ∀ s, IsFullyFaithful (fibreMap b hbp s)) {f g : K ⟶ B}
    (h : AreNaturallyEquivalentOver r (f ≫ b) (g ≫ b)) : AreNaturallyEquivalentOver p f g := by
  obtain ⟨b', hb', hbe⟩ := Tori.exists_isEquivalence_fibrewiseImage hbp hr hp hb hff
  have hr' := isCoCartesianFibration_fullSubfamily hr
    (isPushforwardClosed_fibrewiseImage hr (hbp ▸ hp) (hbp ▸ hb))
  have := hp.1
  have := hr.1
  have := hr'.1
  have hi := isIsofibration_of_isCoCartesianFibration hp
  obtain ⟨G, hG, -, hbG⟩ := LanglandsSpectral.exists_strict_isEquivalenceOver
    (q := (fullSubcomplex F (fibrewiseImage r b)).ι ≫ r) hi hi (Category.comp_id p)
      (Category.comp_id _) hbe ((Category.assoc _ _ _).symm.trans ((hb' =≫ r).trans hbp))
  have h' : AreNaturallyEquivalentOver ((fullSubcomplex F (fibrewiseImage r b)).ι ≫ r) (f ≫ b')
      (g ≫ b') := by
    refine areNaturallyEquivalentOver_fullSubfamily ?_
    rwa [Category.assoc, Category.assoc, hb']
  have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_right (r := p) G hG h'
  have h₂ (k : K ⟶ B) := CatTransfer.areNaturallyEquivalentOver_comp_left k hbG
  simp only [Category.comp_id, ← Category.assoc] at h₂
  exact CatTransfer.areNaturallyEquivalentOver_trans hp
    (CatTransfer.areNaturallyEquivalentOver_symm hp (h₂ f))
      (CatTransfer.areNaturallyEquivalentOver_trans hp h₁ (h₂ g))

/-- The diagram on the intervals of `I` that a diagram on `Δⁿ` restricts to. -/
theorem fibreMap_ofDiagram (M : nerve (DeltaN.{u} n)ᵒᵖ ⟶ X) (I : Fin n → SimplexCategory) :
    fibreMap (ofDiagram M) (ofValues_comp _) (nerveEquiv.symm (op (DeltaN.of I))) =
      curry (fst _ _ ≫ nerveMap (Functor.Fiber.fiberInclusion ⋙ target n) ≫ M) ≫
        (SectionFamily.fiberFunctors X (source n) (op (DeltaN.of I))).inv := by
  rw [Iso.eq_comp_inv]
  exact SectionFamily.fibreMap_lift_fiberFunctors _

/-- A monoid diagram restricts to product diagrams on the intervals. -/
theorem IsMonoidDiagram.isProductDiagram {M : nerve (DeltaN.{u} n)ᵒᵖ ⟶ X} (hM : IsMonoidDiagram M)
    (I : Fin n → SimplexCategory) :
    IsProductDiagram (cell I) (nerveMap (Functor.Fiber.fiberInclusion ⋙ target n) ≫ M) :=
  SendsCellsToProducts.isProductDiagram hM.sendsCellsToProducts (Category.comp_id _) fun _ =>
    isCoCartesianEdge_id _

/-- The values at the whole intervals are the values. -/
theorem areNaturallyEquivalent_values_evalWhole (hq : IsCoCartesianFibration q) :
    AreNaturallyEquivalent ϖ (values hq ϖ ≫ evalWhole n X) := by
  rw [values_evalWhole, ← Category.assoc]
  exact Category.id_comp ϖ ▸
    (areNaturallyEquivalentOver_toPairs_push hq).areNaturallyEquivalent.comp_right ϖ

variable [Quasicategory X]

/-- The functors from the intervals form a coCartesian fibration. -/
theorem isCoCartesianFibration_functorsProj : IsCoCartesianFibration (functorsProj n X) :=
  SectionFamily.isCoCartesianFibration_proj (isCoCartesianFibration_snd _ _)

/-- The restrictions of a monoid diagram to intervals come from objects of `Y`. -/
theorem IsCartesianFamily.ofDiagram_mem_fibrewiseImage (h : IsCartesianFamily q ϖ)
    (hq : IsCoCartesianFibration q) {M : nerve (DeltaN.{u} n)ᵒᵖ ⟶ X} (hM : IsMonoidDiagram M) (x) :
    (ofDiagram M).app _ x ∈ fibrewiseImage (functorsProj n X) (values hq ϖ) := by
  obtain ⟨⟨⟨I⟩⟩, rfl⟩ := nerveEquiv.symm.surjective x
  let y : (fibre (𝟙 (nerve (DeltaN.{u} n)ᵒᵖ)) (nerveEquiv.symm (op (DeltaN.of I))) : SSet.{u})
      _⦋0⦌ := ⟨nerveEquiv.symm (op (DeltaN.of I)), (vertex_mem_fibre_iff _ _ _).2 rfl⟩
  have hy : IsProductDiagram (cell I) (homOfVertex ((curry (fst (nerve (Intervals.{u} I)) _ ≫
      nerveMap (Functor.Fiber.fiberInclusion ⋙ target n) ≫ M)).app _ y)) := by
    rw [homOfVertex_curry_app, lift_fst_assoc, Category.id_comp]
    exact hM.isProductDiagram I
  exact (congrArg (fun f => (f.app (op ⦋0⦌) y).1 ∈ fibrewiseImage (functorsProj n X)
    (values hq ϖ)) (fibreMap_ofDiagram M I)).mpr (h.mem_fibrewiseImage hq I ⟨_,
      (vertex_mem_fullSubcomplex_iff _).2 hy⟩)

namespace IsCartesianFamily

variable (h : IsCartesianFamily q ϖ)

include h

/-- Every monoid diagram is, up to equivalence, that of the values of an algebra. -/
theorem exists_section {M : nerve (DeltaN.{u} n)ᵒᵖ ⟶ X} (hM : IsMonoidDiagram M) :
    ∃ A : nerve (DeltaN.{u} n)ᵒᵖ ⟶ Y, A ≫ q = 𝟙 _ ∧
      (∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge q (A.app _ e)) ∧
        AreNaturallyEquivalent (A ≫ ϖ) M := by
  have hq := h.isDeltaMonoidal.isCoCartesianFibration
  obtain ⟨A, hA, hAM, hA'⟩ := Tori.exists_map_through_fibrewiseImage (a := ofDiagram M)
    (ofValues_comp _) isCoCartesianFibration_functorsProj hq (fun _ => isCoCartesianEdge_values h)
    (h.isFullyFaithful_fibreMap_values hq) (r := q) (r' := functorsProj n X) (ρ := 𝟙 _)
    (isIsofibration_of_isCoCartesianFibration hq) (ofValues_comp _) (Category.comp_id _)
    (h.ofDiagram_mem_fibrewiseImage hq hM)
  refine ⟨A, hA, fun e he => hA' e (isCoCartesianEdge_ofDiagram M he), ?_⟩
  have h₁ := (areNaturallyEquivalent_values_evalWhole (ϖ := ϖ) hq).comp_left A
  have h₂ := hAM.areNaturallyEquivalent.comp_right (evalWhole n X)
  rw [Category.assoc, ofDiagram_evalWhole] at h₂
  exact h₁.trans h₂

/-- Algebras with equivalent values are equivalent. -/
theorem areNaturallyEquivalentOver {A A' : nerve (DeltaN.{u} n)ᵒᵖ ⟶ Y} (hA : A ≫ q = 𝟙 _)
    (hA' : ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge q (A.app _ e)) (hB : A' ≫ q = 𝟙 _)
    (hB' : ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge q (A'.app _ e))
    (hAB : AreNaturallyEquivalent (A ≫ ϖ) (A' ≫ ϖ)) : AreNaturallyEquivalentOver q A A' := by
  have hq := h.isDeltaMonoidal.isCoCartesianFibration
  have hf := isCoCartesianFibration_functorsProj (n := n) (X := X)
  refine areNaturallyEquivalentOver_of_fibrewise (ofValues_comp _) hf hq
    (fun _ => isCoCartesianEdge_values h) (h.isFullyFaithful_fibreMap_values hq) ?_
  exact CatTransfer.areNaturallyEquivalentOver_trans hf
    (areNaturallyEquivalentOver_comp_values hA hA' hq)
    (CatTransfer.areNaturallyEquivalentOver_trans hf (areNaturallyEquivalentOver_ofValues
      ((hAB.comp_left (nerveMap (target n))).comp_left _))
      (CatTransfer.areNaturallyEquivalentOver_symm hf
        (areNaturallyEquivalentOver_comp_values hB hB' hq)))

omit [Quasicategory X] in
/-- The values of an algebra form a monoid diagram. -/
theorem isMonoidDiagram_comp {A : nerve (DeltaN.{u} n)ᵒᵖ ⟶ Y} (hA : A ≫ q = 𝟙 _)
    (hA' : ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge q (A.app _ e)) :
    IsMonoidDiagram (A ≫ ϖ) := fun I =>
  h.sendsCellsToProducts (fun c => (NDelta.cellEdge I c).map A)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hA _) _)
    (fun _ => ConcreteCategory.congr_hom (NatTrans.congr_app hA _) _)
    fun c => hA' _ (DeltaN.isInert_cellHom I c)

end IsCartesianFamily

end InfinityCat

end
