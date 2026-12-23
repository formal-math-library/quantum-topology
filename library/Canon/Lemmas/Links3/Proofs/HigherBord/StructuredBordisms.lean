import Canon.CobordismLow.Structured.Proofs.Continuous.Comparison

/-!
# Bordisms with a tangential structure

The proofs describe a tangential structure by a space `P` with an action of the orthogonal group,
the official notion by a vector bundle `E` of rank `n` over a space `X`. If `P` is the space of
orthonormal frames of `E`, the two spaces of structured bordisms are levelwise weakly equivalent:
restriction to topological simplices turns an isomorphism of the tangent spaces with the fibres of
`E` into the classes of the pairs of corresponding frames. Other spaces `P`, on which the group need
not act freely, have no official counterpart.

## Main definitions

* `Published3.Links.HigherBord.structuredComparison E`: the map from the official bordisms with an
  `(X, E)`-structure to the structured bordisms of the proofs.

## Main results

* `Published3.Links.HigherBord.isWeakEquivalence_structuredComparison`: it is a weak equivalence at
  every level.
* `Published3.Links.HigherBord.cls_structuredComparison`: its value at a point.
-/

open CategoryTheory Bundle HigherBord HigherCat.Bridge Canon.Bordism CobordismLow

namespace Published3.Links.HigherBord

variable {n : ℕ} {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The fields of classes of a structured bordism of the proofs, natural in the intervals and the
pointed sets. -/
noncomputable def classFields :
    ofGammaSpace (Canon.PBordStructured n (OrthonormalFrameB n E)) ⟶ ofGammaSpace
      (StructuredFamily.gammaSpace
        (fieldStructure (structureClassType n (OrthonormalFrameB n E)))) :=
  Functor.whiskerLeft toCanonGamma (Functor.curry.map (ofTangentialStructure n _))

instance : IsIso (classFields E (n := n)) :=
  have := isIso_ofTangentialStructure (n := n) (P := OrthonormalFrameB n E)
  inferInstanceAs (IsIso (Functor.whiskerLeft toCanonGamma
    (Functor.curry.map (ofTangentialStructure n (OrthonormalFrameB n E)))))

/-- Restriction to topological simplices, from the official bordisms with an `(X, E)`-structure to
the bordisms of the proofs structured by the orthonormal frames of `E`. -/
noncomputable def structuredComparison :
    PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n ⟶
      ofGammaSpace (Canon.PBordStructured n (OrthonormalFrameB n E)) :=
  strComparison E ≫ inv (classFields E)

/-- The fields of classes of the comparison are those of the tuple of structured bordisms. -/
theorem structuredComparison_comp :
    structuredComparison E (n := n) ≫ classFields E = strComparison E := by
  simp [structuredComparison]

/-- **Structured bordisms.** The official bordisms with an `(X, E)`-structure and the bordisms of
the proofs structured by the orthonormal frames of `E` are weakly equivalent at every level. -/
theorem isWeakEquivalence_structuredComparison (m : HigherCat.SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((structuredComparison E).app m).app K) :=
  (isWeakEquivalence_iff _).1 ((isWeakEquivalence_strRestrict m K).comp
    (Canon.IsWeakEquivalence.of_isIso (((inv (classFields E)).app m).app K)))

/-- **The structure at a point.** Let a tuple of official structured bordisms send the vectors `v`
of a basis of the tangent space at a point to an orthonormal frame `u` of `E`. Then the structure of
the proofs at this point is the class of the pair of `u` and `v`. -/
theorem cls_structuredComparison {m : HigherCat.SegalGamma} {K : (Fin n → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    (p : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj m).obj K).obj L)
    (τ : StructuredFamily (tangentialStructure (OrthonormalFrameB n E)) m
      (fun i => (K.unop i).len) L.unop)
    (hτ : (((structuredComparison E).app m).app K).app L p = τ) (q : τ.family.total)
    {x : OrthonormalFrameB n E × (Fin n → Ambient n)}
    (hx : IsRepAt (n := n) (l := L.unop.len) p (q.1.1, stdToExt q.1.2) x) :
    (τ.str : TangentialStructure _ _).cls q = Quotient.mk _ x := by
  have h : (⟨τ.family, (τ.str : TangentialStructure _ _).toTangentField⟩ :
      StructuredFamily (fieldStructure (structureClassType n (OrthonormalFrameB n E))) _ _ _) =
        strToFields (a := L.unop) p := by
    rw [← hτ]
    exact congrArg (fun f => ((f.app m).app K).app L p) (structuredComparison_comp E)
  have hq : q.1 ∈ (strToFields (a := L.unop) p).family.total := h ▸ q.2
  exact (StructuredFamily.value_congr h q.2 hq).trans (classAt_eq_of_isRepAt _ hx)

end Published3.Links.HigherBord
