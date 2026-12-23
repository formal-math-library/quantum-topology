import Canon.Lemmas.Links3.Proofs.Bordism.ContinuousBordisms
import Canon.Lemmas.Links3.Proofs.HigherBord.StructuredBordisms

/-!
# Families of bordisms with a kind of structure

The proofs put a structure on families of bordisms by means of a presheaf on families of
manifolds. For the tangential structures given by the orthonormal frames of a vector bundle `E`
over `X`, the structured families over a point are the official tuples of disjoint bordisms with an
`(X, E)`-structure. Over a simplex the official families are smooth in the parameter and those of
the proofs are continuous, and the two spaces are weakly equivalent. The comparison keeps the
underlying bordisms.

## Main results

* `Published3.Links.StructuredFamilies.bijective_comparison`: structured families over a point.
* `Published3.Links.StructuredFamilies.isWeakEquivalence_gammaSpace`: the spaces of families.
* `Published3.Links.StructuredFamilies.comparison_forget`: the underlying bordisms.
-/

open CategoryTheory Bundle Opposite HigherBord HigherCat.Bridge Canon.Bordism CobordismLow
open Published3.Links.HigherBord (structuredComparison classFields)
open scoped Simplicial

namespace Published3.Links.StructuredFamilies

variable {n : ℕ} {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- **The space of structured families.** With the orthonormal frames of `E` as structure, the
space of structured families is weakly equivalent, at every level, to the official space of tuples
of disjoint bordisms with an `(X, E)`-structure. -/
theorem isWeakEquivalence_gammaSpace (m : HigherCat.SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((NatTrans.app (F := PBordStrGamma _ E n n) (G := ofGammaSpace
      (StructuredFamily.gammaSpace (tangentialStructure (OrthonormalFrameB n E))))
        (structuredComparison E)) m).app K) :=
  HigherBord.isWeakEquivalence_structuredComparison E m K

/-- Over a point the tuples of structured bordisms are the families of the proofs with fields of
classes of frames. -/
theorem bijective_strToFields {m : ℕ} {k : Fin n → ℕ} :
    Function.Bijective (strToFields (n := n) (E := E) (m := m) (k := k) (a := ⦋0⦌)) := by
  refine ⟨fun p q h => strMembers_injective (funext fun s => ?_), fun σ => ?_⟩
  · let t : Canon.TopologicalSimplex 0 := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
    have h' := congrArg fieldMembers h
    rw [fieldMembers_strToFields, fieldMembers_strToFields] at h'
    rw [ContinuousBordisms.extSimplex_zero_eq s (stdToExt t)]
    exact congrFun h' t
  · let t : Canon.TopologicalSimplex 0 := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
    have hv := (isFieldMemberFamily_fieldMembers σ).comp (ContinuousMap.const (ExtSimplex 0) t)
    obtain ⟨F, hF⟩ := hv.isMemberFamily
    obtain ⟨T, rfl⟩ := ContinuousBordisms.isSmooth_of_point F
    obtain ⟨p, hp⟩ := exists_strMembers_eq hv hF
    refine ⟨p, fieldMembers_injective ?_⟩
    rw [fieldMembers_strToFields, hp]
    exact funext fun s => congrArg (fieldMembers σ)
      ((inferInstance : Subsingleton (stdSimplex ℝ (Fin 1))).elim _ _)

/-- **Structured families over a point.** With the orthonormal frames of `E` as structure they are
the vertices of the official space of tuples of disjoint bordisms with an `(X, E)`-structure. -/
theorem bijective_comparison (m : HigherCat.SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    Function.Bijective (α := (((PBordStrGamma _ E n n).obj m).obj K).obj (op ⦋0⦌))
      (β := StructuredFamily (tangentialStructure (OrthonormalFrameB n E)) m
        (fun i => (K.unop i).len) ⦋0⦌)
      fun p => (((structuredComparison E).app m).app K).app _ p := by
  have h : ∀ p, ((((classFields E (n := n)).app m).app K).app (op ⦋0⦌))
      ((((structuredComparison E).app m).app K).app _ p) = strToFields p := fun p =>
    congrArg (fun f => ((f.app m).app K).app (op ⦋0⦌) p)
      (HigherBord.structuredComparison_comp E (n := n))
  have hc : Function.Bijective (((classFields E (n := n)).app m).app K |>.app (op ⦋0⦌)) :=
    (isIso_iff_bijective _).1 inferInstance
  have hp := bijective_strToFields E (m := m) (k := fun i => (K.unop i).len)
  rw [← show _ = strToFields from funext h] at hp
  exact (hc.of_comp_iff' _).1 hp

/-- **The underlying bordisms.** Forgetting the structure of the proofs is the official map to the
bordisms without a structure. -/
theorem comparison_forget :
    structuredComparison E ≫ Functor.whiskerLeft toCanonGamma (Functor.curry.map
      (StructuredFamily.forget (tangentialStructure (OrthonormalFrameB n E)))) =
        PBordStrGamma.forget _ E n n ≫ ContinuousBordisms.comparison n := by
  let u (S : FamilyPresheaf n) : ofGammaSpace (StructuredFamily.gammaSpace S) ⟶
      ofGammaSpace (Canon.PBord n) :=
    Functor.whiskerLeft toCanonGamma (Functor.curry.map (StructuredFamily.forget S))
  have h : classFields E (n := n) ≫ u _ = u (tangentialStructure (OrthonormalFrameB n E)) := rfl
  show _ ≫ u _ = _
  rw [← h, ← Category.assoc, HigherBord.structuredComparison_comp]
  rfl

end Published3.Links.StructuredFamilies
