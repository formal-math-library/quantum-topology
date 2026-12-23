import Canon.Lemmas.InfinityCat.MarkedDescent.Sections
import Canon.Lemmas.InfinityCat.Straightening.Basic

/-!
# Sections of a base change

For a base change `p` of a coCartesian fibration `q` along `b`, the coCartesian sections of `p`
at a vertex of the parameters are those of `q` over the composite with `b`.

## Main results

* `InfinityCat.MarkedPair.exists_isIso_sectionsAt_of_isPullback`: sections of a base change.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.MarkedPair

variable {M X B B' K T T' : SSet.{u}}

/-- The coCartesian sections of a base change at a vertex are the coCartesian sections over the
composite, compatibly with the families. -/
theorem exists_isIso_sectionsAt_of_isPullback {θ : M ⟶ X} {p : M ⟶ B'} {q : X ⟶ B} {b : B' ⟶ B}
    (sq : IsPullback θ p q b) (hq : IsCoCartesianFibration q) (g : K ⊗ T ⟶ B') (t : T _⦋0⦌)
    (g' : K ⊗ T' ⟶ B) (t' : T' _⦋0⦌) (h : baseAt g' t' = baseAt g t ≫ b) :
    ∃ φ : (sectionsAt p g t : SSet.{u}) ⟶ (sectionsAt q g' t' : SSet.{u}),
      IsIso φ ∧ K ◁ φ ≫ sectionFamily q g' t' = sectionFamily p g t ≫ θ := by
  obtain ⟨φ, hφ⟩ := exists_hom_sectionsAt (q := q) (g := g') (t := t') (sectionFamily p g t ≫ θ)
    (by rw [Category.assoc, sq.w, ← Category.assoc, sectionFamily_comp, h, Category.assoc])
    (fun e y => (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq _).2
      (isCoCartesianEdge_sectionFamily e y))
  have w : sectionFamily q g' t' ≫ q = (fst _ _ ≫ baseAt g t) ≫ b :=
    sectionFamily_comp.trans ((congrArg (fst _ _ ≫ ·) h).trans (Category.assoc _ _ _).symm)
  obtain ⟨ψ, hψ⟩ := exists_hom_sectionsAt (q := p) (g := g) (t := t) (sq.lift _ _ w)
    (sq.lift_snd _ _ _) (fun e y => by
      refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq _).1 ?_
      exact (congrArg (IsCoCartesianEdge q)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift_fst _ _ w) _) _)).mpr
        (isCoCartesianEdge_sectionFamily e y))
  have hψθ : K ◁ ψ ≫ sectionFamily p g t ≫ θ = sectionFamily q g' t' := by
    rw [reassoc_of% hψ, sq.lift_fst]
  refine ⟨φ, ⟨ψ, sectionsAt_hom_ext ?_, sectionsAt_hom_ext ?_⟩, hφ⟩
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hψ, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, sq.lift_fst, hφ]
    · rw [Category.assoc, sq.lift_snd, whiskerLeft_fst_assoc, sectionFamily_comp]
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hφ, hψθ,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]

end InfinityCat.MarkedPair
