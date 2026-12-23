import Canon.InfinityCat.ClassifyingFibration
import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.Lemmas.InfinityCat.CatTransfer.SectionsMap
import Canon.Lemmas.InfinityCat.LeftStraighten.Lifting

/-!
# The sections of a left fibration

Every edge of a left fibration is coCartesian, so a left fibration is a coCartesian fibration all
of whose sections are coCartesian.  Its space of sections is a Kan complex, isomorphic to its
infinity-category of coCartesian sections compatibly with the evaluations (Lurie, *Higher topos
theory*, Proposition 2.4.2.4 and Corollary 3.3.3.4).

## Main results

* `InfinityCat.CatTransfer.isCoCartesianEdge_of_leftFibrations`
* `InfinityCat.CatTransfer.toSectionSpace`, `InfinityCat.CatTransfer.isIso_toSectionSpace`,
  `InfinityCat.CatTransfer.toSectionSpace_eval`
* `InfinityCat.CatTransfer.kanComplex_sectionSpace`,
  `InfinityCat.CatTransfer.isEquivalence_toSectionSpace`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (curry uncurry)
open SSet (yonedaEquiv)

namespace InfinityCat.CatTransfer

variable {K L X : SSet.{u}} {q : X ⟶ K}

/-- Every edge of a left fibration is coCartesian. -/
theorem isCoCartesianEdge_of_leftFibrations (hq : SSet.leftFibrations q) (a : X _⦋1⦌) :
    IsCoCartesianEdge q a := fun n σ₀ τ h₀ _ => by
  have := hq _ (SSet.leftHornInclusions.intro (n := n + 1) 0 Fin.last_pos)
  have sq : CommSq σ₀ Λ[n + 2, 0].ι q τ := ⟨h₀⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- The family of identities is constant at the vertex of the identity. -/
theorem curry_fst_eq_const (K L : SSet.{u}) :
    curry (fst K L) = SSet.const (homVertexEquiv K K (𝟙 K)) := by
  have h : curry (fst K (Δ[0] : SSet.{u})) = SSet.const (homVertexEquiv K K (𝟙 K)) := by
    refine yonedaEquiv.injective ?_
    rfl
  rw [← whiskerLeft_fst K (stdSimplex.isTerminalObj₀.from L), MonoidalClosed.curry_natural_left,
    h, comp_const]

/-- The simplices of the space of sections lie over the identity. -/
theorem sectionSpace_ι_comp (q : X ⟶ K) :
    (sectionSpace q).ι ≫ (ihom K).map q = curry (fst K _) := by
  rw [curry_fst_eq_const]
  ext d ⟨x, hx⟩
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
  exact hf.symm.trans (congrArg (fun r => ((ihom K).obj K).map (Quiver.Hom.op r) _)
    (Subsingleton.elim (α := d.unop ⟶ ⦋0⦌) _ _))

/-- The coCartesian sections are sections. -/
theorem range_toSectionSpace_le (q : X ⟶ K) :
    Subcomplex.range ((coCartesianSections q (fst K (Δ[0] : SSet.{u}))).ι ≫ fst _ _) ≤
      sectionSpace q := by
  rintro d _ ⟨x, rfl⟩
  have h : ((coCartesianSections q (fst K (Δ[0] : SSet.{u}))).ι ≫ fst _ _) ≫ (ihom K).map q =
      SSet.const (homVertexEquiv K K (𝟙 K)) := by
    rw [← curry_fst_eq_const, ← family_comp q, MonoidalClosed.curry_natural_right,
      MonoidalClosed.curry_uncurry]
  exact (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨d.unop.const ⦋0⦌ 0,
    (ConcreteCategory.congr_hom (NatTrans.congr_app h d) x).symm⟩

/-- The comparison of coCartesian sections with sections. -/
noncomputable def toSectionSpace (q : X ⟶ K) : Sections q ⟶ (sectionSpace q : SSet.{u}) :=
  Subcomplex.lift _ (range_toSectionSpace_le q)

/-- The comparison commutes with evaluation. -/
theorem toSectionSpace_eval (q : X ⟶ K) (k : K _⦋0⦌) :
    toSectionSpace q ≫ sectionSpace.eval q k =
      coCartesianSectionsEval q (fst K (Δ[0] : SSet.{u})) k := by
  rw [sectionSpace.eval, coCartesianSectionsEval, comp_lift_const_assoc,
    ← MonoidalClosed.uncurry_natural_left, toSectionSpace, Subcomplex.lift_ι]

/-- The coCartesian sections of a left fibration are all sections. -/
theorem isIso_toSectionSpace (hq : SSet.leftFibrations q) : IsIso (toSectionSpace q) := by
  let back : (sectionSpace q : SSet.{u}) ⟶ Sections q := Subcomplex.lift _
    (range_lift_le_coCartesianSections q (sectionSpace q).ι (sectionSpace_ι_comp q)
      fun _ _ => isCoCartesianEdge_of_leftFibrations hq _)
  refine ⟨back, sections_hom_ext ?_, ?_⟩
  · rw [Category.assoc, Subcomplex.lift_ι_assoc, lift_fst, toSectionSpace, Subcomplex.lift_ι,
      Category.id_comp]
  · rw [← cancel_mono (sectionSpace q).ι, Category.assoc, toSectionSpace, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, lift_fst, Category.id_comp]

/-- The range condition for maps over the base as coCartesian sections. -/
theorem range_mapOver_le (hq : SSet.leftFibrations q) :
    Subcomplex.range (lift (curry (mapOver.ev (𝟙 K) q))
      (stdSimplex.isTerminalObj₀.from (mapOver (𝟙 K) q))) ≤
      coCartesianSections q (fst K (Δ[0] : SSet.{u})) :=
  range_lift_le_coCartesianSections q _ (by
    rw [← MonoidalClosed.curry_natural_right, mapOver.ev_comp, Category.comp_id])
    fun _ _ => isCoCartesianEdge_of_leftFibrations hq _

/-- The coCartesian sections of a left fibration are the maps over the base. -/
theorem isIso_curry_family (hq : SSet.leftFibrations q) :
    IsIso (mapOver.curry (𝟙 K) q (family q) (by rw [family_comp, Category.comp_id])) := by
  refine ⟨Subcomplex.lift _ (range_mapOver_le hq), sections_hom_ext ?_,
    mapOver.hom_ext (𝟙 K) q ?_⟩
  · rw [Category.assoc, Subcomplex.lift_ι_assoc, lift_fst, Category.id_comp,
      ← MonoidalClosed.curry_natural_left, mapOver.whiskerLeft_curry_ev,
      MonoidalClosed.curry_uncurry]
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, ← MonoidalClosed.uncurry_natural_left,
      Subcomplex.lift_ι_assoc, lift_fst, MonoidalClosed.uncurry_curry]

/-- The coCartesian sections of a left fibration form a Kan complex. -/
theorem kanComplex_sections (hq : SSet.leftFibrations q) : KanComplex (Sections q) :=
  have := hq.kanComplex_mapOver (𝟙 K)
  have := isIso_curry_family hq
  HigherCat.kanComplex_of_isIso (mapOver.curry (𝟙 K) q (family q) _)

/-- The space of sections of a left fibration is a Kan complex. -/
theorem kanComplex_sectionSpace (hq : SSet.leftFibrations q) :
    KanComplex (sectionSpace q : SSet.{u}) :=
  have := kanComplex_sections hq
  have := isIso_toSectionSpace hq
  HigherCat.kanComplex_of_isIso (inv (toSectionSpace q))

/-- The comparison of the coCartesian sections of a left fibration with its sections is an
equivalence. -/
theorem isEquivalence_toSectionSpace (hq : SSet.leftFibrations q) :
    IsEquivalence (toSectionSpace q) :=
  have := kanComplex_sections hq
  have := kanComplex_sectionSpace hq
  have := isIso_toSectionSpace hq
  isEquivalence_of_isIso _

end InfinityCat.CatTransfer
