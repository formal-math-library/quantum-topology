import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.SectionColimitFull

/-!
# Colimits of coCartesian sections

For a coCartesian fibration whose transports keep colimit cocones of a shape, the coCartesian
sections over a fixed map have colimits of that shape, computed vertex by vertex: they are the
sections that send every edge to a coCartesian edge.  So the projection of a totalisation of
colimit-preserving functors to each of its terms preserves colimits.

## Main results

* `InfinityCat.fullSectionsIsoCoCartesianSections`: sections with all edges coCartesian.
* `InfinityCat.coCartesianSections_colimits`: existence and preservation by evaluation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open relativeCones

/-- The curried constant family is the constant one. -/
theorem curry_fst_app {K S : SSet.{u}} (u : K ⟶ S) {Δ : SimplexCategoryᵒᵖ}
    (d : (Δ[0] : SSet.{u}).obj Δ) :
    (MonoidalClosed.curry (fst K Δ[0] ≫ u)).app Δ d =
      ((ihom K).obj S).map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op (homVertexEquiv K S u) := by
  have hz : (MonoidalClosed.curry (fst K Δ[0] ≫ u)).app _ (stdSimplex.obj₀Equiv.symm 0) =
      homVertexEquiv K S u := by
    apply (homVertexEquiv K S).symm.injective
    rw [Equiv.symm_apply_apply, homVertexEquiv_symm_app_eq_lift_comp_uncurry,
      MonoidalClosed.uncurry_curry, lift_fst_assoc, Category.id_comp]
  rw [← hz, ← NatTrans.naturality_apply]
  exact congrArg _ (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)

variable {P X S L : SSet.{u}} [Quasicategory S] {q : X ⟶ S} {M : P ⟶ S} {g : P ⊗ Δ[0] ⟶ S}

omit [Quasicategory S] in
/-- The sections that send all edges to coCartesian edges, as coCartesian sections over a
point. -/
noncomputable def fullSectionsIsoCoCartesianSections (q : X ⟶ S) (M : P ⟶ S) :
    (fullSections q M {s | ∀ e : P _⦋1⦌,
        IsCoCartesianEdge q (((homVertexEquiv P X).symm s).app _ e)} : SSet.{u}) ≅
      (coCartesianSections q (fst P Δ[0] ≫ M) : SSet.{u}) :=
  let C : Set (((ihom P).obj X) _⦋0⦌) :=
    {s | ∀ e : P _⦋1⦌, IsCoCartesianEdge q (((homVertexEquiv P X).symm s).app _ e)}
  { hom := Subcomplex.lift
      (lift (fullSections q M C).ι (stdSimplex.isTerminalObj₀.from _)) (by
        rintro Δ _ ⟨x, rfl⟩
        refine ⟨?_, x.2.2⟩
        obtain ⟨d, hd⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 x.2.1
        refine Eq.trans ?_ (curry_fst_app M _).symm
        exact hd.symm.trans (congrArg (fun d : Δ.unop ⟶ ⦋0⦌ => ((ihom P).obj S).map d.op
          (homVertexEquiv P S M)) (Subsingleton.elim d _)))
    inv := Subcomplex.lift ((coCartesianSections q _).ι ≫ fst _ _) (by
      rintro Δ _ ⟨x, rfl⟩
      refine ⟨(Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, ?_⟩, x.2.2⟩
      exact ((x.2.1).trans (curry_fst_app M _)).symm)
    hom_inv_id := by
      ext Δ x
      rfl
    inv_hom_id := by
      ext Δ x
      exact Subtype.ext (Prod.ext rfl
        (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)) }

omit [Quasicategory S] in
/-- The isomorphism with the coCartesian sections keeps the values. -/
theorem fullSectionsValue_eq_iso_hom_comp (q : X ⟶ S) (M : P ⟶ S) (k : P _⦋0⦌)
    {F : (coCartesianSections q (fst P Δ[0] ≫ M) : SSet.{u}) ⟶
      (fibre q (M.app _ k) : SSet.{u})}
    (hF : F ≫ (fibre q (M.app _ k)).ι = coCartesianSectionsEval q _ k) :
    fullSectionsValue q M _ k = (fullSectionsIsoCoCartesianSections q M).hom ≫ F := by
  rw [← cancel_mono (fibre q (M.app _ k)).ι, Category.assoc (fullSectionsIsoCoCartesianSections
    q M).hom, hF]
  ext Δ x
  rfl

/-- **Colimits of coCartesian sections** exist and evaluations preserve them, if transports
keep colimit cocones. -/
theorem coCartesianSections_colimits (hq : IsCoCartesianFibration q) (hg : g = fst _ _ ≫ M)
    (hT : ∀ c : Δ[1] ⟶ relativeCones q L, IsCoCartesianPath c →
      IsColimitInFibre (c.app _ (stdSimplex.obj₀Equiv.symm 0)) →
      IsColimitInFibre (c.app _ (stdSimplex.obj₀Equiv.symm 1)))
    (hw : ∀ w : (relativeDiagrams q L) _⦋0⦌,
      ∃ z, (toDiagrams q L).app _ z = w ∧ IsColimitInFibre z) :
    HasColimitsOfShape L (coCartesianSections q g : SSet.{u}) ∧
      ∀ (k : P _⦋0⦌) (F : (coCartesianSections q g : SSet.{u}) ⟶
        (fibre q (M.app _ k) : SSet.{u})),
        F ≫ (fibre q (M.app _ k)).ι = coCartesianSectionsEval q g k →
          PreservesColimitsOfShape L F := by
  subst hg
  let C : Set (((ihom P).obj X) _⦋0⦌) :=
    {s | ∀ e : P _⦋1⦌, IsCoCartesianEdge q (((homVertexEquiv P X).symm s).app _ e)}
  let φ := fullSectionsIsoCoCartesianSections q M
  have hC : ∀ v ∈ (sections q M).obj (op ⦋0⦌), (v ∈ C ↔ ∀ e ∈ (Set.univ : Set (P _⦋1⦌)),
      IsCoCartesianEdge q (((homVertexEquiv P X).symm v).app _ e)) := fun v _ =>
    ⟨fun h e _ => h e, fun h e => h e trivial⟩
  refine ⟨HasColimitsOfShape.of_iso φ fun d => ?_, fun k F hF => ?_⟩
  · obtain ⟨h, x, hd, hh, -⟩ := exists_isColimitCocone_fullSections hq hT hw hC d
    exact ⟨h, x, hd, hh⟩
  · have e : F = φ.inv ≫ fullSectionsValue q M C k ≫ (Iso.refl _).hom := by
      rw [Iso.refl_hom, Category.comp_id, fullSectionsValue_eq_iso_hom_comp q M k hF,
        Iso.inv_hom_id_assoc]
    rw [e]
    exact (preservesColimitsOfShape_fullSectionsValue hq hT hw hC k).iso_comp_iso φ.symm
      (Iso.refl _)

end InfinityCat
