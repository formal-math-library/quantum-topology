import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.LanglandsSpectral.SL.AlgebrasInSections

/-!
# The algebras over one semifree algebra

The algebras of the family over one semifree algebra are the commutative algebras in the
symmetric monoidal infinity-category of its modules, strictly and with matching underlying
modules (Lurie, *Higher algebra*, Definition 2.1.3.1).

## Main definitions and results

* `LanglandsSpectral.algebraFamilyFibreIso`: the isomorphism.
* `LanglandsSpectral.algebraFamilyFibreIso_forget`: it keeps underlying modules.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k]

section

variable (R : (DGAlgebra k) _⦋0⦌)

/-- The tuples of the commutative algebras in the modules over an algebra. -/
abbrev commutativeAlgebraTuples :
    NFin.{u + 1} ⊗ commutativeAlgebras (modProj R) ⟶ (Mod R : SSet.{u + 1}) :=
  MonoidalClosed.uncurry (operadAlgebras (𝟙 NFin.{u + 1}) (modProj R)).ι

/-- The tuples lie over their positions. -/
theorem commutativeAlgebraTuples_comp :
    commutativeAlgebraTuples R ≫ modProj R = fst _ _ := by
  have h := uncurry_sections_comp (π := modProj R) (u := 𝟙 NFin.{u + 1})
    (Subcomplex.homOfLE (inf_le_left : operadAlgebras (𝟙 NFin.{u + 1}) _ ≤ sections _ _))
  rw [Category.comp_id] at h
  exact h

variable [Algebra ℚ k]

/-- A commutative algebra in the modules over an algebra is one of the family over it. -/
theorem exists_fibre_of_commutativeAlgebras :
    ∃ h : commutativeAlgebras (modProj R) ⟶ (fibre (algebraFamilyProj k) R : SSet.{u + 1}),
      NFin.{u + 1} ◁ (h ≫ (fibre (algebraFamilyProj k) R).ι) ≫ algebraTuples k =
        commutativeAlgebraTuples R ≫ (Mod R).ι := by
  obtain ⟨h, h₁, h₂⟩ := exists_hom_algebraFamily (commutativeAlgebraTuples R ≫ (Mod R).ι)
    (SSet.const R) (by
      rw [Category.assoc, (Prestack.isPullback_mod R).w, reassoc_of% commutativeAlgebraTuples_comp]
      ext d x <;> rfl) fun y e he => by
    have hy := (vertex_mem_fullSubcomplex_iff _).1 y.2.2
    have hc := (hy.2 e ⟨he, isCoCartesianEdge_id e⟩).2
    rw [show y.1 = (operadAlgebras (𝟙 NFin.{u + 1}) _).ι.app _ y from rfl,
      homVertexEquiv_symm_app_eq_lift_comp_uncurry, NatTrans.comp_app_apply] at hc
    refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback
      (isCoCartesianFibration_moduleFamilyProj k) (Prestack.isPullback_mod R) _).2 ?_
    exact cast (congrArg (fun z => IsCoCartesianEdge _
      ((commutativeAlgebraTuples R).app _ (e, z))) (const_app_one y e)) hc
  exact ⟨Subcomplex.lift h (range_le_fibre _ _ _ h₂), by rw [Subcomplex.lift_ι, h₁]⟩

/-- An algebra of the family over an algebra is a commutative algebra in its modules. -/
theorem exists_commutativeAlgebras_of_fibre :
    ∃ g : (fibre (algebraFamilyProj k) R : SSet.{u + 1}) ⟶ commutativeAlgebras (modProj R),
      NFin.{u + 1} ◁ g ≫ commutativeAlgebraTuples R ≫ (Mod R).ι =
        NFin.{u + 1} ◁ (fibre (algebraFamilyProj k) R).ι ≫ algebraTuples k := by
  let G := NFin.{u + 1} ◁ (fibre (algebraFamilyProj k) R).ι ≫ algebraTuples k
  have hG : G ≫ moduleFamilyProj k = fst _ _ ≫ lift (SSet.const R) (𝟙 NFin.{u + 1}) := by
    rw [Category.assoc, algebraTuples_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
      fibre_ι_comp]
    ext d x <;> rfl
  let G' := (Prestack.isPullback_mod R).lift G (fst _ _) hG
  have hG₁ : G' ≫ (Mod R).ι = G := (Prestack.isPullback_mod R).lift_fst _ _ _
  obtain ⟨g, hg⟩ : ∃ g : (fibre (algebraFamilyProj k) R : SSet.{u + 1}) ⟶
      commutativeAlgebras (modProj R),
      MonoidalClosed.uncurry (g ≫ (operadAlgebras (𝟙 NFin.{u + 1}) (modProj R)).ι) = G' :=
    exists_hom_sectionsWith (π := modProj R) (m := 𝟙 NFin.{u + 1})
      (P := IsOperadMap (𝟙 _) (modProj R)) G'
      (by rw [(Prestack.isPullback_mod R).lift_snd, Category.comp_id]) fun y => by
      have hP : G' ≫ modProj R = fst _ _ := (Prestack.isPullback_mod R).lift_snd _ _ _
      refine ⟨by rw [Category.assoc, hP, lift_fst], fun e he => ?_⟩
      have e₀ : (lift (𝟙 NFin.{u + 1}) (SSet.const y) ≫ G').app _ e =
          G'.app _ (e, (fibre (algebraFamilyProj k) R : SSet.{u + 1}).σ 0 y) :=
        congrArg (fun z => G'.app _ (e, z)) (const_app_one y e)
      rw [e₀]
      refine ⟨cast (congrArg NFin.IsInertEdge ?_) he.1, ?_⟩
      · exact (congrArg (fun φ : _ ⟶ NFin.{u + 1} =>
          φ.app _ (e, (fibre (algebraFamilyProj k) R : SSet.{u + 1}).σ 0 y)) hP).symm
      · refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback
          (isCoCartesianFibration_moduleFamilyProj k) (Prestack.isPullback_mod R) _).1 ?_
        refine (congrArg (IsCoCartesianEdge _) (congrArg (fun φ : _ ⟶ moduleFamily k =>
          φ.app _ (e, (fibre (algebraFamilyProj k) R : SSet.{u + 1}).σ 0 y)) hG₁)).mpr ?_
        exact cast (congrArg (fun z => IsCoCartesianEdge _ ((algebraTuples k).app _ (e, z)))
          (σ_naturality_apply (fibre (algebraFamilyProj k) R).ι 0 y).symm)
          (isCoCartesianEdge_algebraTuples he.1 _)
  refine ⟨g, ?_⟩
  rw [← Category.assoc, commutativeAlgebraTuples, ← MonoidalClosed.uncurry_natural_left g, hg, hG₁]

omit [Algebra ℚ k] in
/-- Maps to the commutative algebras in modules are determined by their tuples. -/
theorem commutativeAlgebras_mod_hom_ext {L : SSet.{u + 1}}
    {g g' : L ⟶ commutativeAlgebras (modProj R)}
    (e : NFin.{u + 1} ◁ g ≫ commutativeAlgebraTuples R ≫ (Mod R).ι =
      NFin.{u + 1} ◁ g' ≫ commutativeAlgebraTuples R ≫ (Mod R).ι) : g = g' := by
  refine (cancel_mono (operadAlgebras (𝟙 NFin.{u + 1}) (modProj R)).ι).1
    (MonoidalClosed.uncurry_injective ((cancel_mono (Mod R).ι).1 ?_))
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left, Category.assoc,
    Category.assoc]
  exact e

omit [Algebra ℚ k] in
/-- Maps to the algebras of the family over one algebra are determined by their tuples. -/
theorem algebraFamilyFibre_hom_ext {L : SSet.{u + 1}}
    {g g' : L ⟶ (fibre (algebraFamilyProj k) R : SSet.{u + 1})}
    (e : NFin.{u + 1} ◁ (g ≫ (fibre (algebraFamilyProj k) R).ι) ≫ algebraTuples k =
      NFin.{u + 1} ◁ (g' ≫ (fibre (algebraFamilyProj k) R).ι) ≫ algebraTuples k) : g = g' := by
  refine (cancel_mono (fibre (algebraFamilyProj k) R).ι).1 (algebraFamily_hom_ext e ?_)
  rw [Category.assoc, Category.assoc, fibre_ι_comp, comp_const, comp_const]

/-- **The algebras of the family over an algebra are the commutative algebras in its modules.** -/
def algebraFamilyFibreIso :
    (fibre (algebraFamilyProj k) R : SSet.{u + 1}) ≅ commutativeAlgebras (modProj R) where
  hom := (exists_commutativeAlgebras_of_fibre R).choose
  inv := (exists_fibre_of_commutativeAlgebras R).choose
  hom_inv_id := algebraFamilyFibre_hom_ext R (by
    rw [Category.assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      (exists_fibre_of_commutativeAlgebras R).choose_spec,
      (exists_commutativeAlgebras_of_fibre R).choose_spec, Category.id_comp])
  inv_hom_id := commutativeAlgebras_mod_hom_ext R (by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      (exists_commutativeAlgebras_of_fibre R).choose_spec,
      ← MonoidalCategory.whiskerLeft_comp_assoc,
      (exists_fibre_of_commutativeAlgebras R).choose_spec, MonoidalCategory.whiskerLeft_id,
      Category.id_comp])

/-- The isomorphism keeps tuples. -/
theorem algebraFamilyFibreIso_tuples :
    NFin.{u + 1} ◁ (algebraFamilyFibreIso R).hom ≫ commutativeAlgebraTuples R ≫ (Mod R).ι =
      NFin.{u + 1} ◁ (fibre (algebraFamilyProj k) R).ι ≫ algebraTuples k :=
  (exists_commutativeAlgebras_of_fibre R).choose_spec

/-- **The isomorphism keeps underlying modules.** -/
theorem algebraFamilyFibreIso_forget :
    (algebraFamilyFibreIso R).hom ≫ commutativeAlgebraForget (modProj R) ≫
        (underlying (modProj R)).ι ≫ (Mod R).ι =
      (fibre (algebraFamilyProj k) R).ι ≫ algebraFamilyForget k := by
  have h := congrArg (lift (SSet.const (NFin.pt.{u + 1} 1)) (𝟙 _) ≫ ·)
    (algebraFamilyFibreIso_tuples R)
  refine Eq.trans ?_ (h.trans ?_)
  · ext d x
    rfl
  · rw [algebraFamilyForget, evalVertex]
    ext d x
    rfl

end

end LanglandsSpectral

end
