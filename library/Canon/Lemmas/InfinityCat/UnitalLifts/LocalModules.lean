import Canon.Lemmas.InfinityCat.UnitalLifts.Classification
import Canon.Lemmas.InfinityCat.UnitalLifts.LocalFibration

/-!
# Modules over an idempotent algebra

Let `A` be a commutative algebra whose unit `e : 1 ⟶ A` makes `A` idempotent.  The values of `A`
are local tuples, its unit is coCartesian among them and the underlying object of every module is
local.  So forgetting the action is a trivial fibration onto the local objects: it is fully
faithful and its essential image is the full subcategory of local objects.

See more: Lurie, *Higher algebra*, Proposition 4.8.2.10.

## Main results

* `InfinityCat.Operators.isFullyFaithful_moduleForget_of_idempotent`: forgetting the action is
  fully faithful, with essential image the local objects.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

namespace Operators

variable {C : SymmetricMonoidalInfinityCategory.{u}}
  {A : (operadAlgebras (𝟙 NFin.{u}) C.proj : SSet.{u}) _⦋0⦌}

/-- The values of an idempotent algebra are local tuples. -/
theorem algebraSection_mem_localTuples (hA : IsIdempotentObject (algebraUnitHom C A))
    (z : NFin.{u} _⦋0⦌) :
    (algebraSection C.proj A).app _ z ∈ localTuples C (algebraUnitHom C A) := by
  have hF := isOperadMap_algebraSection C.proj A
  have hp : ∀ {k : ℕ} (y : NFin.{u} _⦋k⦌),
      C.proj.app _ ((algebraSection C.proj A).app _ y) = y := fun y =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hF.1 _) y
  obtain ⟨n, rfl⟩ : ∃ n, z = NFin.pt n :=
    ⟨(nerveEquiv z).card, (nerveEquiv.symm_apply_apply _).symm⟩
  refine mem_localTuples_of_projections (hp _) fun i =>
    ⟨(algebraSection C.proj A).app _ (NFin.rho n i).edge, ?_, hp _,
      (hF.2 _ ⟨NFin.isInertEdge_rho n i, isCoCartesianEdge_id _⟩).2, ?_⟩
  · rw [← δ_naturality_apply, (NFin.rho n i).src_eq]
  · rw [← δ_naturality_apply, (NFin.rho n i).tgt_eq]
    exact (mem_localTuples_iff (algebraColour C A).2).2 hA.1

/-- The unit of an idempotent algebra is coCartesian relative to the local tuples. -/
theorem isCoCartesianEdge_algebraSection_unit (hA : IsIdempotentObject (algebraUnitHom C A))
    (hmem : (algebraSection C.proj A).app _ (NFin.fold.{u} 0).edge ∈
      (fullSubcomplex C.total (localTuples C (algebraUnitHom C A))).obj (op ⦋1⦌)) :
    IsCoCartesianEdge (restrictTo C.proj (localTuples C (algebraUnitHom C A)))
      (⟨_, hmem⟩ : (fullSubcomplex C.total (localTuples C (algebraUnitHom C A)) : SSet.{u}) _⦋1⦌) := by
  let c := (algebraSection C.proj A).app _ (NFin.fold.{u} 0).edge
  let c' : Edge _ _ := (nerve.edgeMk (FinPtd.fold.{u} 0)).map (algebraSection C.proj A)
  have harr : Arrow.mk (edgeClass C (Edge.mk' c)) =
      Arrow.mk ((algebraFunctor C A).map (FinPtd.fold.{u} 0)) :=
    arrowMk_edgeClass_eq (Edge.mk' c) c' rfl
  obtain ⟨hs, ht, hmap⟩ := (Arrow.mk_eq_mk_iff _ _).1 harr
  refine isCoCartesianEdge_of_unit hA _ ht ?_
  have hz : (homotopyIndex C.proj).obj ((algebraFunctor C A).obj (FinPtd.of.{u} 0)) =
      FinPtd.of 0 :=
    (congrArg nerveEquiv
      (ConcreteCategory.congr_hom (congr_app (isOperadMap_algebraSection C.proj A).1 (op ⦋0⦌))
        (nerveEquiv.symm (FinPtd.of 0)))).trans (nerveEquiv.apply_symm_apply _)
  change edgeClass C (Edge.mk' c) ≫ eqToHom ht = _
  rw [hmap]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact (unitOp_unitHom (a := algebraColour C A) (isOperatorCategory_homotopyIndex C) hz
    ((algebraFunctor C A).map (FinPtd.fold.{u} 0)) (eqToHom hs)).symm

/-- The underlying object of a module over an idempotent algebra is local. -/
theorem moduleForget_mem_localTuples (hA : IsIdempotentObject (algebraUnitHom C A))
    (M : (underlying (commutativeModulesOver.proj C.proj A) : SSet.{u}) _⦋0⦌) :
    ((moduleForget C.proj A).app _ M).1 ∈ localTuples C (algebraUnitHom C A) := by
  have h := moduleColour_eq_forget C A M
  have hM : (homotopyIndex C.proj).obj (HomotopyCategory.mk
      ((commutativeModules.forget C.proj).app _ M.1.1)) = FinPtd.of 1 :=
    h ▸ (moduleColour C A M).2
  have heq : (⟨_, hM⟩ : Colours (isOperatorCategory_homotopyIndex C)) = moduleColour C A M :=
    Subtype.ext h.symm
  exact (mem_localTuples_iff hM).2 (heq ▸ isIso_whiskerRight_moduleColour C A M hA)

/-- An object of the underlying infinity-category is a local tuple exactly when it is local. -/
theorem mem_localTuples_iff_colourOf {E : Colours (isOperatorCategory_homotopyIndex C)}
    {e : 𝟙_ (Colours (isOperatorCategory_homotopyIndex C)) ⟶ E}
    (x : (underlying C.proj : SSet.{u}) _⦋0⦌) :
    x.1 ∈ localTuples C e ↔ IsIso (e ▷ colourOf x) :=
  mem_localTuples_iff (colourOf x).2

/-- Forgetting the action of an idempotent algebra is fully faithful, with essential image the
local objects. -/
theorem isFullyFaithful_moduleForget_of_idempotent
    (hA : IsIdempotentObject (algebraUnitHom C A)) :
    IsFullyFaithful (moduleForget C.proj A) ∧
      ∀ x, x ∈ (essentialImage (moduleForget C.proj A)).obj (op ⦋0⦌) ↔
        IsIso (algebraUnitHom C A ▷ colourOf x) := by
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (nullaryOperations C.proj : SSet.{u}) :=
    quasicategory_fibre ((ihom (Δ[1] : SSet.{u})).map C.proj) _
  let F := Subcomplex.lift (algebraSection C.proj A)
    (range_le_fullSubcomplex _ (algebraSection_mem_localTuples hA))
  have hη : ((algebraUnit C.proj).app (op ⦋0⦌) A).1 = homVertexEquiv (Δ[1] : SSet.{u}) C.total
      (SSet.yonedaEquiv.symm (F.app _ (NFin.fold.{u} 0).edge).1) := by
    rw [show SSet.yonedaEquiv.symm (F.app _ (NFin.fold.{u} 0).edge).1 =
      unitArrow ≫ algebraSection C.proj A from (yonedaEquiv_symm_comp _ _).symm, ← pre_app_vertex,
      algebraSection, Equiv.apply_symm_apply]
    rfl
  obtain ⟨h₁, h₂⟩ := (hasUnitalLifts_localTuples hA).isFullyFaithful_moduleForget _ _ hη
    (isCoCartesianEdge_algebraSection_unit hA (F.app _ (NFin.fold.{u} 0).edge).2) A
    ⟨CategoryTheory.Iso.refl _⟩ (moduleForget_mem_localTuples hA)
  exact ⟨h₁, fun x => (h₂ x).trans (mem_localTuples_iff_colourOf x)⟩

end Operators

end InfinityCat
