import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.StepModification
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ClassifiedAdjointable
import Canon.Lemmas.LanglandsStatement.Hecke.ModificationIndProjective
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ReductiveModel

/-!
# Transport to a part that misses the first modification

Let a map to a part have a node of the part without modification over the start of the whole, and
let the points over a chain of the part be classified by their first modifications. For a reductive
group on a smooth projective curve the transport along the map then has universally left
adjointable de Rham map, as soon as chains over the part descend to reduced algebras of finite
type. Chains over the whole then descend too.

## Main results

* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_stepSliceMap_and_descended`
* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_curveTransport_of_modifications`
* `LanglandsTheory.Hecke.exists_descended_curveFibre_of_modifications`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry InfinityCat

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

/-- An isomorphism of functors to types, applied and undone. -/
theorem inv_app_hom_app {C : Type*} [Category C] {F G : C ⥤ Type u} (e : F ≅ G) (A : C)
    (f : F.obj A) : e.inv.app A (e.hom.app A f) = f :=
  (e.app A).toEquiv.symm_apply_apply f

/-- The point of an algebra of a map of algebras is that map. -/
theorem coyonedaIsoSchemePoints_inv_apply {k : Type u} [Field k] {R A : CommAlgCat.{u} k}
    (f : R ⟶ A) :
    (coyonedaIsoSchemePoints R).inv.app A (algHomEquivSpec f.hom) = f := by
  have h : ((coyonedaIsoSchemePoints R).hom.app A f : _) =
      (algSpec (CommRingCat.of k)).map f.op := rfl
  exact (congrArg _ ((algHomEquivSpec_eq_testHom f).trans h.symm)).trans
    (inv_app_hom_app (coyonedaIsoSchemePoints R) A f)

/-- The map of algebras of a point of the slice is that of its modification. -/
theorem valueAt_stepParameters {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {ρ ρ' : ModuleOperation.{u + 1}} {o : ρ ⟶ ρ'} {v : (curveFibre X G ρ').obj}
    (y : (sliceTotal (curveTransport X G o) v).obj) :
    ClassicalPrestack.valueAt ((sliceMap (curveTransport X G o) v).comp (sliceToPoints v)) y =
      stepParam y := by
  refine (ClassicalPrestack.valueAt_comp _ _ y).trans ?_
  refine (congrArg _ (valueAt_sliceToPoints (V := curveFibre X G ρ') v _)).trans ?_
  change GlobalChain.Hom.map (stepTarget y).1 ≫ eqToHom _ =
    GlobalChain.Hom.map (stepTarget y).1 ≫ inv (stepSource y).map
  refine congrArg (_ ≫ ·) (IsIso.eq_inv_of_hom_inv_id ?_)
  exact (congrArg (· ≫ _) (map_stepSource y)).trans (eqToHom_trans _ _)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hG : HopfAlgebra.IsReductive k H) {ρ ρ' : ModuleOperation.{u + 1}} {o : ρ ⟶ ρ'}
  {N : GlobalNode ρ'} (hN : N.inputs = ∅) (hN' : (GlobalCut.start ρ).1 ≤ N.lift o)
  (hiso : ∀ (v : (curveFibre X (hopfGroup k H) ρ').obj)
    (y y' : (sliceTotal (curveTransport X (hopfGroup k H) o) v).obj)
    (e : (stepChain y).1.algebra = (stepChain y').1.algebra),
    IsReduced (stepChain y).1.algebra →
      Modification.IsPush (eqToHom e).hom (stepModification hN hN' y)
        (stepModification hN hN' y') →
      ∃! φ : y ⟶ y', GlobalChain.Hom.map φ.1.1 = eqToHom e)
  (hsurj : ∀ (v : (curveFibre X (hopfGroup k H) ρ').obj) (A : CommAlgCat.{u} k),
    IsReduced A → ∀ M : Modification A (stepPoints N v) (stepBundle v).torsor,
      ∃ (y : (sliceTotal (curveTransport X (hopfGroup k H) o) v).obj)
        (e : (stepChain y).1.algebra = A),
        Modification.IsPush (eqToHom e).hom (stepModification hN hN' y) M)

include hG hiso hsurj

/-- **The slice of transport at a chain over a reduced algebra of finite type** has universally
left adjointable de Rham map, and its points over reduced algebras come from reduced algebras of
finite type. -/
theorem isUniversallyLeftAdjointable_stepSliceMap_and_descended
    (v : (curveFibre X (hopfGroup k H) ρ').obj) (hv : Algebra.FiniteType k v.1.algebra)
    (hv' : IsReduced v.1.algebra) :
    Prestack.IsUniversallyLeftAdjointable
        (ClassicalPrestack.deRhamMap (sliceMap (curveTransport X (hopfGroup k H) o) v)) ∧
      ∀ y : (sliceTotal (curveTransport X (hopfGroup k H) o) v).obj,
        IsReduced (stepChain y).1.algebra →
        ∃ w : (sliceTotal (curveTransport X (hopfGroup k H) o) v).obj, Nonempty (w ⟶ y) ∧
          Algebra.FiniteType k (stepChain w).1.algebra ∧ IsReduced (stepChain w).1.algebra := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) :=
    (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨K⟩ := hG.nonempty_matrixModel
  have hp := isIndProjectiveOnAlgebras_modificationClassesProj (stepPoints N v)
    (stepBundle v).torsor K.isComatrix K.adjoin_eq_top K.isIntegral
  let P := (sliceMap (curveTransport X (hopfGroup k H) o) v).comp (sliceToPoints v)
  have hc : ∀ {y y' : (sliceTotal (curveTransport X (hopfGroup k H) o) v).obj} (φ : y ⟶ y'),
      (modificationClasses (stepPoints N v) (stepBundle v).torsor).map
        (GlobalChain.Hom.map φ.1.1) (stepClass hN hN' y) = stepClass hN hN' y' :=
    fun φ => map_stepClass hN hN' φ
  have hiso' : ∀ {y y' : (sliceTotal (curveTransport X (hopfGroup k H) o) v).obj}
      (e : (stepChain y).1.algebra = (stepChain y').1.algebra),
      IsReduced (stepChain y).1.algebra →
      (modificationClasses (stepPoints N v) (stepBundle v).torsor).map (eqToHom e)
          (stepClass hN hN' y) = stepClass hN hN' y' →
        ∃! φ : y ⟶ y', GlobalChain.Hom.map φ.1.1 = eqToHom e :=
    fun e hy h => hiso v _ _ e hy (modificationClasses_map_mk_eq_iff.1 h)
  have hsurj' : ∀ A : CommAlgCat.{u} k, IsReduced A →
      ∀ a : (modificationClasses (stepPoints N v) (stepBundle v).torsor).obj A,
      ∃ (y : (sliceTotal (curveTransport X (hopfGroup k H) o) v).obj)
        (e : (stepChain y).1.algebra = A),
        (modificationClasses (stepPoints N v) (stepBundle v).torsor).map (eqToHom e)
          (stepClass hN hN' y) = a := by
    intro A hA a
    obtain ⟨M, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y, e, h⟩ := hsurj v A hA M
    exact ⟨y, e, modificationClasses_map_mk_eq_iff.2 h⟩
  refine ⟨?_, exists_descended_of_classified hv hv' hp hc hiso' hsurj'⟩
  have hP : Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap P) := by
    refine isUniversallyLeftAdjointable_deRhamMap_of_classified P hv hv' hp hc
      (fun y => ?_) hiso' hsurj'
    refine (congrArg ((coyonedaIsoSchemePoints v.1.algebra).inv.app _) (proj_stepClass hN hN'
      y)).trans ?_
    exact (coyonedaIsoSchemePoints_inv_apply (stepParam y)).trans
      (valueAt_stepParameters y).symm
  rw [deRhamMap_comp'] at hP
  exact hP.of_square (Prestack.isPointwiseEquivalence_id _)
    (isPointwiseEquivalence_deRhamMap_sliceToPoints v) (Category.id_comp _).symm

/-- **Transport to a part that misses the first modification is universally left adjointable**
when chains over the part descend. -/
theorem isUniversallyLeftAdjointable_curveTransport_of_modifications
    (hdesc : ∀ x : (curveFibre X (hopfGroup k H) ρ').obj, IsReduced x.1.algebra →
      ∃ v : (curveFibre X (hopfGroup k H) ρ').obj, Nonempty (v ⟶ x) ∧
        Algebra.FiniteType k v.1.algebra ∧ IsReduced v.1.algebra) :
    Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (curveTransport X (hopfGroup k H) o)) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) :=
    (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  refine isUniversallyLeftAdjointable_deRhamMap_of_slices _ fun x hx => ?_
  obtain ⟨v, hvx, hv, hv'⟩ := hdesc x hx
  exact ⟨v, hvx,
    (isUniversallyLeftAdjointable_stepSliceMap_and_descended hG hN hN' hiso hsurj v hv hv').1⟩

/-- **Chains over the whole descend** when those over the part do. -/
theorem exists_descended_curveFibre_of_modifications
    (hdesc : ∀ x : (curveFibre X (hopfGroup k H) ρ').obj, IsReduced x.1.algebra →
      ∃ v : (curveFibre X (hopfGroup k H) ρ').obj, Nonempty (v ⟶ x) ∧
        Algebra.FiniteType k v.1.algebra ∧ IsReduced v.1.algebra)
    (x : (curveFibre X (hopfGroup k H) ρ).obj) (hx : IsReduced x.1.algebra) :
    ∃ v : (curveFibre X (hopfGroup k H) ρ).obj, Nonempty (v ⟶ x) ∧
      Algebra.FiniteType k v.1.algebra ∧ IsReduced v.1.algebra := by
  have e := transportObj_snd (curveBase X (hopfGroup k H)) curveBase_exists_lift o x
  obtain ⟨v, ⟨m⟩, hv, hv'⟩ := hdesc ((curveTransport X (hopfGroup k H) o).obj x)
    (Eq.mp (congrArg (fun A : CommAlgCat.{u} k => IsReduced A) e) hx)
  obtain ⟨w, ⟨φ⟩, hw, hw'⟩ :=
    (isUniversallyLeftAdjointable_stepSliceMap_and_descended hG hN hN' hiso hsurj v hv hv').2
      ⟨x, m⟩ hx
  exact ⟨w.1, ⟨φ.1⟩, hw, hw'⟩

end LanglandsTheory.Hecke

end
