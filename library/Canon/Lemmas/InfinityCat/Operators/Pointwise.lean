import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra
import Canon.InfinityCat.SymmetricMonoidalCategory
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.Operators.PointwiseFibre
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# The pointwise symmetric monoidal structure on functors

For a symmetric monoidal infinity-category `C` and a simplicial set `K` the pointwise structure
`Fun(K, C^⊗) ×_{Fun(K, N(Fin_*))} N(Fin_*)` is a symmetric monoidal infinity-category with
underlying infinity-category `Fun(K, C)` (Lurie, *Higher algebra*, Remark 2.1.3.4).  Its homotopy
category is the symmetric monoidal category of functors out of `K` up to natural equivalence,
in which calculations with natural transformations can be made.

## Main definitions and results

* `InfinityCat.Operators.pointwise C K`: the symmetric monoidal infinity-category.
* `InfinityCat.Operators.isCoCartesianEdge_pointwise`: pointwise coCartesian edges.
* `InfinityCat.Operators.exists_pointwise_lift`: every edge of the base has such a lift.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open MonoidalClosed (curry uncurry)

namespace Operators

variable (C : SymmetricMonoidalInfinityCategory.{u}) (K : SSet.{u})

instance quasicategory_nerveBase : Quasicategory NFin.{u} :=
  inferInstanceAs (Quasicategory (nerve FinPtd.{u}))

/-- The square that defines the pointwise structure. -/
theorem isPullback_pointwise :
    IsPullback (pullback.fst ((ihom K).map C.proj) (curry (snd K NFin.{u})))
      (SSet.pointwiseFunctorOperad C.proj K).hom ((ihom K).map C.proj)
      (curry (snd K NFin.{u})) :=
  IsPullback.of_hasPullback _ _

/-- The pointwise symmetric monoidal infinity-category of functors out of `K`. -/
noncomputable def pointwise : SymmetricMonoidalInfinityCategory.{u} where
  total := (SSet.pointwiseFunctorOperad C.proj K).left
  proj := (SSet.pointwiseFunctorOperad C.proj K).hom
  isSymmetricMonoidal := by
    have hC := C.isSymmetricMonoidal
    have := hC.isCoCartesianFibration.1
    refine ⟨(hC.isCoCartesianFibration.ihom_map K).of_isPullback (isPullback_pointwise C K),
      fun n => ?_⟩
    obtain ⟨F, hF, hE⟩ := hC.segal n
    refine exists_isAssociatedFunctor_of_isPullback (isPullback_pointwise C K)
      (c := fun _ => NFin.pt 1) (NFin.rho n)
      (fun i => (fibreIhomIso K C.proj _).hom ≫ (ihom K).map (F i) ≫
        (fibreIhomIso K C.proj _).inv)
      (fun i => (hF i).ihom_map K) ?_
    have key : (Pi.lift fun i => (fibreIhomIso K C.proj (NFin.pt n)).hom ≫ (ihom K).map (F i) ≫
        (fibreIhomIso K C.proj (NFin.pt 1)).inv) =
        (fibreIhomIso K C.proj (NFin.pt n)).hom ≫ (ihom K).map (Pi.lift F) ≫
          (PreservesProduct.iso (ihom K) (fun _ => (underlying C.proj : SSet.{u})) ≪≫
            Limits.Pi.mapIso fun _ => (fibreIhomIso K C.proj (NFin.pt 1)).symm).hom := by
      apply Pi.hom_ext
      intro i
      simp
    rw [key]
    exact (hE.ihom_map K).iso_comp_iso _ _

/-- The map to functors into the total space. -/
noncomputable abbrev pointwiseFun : (pointwise C K).total ⟶ (ihom K).obj C.total :=
  pullback.fst _ _

/-- An edge whose values at the vertices of `K` are coCartesian is coCartesian. -/
theorem isCoCartesianEdge_pointwise (e : (pointwise C K).total _⦋1⦌)
    (he : ∀ k : K _⦋0⦌, IsCoCartesianEdge C.proj
      (((ihom.ev K).app C.total).app _ (K.σ 0 k, (pointwiseFun C K).app _ e))) :
    IsCoCartesianEdge (pointwise C K).proj e :=
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  (isCoCartesianEdge_ihom_map inferInstance _ he).of_isPullback (isPullback_pointwise C K)

/-- Every edge of the base out of the image of a vertex has a lift with coCartesian values. -/
theorem exists_pointwise_lift (x : (pointwise C K).total _⦋0⦌) (f : NFin.{u} _⦋1⦌)
    (hf : NFin.{u}.δ 1 f = (pointwise C K).proj.app _ x) :
    ∃ e : (pointwise C K).total _⦋1⦌, (pointwise C K).total.δ 1 e = x ∧
      (pointwise C K).proj.app _ e = f ∧ ∀ k : K _⦋0⦌, IsCoCartesianEdge C.proj
        (((ihom.ev K).app C.total).app _ (K.σ 0 k, (pointwiseFun C K).app _ e)) := by
  have hsq := isPullback_pointwise C K
  obtain ⟨e, he₁, he₂, he₃⟩ := C.isSymmetricMonoidal.isCoCartesianFibration.exists_ihom_lift K
    ((pointwiseFun C K).app _ x) ((curry (snd K NFin.{u})).app _ f)
    (by rw [← δ_naturality_apply, hf]; exact (congrArg (fun φ => φ.app _ x) hsq.w).symm)
  obtain ⟨e', hfst, hsnd⟩ := exists_app_of_isPullback hsq e f he₂
  refine ⟨e', app_ext_of_isPullback hsq ?_ ?_, hsnd, fun k => ?_⟩
  · exact (δ_naturality_apply _ 1 e').trans ((congrArg _ hfst).trans he₁)
  · exact (δ_naturality_apply _ 1 e').trans ((congrArg _ hsnd).trans hf)
  · exact cast (congrArg (fun z => IsCoCartesianEdge C.proj
      (((ihom.ev K).app C.total).app _ (K.σ 0 k, z))) hfst.symm) (he₃ k)

end Operators

end InfinityCat
