import Canon.InfinityCat.AlgebraUnit
import Canon.Lemmas.InfinityCat.LeftClasses.RestrictedCone
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.PullbackCoproductClasses
import Canon.Lemmas.InfinityCat.SectionsFunctor.Comparison

/-!
# Algebras with equivalent units

An algebra whose unit is equivalent to `η` is a point of the space of algebras with unit `η`.  So
if this space is contractible, any two such algebras are equivalent.

## Main results

* `InfinityCat.exists_algebrasWithUnit`: the point of an algebra.
* `InfinityCat.vertexIso_of_isContractible_algebrasWithUnit`: equivalent algebras.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

/-- The vertices of a contractible simplicial set lie in one connected component. -/
theorem π₀_mk_eq_of_isContractible {X : SSet.{u}} (h : X.IsContractible) (a b : X _⦋0⦌) :
    SSet.π₀.mk a = SSet.π₀.mk b := by
  let φ : X ⟶ HigherCat.discrete.obj (SSet.π₀ X) := HigherCat.discreteHomEquiv.symm id
  have hφ (x : X _⦋0⦌) : φ.app _ x = SSet.π₀.mk x :=
    (HigherCat.discreteHomEquiv_mk φ x).symm.trans
      (congrFun (HigherCat.discreteHomEquiv.apply_symm_apply id) _)
  obtain ⟨k, hk⟩ := (comp_const_bijective_of_isWeakEquivalence _ h (SSet.π₀ X)).2 φ
  have key (x : X _⦋0⦌) : SSet.π₀.mk x = k.app _ (stdSimplex.obj₀Equiv.symm 0) := by
    rw [← hφ, ← hk]
    exact congrArg (k.app _) (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  exact (key a).trans (key b).symm

variable {P : SSet.{u}} {q : P ⟶ NFin.{u}} {η : (nullaryOperations q : SSet.{u}) _⦋0⦌}
  {A A' : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- An algebra with unit `η` is a point of the space of algebras with unit `η`. -/
theorem exists_algebrasWithUnit [Quasicategory (nullaryOperations q : SSet.{u})]
    (h : HasUnit q A η) : ∃ a : (algebrasWithUnit q η) _⦋0⦌,
      ((pullback.fst _ _ : algebrasWithUnit q η ⟶ _).app _ a).1 = A := by
  obtain ⟨m⟩ := h
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso m
  let a : (core (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) : SSet.{u}) _⦋0⦌ :=
    ⟨A, HigherCat.vertex_mem_core _ A⟩
  let E : (core (nullaryOperations q : SSet.{u}) : SSet.{u}) _⦋1⦌ :=
    ⟨e.edge, mem_core_of_isInvertibleEdge e he⟩
  obtain ⟨w, hw, -⟩ := exists_pullback_app (r₁ := coreMap (algebraUnit q)) a
    (altSlice.coconeVertexOf (snd _ _ ≫ SSet.yonedaEquiv.symm E)
      ((coreMap (algebraUnit q)).app _ a)
      ((ι₀_snd_yonedaEquiv_symm E).trans (congrArg SSet.const
        (Subtype.ext e.src_eq : _ = (⟨η, HigherCat.vertex_mem_core _ η⟩ :
          (core (nullaryOperations q : SSet.{u}) : SSet.{u}) _⦋0⦌))))
      ((ι₁_snd_yonedaEquiv_symm E).trans (congrArg SSet.const (Subtype.ext e.tgt_eq))))
    (LeftClass.forget_coconeVertexOf _ _ _ _).symm
  exact ⟨w, congrArg Subtype.val hw⟩

/-- If the algebras with unit `η` form a contractible space, any two of them are equivalent. -/
theorem vertexIso_of_isContractible_algebrasWithUnit
    [Quasicategory (nullaryOperations q : SSet.{u})] (h : (algebrasWithUnit q η).IsContractible)
    (hA : HasUnit q A η) (hA' : HasUnit q A' η) :
    SSet.VertexIso (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) A A' := by
  obtain ⟨a, rfl⟩ := exists_algebrasWithUnit hA
  obtain ⟨b, rfl⟩ := exists_algebrasWithUnit hA'
  have h := (SSet.π₀.mk_eq_mk_iff _ _).1 (π₀_mk_eq_of_isContractible h a b)
  clear hA hA'
  induction h with
  | rel x y hxy =>
    obtain ⟨e⟩ := hxy
    exact nonempty_hoIso_of_edge ((e.map (pullback.fst _ _)).map (core _).ι)
      (isInvertibleEdge_of_edge_eq (Functor.map_id_apply _ _ _)
        (((e.map (pullback.fst _ _)).edge).2 (𝟙 _)))
  | refl x => exact ⟨CategoryTheory.Iso.refl _⟩
  | symm x y _ ih => exact ⟨(ih).some.symm⟩
  | trans x y z _ _ ih ih' => exact ⟨ih.some ≪≫ ih'.some⟩

end InfinityCat
