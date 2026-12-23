import Canon.Lemmas.FoundationalLemmas.NonIdempotentComplete.FiniteColimits
import Canon.Lemmas.FoundationalLemmas.StableSpectra.IdempotentSplitting
import Canon.AlgebraicTopology.Quasicategory.ExactFunctor
import Canon.Lemmas.CategoryTheory.IdempotentColimit
import Mathlib.CategoryTheory.Quotient
import Mathlib.LinearAlgebra.Trace

/-!
# A quasi-category with finite colimits that is not idempotent complete

The coherent nerve of the even differential modules over two elements has all finite colimits.
The projection of a plane with zero differential onto a line is an idempotent; were it split by
`i` and `c`, the trace of `c ∘ i`, an endomorphism of an even-dimensional module homotopic to the
identity, would be `0`, and that of `i ∘ c` would be `1`.

## Main results

* `FoundationalLemmas.exists_idem_splitting`: a colimit of an idempotent splits it in any category
  under the quasi-category.
* `FoundationalLemmas.DifferentialModules.not_homotopic_projection`: the projection of the plane
  does not split up to homotopy.
* `FoundationalLemmas.DifferentialModules.not_isIdempotentComplete`: the coherent nerve of the even
  differential modules, which has finite colimits, is not idempotent complete.
-/

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat

noncomputable section

namespace FoundationalLemmas

universe v u

/-- **A colimit of an idempotent splits it in every category under the quasi-category.** -/
theorem exists_idem_splitting {D : Type u} [Category.{v} D] {C : SSet.{max u v}} [Quasicategory C]
    (π : C ⟶ nerve D) {h : idemShape.{max u v} ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌}
    (hh : IsColimitCocone h x) :
    ∃ (i : nerveEquiv (π.app _ x) ⟶
        nerveEquiv (π.app _ ((ι₀ ≫ h).app _ StableSpectra.idemVertex.{max u v})))
      (c : nerveEquiv (π.app _ ((ι₀ ≫ h).app _ StableSpectra.idemVertex.{max u v})) ⟶
        nerveEquiv (π.app _ x)),
      i ≫ c = 𝟙 _ ∧
        c ≫ i = nerve.homEquiv ((StableSpectra.idemEdge.{max u v}.map (ι₀ ≫ h)).map π) := by
  obtain ⟨r, hr⟩ := StableSpectra.exists_retract_comp_eq_idempotent hh
  let L : ((truncation 2).obj C).HomotopyCategory ⥤ D :=
    Truncated.HomotopyCategory.lift (fun v => nerveEquiv (π.app _ v))
      (fun e => nerve.homEquiv ((Edge.ofTruncated e).map π))
      (fun v => (congrArg nerve.homEquiv (Edge.map_id (X := C) v π)).trans (nerve.homEquiv_id _))
      (fun h => nerve.homEquiv_comp ((Edge.CompStruct.ofTruncated h).map π))
  refine ⟨L.map r.i, L.map r.r,
    (L.map_comp r.i r.r).symm.trans ((congrArg L.map r.retract).trans (L.map_id _)), ?_⟩
  exact (L.map_comp r.r r.i).symm.trans
    ((congrArg L.map hr).trans (Truncated.HomotopyCategory.lift_map_homMk _ _ _ _ _))

namespace DifferentialModules

attribute [local instance] EvenModule.addCommGroup EvenModule.module
  EvenModule.finiteDimensional kanComplex_sHom

/-- Homotopy of morphisms, as a relation on the category. -/
def homotopicRel : HomRel EvenModule := fun _ _ f g => Homotopic f g

/-- Homotopy is a congruence. -/
instance : Congruence homotopicRel where
  equivalence :=
    ⟨Homotopic.refl, fun ⟨h, hh⟩ => ⟨h, hh.trans (add_comm _ _)⟩,
      fun {f g k} ⟨h, hh⟩ ⟨h', hh'⟩ => ⟨h + h', by
        rw [LinearMap.comp_add, LinearMap.add_comp, add_add_add_comm, hh, hh']
        abel_nf
        simp [two_smul, ZModModule.add_self]⟩⟩
  comp_left {W X Y} f {g g'} := fun ⟨h, hh⟩ => ⟨h ∘ₗ linearMap f, by
    rw [linearMap_comp, linearMap_comp, ← LinearMap.add_comp, ← hh, LinearMap.add_comp,
      LinearMap.comp_assoc W.d, ← d_comp_linearMap f]
    simp only [LinearMap.comp_assoc]⟩
  comp_right {W X Y f f'} g := fun ⟨h, hh⟩ => ⟨linearMap g ∘ₗ h, by
    rw [linearMap_comp, linearMap_comp, ← LinearMap.comp_add, ← hh, LinearMap.comp_add,
      ← LinearMap.comp_assoc h, d_comp_linearMap g]
    simp only [LinearMap.comp_assoc]⟩

/-- Morphisms up to homotopy are constant on the edges of mapping objects. -/
theorem isConstantOnEdges_functor :
    CoherentNerve.IsConstantOnEdges (CategoryTheory.Quotient.functor homotopicRel) :=
  fun _ _ e => CategoryTheory.Quotient.sound _
    ((exists_edge_iff _ _).1
      ⟨e, (Equiv.apply_symm_apply _ _).symm, (Equiv.apply_symm_apply _ _).symm⟩)

/-- The map to the nerve of the category of morphisms up to homotopy. -/
def toHomotopy : SimplicialNerve EvenModule ⟶ nerve (CategoryTheory.Quotient homotopicRel) where
  app d := ↾fun S => CoherentNerve.toNerveApp isConstantOnEdges_functor d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality isConstantOnEdges_functor g.unop S

/-- The plane with zero differential. -/
abbrev plane : EvenModule where
  carrier := ZMod 2 × ZMod 2
  d := 0
  d_comp_d := by simp
  even_finrank := by
    rw [Module.finrank_prod, Module.finrank_self]
    exact even_two

/-- The projection of the plane onto a line. -/
def projection : plane ⟶ plane :=
  ofChainMap (LinearMap.inl _ _ _ ∘ₗ LinearMap.fst _ _ _) (by simp)

/-- The projection is idempotent. -/
theorem projection_comp_projection : projection ≫ projection = projection :=
  hom_ext (LinearMap.ext fun x => by simp [projection])

/-- The diagram of the projection. -/
def idemFunctor : SingleObj (ULift.{1} (ZMod 2)) ⥤ EvenModule :=
  SingleObj.functor (idempotentHom.{1} projection projection_comp_projection)

/-- The diagram of the projection in the coherent nerve. -/
def idemDiagram : idemShape.{1} ⟶ SimplicialNerve EvenModule where
  app d := ↾fun x => (CoherentNerve.ofNerve EvenModule).app d
    (Functor.comp (show Fin (d.unop.len + 1) ⥤ SingleObj (ULift.{1} (ZMod 2)) from x) idemFunctor)
  naturality d d' θ := by
    ext x
    exact NatTrans.naturality_apply (CoherentNerve.ofNerve EvenModule) θ
      (show ComposableArrows EvenModule d.unop.len from
        Functor.comp (show Fin (d.unop.len + 1) ⥤ SingleObj (ULift.{1} (ZMod 2)) from x)
          idemFunctor)

/-- The edge of the idempotent goes to the class of the projection. -/
theorem homEquiv_idemEdge :
    nerve.homEquiv ((StableSpectra.idemEdge.{1}.map idemDiagram).map toHomotopy) =
      (CategoryTheory.Quotient.functor homotopicRel).map projection := by
  have h : ((StableSpectra.idemEdge.{1}.map idemDiagram).map toHomotopy).edge =
      ComposableArrows.mk₁ ((CategoryTheory.Quotient.functor homotopicRel).map projection) := by
    refine (CoherentNerve.toNerveApp_ofOrderFunctor isConstantOnEdges_functor 1 _).trans ?_
    refine ComposableArrows.ext₁ rfl rfl ?_
    simp only
    exact congrArg (CategoryTheory.Quotient.functor homotopicRel).map
      ((idempotentHom_zero.{1} projection projection_comp_projection).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
  exact nerve.homEquiv.symm.injective (Edge.ext (by rw [Equiv.symm_apply_apply]; exact h))

/-- The trace of a morphism homotopic to the identity vanishes. -/
theorem trace_eq_zero {X : EvenModule} {f : X ⟶ X} (hf : Homotopic f (𝟙 X)) :
    LinearMap.trace (ZMod 2) X.carrier (linearMap f) = 0 := by
  obtain ⟨h, hh⟩ := hf
  obtain ⟨n, hn⟩ := X.even_finrank
  have ht := congrArg (LinearMap.trace (ZMod 2) X.carrier) hh
  rw [map_add, map_add, LinearMap.trace_comp_comm', ZModModule.add_self, linearMap_id,
    ← Module.End.one_eq_id, LinearMap.trace_one, hn, Nat.cast_add, ZModModule.add_self, add_zero]
    at ht
  exact ht.symm

/-- The projection does not split up to homotopy. -/
theorem not_homotopic_projection {X : EvenModule} {i : X ⟶ plane} {c : plane ⟶ X}
    (hic : Homotopic (i ≫ c) (𝟙 X)) : ¬ Homotopic (c ≫ i) projection := by
  rintro ⟨h, hh⟩
  have hd : plane.d = 0 := rfl
  rw [hd, LinearMap.zero_comp, LinearMap.comp_zero, add_zero, linearMap_comp] at hh
  have hx := trace_eq_zero hic
  have ht := congrArg (LinearMap.trace (ZMod 2) plane.carrier) hh
  rw [map_zero, map_add, LinearMap.trace_comp_comm', ← linearMap_comp, hx, zero_add] at ht
  simp [projection, LinearMap.trace_eq_matrix_trace _ (Module.Basis.finTwoProd (ZMod 2)),
    Matrix.trace, LinearMap.toMatrix_apply] at ht

/-- The coherent nerve of the even differential modules is not idempotent complete. -/
theorem not_isIdempotentComplete :
    ¬ SSet.IsIdempotentComplete (SimplicialNerve EvenModule) := by
  intro hX
  obtain ⟨c₀, hc₀⟩ := hX idemDiagram
  obtain ⟨i, c, hic, hci⟩ := exists_idem_splitting toHomotopy (isColimitCocone_of_sset hc₀)
  revert i c
  generalize ι₀_coconeCylinder c₀ = e
  revert e
  generalize ι₀ ≫ coconeCylinder c₀ = q
  rintro rfl i c hic hci
  rw [homEquiv_idemEdge] at hci
  obtain ⟨i', rfl⟩ := (CategoryTheory.Quotient.functor homotopicRel).map_surjective i
  obtain ⟨c', rfl⟩ := (CategoryTheory.Quotient.functor homotopicRel).map_surjective c
  exact not_homotopic_projection
    ((CategoryTheory.Quotient.functor_map_eq_iff homotopicRel _ _).1
      (((CategoryTheory.Quotient.functor homotopicRel).map_comp i' c').trans hic))
    ((CategoryTheory.Quotient.functor_map_eq_iff homotopicRel _ _).1
      (((CategoryTheory.Quotient.functor homotopicRel).map_comp c' i').trans hci))

end DifferentialModules

end FoundationalLemmas

end
