import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf
import Canon.Lemmas.DerivedGeometry.FlatDescent.CellHomology
import Canon.Lemmas.DerivedGeometry.FlatDescent.SemilinearBaseChange
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ResolutionDiagram
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Mathlib.CategoryTheory.Category.ULift

/-!
# Semifree models of the modules of a representation

The modules `R ⊗ V` of a representation along a diagram of trivial torsors are modules over the
semifree resolutions of the algebras, and their maps are base changes.  So they give a coCartesian
diagram in the infinity-category of modules if every torsor of the diagram has an arrow from one
over a field.  Their resolutions at all trivial torsors resolve the modules of the representation.

## Main definitions and results

* `LanglandsStatement.PowerRepresentation.resolvedPairs V Q`: the modules along a diagram `Q`, with
  `isCoCartesianEdge_sectionMap_resolvedPairs`;
* `LanglandsStatement.PowerRepresentation.torsorResolution V`: the resolutions at the torsors, with
  `isHomologyBijective_torsorResolution` and `quasiIsomorphisms_torsorResolution`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry CommDGAlgCat
  LanglandsStatement
open scoped TensorProduct

/-- The map `w ↦ 1 ⊗ w` is a base change. -/
theorem LinearMap.isSemilinearBaseChange_of_eq_one_tmul {k R W : Type*} [CommRing k] [CommRing R]
    {φ : k →+* R} [i : Algebra k R] (h : φ.toAlgebra = i) [AddCommGroup W] [Module k W]
    {g : W →ₛₗ[φ] R ⊗[k] W} (hg : ∀ w, g w = 1 ⊗ₜ w) : g.IsSemilinearBaseChange := by
  subst h
  let := φ.toAlgebra
  have e : ∀ x : R ⊗[k] W, g.tensorLift x = x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact map_zero g.tensorLift
    | add x y hx hy => exact (map_add g.tensorLift x y).trans (congrArg₂ (· + ·) hx hy)
    | tmul r w =>
      refine (tensorLift_tmul g r w).trans ?_
      rw [hg, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact (isSemilinearBaseChange_iff g).2
    ⟨fun a b h => ((e a).symm.trans h).trans (e b), fun y => ⟨y, e y⟩⟩

namespace LanglandsStatement.PowerRepresentation

open LanglandsTheory.RepresentationAction

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ}
  (V : PowerRepresentation k H n) {o o' : PowerTorsor k H n}

/-- The points of the group act bijectively. -/
theorem bijective_action {R : CommAlgCat.{u} k} (g : Fin n → HopfAlgebra.Points k H R) :
    Function.Bijective (V.action R g) := by
  refine Function.bijective_iff_has_inverse.2 ⟨V.action R g⁻¹, fun x => ?_, fun x => ?_⟩
  · refine (LinearMap.congr_fun (action_mul V g⁻¹ g) x).symm.trans ?_
    rw [inv_mul_cancel, action_one, Module.End.one_apply]
  · refine (LinearMap.congr_fun (action_mul V g g⁻¹) x).symm.trans ?_
    rw [mul_inv_cancel, action_one, Module.End.one_apply]

/-- The map of modules of a map of trivial torsors, over the map of algebras. -/
def moduleMapₛₗ (m : o ⟶ o') :
    o.base ⊗[k] V.carrier →ₛₗ[m.base.hom.toRingHom] o'.base ⊗[k] V.carrier where
  toFun := V.moduleMap m
  map_add' := map_add _
  map_smul' := V.moduleMap_smul m

/-- The maps of the modules are base changes. -/
theorem isSemilinearBaseChange_moduleMap (m : o ⟶ o') :
    (V.moduleMapₛₗ m).IsSemilinearBaseChange := by
  let one : ∀ R : CommAlgCat.{u} k, V.carrier →ₛₗ[algebraMap k R] R ⊗[k] V.carrier := fun R =>
    { toFun := fun v => 1 ⊗ₜ v
      map_add' := TensorProduct.tmul_add _
      map_smul' := fun a v => by rw [TensorProduct.tmul_smul, algebraMap_smul] }
  have hone : ∀ R, (one R).IsSemilinearBaseChange := fun R =>
    have h : (algebraMap k R).toAlgebra = CommAlgCat.algebra R :=
      Algebra.algebra_ext _ _ fun _ => rfl
    LinearMap.isSemilinearBaseChange_of_eq_one_tmul (φ := algebraMap k R) h fun _ => rfl
  have : RingHomCompTriple (algebraMap k o.base) m.base.hom.toRingHom (algebraMap k o'.base) :=
    ⟨m.base.hom.comp_algebraMap⟩
  refine (hone o.base).of_comp (((hone o'.base).bijective_iff (V.action o'.base m.elem) _
    fun v => ?_).2 (V.bijective_action m.elem))
  exact congrArg (fun r => V.action o'.base m.elem (r ⊗ₜ v)) (map_one m.base.hom).symm

section Diagram

variable {I : Type (u + 1)} [SmallCategory I] (Q : I ⥤ PowerTorsor k H n)

/-- The modules `R ⊗ V` along a diagram of trivial torsors. -/
def indexedModules : I ⥤ IndexedModule (Q ⋙ ActedFunctor.QuotientPoint.forget _) where
  obj a := ⟨a, ⟨(Q.obj a).base, .of _ ((Q.obj a).base ⊗[k] V.carrier)⟩, Iso.refl _⟩
  map θ := ⟨θ, ⟨(Q.map θ).base, (V.moduleMap (Q.map θ)).toAddMonoidHom, V.moduleMap_smul _⟩,
    (Category.comp_id _).trans (Category.id_comp _).symm⟩
  map_id a := IndexedModule.hom_ext rfl fun x =>
    (congrArg (V.moduleMap · x) (Q.map_id a)).trans
      (LinearMap.congr_fun (V.moduleMap_id (Q.obj a)) x)
  map_comp θ θ' := IndexedModule.hom_ext rfl fun x =>
    (congrArg (V.moduleMap · x) (Q.map_comp θ θ')).trans
      (LinearMap.congr_fun (V.moduleMap_comp (Q.map θ) (Q.map θ')) x)

variable [Algebra ℚ k]

/-- The modules along a diagram of trivial torsors, over the resolutions of the algebras. -/
abbrev resolvedPairs : I ⥤ DGModulePair k :=
  V.indexedModules Q ⋙ IndexedModule.toPair (resolutionModels _)

/-- Their diagram of modules lies over the resolutions. -/
theorem sectionMap_resolvedPairs_proj :
    DGModulePair.sectionMap (V.resolvedPairs Q) ≫ moduleFamilyProj k =
      CartesianMonoidalCategory.lift
        (resolutionDiagram (Q ⋙ ActedFunctor.QuotientPoint.forget _))
        (SSet.const (NFin.pt.{u + 1} 1)) :=
  DGModulePair.sectionMap_proj _

variable {Q} {A : Set I}

/-- An arrow from a trivial torsor over a field goes to a coCartesian edge. -/
theorem isCoCartesianEdge_sectionMap_resolvedPairs_of_isField {a b : I} (θ : a ⟶ b)
    (ha : IsField (Q.obj a).base) :
    IsCoCartesianEdge (moduleFamilyProj k)
      ((DGModulePair.sectionMap (V.resolvedPairs Q)).app (op ⦋1⦌) (ComposableArrows.mk₁ θ)) := by
  have : CharZero k := algebraRat.charZero k
  let := ha.toField
  have e : (DGModulePair.sectionMap (IndexedModule.toPair (resolutionModels _))).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((V.indexedModules Q).map θ)) =
      (DGModulePair.sectionMap (V.resolvedPairs Q)).app (op ⦋1⦌) (ComposableArrows.mk₁ θ) :=
    (DGModulePair.sectionMap_app_one _ _).trans
      (DGModulePair.sectionMap_app_one (V.resolvedPairs Q) (ComposableArrows.mk₁ θ)).symm
  exact e ▸ IndexedModule.isCoCartesianEdge_sectionMap_toPair _
    (fun _ => isHomologyBijective_resolvedAlgebrasProj _) ((V.indexedModules Q).map θ)
    (isFlatMap_resolvedObj (Q.map θ).base (by
      algebraize [(Q.map θ).base.hom.toRingHom]
      exact (inferInstance : Module.Flat (Q.obj a).base (Q.obj b).base)))
    (V.isSemilinearBaseChange_moduleMap (Q.map θ))

/-- **The diagram of modules is coCartesian** if every torsor of the diagram has an arrow from one
over a field. -/
theorem isCoCartesianEdge_sectionMap_resolvedPairs (h : ∀ a, ∃ a₀ ∈ A, Nonempty (a₀ ⟶ a))
    (hA : ∀ a ∈ A, IsField (Q.obj a).base) (e : (nerve I) _⦋1⦌) :
    IsCoCartesianEdge (moduleFamilyProj k)
      ((DGModulePair.sectionMap (V.resolvedPairs Q)).app (op ⦋1⦌) e) := by
  obtain ⟨a, b, θ, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨a₀, ha₀, ⟨ψ⟩⟩ := h a
  have := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_tensorObj (DGAlgebra k) NFin.{u + 1}
  have hF := fun {a b} (θ : a ⟶ b) ha =>
    V.isCoCartesianEdge_sectionMap_resolvedPairs_of_isField (Q := Q) θ (hA a ha)
  let F := DGModulePair.sectionMap (V.resolvedPairs Q)
  have hδ := fun i => δ_naturality_apply (n := 1) F i (ComposableArrows.mk₂ ψ θ)
  have h₀ := IsCoCartesianEdge.second_of_triangle (innerFibration_moduleFamilyProj k)
    (F.app (op ⦋2⦌) (ComposableArrows.mk₂ ψ θ))
  rw [← hδ, ← hδ, ← hδ, nerve.δ₂_mk₂_eq, nerve.δ₁_mk₂_eq, nerve.δ₀_mk₂_eq] at h₀
  exact h₀ (hF ψ ha₀) (hF (ψ ≫ θ) ha₀)

end Diagram

variable [Algebra ℚ k]

/-- The modules over the resolutions at all trivial torsors. -/
abbrev torsorPairs : PowerTorsor k H n ⥤ DGModulePair k :=
  (ULiftHom.up : _ ⥤ ULiftHom.{u + 1} (PowerTorsor k H n)) ⋙ V.resolvedPairs ULiftHom.down

/-- They are the modules of the representation, through the maps of the resolutions. -/
def torsorPairsHom (o : PowerTorsor k H n) :
    (V.torsorPairs.obj o).toDGModuleOver ⟶ V.modules.obj o :=
  DGModuleOver.homMk (resolutionProj ((degreeZeroAlgebras k).obj o.base)).hom (AddMonoidHom.id _)
    (fun _ _ => rfl) (fun hx => hx) fun _ => rfl

/-- This is natural in the torsor. -/
theorem torsorPairsHom_naturality (m : o ⟶ o') :
    (show (V.torsorPairs.obj o).toDGModuleOver ⟶ (V.torsorPairs.obj o').toDGModuleOver from
      V.torsorPairs.map m) ≫ V.torsorPairsHom o' = V.torsorPairsHom o ≫ V.modules.map m :=
  DGModuleOver.hom_ext (congrArg (fun φ => φ.hom)
    (resolutionMap_proj ((degreeZeroAlgebras k).map m.base))) fun _ => rfl

/-- **Semifree modules that resolve the modules of the representation.** -/
def torsorResolution :
    (V.torsorPairs ⋙ DGModulePair.resolution k) ⋙ underlyingModules k ⟶ V.modules where
  app o := (DGModuleOver.resolutionMap (V.torsorPairs.obj o).toDGModuleOver :) ≫ V.torsorPairsHom o
  naturality _ o' m :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V.torsorPairsHom o')
      (DGModuleOver.resolutionMap_naturality (V.torsorPairs.map m))).trans
        ((Category.assoc _ _ _).trans ((congrArg (DGModuleOver.resolutionMap _ ≫ ·)
          (V.torsorPairsHom_naturality m)).trans (Category.assoc _ _ _).symm)))

/-- The maps of algebras are bijective on homology. -/
theorem isHomologyBijective_torsorResolution (o : PowerTorsor k H n) :
    IsHomologyBijective (R := ((V.torsorPairs ⋙ DGModulePair.resolution k).obj o).alg.1)
      (S := ofAlgebra k o.base) (ObjectProperty.homMk (V.torsorResolution.app o).algHom) := by
  have key : ∀ {f : (semifreeResolution ((degreeZeroAlgebras k).obj o.base)).obj ⟶
      (ofAlgebra k o.base).obj}, f = (resolutionProj ((degreeZeroAlgebras k).obj o.base)).hom →
      IsHomologyBijective (R := semifreeResolution ((degreeZeroAlgebras k).obj o.base))
        (S := ofAlgebra k o.base) (ObjectProperty.homMk f) := by
    rintro _ rfl
    exact isHomologyBijective_resolvedAlgebrasProj o.base
  exact key (Category.id_comp _)

/-- The maps of modules are quasi-isomorphisms. -/
theorem quasiIsomorphisms_torsorResolution (o : PowerTorsor k H n) :
    DGModule.quasiIsomorphisms _ (V.torsorResolution.app o).map :=
  (DGModuleOver.isAcyclicSurjection_resolutionMap
    (V.torsorPairs.obj o).toDGModuleOver).quasiIsomorphisms

end LanglandsStatement.PowerRepresentation
