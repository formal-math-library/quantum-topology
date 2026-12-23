import Canon.DerivedGeometry.NegatedSheaves
import Canon.Lemmas.DerivedGeometry.DG.ModuleDegrees
import Canon.Lemmas.DerivedGeometry.DG.PairEdgeHomology
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues

/-!
# Families of single modules by semilinear maps

A family of single modules has a pair of an algebra and a module at each vertex and a semilinear
map of pairs along each edge; along a coCartesian edge its extension to the base change is a
quasi-isomorphism, and along a triangle the long map is the composite on cycles up to boundaries.
A quasi-coherent sheaf gives such a family on the dg points.

## Main results

* `DerivedGeometry.SemifreePair.exists_vertexPair`, `exists_edgeMap`, `algMap_eq_of_edge`.
* `DerivedGeometry.Prestack.sectionMap_comp_toNFin`,
  `DerivedGeometry.Prestack.isCoCartesianEdge_sectionMap_app`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

noncomputable section

namespace DerivedGeometry

namespace SemifreePair

variable {k : Type u} [CommRing k]

/-- A pair is determined by its tuple. -/
theorem eq_of_tuple_eq : ∀ {X Y : SemifreePair k}, X.tuple = Y.tuple → X = Y := by
  rintro ⟨A, M⟩ ⟨B, N⟩ h
  obtain ⟨rfl, -, hM⟩ := (SemifreeTuple.mk.injEq _ _ _ _ _ _).mp h
  exact congrArg (SemifreePair.mk A) (congrFun (eq_of_heq hM) (0 : Fin 1))

variable [Algebra ℚ k] {L : SSet.{u + 1}} (σ : L ⟶ moduleFamily k)
  (hσ : σ ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1))

include hσ in
omit [Algebra ℚ k] in
/-- The simplices of a family over one position are single modules. -/
theorem app_mem_singleModules {n : ℕ} (x : L _⦋n⦌) :
    σ.app _ x ∈ (singleModules k).obj (op ⦋n⦌) :=
  (mem_ofSimplex_vertex_iff _ _).2
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hσ _) x).trans rfl)

include hσ in
omit [Algebra ℚ k] in
/-- The value at a vertex is a pair. -/
theorem exists_vertexPair (v : L _⦋0⦌) :
    ∃ X : SemifreePair k, tupleOf (σ.app _ v) = X.tuple := by
  obtain ⟨X, Y, f, hf⟩ := exists_edge_eq
    (⟨σ.app _ (L.σ 0 v), app_mem_singleModules σ hσ _⟩ : (singleModules k : SSet.{u + 1}) _⦋1⦌)
  refine ⟨X, ?_⟩
  have h : σ.app _ v = (moduleFamily k).δ 1 (edge f) := by
    rw [hf, ← SSet.δ_naturality_apply]
    exact congrArg (σ.app _) (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) v).symm
  exact (congrArg tupleOf h).trans (tupleOf_δ_one_edge f)

include hσ in
omit [Algebra ℚ k] in
/-- The value at an edge is the edge of a map of pairs. -/
theorem exists_edgeMap (ε : L _⦋1⦌) {X Y : SemifreePair k}
    (hX : tupleOf (σ.app _ (L.δ 1 ε)) = X.tuple) (hY : tupleOf (σ.app _ (L.δ 0 ε)) = Y.tuple) :
    ∃ f : X ⟶ Y, edge f = σ.app _ ε := by
  obtain ⟨X', Y', f, hf⟩ := exists_edge_eq
    (⟨σ.app _ ε, app_mem_singleModules σ hσ _⟩ : (singleModules k : SSet.{u + 1}) _⦋1⦌)
  obtain rfl : X' = X := eq_of_tuple_eq (((tupleOf_δ_one_edge f).symm.trans (congrArg tupleOf
    ((congrArg _ hf).trans (SSet.δ_naturality_apply σ 1 ε).symm))).trans hX)
  obtain rfl : Y' = Y := eq_of_tuple_eq (((tupleOf_δ_zero_edge f).symm.trans (congrArg tupleOf
    ((congrArg _ hf).trans (SSet.δ_naturality_apply σ 0 ε).symm))).trans hY)
  exact ⟨f, hf⟩

omit [Algebra ℚ k] in
/-- The map of algebras of a map of pairs is determined by the algebras below its edge. -/
theorem algMap_eq_of_edge {X Y : SemifreePair k} (f : X ⟶ Y) {φ : X.alg.1 ⟶ Y.alg.1}
    (h : (moduleFamilyToAlgebra k).app _ (edge f) = (algebraEdge φ).edge) : algMap f = φ := by
  rw [moduleFamilyToAlgebra_edge] at h
  rw [← simplexMap_algebraEdge φ, ← simplexMap_algebraEdge (algMap f)]
  congr 1

end SemifreePair

namespace Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)

/-- The family of a sheaf has one position. -/
theorem sectionMap_comp_toNFin :
    sectionMap Y F ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
  obtain ⟨⟨⟨s, t⟩, h, hc⟩, hF⟩ := F
  obtain rfl : t = NFin.pt.{u + 1} 1 := (vertex_mem_fibre_iff (qcohProj Y) _ _).1 hF
  replace h : ((ihom (dgPoints Y : SSet.{u + 1})).map (moduleFamilyProj k)).app _ s =
      (MonoidalClosed.curry (dgPoints.algebra Y ▷ NFin.{u + 1})).app _ (NFin.pt.{u + 1} 1) := h
  have h' : (homVertexEquiv _ _).symm s ≫ moduleFamilyProj k =
      lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) ≫ dgPoints.algebra Y ▷ NFin.{u + 1} := by
    have e := homVertexEquiv_symm_app_eq_lift_comp_uncurry
      (MonoidalClosed.curry (dgPoints.algebra Y ▷ NFin.{u + 1})) (NFin.pt.{u + 1} 1)
    rw [MonoidalClosed.uncurry_curry] at e
    exact Eq.trans (congrArg (homVertexEquiv _ _).symm h) e
  have h'' := congrArg (· ≫ snd _ _) h'
  simp only [moduleFamilyProj, Category.assoc, lift_snd, whiskerRight_snd] at h''
  exact h''

/-- The family of a sheaf sends maps of points to coCartesian edges. -/
theorem isCoCartesianEdge_sectionMap_app (e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌) :
    IsCoCartesianEdge (moduleFamilyProj k) ((sectionMap Y F).app _ e) :=
  (vertex_mem_fullSubcomplex_iff _).1 F.1.2.2 e

end Prestack

end DerivedGeometry
