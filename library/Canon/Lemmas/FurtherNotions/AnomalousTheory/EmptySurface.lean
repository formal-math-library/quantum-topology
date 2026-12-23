/-
The state space of the empty surface.
-/
import Canon.Lemmas.Supplements.ColouredBoundary.UnitPart
import Canon.Lemmas.Supplements.HigherCat.RelLooping
import Canon.Lemmas.FurtherNotions.AnomalousTheory.LinearTheory

/-!
# The state space of the empty surface

An anomalous theory gives the ground field to the empty surface with the empty filling.  The closed
3-morphism of such a filling has no points, so that it comes from the unit part of the bordisms, and
a symmetric monoidal functor sends the unit part to the unit.

* `Supplements.nonempty_stateSpace_iso_of_isEmpty`: the state space of the empty surface.
-/

open CategoryTheory MonoidalCategory Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord
open Bundle PrTensor FurtherNotions
open scoped Simplicial

namespace Supplements

/-- A symmetric monoidal functor sends the closed cells of the unit part to the unit. -/
theorem GammaMonoidal.nonempty_unit_iso_of_mem_range {E : SegalGamma ⥤ NUpleSimplicialSpace 1}
    {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    {V : hoCat (E.obj (1 : ℕ)) ⥤ C} (h : GammaMonoidal V) {c : (E.obj (1 : ℕ)).Obj}
    (hc : c ∈ Set.range (objMap (E.map (SegalGamma.unitHom (1 : ℕ))))) :
    Nonempty (𝟙_ C ≅ V.obj (hoCat.mk c)) := by
  obtain ⟨e, rfl⟩ := hc
  exact ⟨h.unitIso.app (hoCat.mk e)⟩

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]

/-- A closed 3-morphism without points comes from the unit part. -/
theorem mem_range_objMap_unitHom_of_eq_empty
    {c : (closedCells 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)).Obj}
    (h : ((closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      (zeroIndex 1)).app (op ⦋0⦌) c).1.2 (0 : Fin 1) = ∅) :
    c ∈ Set.range (objMap ((closedCellsGamma 3 (n := 1) (PBordStrBdryGamma
      (EuclideanSpace ℝ (Fin 4)) E 4 4)).map (SegalGamma.unitHom (1 : ℕ)))) := by
  have h₁ := (mem_range_map_unitHom_iff _).2 h
  have h₂ := mem_range_closedCellsGamma_map_unitHom_iff 3 (n := 1)
    (A := PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) isComponentwiseMono_map_unitHom
    (zeroIndex 1) ⦋0⦌ c
  exact h₂.2 h₁

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}

/-- A closed 3-morphism whose oriented 3-manifold is empty has no points. -/
theorem eq_empty_of_positiveFrames_eq_empty
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
      Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ)
    {c : (closedCells 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)).Obj}
    {m : ℝ} (hm : m = 1 / 2)
    (h : positiveFrames (E := E) (K := zeroIndex 1) hφ c m m = ∅) :
    ((closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      (zeroIndex 1)).app (op ⦋0⦌) c).1.2 (0 : Fin 1) = ∅ := by
  subst hm
  set p := (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      (zeroIndex 1)).app (op ⦋0⦌) c with hp
  by_contra hne
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨z', hz', -, hmid⟩ := exists_mem_stableBdryTuple_between_middles p (0 : Fin 1) hz
  obtain ⟨q, -, -, hG⟩ := p.2
  have hz'' := hz'
  rw [hG] at hz''
  obtain ⟨y, V, T, hT⟩ := q.exists_linearEquiv_graph (0 : Fin 1) ⟨_, hz''.1, rfl⟩
  obtain ⟨a, ha⟩ := hφ.1.surjective y
  have hy := hφ.2.2.2.1 a
  rcases h' : φ a with ⟨y', b⟩
  obtain rfl : y' = y := by
    rw [h'] at hy
    exact hy.trans ha
  have ht : z'.1.1.2.2 = ExtSimplex.vertex 0 := ExtSimplex.eq_vertex_zero _
  have ht₀ : z.1.1.2.2 = ExtSimplex.vertex 0 := ExtSimplex.eq_vertex_zero _
  have hw : ((z'.1.1.1, z'.1.1.2.1), fun i => ((T.symm (b i) : V) : (ℕ → ℝ) × (Fin 4 → ℝ))) ∈
      positiveFrames (E := E) (K := zeroIndex 1) hφ c (1 / 2) (1 / 2) := by
    refine ⟨?_, a, fun i => ?_⟩
    · have h3 := hmid 3
      rw [ht₀] at h3
      have h4 (u v : ℝ) : (1 - 1 / 2) * u + 1 / 2 * v = (u + v) / 2 := by ring
      exact ⟨(h4 _ _).trans_le h3.1, h3.2.trans_eq (h4 _ _).symm⟩
    · have h1 : ((z'.1.1, ((T.symm (b i) : V) : (ℕ → ℝ) × (Fin 4 → ℝ))), TotalSpace.mk y' (b i)) ∈
          p.1.2 0 := by
        rw [hG]
        exact ⟨(hT _ _).2 ⟨(T.symm (b i)).2, by simp⟩, hz''.2⟩
      rw [h', show (z'.1.1.1, z'.1.1.2.1, ExtSimplex.vertex 0) = z'.1.1 by rw [← ht]]
      exact h1
  rw [h] at hw
  exact hw

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4}
  {S : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) B).Obj}
  {k : Type} [Field k] {T : SubBrTens k} {Q : BrTensPresentation T B}
  {hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ}

/-- The state space of the empty surface, with the empty filling, is the ground field. -/
theorem nonempty_stateSpace_iso_of_isEmpty (hQ : Q.IsStrictAtUnit)
    (R : {R : (symmMonoidalFun (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) B).Obj //
      IsDBrane R S}) {N : FilledSurface hφ} [IsEmpty N.filling.carrier] :
    Nonempty ((anomalousTheory hφ hQ R).1.obj N ≅ ModuleCat.of k k) := by
  have h := N.isFace.2.2.1
  rw [Set.range_eq_empty, Set.univ_inter] at h
  obtain ⟨h₁⟩ := nonempty_gammaMonoidal_linearTheory hQ R
  exact (h₁.nonempty_unit_iso_of_mem_range (mem_range_objMap_unitHom_of_eq_empty
    (eq_empty_of_positiveFrames_eq_empty hφ (by norm_num)
      (Set.image_eq_empty.1 h.symm)))).map Iso.symm

end Supplements
