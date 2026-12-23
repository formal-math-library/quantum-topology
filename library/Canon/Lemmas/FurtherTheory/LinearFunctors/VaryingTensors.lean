import Canon.Lemmas.FurtherTheory.InfinityCat.AssociativeCut
import Canon.Lemmas.FurtherTheory.LinearFunctors.UnitValue
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.Stable.Powers
import Canon.Lemmas.InfinityCat.Stable.RightExactPrecomposition
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence

/-!
# Functors over a monoidal infinity-category that are not linear

Let `A` be a monoidal infinity-category and `C` a simplicial object of `A`.  Tensoring the objects
over `[n]` of `A`, as a module over itself, with the value of `C` at `[n]` is a functor over `A`,
which on objects without acting objects is tensoring with the value at `[0]`.  It is linear only if
`C` sends the last vertex of `[1]` to an invertible edge.  For the powers of a unit that is not zero
this fails.

## Main definitions and results

* `FurtherTheory.UnitValue.Tensors.varying`: the functor.
* `FurtherTheory.UnitValue.Tensors.isInvertibleEdge_of_isLinearFunctor_varying`
* `FurtherTheory.UnitValue.exists_not_isLinearFunctor`: a functor that is not linear.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat leftModuleOfFunctor

namespace FurtherTheory.UnitValue

variable {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1} (E : Tensors p (toAlgebra p (𝟙 A)))

/-- Tensoring with the unit from the left is an equivalence. -/
theorem isEquivalence_unit_left (hp : IsDeltaMonoidal 1 p)
    {u₀ : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) _⦋0⦌}
    (hu : IsMonoidalUnit p ((source₀ p).app _ u₀)) :
    InfinityCat.IsEquivalence (lift (SSet.const u₀) (𝟙 _) ≫ E.value₀) := by
  obtain ⟨T, hT⟩ := hp.exists_isMonoidalProduct
  have hS := isEquivalence_source₀ hp
  obtain ⟨_, _, -⟩ := id hS
  refine hS.of_comp_right (hS.of_areNaturallyEquivalent (AreNaturallyEquivalent.symm ?_))
  have h₁ := (areNaturallyEquivalent_value₀ E hp hT).comp_left (lift (SSet.const u₀) (𝟙 _))
  have h₂ := (FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_unit_left hT hu).comp_left
    (source₀ p)
  have e : lift (SSet.const u₀) (𝟙 _) ≫ (source₀ p ⊗ₘ source₀ p) ≫ T =
      source₀ p ≫ lift (SSet.const ((source₀ p).app _ u₀)) (𝟙 _) ≫ T := by
    rw [lift_map_assoc, comp_lift_assoc, const_comp, comp_const, Category.comp_id,
      Category.id_comp]
  rw [e] at h₁
  rw [Category.comp_id] at h₂
  rw [Category.assoc]
  exact h₁.trans h₂

/-- Up to equivalence every object without acting objects is the end of a coCartesian edge that
forgets one acting object. -/
theorem exists_isCoCartesianEdge_lastVertex {M : SSet.{u}} {r : M ⟶ A} (hM : IsLeftTensored p r)
    (x : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌)
    (a : (fibre p (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) _⦋0⦌) :
    ∃ (e : M _⦋1⦌) (y : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌) (i : SSet.Edge x y),
      M.δ 0 e = y.1 ∧ (r ≫ p).app _ e = (NDelta.lastVertexEdge 1).edge ∧
        IsCoCartesianEdge (r ≫ p) e ∧ IsInvertibleEdge i := by
  obtain ⟨F, hF, _, _, G, -, h⟩ := hM.segal 1
  obtain ⟨j, hj⟩ := h.symm.exists_edge (a, x)
  obtain ⟨e, -, h₀, he, hec⟩ := hF.exists_isCoCartesianEdge (G.app _ (a, x))
  exact ⟨e, _, j.map (snd _ _), h₀, he, hec, hj.map _⟩

namespace Tensors

section Varying

variable (C : NDelta.{u} 1 ⟶ (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}))

/-- The tensor products of the objects over `[n]` with the value of a simplicial object at `[n]`. -/
noncomputable def varying : leftModuleOfFunctor p (𝟙 A) ⟶ leftModuleOfFunctor p (𝟙 A) :=
  lift (𝟙 _) ((toAlgebra p (𝟙 A) ≫ p) ≫ C) ≫ E.value

/-- They keep the acting objects. -/
theorem varying_comp : E.varying C ≫ toAlgebra p (𝟙 A) = toAlgebra p (𝟙 A) := by
  rw [varying, Category.assoc, E.value_comp, lift_fst_assoc, Category.id_comp]

/-- Without acting objects they are the tensor products with the value at `[0]`. -/
theorem fibreMap_varying
    (h : E.varying C ≫ toAlgebra p (𝟙 A) ≫ p = toAlgebra p (𝟙 A) ≫ p) :
    fibreMap (E.varying C) h (NDelta.pt fun _ => ⦋0⦌) =
      lift (𝟙 _) (SSet.const (C.app _ (NDelta.pt fun _ => ⦋0⦌))) ≫ E.value₀ := by
  refine (cancel_mono (tensoredUnderlying p (toAlgebra p (𝟙 A))).ι).1
    ((Subcomplex.lift_ι _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
  rw [varying, E.value₀_ι, lift_whiskerRight_assoc, Category.id_comp, comp_lift_assoc,
    Category.comp_id, ← Category.assoc _ _ C, fibre_ι_comp, const_comp]

/-- **They are linear only if the simplicial object does not vary**: then it sends the last vertex
of `[1]` to an invertible edge. -/
theorem isInvertibleEdge_of_isLinearFunctor_varying (hp : IsDeltaMonoidal 1 p)
    (h : IsLinearFunctor p (toAlgebra p (𝟙 A)) (toAlgebra p (𝟙 A)) (E.varying C)) :
    IsInvertibleEdge ((NDelta.lastVertexEdge 1).map C) := by
  have hM := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hp (isMonoidalFunctor_id p)
  obtain ⟨u₀, hu⟩ := exists_unit hp
  obtain ⟨e, y, i, h₀, he, hec, hi⟩ :=
    exists_isCoCartesianEdge_lastVertex hM u₀ ((source₀ p).app _ u₀)
  have hy := FoundationalLemmas.MonoidalTensor.isMonoidalUnit_of_isInvertibleEdge hu
    (hi.map (source₀ p))
  refine (isEquivalence_unit_left E hp hy).isInvertibleEdge_of_map _ ?_
  have := quasicategory_nDelta_one.{u}
  have := hM.isCoCartesianFibration.1
  let U : SSet.{u} := leftModuleOfFunctor p (𝟙 A)
  let M₀ := tensoredUnderlying p (toAlgebra p (𝟙 A))
  let c : (M₀ : SSet.{u}) _⦋1⦌ := C.app _ (NDelta.lastVertexEdge 1).edge
  -- the triangle from `e` tensored with the value at `[1]` to `e` tensored with the edge `c`
  let t : U _⦋2⦌ := E.value.app _ (U.σ 1 e, (M₀ : SSet.{u}).σ 0 c)
  have key : ∀ i : Fin 3, U.δ i t =
      E.value.app _ (U.δ i (U.σ 1 e), (M₀ : SSet.{u}).δ i ((M₀ : SSet.{u}).σ 0 c)) := fun i =>
    (δ_naturality_apply E.value i _).symm
  have t₂ : U.δ 2 t = (lift (𝟙 U) (SSet.const ((M₀ : SSet.{u}).δ 1 c)) ≫ E.value).app _ e :=
    (key 2).trans (congrArg (E.value.app (op ⦋1⦌)) (Prod.ext (δ_comp_σ_succ_apply 1 e)
      ((δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) c).trans
        (InfinityCat.const_app_one _ _).symm)))
  have t₁ : U.δ 1 t = (E.varying C).app _ e :=
    (key 1).trans (congrArg (E.value.app (op ⦋1⦌)) (Prod.ext (δ_comp_σ_self_apply 1 e)
      ((δ_comp_σ_succ_apply 0 c).trans (congrArg (C.app _) he.symm))))
  have t₀ : U.δ 0 t = E.value.app _ (U.σ 0 y.1, c) :=
    (key 0).trans (congrArg (E.value.app (op ⦋1⦌)) (Prod.ext
      ((δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl e).trans (congrArg (U.σ 0) h₀))
        (δ_comp_σ_self_apply 0 c)))
  have ht := IsCoCartesianEdge.second_of_triangle this t
    (t₂ ▸ (E.isLinearFunctor hM _).2 e hec) (t₁ ▸ h.2 e hec)
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre (p := toAlgebra p (𝟙 A) ≫ p)
    (((NDelta.lastVertexEdge 1).map C).map (lift (SSet.const y) (𝟙 _) ≫ E.value₀))
    ((congrArg (IsCoCartesianEdge _) ((congrArg (fun z : (M₀ : SSet.{u}) _⦋1⦌ =>
      E.value.app (op ⦋1⦌) (z.1, c)) (InfinityCat.const_app_one y c)).trans t₀.symm)).mpr ht)
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end Varying

end Tensors

/-- The functor `[n] ↦ {0, …, n}` from `Δ` to finite sets, on nerves of opposites. -/
def deltaToFin : NDelta.{u} 1 ⟶ nerve FintypeCat.Skeleton.{u}ᵒᵖ where
  app _ := ↾fun c => c ⋙ AssociativeCut.toSimplexOp ⋙ simplexToFin.op

/-- **A functor over `A` that is not linear.**  Let `A` be a stable monoidal infinity-category with
units that are not zero.  Then `A`, as a module over itself, has an endomorphism over `A` that is
right exact on objects without acting objects and is not linear: it tensors the objects over `[n]`
with the power `1ⁿ⁺¹` of the unit. -/
theorem exists_not_isLinearFunctor (hp : IsDeltaMonoidal 1 p)
    (hs : IsStableCategory (deltaUnderlying 1 p : SSet.{u}))
    (hu : ∀ x, IsMonoidalUnit p x → ¬ IsZeroVertex (deltaUnderlying 1 p : SSet.{u}) x) :
    ∃ (F : leftModuleOfFunctor p (𝟙 A) ⟶ leftModuleOfFunctor p (𝟙 A))
      (h : F ≫ toAlgebra p (𝟙 A) = toAlgebra p (𝟙 A)),
      SSet.IsRightExact (fibreMap F (p := toAlgebra p (𝟙 A) ≫ p) (q := toAlgebra p (𝟙 A) ≫ p)
        (by rw [← Category.assoc, h]) (NDelta.pt fun _ => ⦋0⦌)) ∧
      ¬ IsLinearFunctor p (toAlgebra p (𝟙 A)) (toAlgebra p (𝟙 A)) F := by
  obtain ⟨E⟩ := nonempty_tensors
    (LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hp (isMonoidalFunctor_id p))
  obtain ⟨u₀, hu₀⟩ := exists_unit hp
  have hS := isEquivalence_source₀ hp
  obtain ⟨_, _, S, h₁, h₂⟩ := id hS
  have hs' : IsStableCategory (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) :=
    isStableCategory_of_isEquivalence (F := S)
      ⟨inferInstance, inferInstance, _, h₂.symm, h₁.symm⟩ hs
  obtain ⟨P, hP⟩ := exists_isPowerFunctor_of_isStableCategory hs' u₀
  refine ⟨E.varying (deltaToFin ≫ P), E.varying_comp _, ?_, fun h => ?_⟩
  · obtain ⟨⟨e, he⟩, -⟩ := hP
    obtain ⟨I⟩ := he.nonempty_invStruct
    have hc := FoundationalLemmas.MonoidalTensor.isMonoidalUnit_of_isInvertibleEdge hu₀
      (InfinityCat.IsInvertibleEdge.map (e := I.inv) ⟨e, e, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩ (source₀ p))
    rw [E.fibreMap_varying]
    exact (isEquivalence_unit_right E hp hc).isRightExact
  · have hi := E.isInvertibleEdge_of_isLinearFunctor_varying _ hp h
    refine hu _ hu₀ (hS.isZeroVertex_app (isZeroVertex_of_isInvertibleEdge_cofanLeg hs' hP
      (i := ⟨1⟩) (isInvertibleEdge_of_edge_eq ?_ hi)))
    exact congrArg (P.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)

end FurtherTheory.UnitValue
