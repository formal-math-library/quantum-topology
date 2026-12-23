/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.Opposite
import Canon.Lemmas.KTheory.PushForward.TubeOrientation
import Canon.Lemmas.KTheory.Spinors.DirectSum
import Canon.Lemmas.FurtherNotions.SurfaceComponents.TubeAlong
import Canon.Lemmas.FurtherProofs.PushForward.LinearActions
import Canon.Lemmas.FurtherProofs.PushForward.ThomPower

/-!
# Tubes with spinors

An open embedding of the product of a space with a representation in the product of another space
with a representation, both with spinors, gives images of classes.  Such tubes restrict to other
groups and have products.

## Main definitions

* `FurtherNotions.SurfaceComponents.SpinorTube`: tubes with spinors.
* `FurtherNotions.SurfaceComponents.SpinorTube.IsImage`: images along them.
* `FurtherNotions.SurfaceComponents.HasThomProducts`: products of Thom classes are Thom classes.

## Main results

* `FurtherNotions.SurfaceComponents.SpinorTube.exists_along`: restriction to another group.
* `FurtherNotions.SurfaceComponents.SpinorTube.exists_prod`: products.
-/

noncomputable section

open KTheory KTheory.CompactOperatorBundle Topology
open scoped Matrix.Norms.L2Operator

namespace FurtherNotions.SurfaceComponents

/-- A **tube with spinors**: an open embedding of `Y × V` in `X × W`, for two representations `V`
and `W` with spinors. -/
structure SpinorTube (G Y X : Type) [Group G] [TopologicalSpace G] [TopologicalSpace Y]
    [MulAction G Y] [TopologicalSpace X] [MulAction G X] where
  /-- The representation `V`. -/
  Source : Type
  [sourceAddCommGroup : AddCommGroup Source]
  [sourceModule : Module ℝ Source]
  [sourceTopologicalSpace : TopologicalSpace Source]
  [sourceT2Space : T2Space Source]
  [sourceIsTopologicalAddGroup : IsTopologicalAddGroup Source]
  [sourceContinuousSMulReal : ContinuousSMul ℝ Source]
  [sourceMulAction : MulAction G Source]
  [sourceContinuousSMul : ContinuousSMul G Source]
  /-- Its square length. -/
  sourceForm : Source → ℝ
  /-- Its spinors. -/
  source : SpinorModule G Source sourceForm
  /-- The representation `W`. -/
  Target : Type
  [targetAddCommGroup : AddCommGroup Target]
  [targetModule : Module ℝ Target]
  [targetTopologicalSpace : TopologicalSpace Target]
  [targetT2Space : T2Space Target]
  [targetMulAction : MulAction G Target]
  [targetContinuousSMul : ContinuousSMul G Target]
  /-- Its square length. -/
  targetForm : Target → ℝ
  /-- Its spinors. -/
  target : SpinorModule G Target targetForm
  /-- The embedding. -/
  map : EquivariantMap G (Y × Source) (X × Target)
  isOpenEmbedding_map : IsOpenEmbedding map.1

namespace SpinorTube

section instances

variable {G Y X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Y] [MulAction G Y]
  [TopologicalSpace X] [MulAction G X] (C : SpinorTube G Y X)

instance : AddCommGroup C.Source := C.sourceAddCommGroup
instance : Module ℝ C.Source := C.sourceModule
instance : TopologicalSpace C.Source := C.sourceTopologicalSpace
instance : T2Space C.Source := C.sourceT2Space
instance : IsTopologicalAddGroup C.Source := C.sourceIsTopologicalAddGroup
instance : ContinuousSMul ℝ C.Source := C.sourceContinuousSMulReal
instance : MulAction G C.Source := C.sourceMulAction
instance : ContinuousSMul G C.Source := C.sourceContinuousSMul
instance : AddCommGroup C.Target := C.targetAddCommGroup
instance : Module ℝ C.Target := C.targetModule
instance : TopologicalSpace C.Target := C.targetTopologicalSpace
instance : T2Space C.Target := C.targetT2Space
instance : MulAction G C.Target := C.targetMulAction
instance : ContinuousSMul G C.Target := C.targetContinuousSMul

end instances

variable {G Y X H A P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace A] [MulAction G A] [TopologicalSpace P] [MulAction G P]

/-- The class `y` is the **image of `x` along the tube**. -/
def IsImage (C : SpinorTube G Y X) (α : CompactOperatorBundle G Y H A)
    (τ : CompactOperatorBundle G X H P) (x : equivariantK0 α.action) (y : equivariantK0 τ.action) :
    Prop :=
  IsStableTubeImage α τ C.isOpenEmbedding_map C.source.thomClass C.target.thomClass x y

/-- **Tubes restrict to other groups**, with the images along them. -/
theorem exists_along [T2Space Y] (C : SpinorTube G Y X) {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [CompactSpace Γ] (φ : Γ →ₜ* G) :
    ∃ C' : SpinorTube Γ (Along φ Y) (Along φ X),
      (∀ y, (C'.map.1 (y, 0)).1 = Along.mk φ (C.map.1 (y.out, 0)).1) ∧
      ∀ {H A P : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [Nontrivial H] [TopologicalSpace A] [MulAction G A] [TopologicalSpace P] [MulAction G P]
        {α : CompactOperatorBundle G Y H A} {τ : CompactOperatorBundle G X H P} {x y},
        C.IsImage α τ x y →
          C'.IsImage (α.along φ) (τ.along φ) (α.alongK0 φ x) (τ.alongK0 φ y) := by
  let C' : SpinorTube Γ (Along φ Y) (Along φ X) :=
    { Source := Along φ C.Source
      sourceForm := fun v => C.sourceForm v.out
      source := C.source.along φ
      Target := Along φ C.Target
      targetForm := fun v => C.targetForm v.out
      target := C.target.along φ
      map := ⟨⟨fun q => (Along.mk φ (C.map.1 (q.1.out, q.2.out)).1,
        Along.mk φ (C.map.1 (q.1.out, q.2.out)).2), C.map.1.continuous⟩,
          fun g q => C.map.2 (φ g) (q.1.out, q.2.out)⟩
      isOpenEmbedding_map := C.isOpenEmbedding_map }
  refine ⟨C', fun _ => rfl, fun {H A P} _ _ _ _ _ _ _ _ {α τ x y} h => ?_⟩
  have h' := IsStableTubeImage.along h φ C'.isOpenEmbedding_map fun _ => rfl
  rw [C.source.scalarPull_thomClass, C.target.scalarPull_thomClass] at h'
  exact h'

end SpinorTube

section join

variable {G Y Y₁ Y₂ X X₁ X₂ V₁ V₂ W₁ W₂ : Type} [Group G]
  [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace Y₁] [MulAction G Y₁]
  [TopologicalSpace Y₂] [MulAction G Y₂] [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace X₁] [MulAction G X₁] [TopologicalSpace X₂] [MulAction G X₂]
  [TopologicalSpace V₁] [MulAction G V₁] [TopologicalSpace V₂] [MulAction G V₂]
  [TopologicalSpace W₁] [MulAction G W₁] [TopologicalSpace W₂] [MulAction G W₂]

/-- The product of two open embeddings, in other coordinates. -/
theorem exists_joinedEmbedding {f : EquivariantMap G (Y₁ × Y₂) Y} (hf : IsHomeomorph f.1)
    {g : EquivariantMap G (X₁ × X₂) X} (hg : IsHomeomorph g.1)
    {j₁ : EquivariantMap G (Y₁ × V₁) (X₁ × W₁)} (hj₁ : IsOpenEmbedding j₁.1)
    {j₂ : EquivariantMap G (Y₂ × V₂) (X₂ × W₂)} (hj₂ : IsOpenEmbedding j₂.1) :
    ∃ j : EquivariantMap G (Y × (V₁ × V₂)) (X × (W₁ × W₂)), IsOpenEmbedding j.1 ∧
      ∀ q₁ q₂, j.1 (f.1 (q₁.1, q₂.1), (q₁.2, q₂.2)) =
        (g.1 ((j₁.1 q₁).1, (j₂.1 q₂).1), ((j₁.1 q₁).2, (j₂.1 q₂).2)) := by
  let s : EquivariantMap G ((Y₁ × Y₂) × (V₁ × V₂)) ((Y₁ × V₁) × (Y₂ × V₂)) :=
    ⟨⟨fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2)), by fun_prop⟩, fun _ _ => rfl⟩
  let s' : EquivariantMap G ((X₁ × W₁) × (X₂ × W₂)) ((X₁ × X₂) × (W₁ × W₂)) :=
    ⟨⟨fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2)), by fun_prop⟩, fun _ _ => rfl⟩
  refine ⟨(g.prodMap ⟨ContinuousMap.id _, fun _ _ => rfl⟩).compMap (s'.compMap
    ((j₁.prodMap j₂).compMap (s.compMap ((EquivariantMap.symm f hf).prodMap
      ⟨ContinuousMap.id _, fun _ _ => rfl⟩)))), ?_, fun q₁ q₂ => ?_⟩
  · exact (hg.isOpenEmbedding.prodMap IsOpenEmbedding.id).comp
      ((Homeomorph.prodProdProdComm X₁ W₁ X₂ W₂).isOpenEmbedding.comp ((hj₁.prodMap hj₂).comp
        ((Homeomorph.prodProdProdComm Y₁ Y₂ V₁ V₂).isOpenEmbedding.comp
          ((hf.homeomorph f.1).symm.isOpenEmbedding.prodMap IsOpenEmbedding.id))))
  · exact congrArg (fun y : Y₁ × Y₂ => (g.1 ((j₁.1 (y.1, q₁.2)).1, (j₂.1 (y.2, q₂.2)).1),
      ((j₁.1 (y.1, q₁.2)).2, (j₂.1 (y.2, q₂.2)).2)))
        ((hf.homeomorph f.1).symm_apply_apply (q₁.1, q₂.1))

end join

/-- The products of Thom classes of the group `G` are **Thom classes of spinors** of the sums. -/
def HasThomProducts (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] : Prop :=
  ∀ {V W : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [MulAction G V]
    [ContinuousSMul G V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W]
    [MulAction G W] [ContinuousSMul G W] {q : V → ℝ} {r : W → ℝ} (S : SpinorModule G V q)
    (T : SpinorModule G W r), ∃ U : SpinorModule G (V × W) fun v => q v.1 + r v.2,
      (trivialPairing G V W).IsProduct S.thomClass T.thomClass U.thomClass

open LieAlgebra.IsKilling ConjugationTwisting in
/-- **Products of Thom classes** are Thom classes for powers of a simply connected compact group,
as its representation ring has no units but signs. -/
theorem hasThomProducts_pi {n : Type} [Fintype n] [DecidableEq n]
    {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G] {L : Type} [LieRing L]
    [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) (k : ℕ) :
    HasThomProducts (Fin k → G) := by
  intro V W _ _ _ _ _ _ _ _ _ _ _ _ q r S T
  let i : EquivariantMap (Fin k → G) (V × W) (V × W) := ⟨ContinuousMap.id _, fun _ _ => rfl⟩
  obtain ⟨η, hη⟩ := FurtherProofs.PushForward.exists_scalarPush_thomClass hG (S₁ := S) (S₂ := T)
    rfl rfl (S.prod T) i IsOpenEmbedding.id Function.surjective_id
  obtain ⟨u, hu, -⟩ := (trivialPairing (Fin k → G) V W).existsUnique_isProduct IsHomeomorph.id
    S.augmentation_thomClass_eq_zero T.augmentation_thomClass_eq_zero
  have h := (scalarPush_id IsOpenEmbedding.id (fun _ => rfl) u).symm.trans (hη u hu)
  rcases Int.units_eq_one_or η with rfl | rfl
  · exact ⟨S.prod T, ((one_zsmul _).symm.trans h.symm) ▸ hu⟩
  · refine ⟨(S.prod T).opposite, ?_⟩
    rw [SpinorModule.thomClass_opposite, ← neg_one_zsmul]
    exact h ▸ hu

variable {G Y Y₁ Y₂ X X₁ X₂ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Y₁] [MulAction G Y₁] [ContinuousSMul G Y₁]
  [TopologicalSpace Y₂] [MulAction G Y₂] [ContinuousSMul G Y₂]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X₁] [T2Space X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [T2Space X₂] [MulAction G X₂] [ContinuousSMul G X₂]

/-- **Products of tubes**, with exterior products of images along them. -/
theorem SpinorTube.exists_prod (hG : HasThomProducts G) (C₁ : SpinorTube G Y₁ X₁)
    (C₂ : SpinorTube G Y₂ X₂) {f : EquivariantMap G (Y₁ × Y₂) Y} (hf : IsHomeomorph f.1)
    {g : EquivariantMap G (X₁ × X₂) X} (hg : IsHomeomorph g.1) :
    ∃ C : SpinorTube G Y X,
      (∀ y₁ y₂, (C.map.1 (f.1 (y₁, y₂), 0)).1 =
        g.1 ((C₁.map.1 (y₁, 0)).1, (C₂.map.1 (y₂, 0)).1)) ∧
      ∀ {H A A₁ A₂ P P₁ P₂ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [Nontrivial H] [TopologicalSpace A] [MulAction G A] [TopologicalSpace A₁] [MulAction G A₁]
        [TopologicalSpace A₂] [MulAction G A₂] [TopologicalSpace P] [MulAction G P]
        [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
        {α : CompactOperatorBundle G Y H A} {α₁ : CompactOperatorBundle G Y₁ H A₁}
        {α₂ : CompactOperatorBundle G Y₂ H A₂} {τ : CompactOperatorBundle G X H P}
        {τ₁ : CompactOperatorBundle G X₁ H P₁} {τ₂ : CompactOperatorBundle G X₂ H P₂}
        (μ : Pairing α₁ α₂ α f) (ν : Pairing τ₁ τ₂ τ g) {x₁ x₂ x y₁ y₂ y},
        C₁.IsImage α₁ τ₁ x₁ y₁ → C₂.IsImage α₂ τ₂ x₂ y₂ → μ.IsProduct x₁ x₂ x →
          ν.IsProduct y₁ y₂ y → C.IsImage α τ x y := by
  obtain ⟨S, hS⟩ := hG C₁.source C₂.source
  obtain ⟨T, hT⟩ := hG C₁.target C₂.target
  obtain ⟨j, hj, hjq⟩ := exists_joinedEmbedding hf hg C₁.isOpenEmbedding_map C₂.isOpenEmbedding_map
  exact ⟨⟨C₁.Source × C₂.Source, _, S, C₁.Target × C₂.Target, _, T, j, hj⟩,
    fun y₁ y₂ => congrArg Prod.fst (hjq (y₁, 0) (y₂, 0)),
    fun μ ν _ _ _ _ _ _ h₁ h₂ hx hy => IsStableTubeImage.prod hf hg μ ν hj hjq hS hT h₁ h₂ hx hy⟩

end FurtherNotions.SurfaceComponents
