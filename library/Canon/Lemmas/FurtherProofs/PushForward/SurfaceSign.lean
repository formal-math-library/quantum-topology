/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.BaseChart
import Canon.Lemmas.FurtherProofs.PushForward.FixedOrigin
import Canon.Lemmas.FurtherProofs.PushForward.LinearActions
import Canon.Lemmas.FurtherProofs.PushForward.SurfaceIsotopy
import Canon.Lemmas.FurtherProofs.PushForward.TubePush

/-!
# The sign of a surface near its trivial connection

A tubular embedding of a surface is near the trivial connection an open embedding of a
representation, and the tube around the units of the outgoing circles is another.  They push
generators to the same class up to a sign, which is the same for all tubular embeddings and
twistings, as these embeddings are isotopic.

## Main results

* `KTheory.ConjugationTwisting.isOpenEmbedding_baseData`: the coordinates near the trivial
  connection.
* `KTheory.ConjugationTwisting.exists_surfaceSign`: the sign.
-/

noncomputable section

open Topology Set
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

open CompactOperatorBundle LieAlgebra.IsKilling FurtherProofs.PushForward

attribute [local instance 10000] baseGroup baseMonoid conjugationAction powerMonoid circlesAction
  connectionAction sourceAction targetAction tubeAction incomingTubeAction

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {g p m d : ℕ}

section vectors

variable (G g p m d)

/-- Equivariant maps of the normal bundle of a surface to the thickening of its outgoing circles. -/
abbrev NormalMap : Type :=
  EquivariantMap (Fin (m + 1) → G) (SuspendedConnection G g p m d × SourceNormal G g p m d)
    (CirclePower G d (m + 1) × TargetNormal G g p m d)

/-- The vectors at the trivial connection of a surface, with the normal ones. -/
abbrev SourceVectors : Type :=
  Directions G g m × Along (diagonalHom G (m + 1)) (IncomingTube G p m d × SourceNormal G g p m d)

/-- The vectors at the trivial connections of the outgoing circles, with the thickening. -/
abbrev TargetVectors : Type :=
  Along (diagonalHom G (m + 1)) ((Fin (m + 1) → ThomSpace G d) × TargetNormal G g p m d)

/-- The action on the vectors of the surface. -/
abbrev sourceVectorsAction : MulAction G (SourceVectors G g p m d) :=
  inferInstance

/-- The action on the vectors of the circles. -/
abbrev targetVectorsAction : MulAction G (TargetVectors G g p m d) :=
  inferInstance

attribute [local instance 10000] sourceVectorsAction targetVectorsAction

/-- The action on the vectors of the surface is continuous. -/
theorem continuousSMul_sourceVectors : ContinuousSMul G (SourceVectors G g p m d) := by
  have h1 := continuousSMul_incomingTube G p m d
  have h2 : ContinuousSMul (Fin (m + 1) → G) (SourceNormal G g p m d) := inferInstance
  have h3 : ContinuousSMul (Fin (m + 1) → G) (IncomingTube G p m d × SourceNormal G g p m d) :=
    inferInstance
  have h4 : ContinuousSMul G (Directions G g m) := inferInstance
  infer_instance

/-- The action on the vectors of the circles is continuous. -/
theorem continuousSMul_targetVectors : ContinuousSMul G (TargetVectors G g p m d) := by
  have h1 := continuousSMul_tube G d (m + 1)
  have h2 : @ContinuousSMul (Fin (m + 1) → G) (TargetNormal G g p m d)
    (targetAction G g p m d).toSMul _ _ := Prod.continuousSMul
  have h3 : ContinuousSMul (Fin (m + 1) → G)
    ((Fin (m + 1) → ThomSpace G d) × TargetNormal G g p m d) := inferInstance
  infer_instance

variable {G g p m d}

/-- The group acts on the vectors of the surface by linear maps. -/
theorem isLinearMap_source (u : G) : IsLinearMap ℝ fun v : SourceVectors G g p m d => u • v where
  map_add v w := smul_add u v w
  map_smul c v := smul_comm u c v

/-- The group acts on the vectors of the circles by linear maps. -/
theorem isLinearMap_target (u : G) : IsLinearMap ℝ fun v : TargetVectors G g p m d => u • v where
  map_add v w := smul_add u v w
  map_smul c v := Prod.ext (funext fun i => smul_comm u c (v.out.1 i))
    (smul_comm (diagonalHom G (m + 1) u) c v.out.2)

end vectors

attribute [local instance 10000] sourceVectorsAction targetVectorsAction
  continuousSMul_sourceVectors continuousSMul_targetVectors

variable [CompactSpace G] {ε : ℝ}

/-- The exponential of a small ball of the Lie algebra is an open embedding. -/
theorem isOpenEmbedding_expGroup_squeeze (hε : IsOpenEmbedding (circlesTube G d ε 1).1) :
    IsOpenEmbedding fun A : AdjointSpace G => expGroup (squeeze ε (liePoint A)) :=
  isOpenEmbedding_of_isotopy (f := fun _ : WithTrivialAction G (EuclideanSpace ℝ (Fin d)) =>
    fun A : AdjointSpace G => expGroup (squeeze ε (liePoint A)))
    ((Homeomorph.funUnique (Fin 1) _).isOpenEmbedding.comp
      (hε.comp (Homeomorph.funUnique (Fin 1) _).symm.isOpenEmbedding)) 0

/-- The exponentials are coordinates of the connections near the trivial one. -/
theorem isOpenEmbedding_baseChart (hε : IsOpenEmbedding (circlesTube G d ε 1).1) :
    IsOpenEmbedding (baseChart (G := G) (g := g) (m := m) ε).1 := by
  have he := IsOpenEmbedding.piMap fun _ : Fin g ⊕ Fin m => isOpenEmbedding_expGroup_squeeze hε
  let q : (Fin g ⊕ Fin m → G) × (Fin g ⊕ Fin m → G) ≃ₜ (SurfaceSlot g 0 m → G) × (Fin m → G) :=
    { toFun := fun v => (Sum.elim (Sum.elim (fun i => v.1 (.inl i)) fun i => v.2 (.inl i))
        (Sum.elim (fun i => i.elim0) fun k => v.1 (.inr k)), fun k => v.2 (.inr k))
      invFun := fun w => (Sum.elim (fun i => w.1 (.inl (.inl i))) fun k => w.1 (.inr (.inr k)),
        Sum.elim (fun i => w.1 (.inl (.inr i))) w.2)
      left_inv := fun v => by
        refine Prod.ext (funext fun s => ?_) (funext fun s => ?_) <;> rcases s with i | k <;> rfl
      right_inv := fun w => by
        refine Prod.ext (funext fun s => ?_) rfl
        rcases s with (i | i) | i | k
        exacts [rfl, rfl, i.elim0, rfl]
      continuous_toFun := by
        refine (continuous_pi fun s => ?_).prodMk (by fun_prop)
        rcases s with (i | i) | i | k <;> simp only [Sum.elim_inl, Sum.elim_inr]
        exacts [by fun_prop, by fun_prop, i.elim0, by fun_prop]
      continuous_invFun := by
        refine (continuous_pi fun s => ?_).prodMk (continuous_pi fun s => ?_) <;>
          rcases s with i | k <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop }
  exact q.isOpenEmbedding.comp (he.prodMap he)

variable (p) in
/-- The vectors at the trivial connection as data of the surface. -/
def baseData (ε : ℝ) (v : SourceVectors G g p m d) :
    SuspendedConnection G g p m d × SourceNormal G g p m d :=
  ((fillIncoming ε).1 (((baseChart ε).1 v.1).out, v.2.out.1), v.2.out.2)

/-- They are coordinates. -/
theorem isOpenEmbedding_baseData (hε : ∀ k, IsOpenEmbedding (circlesTube G d ε k).1) :
    IsOpenEmbedding (baseData (G := G) (g := g) (m := m) (d := d) p ε) :=
  ((isOpenEmbedding_fillIncoming (hε p)).prodMap IsOpenEmbedding.id).comp
    ((Homeomorph.prodAssoc (SurfaceConnection G g 0 m) (IncomingTube G p m d)
      (SourceNormal G g p m d)).symm.isOpenEmbedding.comp
        ((isOpenEmbedding_baseChart (hε 1)).prodMap IsOpenEmbedding.id))

/-- The unit is the exponential of zero. -/
theorem expGroup_squeeze_zero : expGroup (squeeze ε (0 : lieSubmodule G)) = 1 :=
  injective_toMatrix (by
    rw [squeeze, smul_zero, toMatrix_expGroup]
    exact NormedSpace.exp_zero)

/-- **The trivial connection** is a trivial connection of the outgoing circles for any tubular
embedding of the surface. -/
theorem baseTube_zero_mem_range {π : MatrixConj G →ₗ[ℝ] AdjointSpace G}
    {j : NormalMap G g p m d} {hj : IsOpenEmbedding j.1} (h : IsSurfaceTube π j hj) :
    (baseTube p ε j).1 0 ∈
      range (alongMap (diagonalHom G (m + 1)) (outgoingTube G g p m d ε)).1 := by
  obtain ⟨-, -, f, f₀, -, -, -, hf⟩ := h
  have h1 : ∀ s, (baseData (G := G) (g := g) (m := m) (d := d) p ε 0).1.1.transport s = 1 := by
    rintro ((i | i) | i | k) <;> exact expGroup_squeeze_zero
  have h2 : ∀ k, (baseData (G := G) (g := g) (m := m) (d := d) p ε 0).1.1.tailHolonomy k = 1 :=
    fun k => expGroup_squeeze_zero
  obtain ⟨ha, hb, hc, -⟩ := hf (baseData p ε 0)
  refine ⟨Along.mk _ (0, (j.1 (baseData p ε 0)).2), Prod.ext (funext fun i => Prod.ext ?_ ?_) rfl⟩
  · refine expGroup_squeeze_zero.trans ?_
    induction i using Fin.cases with
    | zero =>
      refine injective_toMatrix (.trans ?_ ha.symm)
      rw [show (baseData (G := G) (g := g) (m := m) (d := d) p ε 0).1.1.headHolonomy = 1 by
        simp [SurfaceConnection.headHolonomy, h1, h2]]
      have h3 : (f₀ (baseData (G := G) (g := g) (m := m) (d := d) p ε 0).2.out.2.1 •
        (baseData (G := G) (g := g) (m := m) (d := d) p ε 0).2.out.2.1.out.out) = 0 := smul_zero _
      rw [h3, NormedSpace.exp_zero, mul_one]
    | succ k => exact (h2 k).symm.trans (hb k).symm
  · exact (hc i).symm

/-- **The surface near its trivial connection** moves with its embedding. -/
theorem isIsotopicAtZero_baseTube (hε : ∀ k, IsOpenEmbedding (circlesTube G d ε k).1)
    {k : Icc (0 : ℝ) 1 → NormalMap G g p m d}
    (hk : IsOpenEmbedding fun q : (SuspendedConnection G g p m d × SourceNormal G g p m d) ×
      Icc (0 : ℝ) 1 => ((k q.2).1 q.1, q.2)) (h0 : ∀ t y, (k t).1 (y, 0) = (k 0).1 (y, 0)) :
    IsIsotopicAtZero (V := SourceVectors G g p m d) (baseTube p ε (k 0)) (baseTube p ε (k 1)) :=
  ⟨fun t => baseTube p ε (k t), hk.comp ((isOpenEmbedding_baseData hε).prodMap IsOpenEmbedding.id),
    fun t => h0 t (baseData p ε 0).1, fun _ => rfl, fun _ => rfl⟩

/-- **The surface near its trivial connection** in two embeddings. -/
theorem eqvGen_baseTube (hε : ∀ k, IsOpenEmbedding (circlesTube G d ε k).1)
    {π π' : MatrixConj G →ₗ[ℝ] AdjointSpace G} {j j' : NormalMap G g p m d}
    {hj : IsOpenEmbedding j.1} {hj' : IsOpenEmbedding j'.1} (h : IsSurfaceTube π j hj)
    (h' : IsSurfaceTube π' j' hj') :
    Relation.EqvGen (IsIsotopicAtZero (V := SourceVectors G g p m d)) (baseTube p ε j)
      (baseTube p ε j') := by
  obtain ⟨s, k, hs, hs0, hs1, hk, hk0, hk1, hk2⟩ := exists_surfaceIsotopy h h'
  -- an embedding is isotopic to itself after the squeeze
  let S (t : Icc (0 : ℝ) 1) : EquivariantMap (Fin (m + 1) → G)
      (SuspendedConnection G g p m d × SourceNormal G g p m d)
      (SuspendedConnection G g p m d × SourceNormal G g p m d) :=
    ⟨⟨fun y => (y.1, (s t).1 y.2), continuous_fst.prodMk ((s t).1.continuous.comp continuous_snd)⟩,
      fun u y => Prod.ext rfl ((s t).2 u y.2)⟩
  have hS : IsOpenEmbedding fun q : (SuspendedConnection G g p m d × SourceNormal G g p m d) ×
      Icc (0 : ℝ) 1 => ((S q.2).1 q.1, q.2) :=
    (Homeomorph.prodAssoc _ _ _).symm.isOpenEmbedding.comp
      ((IsOpenEmbedding.id.prodMap hs).comp (Homeomorph.prodAssoc _ _ _).isOpenEmbedding)
  have key : ∀ {i : NormalMap G g p m d} (hi : IsOpenEmbedding i.1),
      IsIsotopicAtZero (V := SourceVectors G g p m d) (baseTube p ε i)
        (baseTube p ε (i.compMap (S 1))) := fun {i} hi => by
    have h1 := isIsotopicAtZero_baseTube (p := p) hε (k := fun t => i.compMap (S t))
      ((hi.prodMap IsOpenEmbedding.id).comp hS) fun t y =>
        congrArg (fun v => i.1 (y, v)) ((hs1 t).trans (hs1 0).symm)
    have h2 : i.compMap (S 0) = i := Subtype.ext (ContinuousMap.ext fun y =>
      congrArg (fun v => i.1 (y.1, v)) (hs0 y.2))
    rwa [h2] at h1
  have h1 : k 0 = j.compMap (S 1) := Subtype.ext (ContinuousMap.ext fun y => hk0 y.1 y.2)
  have h2 : k 1 = j'.compMap (S 1) := Subtype.ext (ContinuousMap.ext fun y => hk1 y.1 y.2)
  refine .trans _ _ _ (.rel _ _ (key hj)) (.trans _ _ _ ?_ (.symm _ _ (.rel _ _ (key hj'))))
  rw [← h1, ← h2]
  exact .rel _ _ (isIsotopicAtZero_baseTube hε hk fun t y => (hk2 t y).trans (hk2 0 y).symm)

/-- **A surface near its trivial connection** pushes generators to the classes that come from the
outgoing circles, with one sign for all tubular embeddings and twistings. -/
theorem exists_surfaceSign {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
    [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) {ε₀ : ℝ}
    (hε : ∀ k, IsOpenEmbedding (circlesTube G d ε₀ k).1)
    {u : ScalarK G (Directions G g m ×
      Along (diagonalHom G (m + 1)) (IncomingTube G p m d × SourceNormal G g p m d))}
    {u' : ScalarK G (Along (diagonalHom G (m + 1))
      ((Fin (m + 1) → ThomSpace G d) × TargetNormal G g p m d))}
    (hu₀ : u ∈ (trivialTwisting G _ ℂ).twistedK)
    (hu : ∀ z ∈ (trivialTwisting G _ ℂ).twistedK, ∃ r, z = repAct r u)
    (hu'₀ : u' ∈ (trivialTwisting G _ ℂ).twistedK)
    (hu' : ∀ z ∈ (trivialTwisting G _ ℂ).twistedK, ∃ r, z = repAct r u')
    (hu'₁ : ∀ r, repAct r u' = 0 → r = 0) :
    ∃ ε : ℤˣ, ∀ (π : MatrixConj G →ₗ[ℝ] AdjointSpace G) (j : NormalMap G g p m d)
        (hj : IsOpenEmbedding j.1), IsSurfaceTube π j hj →
      ∃ (hJ : IsOpenEmbedding (baseTube p ε₀ j).1) (hJ' : IsOpenEmbedding
          (alongMap (diagonalHom G (m + 1)) (outgoingTube G g p m d ε₀)).1),
        ∀ (H P : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          [Nontrivial H] [TopologicalSpace P] [MulAction G P]
          (τ : CompactOperatorBundle G (Along (diagonalHom G (m + 1))
            (CirclePower G d (m + 1) × TargetNormal G g p m d)) H P)
          (D : τ.PointFrames (baseTube p ε₀ j))
          (D' : τ.PointFrames (alongMap (diagonalHom G (m + 1)) (outgoingTube G g p m d ε₀)))
          (z z' : equivariantK0 τ.action),
          D.IsPush hJ u z → D'.IsPush hJ' u' z' → z = (ε : ℤ) • z' := by
  have hJ' : IsOpenEmbedding
      (alongMap (diagonalHom G (m + 1)) (outgoingTube G g p m d ε₀)).1 :=
    (hε (m + 1)).prodMap IsOpenEmbedding.id
  have := hG.simplyConnectedSpace
  have h := exists_isPush_eq_of_eqvGen (V := SourceVectors G g p m d)
    (V' := TargetVectors G g p m d) (fun u => (isLinearMap_source u).map_smul) hu₀ hJ'
    isLinearMap_target (exists_scalarPush_eq (V' := TargetVectors G g p m d) hG
      (fun u => IsLinearMap.map_smul (isLinearMap_target u)) hu'₀ hu₀ hu hu' hu'₁)
    (fun χ hχ => QuantisationTheory.SurfaceCorrespondence.character_eq_one χ hχ) hu'₀
    (ι := {j : NormalMap G g p m d // ∃ π hj, IsSurfaceTube π j hj})
    (J := fun j => baseTube p ε₀ j.1)
    (fun j => j.2.choose_spec.choose.comp (isOpenEmbedding_baseData hε))
    (fun j => baseTube_zero_mem_range j.2.choose_spec.choose_spec)
    fun j j' => eqvGen_baseTube hε j.2.choose_spec.choose_spec j'.2.choose_spec.choose_spec
  obtain ⟨ε, h⟩ := h
  exact ⟨ε, fun π j hj hπ => ⟨hj.comp (isOpenEmbedding_baseData hε), hJ', h ⟨j, π, hj, hπ⟩⟩⟩

end KTheory.ConjugationTwisting
