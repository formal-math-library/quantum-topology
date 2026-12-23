/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Trivialisation.FrameSection
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.Actions
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.SqueezedEmbedding
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.SurfaceIso

/-!
# The twistings along the correspondence of a surface

For a compact, simply connected group of unitary matrices the twisting of the flat connections of a
surface pulled back from the incoming circles is isomorphic, along a tubular embedding and after
multiplication with one twisting of a point, to that pulled back from the outgoing circles.

## Main results

* `FurtherProofs.PushForward.exists_tubeTwisting`: the isomorphism for a given embedding.
* `FurtherProofs.PushForward.exists_connectionTwisting`: an embedding with the isomorphism.
-/

noncomputable section

open Topology Set KTheory KTheory.ConjugationTwisting AngleCocycle
open scoped Matrix.Norms.L2Operator

namespace FurtherProofs.PushForward

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction
  SemigroupAction.toSMul MulAction.toSemigroupAction

attribute [local instance 10000] baseGroup baseMonoid conjugationAction powerMonoid circlesAction
  connectionAction sourceAction targetAction

/-- An isomorphism of a twisting `σ` of `Y` with the pull-back of one of `X` along a map `j` of
`Y × V` to a space over `X`. -/
abbrev TubeIso {Γ X Y Z V H H' P Q : Type*} [Group Γ] [TopologicalSpace Γ]
    [TopologicalSpace X] [MulAction Γ X] [ContinuousSMul Γ X]
    [TopologicalSpace Y] [MulAction Γ Y] [ContinuousSMul Γ Y]
    [TopologicalSpace Z] [MulAction Γ Z] [ContinuousSMul Γ Z]
    [TopologicalSpace V] [MulAction Γ V] [ContinuousSMul Γ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H']
    [TopologicalSpace P] [MulAction Γ P] [TopologicalSpace Q] [MulAction Γ Q]
    (τ : CompactOperatorBundle Γ X H P) (σ : CompactOperatorBundle Γ Y H' Q)
    (b : EquivariantMap Γ Z X) (j : EquivariantMap Γ (Y × V) Z) : Type _ :=
  CompactOperatorBundle.Pairing σ (trivialTwisting Γ V ℂ)
    (τ.pullback (⟨b.1.comp j.1, fun u y => (congrArg b.1 (j.2 u y)).trans (b.2 u (j.1 y))⟩ :
      EquivariantMap Γ (Y × V) X))
    (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap Γ (Y × V) (Y × V))

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {δ : ℝ}

variable (G δ) in
/-- The elements of norm at most `δ` of the Lie algebra, with the adjoint action. -/
def LieBall : Type :=
  ↥(Metric.closedBall (0 : lieSubmodule G) δ)

namespace LieBall

instance : TopologicalSpace (LieBall G δ) :=
  instTopologicalSpaceSubtype

instance : T2Space (LieBall G δ) :=
  inferInstanceAs (T2Space ↥(Metric.closedBall (0 : lieSubmodule G) δ))

instance : CompactSpace (LieBall G δ) :=
  isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : lieSubmodule G) δ)

instance : LocallyPathConnectedSpace (LieBall G δ) :=
  (convex_closedBall (0 : lieSubmodule G) δ).locallyPathConnectedSpace

instance : MulAction G (LieBall G δ) where
  smul u A := ⟨liePoint (u • adjointPoint A.1), mem_closedBall_zero_iff.2
    ((norm_liePoint_smul u _).trans_le (mem_closedBall_zero_iff.1 A.2))⟩
  one_smul A := Subtype.ext (one_smul G (adjointPoint A.1))
  mul_smul u v A := Subtype.ext (mul_smul u v (adjointPoint A.1))

instance : ContinuousSMul G (LieBall G δ) :=
  have hv : Continuous fun A : LieBall G δ => adjointPoint A.1 := continuous_subtype_val
  ⟨Continuous.subtype_mk (continuous_fst.smul (hv.comp continuous_snd)) _⟩

variable [CompactSpace G]

variable (G δ) in
/-- The exponential on the ball. -/
def exp : EquivariantMap G (LieBall G δ) (Conjugation G) :=
  ⟨⟨fun A => Conjugation.mk (expGroup A.1), continuous_expGroup.comp continuous_subtype_val⟩,
    fun u A => mk_expGroup_smul u (adjointPoint A.1)⟩

/-- It is homotopic to a constant. -/
theorem homotopic_exp : ContinuousMap.Homotopic (X := LieBall G δ) (Y := G) (exp G δ).1 1 :=
  ⟨{ toFun := fun q => expGroup ((1 - q.1.1) • q.2.1)
     continuous_toFun := continuous_expGroup.comp (by fun_prop)
     map_zero_left := fun A => congrArg expGroup (by simp)
     map_one_left := fun A => (congrArg expGroup (by simp)).trans
      MultiplicationIso.expGroup_zero }⟩

/-- The centre of the ball. -/
def centre (hδ : 0 ≤ δ) : LieBall G δ :=
  ⟨0, Metric.mem_closedBall_self hδ⟩

omit [CompactSpace G] in
/-- The group fixes the centre. -/
theorem smul_centre (hδ : 0 ≤ δ) (u : G) : u • centre hδ = centre (G := G) hδ :=
  Subtype.ext (congrArg liePoint (MultiplicationIso.smul_zero_adjointSpace u))

end LieBall

/-- **The twistings along the correspondence of a surface** are isomorphic on a given tube, after
multiplication with one twisting of a point. -/
theorem exists_tubeTwisting [CompactSpace G] [SimplyConnectedSpace G]
    [LocallyPathConnectedSpace G] {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
    (hK : ¬ FiniteDimensional ℂ K) {τ : CompactOperatorBundle G (Conjugation G) K P} {d : ℕ}
    (T : PowerSystem τ d) {g p m : ℕ} {π : MatrixConj G →ₗ[ℝ] AdjointSpace G}
    {j : EquivariantMap (Fin (m + 1) → G)
      (SuspendedConnection G g p m d × SourceNormal G g p m d)
      (CirclePower G d (m + 1) × TargetNormal G g p m d)} {hj : IsOpenEmbedding j.1} {δ : ℝ}
    (hδ : 0 < δ) (hs : IsSurfaceTube π j hj) (hjδ : ∀ y, ((j.1 y).1 0).1.out =
      y.1.1.headHolonomy * expGroup (squeeze δ (liePoint y.2.out.2.1))) :
    ∃ (Q₀ : Type) (_ : TopologicalSpace Q₀) (_ : MulAction (Fin (m + 1) → G) Q₀)
      (σ₀ : CompactOperatorBundle (Fin (m + 1) → G)
        (WithTrivialAction (Fin (m + 1) → G) PUnit.{1}) K Q₀)
      (Q' : Type) (_ : TopologicalSpace Q') (_ : MulAction (Fin (m + 1) → G) Q')
      (τ' : CompactOperatorBundle (Fin (m + 1) → G) (CirclePower G d (m + 1)) K Q')
      (_ : CompactOperatorBundle.Pairing (T.twisting (m + 1)) σ₀ τ' EquivariantMap.fst)
      (Q : Type) (_ : TopologicalSpace Q) (_ : MulAction (Fin (m + 1) → G) Q)
      (σ : CompactOperatorBundle (Fin (m + 1) → G) (SuspendedConnection G g p m d) K Q)
      (_ : CompactOperatorBundle.Pairing (inSystem T) σ₀ σ EquivariantMap.fst),
      Nonempty (TubeIso τ' σ (CompactOperatorBundle.compFst
        (V := TargetNormal G g p m d) (circlesId G d (m + 1))) j) := by
  have hD : HasTrivialLineBundles (LieBall G δ) :=
    hasTrivialLineBundles_of_convex (convex_closedBall _ _) (isCompact_closedBall _ _)
  have : ContractibleSpace (LieBall G δ) :=
    (convex_closedBall (0 : lieSubmodule G) δ).contractibleSpace
      ⟨0, Metric.mem_closedBall_self hδ.le⟩
  have hl : Continuous fun y : SuspendedConnection G g p m d × SourceNormal G g p m d =>
      liePoint y.2.out.2.1 := (continuous_fst.comp continuous_snd).comp continuous_snd
  let q : C(SuspendedConnection G g p m d × SourceNormal G g p m d, LieBall G δ) :=
    ⟨fun y => ⟨squeeze δ (liePoint y.2.out.2.1),
      mem_closedBall_zero_iff.2 (norm_squeeze_lt hδ _).le⟩,
      Continuous.subtype_mk (continuous_squeeze.comp hl) _⟩
  have hq : ∀ (u : Fin (m + 1) → G) y, q (u • y) = u 0 • q y := fun u y =>
    Subtype.ext (congrArg liePoint (adjointPoint_squeeze_smul δ (u 0) y.2.out.2.1))
  let x : EquivariantMap (Fin (m + 1) → G)
      (SuspendedConnection G g p m d × SourceNormal G g p m d) (SurfaceConnection G g p m) :=
    ⟨⟨fun y => y.1.1, continuous_fst.comp continuous_fst⟩, fun _ _ => rfl⟩
  let a : EquivariantMap (Fin (m + 1) → G)
      (SuspendedConnection G g p m d × SourceNormal G g p m d) (CirclePower G d (m + 1)) :=
    ⟨⟨fun y => (j.1 y).1, continuous_fst.comp j.1.continuous⟩,
      fun u y => congrArg Prod.fst (j.2 u y)⟩
  obtain ⟨-, -, f, f₀, -, -, -, h⟩ := id hs
  exact exists_surfaceIso hK T hD
    (LieBall.smul_centre hδ.le) LieBall.homotopic_exp x q hq tubeInMap (fun _ _ => rfl) a hjδ
    fun y k => (h y).2.1 k

/-- **The twistings along the correspondence of a surface** are isomorphic on a tube, after
multiplication with one twisting of a point. -/
theorem exists_connectionTwisting [CompactSpace G] [SimplyConnectedSpace G]
    [LocallyPathConnectedSpace G] {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
    (hK : ¬ FiniteDimensional ℂ K) {τ : CompactOperatorBundle G (Conjugation G) K P} {d : ℕ}
    (T : PowerSystem τ d) (g p m : ℕ) :
    ∃ (Q₀ : Type) (_ : TopologicalSpace Q₀) (_ : MulAction (Fin (m + 1) → G) Q₀)
      (σ₀ : CompactOperatorBundle (Fin (m + 1) → G)
        (WithTrivialAction (Fin (m + 1) → G) PUnit.{1}) K Q₀)
      (Q' : Type) (_ : TopologicalSpace Q') (_ : MulAction (Fin (m + 1) → G) Q')
      (τ' : CompactOperatorBundle (Fin (m + 1) → G) (CirclePower G d (m + 1)) K Q')
      (_ : CompactOperatorBundle.Pairing (T.twisting (m + 1)) σ₀ τ' EquivariantMap.fst)
      (Q : Type) (_ : TopologicalSpace Q) (_ : MulAction (Fin (m + 1) → G) Q)
      (σ : CompactOperatorBundle (Fin (m + 1) → G) (SuspendedConnection G g p m d) K Q)
      (_ : CompactOperatorBundle.Pairing (inSystem T) σ₀ σ EquivariantMap.fst)
      (π : MatrixConj G →ₗ[ℝ] AdjointSpace G)
      (j : EquivariantMap (Fin (m + 1) → G)
        (SuspendedConnection G g p m d × SourceNormal G g p m d)
        (CirclePower G d (m + 1) × TargetNormal G g p m d)) (hj : IsOpenEmbedding j.1),
      IsSurfaceTube π j hj ∧ Nonempty (TubeIso τ' σ (CompactOperatorBundle.compFst
        (V := TargetNormal G g p m d) (circlesId G d (m + 1))) j) := by
  obtain ⟨π, j, hj, δ, hδ, hs, hjδ⟩ := exists_squeezedEmbedding (G := G) (g := g) (p := p) (m := m)
    (d := d)
  obtain ⟨Q₀, _, _, σ₀, Q', _, _, τ', ν', Q, _, _, σ, ν, h⟩ := exists_tubeTwisting hK T hδ hs hjδ
  exact ⟨Q₀, _, _, σ₀, Q', _, _, τ', ν', Q, _, _, σ, ν, π, j, hj, hs, h⟩

end FurtherProofs.PushForward
