/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PushforwardRestrict
import Canon.Lemmas.KTheory.FHT.RepresentationClass
import Canon.Lemmas.FurtherProofs.PushForward.BaseChart
import Canon.Lemmas.FurtherProofs.PushForward.FixedPart
import Canon.Lemmas.FurtherProofs.PushForward.LinearActions

/-!
# The restriction of twisted classes to fixed points

Let a commutative group `K` map to `G` and let `t` be an element of `K`.  Over the points fixed by
`t` a twisting for `G` is one for `K`, and the vectors fixed by `t` in a representation of `G` are a
representation of `K`.

## Main definitions

* `KTheory.fixedVectors`: the fixed vectors.
* `KTheory.CompactOperatorBundle.fixed`: the twisting over the fixed points.
* `KTheory.CompactOperatorBundle.PointFrames.IsSplitting`: the representation that moves frames of a
  point.
* `KTheory.ConjugationTwisting.FixedSource`, `KTheory.ConjugationTwisting.FixedTarget`,
  `KTheory.ConjugationTwisting.FixedCircles`: the fixed points on a surface.
-/

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace KTheory

open CompactOperatorBundle

section points

variable {K G : Type*} [Group K] [IsMulCommutative K] [TopologicalSpace K] [Group G]
  [TopologicalSpace G] {ψ : K →ₜ* G} {t : K}

/-- The action on the fixed points, found at once. -/
instance (priority := 10000) {X : Type*} [MulAction G X] : MulAction K (fixedPart (Along ψ X) t) :=
  SubMulAction.mulAction _

/-- The inclusion of the fixed points. -/
def fixedVal {X : Type*} [MulAction G X] (x : fixedPart (Along ψ X) t) : X :=
  Along.out x.1

end points

section vectors

variable {K G V : Type*} [Group K] [IsMulCommutative K] [Group G] [AddCommGroup V] [Module ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] (ψ : K →* G) (t : K)

variable (V) in
/-- The vectors fixed by `t`. -/
def fixedVectors : Submodule ℝ V where
  carrier := {v | ψ t • v = v}
  zero_mem' := smul_zero _
  add_mem' h h' := (smul_add _ _ _).trans (congrArg₂ (· + ·) h h')
  smul_mem' c v h := (smul_comm (ψ t) c v).trans (congrArg (c • ·) h)

instance : DistribMulAction K (fixedVectors V ψ t) where
  smul k v := ⟨ψ k • v.1, show ψ t • ψ k • v.1 = ψ k • v.1 by
    rw [smul_smul, ← map_mul, mul_comm', map_mul, ← smul_smul, show ψ t • v.1 = v.1 from v.2]⟩
  one_smul v := Subtype.ext (show ψ 1 • v.1 = v.1 by rw [map_one, one_smul])
  mul_smul k l v := Subtype.ext (show ψ (k * l) • v.1 = ψ k • ψ l • v.1 by rw [map_mul, mul_smul])
  smul_zero k := Subtype.ext (smul_zero (ψ k))
  smul_add k v w := Subtype.ext (smul_add (ψ k) v.1 w.1)

/-- The action on the fixed vectors, found at once. -/
instance (priority := 10000) : MulAction K (fixedVectors V ψ t) :=
  DistribMulAction.toMulAction

instance : SMulCommClass K ℝ (fixedVectors V ψ t) :=
  ⟨fun k c v => Subtype.ext (smul_comm (ψ k) c v.1)⟩

end vectors

instance {K G V : Type*} [Group K] [IsMulCommutative K] [TopologicalSpace K] [Group G]
    [TopologicalSpace G] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [DistribMulAction G V]
    [SMulCommClass G ℝ V] [ContinuousSMul G V] (ψ : K →ₜ* G) (t : K) :
    ContinuousSMul K (fixedVectors V ψ.toMonoidHom t) :=
  ⟨(((map_continuous ψ).comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

/-- The inclusion of the fixed vectors is proper. -/
theorem isProperMap_fixedVectors {K G V : Type*} [Group K] [IsMulCommutative K] [Group G]
    [TopologicalSpace G] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V]
    [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V] (ψ : K →* G) (t : K) :
    IsProperMap (Subtype.val : fixedVectors V ψ t → V) :=
  IsClosed.isClosedEmbedding_subtypeVal (isClosed_eq (continuous_const_smul _) continuous_id)
    |>.isProperMap

namespace CompactOperatorBundle

variable {K G X H P : Type*} [Group K] [IsMulCommutative K] [TopologicalSpace K] [Group G]
  [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P) (ψ : K →ₜ* G) (t : K)

/-- The frames over the points fixed by `t`. -/
abbrev FixedFrames : Type _ :=
  (τ.along ψ).frames (fixedPart (Along ψ X) t)

/-- The twisting over the points fixed by `t`. -/
abbrev fixed : CompactOperatorBundle K (fixedPart (Along ψ X) t) H (τ.FixedFrames ψ t) :=
  (τ.along ψ).restrict (fixedPart (Along ψ X) t)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [DistribMulAction G V]
  [SMulCommClass G ℝ V] [ContinuousSMul G V]

/-- A frame over a fixed point, with a fixed vector, as a frame over their product. -/
def fixedFrame (q : τ.FixedFrames ψ t × fixedVectors V ψ.toMonoidHom t) :
    τ.PullbackFrames (compFst (V := V)
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G X X)) :=
  ⟨((Along.out ((τ.along ψ).proj q.1.1), q.2.1), Along.out q.1.1), rfl⟩

variable {L : Type*} [Group L] [TopologicalSpace L] (φ : L →ₜ* G) (χ : K →ₜ* L)

/-- This is a map of twistings along the homomorphism from `K`, also when the group is first
restricted to another one. -/
theorem isBundleMapAlong_fixedFrame : IsBundleMapAlong χ.toMonoidHom
    ((τ.fixed (φ.comp χ) t).prodSpace (fixedVectors V (φ.comp χ).toMonoidHom t))
    ((τ.pullback (compFst (V := V)
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G X X))).along φ)
    (fun q => Along.mk φ (fixedVal q.1, q.2.1))
    fun q => Along.mk φ (τ.fixedFrame (φ.comp χ) t q) := by
  have h : Continuous fun q :
      τ.FixedFrames (φ.comp χ) t × fixedVectors V (φ.comp χ).toMonoidHom t =>
      (q.1.1 : Along (φ.comp χ) P) := continuous_subtype_val.comp continuous_fst
  exact ⟨((((τ.along (φ.comp χ)).continuous_proj.comp h).prodMk
    (continuous_subtype_val.comp continuous_snd)).prodMk h).subtype_mk _, fun _ => rfl,
    fun q u => Subtype.ext (Prod.ext (Prod.ext (τ.proj_act _ u) rfl) rfl),
    fun k q => Subtype.ext (Prod.ext (Prod.ext (τ.proj_smul (φ (χ k)) _) rfl) rfl)⟩

variable (X V) in
/-- The inclusion of the fixed points is proper. -/
theorem isProperMap_fixed [T2Space X] [T2Space V] :
    IsProperMap fun q :
        fixedPart (Along (φ.comp χ) X) t × fixedVectors V (φ.comp χ).toMonoidHom t =>
      (Along.mk φ (fixedVal q.1, q.2.1) : Along φ (X × V)) := by
  have h : IsClosed (fixedPart (Along (φ.comp χ) X) t : Set (Along (φ.comp χ) X)) :=
    isClosed_eq (continuous_const_smul t) continuous_id
  exact h.isClosedEmbedding_subtypeVal.isProperMap.prodMap (isProperMap_fixedVectors _ t)

/-- **The restriction of classes to the fixed points.** -/
def fixedClass [T2Space X] [T2Space V] : equivariantK0 ((τ.pullback (compFst (V := V)
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G X X))).along φ).action →+
    equivariantK0 ((τ.fixed (φ.comp χ) t).prodSpace
      (fixedVectors V (φ.comp χ).toMonoidHom t)).action :=
  (τ.isBundleMapAlong_fixedFrame t φ χ).pullClass (isProperMap_fixed X t V φ χ) (map_continuous χ)

end CompactOperatorBundle

namespace CompactOperatorBundle.PointFrames

variable {G W Z H P : Type} [Group G] [TopologicalSpace G] [TopologicalSpace W] [MulAction G W]
  [ContinuousSMul G W] [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G Z H P}
  {J : EquivariantMap G W Z} (D : τ.PointFrames J)

/-- The representation `π` moves the frame `q` of the point as the group does, and with it the unit
is the class of the trivial representation. -/
structure IsSplitting (q : D.Frames) (π : G →* unitary (H →L[ℂ] H)) : Prop where
  /-- It is strongly continuous. -/
  continuous_rep : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v
  /-- It moves the frame. -/
  smul_frame : ∀ g, g • q = D.twisting.act q (π g)
  /-- The unit is the class of an idempotent with an invariant line as its image. -/
  exists_idempotent : ∃ (e : EquivariantIdempotent D.twisting.action)
    (T : (Fin 1 → ℂ) →ₗ[ℂ] (Fin e.rank → H)), (∀ i j, (e.matrix i j).fst = 0) ∧
    D.unit = equivariantK0.of e ∧ Function.Injective T ∧
    Set.range T = Set.range (matrixOperator q e.matrix) ∧
    ∀ g w, T w = tensorAction e.rep π g (T w)

end CompactOperatorBundle.PointFrames

namespace ConjugationTwisting

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  (g p m d : ℕ) (K : Subgroup G) [IsMulCommutative K] (t : K)

omit [IsMulCommutative K] in
/-- A subgroup that acts at all base points at once. -/
abbrev subgroupDiagonal : K →ₜ* (Fin (m + 1) → G) :=
  (diagonalHom G (m + 1)).comp ⟨K.subtype, continuous_subtype_val⟩

/-- The fixed vectors of the tubes of the incoming circles and of the normal space of the
surface. -/
abbrev FixedSource : Type :=
  fixedVectors (IncomingTube G p m d × SourceNormal G g p m d) (subgroupDiagonal m K).toMonoidHom t

/-- The fixed vectors of the thickening of the outgoing circles. -/
abbrev FixedTarget : Type :=
  fixedVectors (TargetNormal G g p m d) (subgroupDiagonal m K).toMonoidHom t

/-- The fixed points of the outgoing circles. -/
abbrev FixedCircles : Type :=
  fixedPart (Along (subgroupDiagonal m K) (CirclePower G d (m + 1))) t

end ConjugationTwisting

end KTheory
