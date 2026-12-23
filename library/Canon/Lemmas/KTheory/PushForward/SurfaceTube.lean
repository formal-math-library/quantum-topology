/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.SurfaceCorrespondence.Restriction
import Canon.Lemmas.KTheory.PushForward.PowerSystem

/-!
# Tubular embeddings of the flat connections of a surface

The restriction of the flat connections of a surface to the outgoing circles is a fibration up to an
embedding of the connections in the product of its target with matrices, whose normal bundle is a
representation.  A class on the incoming circles is pulled back along the restriction to these, and
pushed forward along such an embedding.

## Main definitions

* `KTheory.ConjugationTwisting.IsSurfaceTube`: the tubular embeddings.
* `KTheory.ConjugationTwisting.NormalSpinors`: spinors of the normal spaces.
* `KTheory.ConjugationTwisting.IsTubePush`: pull-back followed by push-forward, as a relation.
-/

noncomputable section

open Topology
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section matrixGroup

variable {n : Type*} [Fintype n] [DecidableEq n] (G : Subgroup (Matrix.unitaryGroup n ℂ))
  (g p m d : ℕ)

/-- A matrix for each free parallel transport, the gauge transformations acting at the two ends. -/
def SlotMatrices : Type _ :=
  SurfaceSlot g p m → MatrixConj G

namespace SlotMatrices

variable {G g p m}

/-- The matrix at a transport. -/
def out (A : SlotMatrices G g p m) (s : SurfaceSlot g p m) : Matrix n n ℂ :=
  MatrixConj.out (A s)

instance : AddCommGroup (SlotMatrices G g p m) :=
  Pi.addCommGroup

instance : Module ℝ (SlotMatrices G g p m) :=
  Pi.module _ _ _

instance : TopologicalSpace (SlotMatrices G g p m) :=
  Pi.topologicalSpace

instance : T2Space (SlotMatrices G g p m) :=
  inferInstanceAs (T2Space (SurfaceSlot g p m → MatrixConj G))

instance : MulAction (Fin (m + 1) → G) (SlotMatrices G g p m) where
  smul u A := fun s =>
    MatrixConj.mk (toMatrix G (u 0) * A.out s * star (toMatrix G (u (slotEnd s))))
  one_smul A := funext fun _ => by
    change (1 : Matrix n n ℂ) * _ * star (1 : Matrix n n ℂ) = _
    rw [star_one, one_mul, mul_one]
    rfl
  mul_smul u v A := funext fun _ => by
    change toMatrix G (u 0) * toMatrix G (v 0) * _ * star (toMatrix G (u _) * toMatrix G (v _)) =
      toMatrix G (u 0) * (toMatrix G (v 0) * _ * star (toMatrix G (v _))) * star (toMatrix G (u _))
    simp only [star_mul, mul_assoc]

instance : ContinuousSMul (Fin (m + 1) → G) (SlotMatrices G g p m) := by
  have h : Continuous fun u : G => toMatrix G u :=
    continuous_subtype_val.comp continuous_subtype_val
  exact ⟨continuous_pi fun s => ((h.comp ((continuous_apply 0).comp continuous_fst)).mul
    ((continuous_apply s).comp continuous_snd)).mul
    (h.comp ((continuous_apply (slotEnd s)).comp continuous_fst)).star⟩

end SlotMatrices

/-- The normal space of the data of the surface in the target of the embedding: a matrix for each
transport, the Lie algebra for the first outgoing holonomy, and the suspension coordinates that
are not those of the incoming circles, all at the first base point. -/
abbrev SourceNormal : Type _ :=
  Along (factorHom G (0 : Fin (m + 1)))
    ((SurfaceSlot g p m → MatrixConj G) × AdjointSpace G ×
      WithTrivialAction G ((Fin g ⊕ Fin g) ⊕ Fin (m + 1) ⊕ Fin m → EuclideanSpace ℝ (Fin d)))

/-- The space by which the target of the embedding is thickened: matrices for the transports, and
for each of them the Lie algebra times `ℝ^d` at the first base point. -/
abbrev TargetNormal : Type _ :=
  SlotMatrices G g p m × Along (factorHom G (0 : Fin (m + 1)))
    ((SurfaceSlot g p m → AdjointSpace G) ×
      WithTrivialAction G (SurfaceSlot g p m → EuclideanSpace ℝ (Fin d)))

variable {G g p m d}

/-- The square length on the normal space of the source. -/
def sourceForm (v : SourceNormal G g p m d) : ℝ :=
  (∑ s, MatrixConj.form (v.out.1 s)) + MatrixConj.form v.out.2.1.out +
    ∑ i, ‖WithTrivialAction.out v.out.2.2 i‖ ^ 2

/-- The square length on the normal space of the target. -/
def targetForm (v : TargetNormal G g p m d) : ℝ :=
  (∑ s, MatrixConj.form (v.1 s)) + (∑ s, MatrixConj.form (v.2.out.1 s).out) +
    ∑ s, ‖WithTrivialAction.out v.2.out.2 s‖ ^ 2

variable (G g p m d) in
/-- The flat connections of the surface times the suspension coordinates of the incoming
circles. -/
abbrev SuspendedConnection : Type _ :=
  SurfaceConnection G g p m ×
    WithTrivialAction (Fin (m + 1) → G) (Fin p → EuclideanSpace ℝ (Fin d))

/-- The restriction `π₋` to the incoming circles times the identity of the suspension coordinates:
it takes a connection to the holonomies `c_j`, read for `G^(m+1)` through the first base point,
and keeps the vector of `ℝ^d` of each incoming circle. -/
def tubeInMap : EquivariantMap (Fin (m + 1) → G) (SuspendedConnection G g p m d)
    (Along (powerHom G fun _ : Fin p => (0 : Fin (m + 1))) (CirclePower G d p)) :=
  ⟨⟨fun y j => (((SurfaceConnection.inMap G g p m).1 y.1).out j,
      WithTrivialAction.mk (y.2.out j)),
    continuous_pi fun j =>
      (((continuous_apply j).comp (SurfaceConnection.inMap G g p m).1.continuous).comp
        continuous_fst).prodMk ((continuous_apply j).comp continuous_snd)⟩, fun _ _ => rfl⟩

/-- As `G` is compact, the restriction to the incoming circles is proper. -/
theorem isProperMap_tubeInMap [CompactSpace G] :
    IsProperMap (tubeInMap (G := G) (g := g) (p := p) (m := m) (d := d)).1 := by
  have h := (((SurfaceConnection.inMap G g p m).1.continuous).isProperMap).prodMap
    (isProperMap_id (X := Fin p → EuclideanSpace ℝ (Fin d)))
  let e : ((Fin p → Conjugation G) × (Fin p → EuclideanSpace ℝ (Fin d))) ≃ₜ
      CirclePower G d p :=
    { toFun := fun q j => (q.1 j, WithTrivialAction.mk (q.2 j))
      invFun := fun q => (fun j => (q j).1, fun j => (q j).2.out)
      continuous_toFun := continuous_pi fun j =>
        ((continuous_apply j).comp continuous_fst).prodMk ((continuous_apply j).comp continuous_snd)
      continuous_invFun := (continuous_pi fun j => continuous_fst.comp (continuous_apply j)).prodMk
        (continuous_pi fun j => continuous_snd.comp (continuous_apply j)) }
  exact (e.isProperMap.comp h : _)

/-- The open embedding `j` is a **tubular embedding of the surface**: it takes the connection `x`,
incoming suspensions `t` and normal `(A, B, e)` to the outgoing circles `(d₀ exp (f₀(B) • B), d_k)`
with suspensions the middle block of `e`, and, at a transport `x_s`, to the matrix
`(1 + f(A_s) • (A_s - π A_s)) x_s`, to `f(A_s) • π A_s` in the Lie algebra, and to the suspension
`t_j` for an incoming circle and the outer blocks of `e` otherwise. -/
def IsSurfaceTube (π : MatrixConj G →ₗ[ℝ] AdjointSpace G)
    (j : EquivariantMap (Fin (m + 1) → G) (SuspendedConnection G g p m d × SourceNormal G g p m d)
      (CirclePower G d (m + 1) × TargetNormal G g p m d)) (_ : IsOpenEmbedding j.1) : Prop :=
  (∀ A : AdjointSpace G, π A.out = A) ∧
  (∀ (u : G) (A : MatrixConj G), π (u • A) = u • π A) ∧
  ∃ (f : MatrixConj G → ℝ) (f₀ : AdjointSpace G → ℝ), (∀ A, 0 < f A) ∧ (∀ B, 0 < f₀ B) ∧
    Continuous f₀ ∧
    ∀ y : SuspendedConnection G g p m d × SourceNormal G g p m d,
      toMatrix G ((j.1 y).1 0).1.out = toMatrix G y.1.1.headHolonomy *
          NormedSpace.exp (f₀ y.2.out.2.1 • y.2.out.2.1.out.out) ∧
      (∀ k : Fin m, ((j.1 y).1 k.succ).1.out = y.1.1.tailHolonomy k) ∧
      (∀ i : Fin (m + 1), ((j.1 y).1 i).2.out = y.2.out.2.2.out (.inr (.inl i))) ∧
      ∀ s : SurfaceSlot g p m,
        (j.1 y).2.1.out s = (1 + f (y.2.out.1 s) • ((y.2.out.1 s).out -
            (π (y.2.out.1 s)).out.out)) * toMatrix G (y.1.1.transport s) ∧
        (j.1 y).2.2.out.1 s = f (y.2.out.1 s) • π (y.2.out.1 s) ∧
        (j.1 y).2.2.out.2.out s = Sum.elim (fun h => y.2.out.2.2.out (.inl h))
          (Sum.elim (fun i => y.1.2.out i) fun k => y.2.out.2.2.out (.inr (.inr k))) s

variable (G d) in
/-- The identity map of the flat connections on `k` circles. -/
abbrev circlesId (k : ℕ) : EquivariantMap (Fin k → G) (CirclePower G d k) (CirclePower G d k) :=
  ⟨ContinuousMap.id _, fun _ _ => rfl⟩

variable (G g p m d) in
/-- A **`K`-orientation of the restriction `π₊`** to the outgoing circles: spinors of the normal
space of the flat connections of the surface in the target of the tubular embedding and of the
space by which that target is thickened. -/
structure NormalSpinors where
  /-- The spinors of the normal space of the flat connections. -/
  source : SpinorModule (Fin (m + 1) → G) (SourceNormal G g p m d) sourceForm
  /-- The spinors of the thickening. -/
  target : SpinorModule (Fin (m + 1) → G) (TargetNormal G g p m d) targetForm

variable [CompactSpace G] {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} (T : PowerSystem τ d)

/-- **The twisting `π₋^* τ`** of the flat connections of the surface, pulled back from the incoming
circles. -/
def inSystem : CompactOperatorBundle (Fin (m + 1) → G) (SuspendedConnection G g p m d) H
    (((T.twisting p).along (powerHom G fun _ : Fin p => (0 : Fin (m + 1)))).PullbackFrames
      (tubeInMap (G := G) (g := g))) :=
  ((T.twisting p).along (powerHom G fun _ : Fin p => (0 : Fin (m + 1)))).pullback
    (tubeInMap (G := G) (g := g))

/-- **The pull-back `π₋^* x`** of a class `x` on the incoming circles to the flat connections of
the surface: `x` read for `G^(m+1)` through the first base point and pulled back along the
restriction, which is proper.  It carries the twisted group, the kernel of the augmentation, to
the twisted group. -/
def inPull : equivariantK0 (T.twisting p).action →+
    equivariantK0 (inSystem (g := g) (p := p) (m := m) T).action :=
  (((T.twisting p).along (powerHom G fun _ : Fin p => (0 : Fin (m + 1)))).pullbackK0
    tubeInMap isProperMap_tubeInMap).comp ((T.twisting p).alongK0 _)

/-- The class `y` on the `m + 1` outgoing circles is a **value of `(π₊)_* π₋^*`** at the class `x`
on the `p` incoming ones, along the flat connections of a surface of genus `g`, for an orientation
`O` of `π₊`; it is a relation, not a map: the pull-back `c` of `x` is pushed forward along a tubular
embedding to the product of `y` with the Thom class of the thickening.  Both twistings are first
multiplied by a twisting `σ₀` of a point with the class `c₀` of the trivial representation, which
changes no `K`-group and makes room for the isomorphism of the pulled-back twistings. -/
def IsTubePush (O : NormalSpinors G g p m d)
    (x : T.CirclesK p) (y : T.CirclesK (m + 1)) :
    Prop :=
  ∃ (Q₀ : Type) (_ : TopologicalSpace Q₀) (_ : MulAction (Fin (m + 1) → G) Q₀)
    (σ₀ : CompactOperatorBundle (Fin (m + 1) → G)
      (WithTrivialAction (Fin (m + 1) → G) PUnit.{1}) H Q₀)
    (c₀ : equivariantK0 σ₀.action) (Q' : Type) (_ : TopologicalSpace Q')
    (_ : MulAction (Fin (m + 1) → G) Q')
    (τ' : CompactOperatorBundle (Fin (m + 1) → G) (CirclePower G d (m + 1)) H Q')
    (ν' : CompactOperatorBundle.Pairing (T.twisting (m + 1)) σ₀ τ' EquivariantMap.fst)
    (y' : equivariantK0 τ'.action) (Q : Type) (_ : TopologicalSpace Q)
    (_ : MulAction (Fin (m + 1) → G) Q)
    (σ : CompactOperatorBundle (Fin (m + 1) → G) (SuspendedConnection G g p m d) H Q)
    (ν : CompactOperatorBundle.Pairing (inSystem T) σ₀ σ EquivariantMap.fst)
    (c : equivariantK0 σ.action)
    (π : MatrixConj G →ₗ[ℝ] AdjointSpace G)
    (j : EquivariantMap (Fin (m + 1) → G) (SuspendedConnection G g p m d × SourceNormal G g p m d)
      (CirclePower G d (m + 1) × TargetNormal G g p m d))
    (hj : IsOpenEmbedding j.1)
    (z : equivariantK0 (τ'.pullback (CompactOperatorBundle.compFst
      (V := TargetNormal G g p m d) (circlesId G d (m + 1)))).action),
    σ₀.IsSplitRepresentationClass (1 : (Fin (m + 1) → G) →* Matrix (Fin 1) (Fin 1) ℂ) c₀ ∧
    ν'.IsProduct y.val c₀ y' ∧
    ν.IsProduct (inPull T x.val) c₀ c ∧
    IsSurfaceTube π j hj ∧
    (∃ κ, τ'.IsTubularPushforward (CompactOperatorBundle.compFst
      (V := TargetNormal G g p m d) (circlesId G d (m + 1))) j hj κ O.source c z) ∧
    τ'.IsThomImage (circlesId G d (m + 1)) O.target
      (τ'.pullbackK0 (circlesId G d (m + 1)) isProperMap_id y') z

end matrixGroup

end KTheory.ConjugationTwisting
