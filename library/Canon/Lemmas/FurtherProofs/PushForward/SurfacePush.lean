/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.CorrespondencePush
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.StablePull
import Canon.Lemmas.FurtherProofs.PushForward.TubePush

/-!
# The two descriptions of a class pushed forward along a surface

If the classes on the incoming and the outgoing circles of a surface come from functions near the
units, the class that is pushed forward between them comes from functions on the connections without
incoming circles and from functions near the units of the outgoing circles.

## Main results

* `KTheory.CompactOperatorBundle.IsStablePush.pull_snd`: base change with a compact factor.
* `KTheory.ConjugationTwisting.isStablePush_inPull`: the pull-back to the surface.
* `KTheory.ConjugationTwisting.exists_isPush_of_isTubePush`: the two descriptions.
-/

noncomputable section

open Topology
open scoped Matrix.Norms.L2Operator

namespace KTheory

namespace CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G K C W X Y H P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace C] [CompactSpace C] [MulAction K C] [ContinuousSMul K C]
  [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [T2Space Y] [MulAction K Y] [ContinuousSMul K Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P} {φ : K →ₜ* G}

/-- **Base change of push-forwards** in multiples, to functions that do not depend on a compact
factor. -/
theorem IsStablePush.pull_snd {J : EquivariantMap G W X} {hJ : IsOpenEmbedding J.1} {u z}
    (h : τ.IsStablePush hJ u z) {f : EquivariantMap K Y (Along φ X)} (hf : IsProperMap f.1)
    {J' : EquivariantMap K (C × Along φ W) Y} (hJ' : IsOpenEmbedding J'.1)
    (hJJ' : ∀ q, (f.1 (J'.1 q)).out = J.1 q.2.out)
    (hrange : ∀ y, (f.1 y).out ∈ Set.range J.1 → y ∈ Set.range J'.1) :
    ((τ.along φ).pullback f).IsStablePush hJ' (scalarPull (ψ := MonoidHom.id K) continuous_id
      (v := Prod.snd) isProperMap_snd_of_compactSpace (fun _ _ => rfl)
      (scalarPull (W := Along φ W) (v := Along.out) (map_continuous φ) isProperMap_id
        (fun _ _ => rfl) u)) ((τ.along φ).pullbackK0 f hf (τ.alongK0 φ z)) := by
  have hv : IsProperMap fun q : C × Along φ W => (q.2.out : W) := isProperMap_snd_of_compactSpace
  have hu := scalarPull_scalarPull (ψ := φ.toMonoidHom) (map_continuous φ) (W := Along φ W)
    (v := Along.out) isProperMap_id (fun _ _ => rfl) (χ := MonoidHom.id K) continuous_id
    (X := C × Along φ W) (w := Prod.snd) isProperMap_snd_of_compactSpace (fun _ _ => rfl)
    (ω := φ.toMonoidHom) (map_continuous φ) hv (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) u
  exact (congrArg₂ (((τ.along φ).pullback f).IsStablePush hJ') hu
    (τ.pullClass_eq_pullbackK0 φ f hf z).symm).mpr (h.pull (ψ := φ.toMonoidHom)
      (map_continuous φ) (τ.isBundleMapAlong_pullback φ f) hf hv (fun _ _ => rfl) hJ' hJJ' hrange)

end CompactOperatorBundle

namespace ConjugationTwisting

open CompactOperatorBundle FurtherProofs.PushForward

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

attribute [local instance 10000] baseGroup baseMonoid conjugationAction powerMonoid circlesAction
  connectionAction sourceAction targetAction tubeAction incomingTubeAction tubeSMul circlesSMul
  connectionSMul sourceSMul targetSMul incomingTubeSMul t2Space_connection continuousSMul_tube
  continuousSMul_incomingTube continuousSMul_circles continuousSMul_connection
  continuousSMul_source continuousSMul_target

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {g p m d : ℕ} {H P : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} {T : PowerSystem τ d} {ε : ℝ}

/-- **The pull-back to a surface** of a class that comes from functions near the units of the
incoming circles. -/
theorem isStablePush_inPull {hε : IsOpenEmbedding (circlesTube G d ε p).1}
    {u : ScalarK (Fin p → G) (Fin p → ThomSpace G d)} {x : equivariantK0 (T.twisting p).action}
    (hx : (T.twisting p).IsStablePush hε u x) :
    (inSystem (g := g) (m := m) T).IsStablePush (isOpenEmbedding_fillIncoming hε)
      (scalarPull (ψ := MonoidHom.id _) continuous_id (v := Prod.snd)
        isProperMap_snd_of_compactSpace (fun _ _ => rfl)
        (scalarPull (W := IncomingTube G p m d) (v := Along.out) (map_continuous
          (powerHom G fun _ : Fin p => (0 : Fin (m + 1)))) isProperMap_id (fun _ _ => rfl) u))
      (inPull T x) :=
  hx.pull_snd isProperMap_tubeInMap (isOpenEmbedding_fillIncoming hε) (fun _ => rfl)
    fun _ => mem_range_fillIncoming

/-- **The two descriptions of a pushed class**: if `x` and `y` are push-forwards of classes of
functions near the units of the circles and `y` is a value of the surface at `x`, then one class `z`
is the push-forward from the connections without incoming circles and from the tube around the units
of the outgoing circles. -/
theorem exists_isPush_of_isTubePush {O : NormalSpinors G g p m d} {x : T.CirclesK p}
    {y : T.CirclesK (m + 1)} (hxy : IsTubePush T O x y)
    (hε : ∀ k, IsOpenEmbedding (circlesTube G d ε k).1)
    {u₀ : ScalarK (Fin p → G) (Fin p → ThomSpace G d)}
    (hu₀ : u₀ ∈ (trivialTwisting (Fin p → G) (Fin p → ThomSpace G d) ℂ).twistedK)
    (hx : (T.twisting p).IsStablePush (hε p) u₀ x.val)
    {u₁ : ScalarK (Fin (m + 1) → G) (Fin (m + 1) → ThomSpace G d)}
    (hu₁ : u₁ ∈ (trivialTwisting (Fin (m + 1) → G) (Fin (m + 1) → ThomSpace G d) ℂ).twistedK)
    (hy : (T.twisting (m + 1)).IsStablePush (hε (m + 1)) u₁ y.val)
    {u : ScalarK (Fin (m + 1) → G) (IncomingTube G p m d × SourceNormal G g p m d)}
    (hu : (trivialPairing (Fin (m + 1) → G) (IncomingTube G p m d)
      (SourceNormal G g p m d)).IsProduct
        (scalarPull (W := IncomingTube G p m d) (v := Along.out) (map_continuous
          (powerHom G fun _ : Fin p => (0 : Fin (m + 1)))) isProperMap_id (fun _ _ => rfl) u₀)
        O.source.thomClass u)
    {u' : ScalarK (Fin (m + 1) → G) ((Fin (m + 1) → ThomSpace G d) × TargetNormal G g p m d)}
    (hu' : (trivialPairing (Fin (m + 1) → G) (Fin (m + 1) → ThomSpace G d)
      (TargetNormal G g p m d)).IsProduct u₁ O.target.thomClass u') :
    ∃ (Q₀ : Type) (_ : TopologicalSpace Q₀) (_ : MulAction (Fin (m + 1) → G) Q₀)
      (σ₀ : CompactOperatorBundle (Fin (m + 1) → G)
        (WithTrivialAction (Fin (m + 1) → G) PUnit.{1}) H Q₀) (c₀ : equivariantK0 σ₀.action)
      (Q' : Type) (_ : TopologicalSpace Q') (_ : MulAction (Fin (m + 1) → G) Q')
      (τ' : CompactOperatorBundle (Fin (m + 1) → G) (CirclePower G d (m + 1)) H Q')
      (_ : Pairing (T.twisting (m + 1)) σ₀ τ' EquivariantMap.fst)
      (π : MatrixConj G →ₗ[ℝ] AdjointSpace G)
      (j : EquivariantMap (Fin (m + 1) → G) (SuspendedConnection G g p m d × SourceNormal G g p m d)
        (CirclePower G d (m + 1) × TargetNormal G g p m d)) (hj : IsOpenEmbedding j.1)
      (hJ : IsOpenEmbedding (surfaceTube p ε j).1)
      (hJ' : IsOpenEmbedding (outgoingTube G g p m d ε).1)
      (D : (τ'.pullback (compFst (V := TargetNormal G g p m d)
        (circlesId G d (m + 1)))).PointFrames (surfaceTube p ε j))
      (D' : (τ'.pullback (compFst (V := TargetNormal G g p m d)
        (circlesId G d (m + 1)))).PointFrames (outgoingTube G g p m d ε)) (z : _),
      σ₀.IsSplitRepresentationClass (1 : (Fin (m + 1) → G) →* Matrix (Fin 1) (Fin 1) ℂ) c₀ ∧
      IsSurfaceTube π j hj ∧
      D.IsPush hJ (scalarPull (ψ := MonoidHom.id _) continuous_id (v := Prod.snd)
        isProperMap_snd_of_compactSpace (fun _ _ => rfl) u) z ∧ D'.IsPush hJ' u' z :=
  exists_isPush_of_correspondence hxy (fun _ => rfl)
    (scalarPull_mem_twistedK (W := IncomingTube G p m d) (v := Along.out) (map_continuous
      (powerHom G fun _ : Fin p => (0 : Fin (m + 1)))) isProperMap_id (fun _ _ => rfl) hu₀)
    (isStablePush_inPull hx) hu₁ hy hu hu' (fun _ _ => rfl) fun _ => rfl

end ConjugationTwisting

end KTheory
