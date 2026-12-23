/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicGeometry.CharacterVariety.OutAction
import Canon.Geometry.Manifold.FlatConnection.GaugeModuli
import Canon.Lemmas.Gauge.FlatHolonomy.ExistsSection
import Canon.Lemmas.Gauge.FlatHolonomy.Isomorphism
import Canon.Lemmas.Gauge.FlatHolonomy.Lift
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold.SmoothLoopRepresentative

/-!
# The holonomy determines a flat connection

On a manifold with or without boundary every flat connection has a holonomy at every point, unique
up to conjugation, and over a connected manifold two flat connections with the same holonomy are
gauge equivalent.

## Main results

* `FlatConnection.FlatBundle.exists_hasHolonomy`, `HasHolonomy.iff_homConj_eq`: existence and
  uniqueness of the holonomy.
* `FlatConnection.FlatBundle.IsGaugeEquivalent.hasHolonomy_iff`,
  `isGaugeEquivalent_of_hasHolonomy`: flat connections are gauge equivalent exactly when they have
  the same holonomies.
-/

open MulOpposite Set PrincipalBundle
open CharacterVariety (HomConj)
open scoped Manifold ContDiff

universe u w

noncomputable section

namespace FlatConnection.FlatBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.NoCorners]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {x : M} {X Y : FlatBundle.{w} IM I G M} {φ φ' : FundamentalGroup.Concat M x →* G}

/-- A flat connection has horizontal sections near every point. -/
theorem exists_isHorizontalSection (X : FlatBundle.{w} IM I G M) {q : M → X.bundle.E}
    (hq : ∀ x, X.bundle.proj (q x) = x) (x : M) :
    ∃ U s, x ∈ U ∧ IsHorizontalSection IM (IM.prod I) X.form U s := by
  obtain ⟨U, s, hs, hx, -, -⟩ := PrincipalBundle.exists_isHorizontalSection X.isFlat (q x)
  rw [hq] at hx
  exact ⟨U, s, hx, hs⟩

/-- The homomorphisms that are the holonomy of a flat connection are the conjugates of the values
of its transport on loops. -/
theorem hasHolonomy_iff_homConj_eq {q : M → X.bundle.E} (hq : ∀ x, X.bundle.proj (q x) = x)
    {τ : PathTransport M G} (hτ : IsFlatTransport IM (IM.prod I) X.form q τ) :
    X.HasHolonomy x φ ↔ HomConj.mk φ = HomConj.mk (τ.loopHom x) := by
  have hloc := X.exists_isHorizontalSection hq
  refine ⟨fun ⟨p, hp, h⟩ => ?_, fun h => ?_⟩
  · obtain ⟨k, rfl⟩ := X.bundle.exists_smul_eq (p := q x) (q := p) ((hq x).trans hp.symm)
    refine Quotient.sound ⟨k, MonoidHom.ext fun z => ?_⟩
    obtain ⟨δ, hδ, hδz⟩ := Manifold.exists_contMDiffOn_loop_homotopic (I := IM) z.unop
    obtain rfl : FundamentalGroup.Concat.mk δ = z := congrArg op hδz
    obtain ⟨c, hc, hc0, h1⟩ := h δ hδ
    rw [hτ.lift_one_eq X.isFlat.1 hq hloc δ hc.1 hc.2 hc0, smul_smul, ← op_mul] at h1
    have h2 : (τ.toFun δ)⁻¹ * k * φ (FundamentalGroup.Concat.mk δ) = k :=
      X.bundle.smul_left_injective (q x) h1
    show τ.toFun δ = k * φ (FundamentalGroup.Concat.mk δ) * k⁻¹
    rw [eq_inv_mul_of_mul_eq h2]
    group
  · obtain ⟨k, hk⟩ := Quotient.exact h
    refine ⟨op k • q x, by rw [X.bundle.proj_smul, hq], fun γ hγ => ?_⟩
    obtain ⟨c, hc, hhor, hc0⟩ := hτ.exists_lift X.isFlat.1 hq hloc γ hγ k
    refine ⟨c, ⟨hc, hhor⟩, hc0, ?_⟩
    have e : τ.toFun γ = k * φ (FundamentalGroup.Concat.mk γ) * k⁻¹ :=
      DFunLike.congr_fun hk (FundamentalGroup.Concat.mk γ)
    rw [hτ.lift_one_eq X.isFlat.1 hq hloc γ hc hhor hc0, smul_smul, ← op_mul, e]
    congr 2
    group

/-- A flat connection has a transport read from chosen points of the fibres. -/
theorem exists_transport (X : FlatBundle.{w} IM I G M) :
    ∃ (q : M → X.bundle.E) (τ : PathTransport M G), (∀ x, X.bundle.proj (q x) = x) ∧
      IsFlatTransport IM (IM.prod I) X.form q τ := by
  have hsurj : ∀ x, ∃ p, X.bundle.proj p = x := fun x => by
    obtain ⟨e, hx, -⟩ := X.bundle.exists_trivialization x
    exact ⟨e.toOpenPartialHomeomorph.symm (x, 1), e.proj_symm_apply' hx⟩
  choose q hq using hsurj
  obtain ⟨τ, hτ⟩ := exists_isFlatTransport X.isFlat.1 hq (X.exists_isHorizontalSection hq)
  exact ⟨q, τ, hq, hτ⟩

/-- **The holonomy.**  A flat connection has a holonomy at every point. -/
theorem exists_hasHolonomy (X : FlatBundle.{w} IM I G M) (x : M) :
    ∃ φ : FundamentalGroup.Concat M x →* G, X.HasHolonomy x φ := by
  obtain ⟨q, τ, hq, hτ⟩ := X.exists_transport
  exact ⟨τ.loopHom x, (hasHolonomy_iff_homConj_eq hq hτ).2 rfl⟩

/-- The holonomy is unique up to conjugation. -/
theorem HasHolonomy.iff_homConj_eq (h : X.HasHolonomy x φ) :
    X.HasHolonomy x φ' ↔ HomConj.mk φ' = HomConj.mk φ := by
  obtain ⟨q, τ, hq, hτ⟩ := X.exists_transport
  rw [hasHolonomy_iff_homConj_eq hq hτ, (hasHolonomy_iff_homConj_eq hq hτ).1 h]

/-- Gauge equivalent flat connections have the same holonomies. -/
theorem IsGaugeEquivalent.hasHolonomy_iff (h : X.IsGaugeEquivalent Y) :
    X.HasHolonomy x φ ↔ Y.HasHolonomy x φ := by
  obtain ⟨q, τ, hq, hτ⟩ := Y.exists_transport
  obtain ⟨F, hFp, hFs, hF⟩ := h
  have hq' : ∀ y, F (F.symm (q y)) = q y := fun y => F.apply_symm_apply _
  have hτ' := hτ.pullback F.contMDiff hFp hFs hF (q := fun y => F.symm (q y)) (k := fun _ => 1)
    fun y => by rw [hq', op_one, one_smul]
  rw [PathTransport.gauge_one] at hτ'
  rw [hasHolonomy_iff_homConj_eq hq hτ, hasHolonomy_iff_homConj_eq (fun y => ?_) hτ']
  rw [← hFp, hq', hq]

/-- **The holonomy determines the flat connection.**  Over a connected manifold flat connections
with the same holonomy are gauge equivalent. -/
theorem isGaugeEquivalent_of_hasHolonomy [ConnectedSpace M] (hX : X.HasHolonomy x φ)
    (hY : Y.HasHolonomy x φ) : X.IsGaugeEquivalent Y := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners IM M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨q, τ, hq, hτ⟩ := X.exists_transport
  obtain ⟨q', τ', hq', hτ'⟩ := Y.exists_transport
  obtain ⟨k, hk⟩ := Quotient.exact (((hasHolonomy_iff_homConj_eq hq hτ).1 hX).symm.trans
    ((hasHolonomy_iff_homConj_eq hq' hτ').1 hY))
  obtain ⟨l, hl⟩ := PathTransport.exists_gauge_eq_of_conj τ' τ fun y =>
    ⟨x, PathConnectedSpace.joined x y, k, fun p => by
      have e : τ'.toFun p = k * τ.toFun p * k⁻¹ :=
        DFunLike.congr_fun hk (FundamentalGroup.Concat.mk p)
      rw [e]
      group⟩
  obtain ⟨F, hFp, hFs, hF, -⟩ := exists_diffeomorph_of_gauge_eq X.isFlat.1 Y.isFlat.1 hq hq' hτ hτ'
    (X.exists_isHorizontalSection hq) (Y.exists_isHorizontalSection hq') hl
  exact ⟨F, hFp, hFs, hF⟩

end FlatConnection.FlatBundle
