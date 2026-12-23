/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Covering.TransportCochain
import Canon.Lemmas.Covering.TransportPatch
import Canon.Lemmas.Gauge.FlatHolonomy.HorizontalSection
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.LocalPotentials

/-!
# The transport of a flat connection

With a point `q x` chosen in every fibre, with no regularity, horizontal sections near every point
patch to a path transport with values in the group: a path from `b` to `c` has value `τ` when its
horizontal lift from `q b` ends at `q c · τ⁻¹`.

## Main definition

* `PrincipalBundle.IsFlatTransport`.

## Main results

* `PrincipalBundle.exists_isFlatTransport`, `IsFlatTransport.unique`: existence and uniqueness.
* `PrincipalBundle.IsFlatTransport.pullback`: a bundle map that preserves the connections changes
  the transport by its coordinate over the chosen points.
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

universe u

noncomputable section

namespace PrincipalBundle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E]

/-- The path transport `τ` is the transport of `Θ` read from the points `q`: where a horizontal
section is `q · g`, the inverse of `g` is a potential of `τ`. -/
def IsFlatTransport (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) (q : M → P.E)
    (τ : PathTransport M G) : Prop :=
  ∀ ⦃U : Set M⦄ ⦃s : M → P.E⦄, IsHorizontalSection IM I' Θ U s → ∀ g : M → G,
    (∀ y ∈ U, op (g y) • q y = s y) → τ.IsPotentialOn U fun y => (g y)⁻¹

variable {IM I'} {Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G} {q : M → P.E}
  {τ τ' : PathTransport M G}

/-- Another choice of the points over which a transport is read changes it by their coordinate. -/
theorem IsFlatTransport.change (hτ : IsFlatTransport IM I' Θ q τ) {q' : M → P.E} {h : M → G}
    (hh : ∀ y, q' y = op (h y) • q y) : IsFlatTransport IM I' Θ q' (τ.gauge h) := by
  intro V s' hs' g hg a b γ hγ
  rw [PathTransport.gauge_toFun, hτ hs' (fun y => h y * g y) (fun y hy => by
    rw [op_mul, mul_smul, ← hh, hg y hy]) γ hγ]
  group

/-- A connection with horizontal sections near every point has only one transport. -/
theorem IsFlatTransport.unique (hτ : IsFlatTransport IM I' Θ q τ)
    (hτ' : IsFlatTransport IM I' Θ q τ') (hq : ∀ x, P.proj (q x) = x)
    (hloc : ∀ x, ∃ U s, x ∈ U ∧ IsHorizontalSection IM I' Θ U s) : τ = τ' := by
  choose U s hxU hs using hloc
  choose g hg using fun x => exists_coord hq (hs x).2.2.1
  exact PathTransport.eq_of_forall_isPotentialOn (fun i => (hs i).1) (fun x => ⟨x, hxU x⟩)
    (fun i => hτ (hs i) (g i) (hg i)) fun i => hτ' (hs i) (g i) (hg i)

section Pullback

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {P₂ : PrincipalBundle.{u} G M} [ChartedSpace H₂ P₂.E]
  {Θ₂ : ∀ p : P₂.E, TangentSpace I₂ p →L[ℝ] GroupLieAlgebra I G}

/-- A smooth map over the identity that preserves the connections carries horizontal sections to
horizontal sections. -/
theorem IsHorizontalSection.map {U : Set M} {s : M → P.E} (hs : IsHorizontalSection IM I' Θ U s)
    {F : P.E → P₂.E} (hF : ContMDiff I' I₂ ∞ F) (hFp : ∀ p, P₂.proj (F p) = P.proj p)
    (hΘ : ∀ p v, Θ₂ (F p) (mfderiv I' I₂ F p v) = Θ p v) :
    IsHorizontalSection IM I₂ Θ₂ U fun y => F (s y) := by
  refine ⟨hs.1, hF.comp_contMDiffOn hs.2.1, fun y hy => (hFp _).trans (hs.2.2.1 y hy),
    fun y hy v => ?_⟩
  have e := mfderiv_comp_apply_of_eq (g := F) (f := s) y (hF.mdifferentiableAt (by simp))
    ((hs.2.1.contMDiffAt (hs.1.mem_nhds hy)).mdifferentiableAt (by simp)) rfl v
  exact (congrArg (Θ₂ (F (s y))) e).trans ((hΘ _ _).trans (hs.2.2.2 y hy v))

/-- A bundle map that preserves the connections changes the transport by its coordinate over the
chosen points. -/
theorem IsFlatTransport.pullback {q₂ : M → P₂.E} {τ₂ : PathTransport M G}
    (hτ₂ : IsFlatTransport IM I₂ Θ₂ q₂ τ₂)
    {F : P.E → P₂.E} (hF : ContMDiff I' I₂ ∞ F) (hFp : ∀ p, P₂.proj (F p) = P.proj p)
    (hFs : ∀ (g : G) p, F (op g • p) = op g • F p)
    (hΘ : ∀ p v, Θ₂ (F p) (mfderiv I' I₂ F p v) = Θ p v) {k : M → G}
    (hk : ∀ y, F (q y) = op (k y) • q₂ y) : IsFlatTransport IM I' Θ q (τ₂.gauge k) := by
  intro V s' hs' g hg a b γ hγ
  rw [PathTransport.gauge_toFun, hτ₂ (hs'.map hF hFp hΘ) (fun y => k y * g y) (fun y hy => by
    rw [op_mul, mul_smul, ← hk, ← hFs, hg y hy]) γ hγ]
  group

end Pullback

variable [LieGroup I ∞ G] [IsManifold IM ∞ M] [IsManifold I' ∞ P.E] {hP : P.IsSmooth IM I I'}

/-- A connection with horizontal sections near every point has a transport. -/
theorem exists_isFlatTransport (hΘ : P.IsConnection I I' hP Θ)
    (hq : ∀ x, P.proj (q x) = x) (hloc : ∀ x, ∃ U s, x ∈ U ∧ IsHorizontalSection IM I' Θ U s) :
    ∃ τ, IsFlatTransport IM I' Θ q τ := by
  choose U s hxU hs using hloc
  choose g hg using fun x => exists_coord hq (hs x).2.2.1
  have hquot : ∀ (i : M) {V : Set M} {s' : M → P.E} {g' : M → G},
      IsHorizontalSection IM I' Θ V s' → (∀ y ∈ V, op (g' y) • q y = s' y) → ∀ x ∈ V ∩ U i,
      ∀ᶠ y in 𝓝 x, (g' y)⁻¹ * ((g i y)⁻¹)⁻¹ = (g' x)⁻¹ * ((g i x)⁻¹)⁻¹ :=
    fun i V s' g' hs' hg' x hx => by
      simpa only [inv_inv] using hs'.eventually_coord (hs i) hΘ hg' (hg i) hx
  obtain ⟨τ, hτ⟩ := PathTransport.exists_isPotentialOn_of_isOpen (U := U) (fun i => (hs i).1)
    (fun x => ⟨x, hxU x⟩) (u := fun i y => (g i y)⁻¹) fun i j x hx =>
      hquot i (hs j) (hg j) x ⟨hx.2, hx.1⟩
  exact ⟨τ, fun V s' hs' g' hg' => PathTransport.isPotentialOn_of_cover (fun i => (hs i).1)
    (fun x => ⟨x, hxU x⟩) hτ hs'.1 fun i x hx =>
      (hquot i hs' hg' x hx).filter_mono nhdsWithin_le_nhds⟩

end PrincipalBundle
