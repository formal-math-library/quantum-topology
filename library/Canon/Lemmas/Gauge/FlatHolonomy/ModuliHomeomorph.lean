/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Geometry.Manifold.FlatConnection.BoundaryHolonomyModuli
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Covering.UniversalCoverPaths
import Canon.Lemmas.Gauge.FlatBundle.OfTransport
import Canon.Lemmas.Gauge.FlatHolonomy.HolonomyMap
import Canon.Lemmas.Manifold.Compressible
import Canon.Lemmas.FurtherNotions.FlatFamilies.Representations

/-!
# The moduli space of flat connections is the space of representations up to conjugation

On a connected manifold that can be moved into a compact part, such as a compact one, the holonomy
gives a homeomorphism of the moduli space of flat connections with the conjugacy classes of
homomorphisms of the fundamental group.

## Main results

* `FlatConnection.FlatBundle.HasHolonomy.eventually_exists`
* `FlatConnection.GaugeModuli.exists_homeomorph_homConj`
* `FlatConnection.exists_homeomorph_boundaryHolonomyModuli`
-/

open Filter MulOpposite Set PrincipalBundle Topology
open CharacterVariety (HomConj)
open scoped Manifold ContDiff

universe w

noncomputable section

namespace FlatConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type w} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]

section General

variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.NoCorners]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [ConnectedSpace M]

/-- Every homomorphism of the fundamental group is the holonomy of a flat connection. -/
theorem FlatBundle.exists_hasHolonomy_eq {x : M} (φ : FundamentalGroup.Concat M x →* G) :
    ∃ X : FlatBundle.{w} IM I G M, X.HasHolonomy x φ := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners IM M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨P, _, _, hP, q, Θ, hΘ, hq, hτ⟩ := PrincipalBundle.exists_flatBundle_of_transport IM I
    ((UniversalCover.pathTransport x).map φ)
  let X : FlatBundle.{w} IM I G M := ⟨P, hP, Θ, hΘ⟩
  refine ⟨X, (FlatBundle.hasHolonomy_iff_homConj_eq (X := X) hq hτ).2 (Quotient.sound
    ⟨φ (FundamentalGroup.Concat.mk (PathConnectedSpace.somePath x x)),
      MonoidHom.ext fun z => ?_⟩)⟩
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective z.unop
  obtain rfl : FundamentalGroup.Concat.mk γ = z := congrArg op hγ
  set a := FundamentalGroup.Concat.mk (PathConnectedSpace.somePath x x)
  show φ (a * (FundamentalGroup.Concat.mk γ * a⁻¹)) =
    φ a * φ (FundamentalGroup.Concat.mk γ) * (φ a)⁻¹
  rw [map_mul, map_mul, map_inv, mul_assoc]

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [Manifold.IsCompressible IM M]

/-- Near a flat connection with holonomy `φ₀` every homomorphism near `φ₀` is the holonomy of a
flat connection on the same bundle. -/
theorem FlatBundle.HasHolonomy.eventually_exists {X : FlatBundle.{w} IM I G M} {x : M}
    {φ₀ : FundamentalGroup.Concat M x →* G} (hX : X.HasHolonomy x φ₀)
    {W : Set (X.bundle.flatConnections I (IM.prod I) X.isSmooth)}
    (hW : IsOpen[.induced (fun Θ p =>
      .ofSubsingleton ℝ (TangentSpace (IM.prod I) p) E (0 : Fin 1) (Θ.1 p))
      (Manifold.smoothFormTopology (IM.prod I) X.bundle.E E 1)] W)
    (hXW : ⟨X.form, X.isFlat⟩ ∈ W) :
    ∀ᶠ φ in @nhds _ (Goldman.homTopology (FundamentalGroup.Concat M x) G) φ₀, ∃ Θ ∈ W,
      FlatBundle.HasHolonomy ⟨X.bundle, X.isSmooth, Θ.1, Θ.2⟩ x φ := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners IM M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨r, K, hr, hid, hK, hrK⟩ := Manifold.IsCompressible.exists_map (I := IM) (M := M)
  obtain ⟨q, τ, hq, hτ⟩ := X.exists_transport
  obtain ⟨k, hk⟩ := Quotient.exact ((hasHolonomy_iff_homConj_eq hq hτ).1 hX)
  have hτk := hτ.change (q' := fun y => op k • q y) (h := fun _ => k) fun _ => rfl
  have hφ₀ : (τ.gauge fun _ => k).loopHom x = φ₀ := MonoidHom.ext fun z => by
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective z.unop
    obtain rfl : FundamentalGroup.Concat.mk p = z := congrArg op hp
    have e : k * φ₀ (FundamentalGroup.Concat.mk p) * k⁻¹ = τ.toFun p :=
      (DFunLike.congr_fun hk (FundamentalGroup.Concat.mk p)).symm
    show k⁻¹ * τ.toFun p * k = _
    rw [← e]
    group
  obtain ⟨A, -, hA, hev⟩ := exists_continuousAt_flatConnections
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners IM M) hr hid hK hrK X.isFlat
    (fun y => (X.bundle.proj_smul _ _).trans (hq y)) (X.exists_isHorizontalSection hq) hτk x
  rw [hφ₀] at hA hev
  obtain ⟨O, hO, rfl⟩ := hW
  filter_upwards [hA (@IsOpen.mem_nhds _ (Manifold.smoothFormTopology _ _ _ _) _ _ hO hXW), hev]
    with φ hφ ⟨hflat, q', τ', hq', hτ', h'⟩
  exact ⟨⟨A φ, hflat⟩, hφ, (hasHolonomy_iff_homConj_eq (X := ⟨X.bundle, X.isSmooth, A φ, hflat⟩)
    hq' hτ').2 (congrArg HomConj.mk h'.symm)⟩

attribute [local instance] Goldman.homConjTopology

/-- **The moduli space of flat connections.**  The conjugacy classes of homomorphisms of the
fundamental group form a space homeomorphic to the moduli space, a flat connection belonging to the
class of its holonomy.  The manifold need not be compact. -/
theorem GaugeModuli.exists_homeomorph_homConj (x : M) :
    ∃ e : HomConj (FundamentalGroup.Concat M x) G ≃ₜ GaugeModuli.{w} IM I G M,
      ∀ A φ, A.HasHolonomy x φ ↔ e (HomConj.mk φ) = A := by
  let _ := Goldman.homTopology (FundamentalGroup.Concat M x) G
  obtain ⟨f, hf, hfh, hinj⟩ :=
    GaugeModuli.exists_continuous_holonomy.{w} (IM := IM) (I := I) (G := G) x
  have hbij : Function.Bijective f := by
    refine ⟨hinj inferInstance, fun c => ?_⟩
    obtain ⟨φ, rfl⟩ := Quotient.exists_rep c
    obtain ⟨X, hX⟩ := FlatBundle.exists_hasHolonomy_eq (IM := IM) (I := I) φ
    exact ⟨Quot.mk _ X, (hfh _ φ).1 ⟨X, rfl, hX⟩⟩
  have hopen : IsOpenMap f := by
    intro U hU
    refine isOpen_coinduced.2 (isOpen_iff_mem_nhds.2 ?_)
    rintro φ₀ ⟨A, hA, hAφ⟩
    obtain ⟨X, rfl, hX⟩ := (hfh A φ₀).2 hAφ
    filter_upwards [hX.eventually_exists
      (W := {Θ | (Quot.mk _ ⟨X.bundle, X.isSmooth, Θ.1, Θ.2⟩ : GaugeModuli.{w} _ I G M) ∈ U})
      (isOpen_coinduced.1 (isOpen_iSup_iff.1 (isOpen_iSup_iff.1 (isOpen_iSup_iff.1
        (isOpen_iSup_iff.1 hU X.bundle) _) _) X.isSmooth)) hA] with φ ⟨Θ, hΘ, hφ⟩
    exact ⟨_, hΘ, (hfh _ φ).1 ⟨_, rfl, hφ⟩⟩
  refine ⟨((Equiv.ofBijective f hbij).toHomeomorphOfContinuousOpen hf hopen).symm, fun A φ => ?_⟩
  rw [hfh, Homeomorph.symm_apply_eq]
  exact eq_comm

end General

variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] [ConnectedSpace M]

/-- Every homomorphism of the fundamental group of a manifold with boundary is the holonomy of a
flat connection. -/
theorem FlatBundle.exists_of_hom {x : M} (φ : FundamentalGroup.Concat M x →* G) :
    ∃ X : FlatBundle.{w} (𝓡∂ n) I G M, X.HasHolonomy x φ :=
  exists_hasHolonomy_eq φ

variable [I.Boundaryless] [CompactSpace M] [T2Space M]

attribute [local instance] Goldman.homConjTopology

/-- The moduli space of flat connections of a compact manifold with boundary. -/
theorem GaugeModuli.exists_homeomorph (x : M) :
    ∃ e : HomConj (FundamentalGroup.Concat M x) G ≃ₜ GaugeModuli.{w} (𝓡∂ n) I G M,
      ∀ A φ, A.HasHolonomy x φ ↔ e (HomConj.mk φ) = A :=
  exists_homeomorph_homConj x

/-- The flat connections with holonomy in given classes round the boundary circles form a space
homeomorphic to the conjugacy classes of homomorphisms with values in these classes on the loops
round these circles. -/
theorem exists_homeomorph_boundaryHolonomyModuli {x : M} {ι : Type*}
    {ℓ : ι → FundamentalGroup.Concat M x} (hℓ : RunsRoundBoundary (𝓡∂ n) ℓ)
    (C : ι → ConjClasses G) :
    ∃ e : boundaryGaugeModuli.{w} (𝓡∂ n) I ℓ C ≃ₜ boundaryHolonomyModuli ℓ C,
      ∀ A φ, A.1.HasHolonomy x φ ↔ (e A).1 = HomConj.mk φ := by
  obtain ⟨e, he⟩ := GaugeModuli.exists_homeomorph.{w} (n := n) (I := I) (G := G) x
  have h : ∀ A φ, A.HasHolonomy x φ ↔ e.symm A = HomConj.mk φ := fun A φ =>
    (he A φ).trans (eq_comm.trans e.symm_apply_eq.symm)
  refine ⟨e.symm.subtype fun A => ?_, fun A φ => h A φ⟩
  exact (and_iff_right hℓ).trans
    (exists_congr fun φ => and_congr_left' ((h A φ).trans eq_comm))

end FlatConnection
