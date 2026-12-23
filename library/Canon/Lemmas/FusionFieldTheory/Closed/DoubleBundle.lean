/-
Principal bundles on a space covered by two sections of one map.
-/
import Canon.FiniteGauge.PullbackFunctor
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.FiniteGauge.BundleMapGluing
import Canon.Lemmas.FiniteGauge.PullbackPoints
import Canon.Lemmas.FiniteGauge.StateSpaceSections
import Mathlib.Topology.Separation.Hausdorff

/-!
# Bundles on doubles

Let two sections `u` and `v` of a map `π` cover a space, as the two sheets cover the double of a
manifold with boundary.  When the transports of a bundle along the two images of a path agree for
all loops at a base point, and for some path from the base point to each point where the sections
meet, the bundle is pulled back along `π` from its restriction to one sheet.

## Main results

* `FusionFieldTheory.isIsomorphic_pullback_of_sections`.
-/

open CategoryTheory FiniteGauge FiniteGauge.PrincipalBundleB MulOpposite

noncomputable section

namespace FusionFieldTheory

variable {G : Type} [Group G] {X D : Type} [TopologicalSpace X] [TopologicalSpace D]

/-- Two transports that agree on the loops at a point of a path-connected space differ by a gauge
transformation which is trivial at the points reached from it by a path on which they agree. -/
theorem exists_gauge_eq_one_of_agree [PathConnectedSpace D] (τ τ' : PathTransport D G) (o : D)
    (hloops : ∀ γ : Path o o, τ.toFun γ = τ'.toFun γ) :
    ∃ h : D → G, τ' = τ.gauge h ∧
      ∀ {w : D} (γ : Path o w), τ.toFun γ = τ'.toFun γ → h w = 1 := by
  have key : ∀ {w : D} (γ δ : Path o w),
      (τ.toFun γ)⁻¹ * τ'.toFun γ = (τ.toFun δ)⁻¹ * τ'.toFun δ := by
    intro w γ δ
    have h := hloops (δ.trans γ.symm)
    rw [τ.map_trans, τ'.map_trans, τ.toFun_symm, τ'.toFun_symm] at h
    have h' : τ'.toFun δ = τ.toFun δ * (τ.toFun γ)⁻¹ * τ'.toFun γ := by
      rw [h]
      group
    rw [h']
    group
  let h : D → G := fun w => (τ.toFun (PathConnectedSpace.somePath o w))⁻¹ *
    τ'.toFun (PathConnectedSpace.somePath o w)
  refine ⟨h, PathTransport.ext' fun {x y} γ => ?_, fun {w} γ hγ => ?_⟩
  · rw [PathTransport.gauge_toFun]
    change _ = ((τ.toFun _)⁻¹ * τ'.toFun _)⁻¹ * τ.toFun γ *
      ((τ.toFun (PathConnectedSpace.somePath o y))⁻¹ * τ'.toFun _)
    rw [key (PathConnectedSpace.somePath o y) ((PathConnectedSpace.somePath o x).trans γ),
      τ.map_trans, τ'.map_trans]
    group
  · exact (key _ γ).trans (by rw [hγ, inv_mul_cancel])

/-- **The double.** A bundle on a space covered by two sections `u` and `v` of `π` whose
transports along the two sections agree on the loops at `o`, and on some path from `o` to each
point where the sections meet, is the pull-back along `π` of its restriction along `u`. -/
theorem isIsomorphic_pullback_of_sections [T2Space X] [PathConnectedSpace D]
    [LocallyPathConnectedSpace D] (P : PrincipalBundleB G X) (S : ∀ x, P.proj ⁻¹' {x})
    (u v : C(D, X)) (π : C(X, D)) (hu : ∀ w, π (u w) = w) (hv : ∀ w, π (v w) = w)
    (hcover : ∀ x, u (π x) = x ∨ v (π x) = x) (o : D)
    (hloops : ∀ γ : Path o o,
      ((P.toPathTransport S).comap u).toFun γ = ((P.toPathTransport S).comap v).toFun γ)
    (hagree : ∀ w, u w = v w → ∃ γ : Path o w,
      ((P.toPathTransport S).comap u).toFun γ = ((P.toPathTransport S).comap v).toFun γ) :
    IsIsomorphic P ((P.pullback u).pullback π) := by
  obtain ⟨h, hgauge, hone⟩ := exists_gauge_eq_one_of_agree _ _ o hloops
  rw [← toPathTransport_pullbackPoints P u S, ← toPathTransport_smul] at hgauge
  rw [← toPathTransport_pullbackPoints P v S] at hgauge
  obtain ⟨ψ, hψ⟩ := exists_hom_mapPoints_eq _ _ hgauge
  let Q := (P.pullback u).pullback π
  let Φu : ContinuousBundleMap (P.pullback u) Q :=
    { toFun := fun e : {q : D × P.TotalSpace // u q.1 = P.proj q.2} =>
        (⟨(u e.1.1, e), hu e.1.1⟩ :
          {q : X × (P.pullback u).TotalSpace // π q.1 = (P.pullback u).proj q.2})
      continuous_toFun := Continuous.subtype_mk ((u.continuous.comp
        (continuous_fst.comp continuous_subtype_val)).prodMk continuous_id) _
      map_smul' := fun _ _ => rfl }
  let Φv : ContinuousBundleMap (P.pullback v) Q :=
    { toFun := fun e : {q : D × P.TotalSpace // v q.1 = P.proj q.2} =>
        (⟨(v e.1.1, ψ.toFun e), (hv e.1.1).trans (ψ.proj_toFun e).symm⟩ :
          {q : X × (P.pullback u).TotalSpace // π q.1 = (P.pullback u).proj q.2})
      continuous_toFun := Continuous.subtype_mk ((v.continuous.comp
        (continuous_fst.comp continuous_subtype_val)).prodMk ψ.continuous_toFun) _
      map_smul' := fun g e => Subtype.ext (Prod.ext rfl (ψ.map_smul' g e)) }
  have hcompat : ∀ (e : (P.pullback u).TotalSpace) (e' : (P.pullback v).TotalSpace),
      (ContinuousBundleMap.ofPullback P u).toFun e = (ContinuousBundleMap.ofPullback P v).toFun e' →
        Φu.toFun e = Φv.toFun e' := by
    rintro ⟨⟨w, p⟩, hp⟩ ⟨⟨w', p'⟩, hp'⟩ (hpp : p = p')
    subst hpp
    have huv : u w = v w' := hp.trans hp'.symm
    obtain rfl : w = w' := by
      have h' := congrArg π huv
      rwa [hu, hv] at h'
    obtain ⟨γ, hγ⟩ := hagree w huv
    -- over a common point the morphism fixes the chosen point, so every point
    obtain ⟨g, hg⟩ := P.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1
      (hp'.symm.trans (S (v w)).2.symm)
    have hS : (S (v w) : P.TotalSpace) = S (u w) := by rw [huv]
    have hψw := congrArg Subtype.val (congrFun hψ w)
    have he : (⟨(w, p), hp'⟩ : {q : D × P.TotalSpace // v q.1 = P.proj q.2}) =
        g • (show (P.pullback v).TotalSpace from (P.pullbackPoints v S w).1) :=
      Subtype.ext (Prod.ext rfl hg.symm)
    refine Subtype.ext (Prod.ext huv (Eq.trans ?_ (congrArg ψ.toFun he).symm))
    rw [ψ.map_smul']
    refine Eq.trans ?_ (congrArg (g • ·) hψw).symm
    refine Subtype.ext (Prod.ext rfl ?_)
    change p = g • (op (h w) • (S (u w) : P.TotalSpace))
    rw [hone γ hγ, op_one, one_smul, ← hS]
    exact hg.symm
  obtain ⟨φ, -, -⟩ := ContinuousBundleMap.exists_hom_of_cover (P' := Q) u v
    (Function.LeftInverse.isClosedEmbedding hu π.continuous u.continuous)
    (Function.LeftInverse.isClosedEmbedding hv π.continuous v.continuous)
    (Set.eq_univ_of_forall fun x => (hcover x).imp (fun e => ⟨π x, e⟩) fun e => ⟨π x, e⟩)
    (ContinuousBundleMap.ofPullback P u) (ContinuousBundleMap.ofPullback P v) Φu Φv
    (fun e => e.2.symm) (fun e => e.2.symm) (fun _ => rfl) (fun _ => rfl) hcompat
  have := isIso_hom φ
  exact ⟨asIso φ⟩

end FusionFieldTheory
