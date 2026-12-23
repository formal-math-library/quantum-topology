/-
Maps into a classifying space of a finite group and principal bundles.
-/
import Canon.FiniteGauge.PullbackFunctor
import Canon.Lemmas.HomotopyFinite.ClassifyingSpaceMaps

/-!
# Components of maps into an aspherical space as bundles and as homomorphisms

The bijection of path components of a space of maps with gauge classes becomes, on locally
path-connected and semilocally simply connected sources, a bijection with the isomorphism classes
of principal bundles which is natural in the source
(`HomotopyFinite.exists_zerothHomotopy_equiv_isoClass`, `HomotopyFinite.pullback_class_eq`).  On a
path connected source with base point it is a bijection with the conjugacy classes of the
homomorphisms of the fundamental group which sends a map to the homomorphism that it induces
(`HomotopyFinite.exists_zerothHomotopy_equiv_conjClass`), and the weight of a map is the reciprocal
of the centraliser of the induced homomorphism (`HomotopyFinite.homotopyWeight_eq_one_div`).
-/

open CategoryTheory Set Topology
open scoped unitInterval Topology.Homotopy

noncomputable section

universe u v w z

namespace HomotopyFinite

variable {X : Type v} [TopologicalSpace X] {G : Type w} [Group G]

/-- The holonomies at the two ends of a path correspond under the isomorphism of the fundamental
groups given by the path, up to conjugation by the transport of the path. -/
theorem holonomyHom_mulEquivOfPath (U : PathTransport X G) {x₀ x₁ : X} (p : Path x₀ x₁)
    (c : FundamentalGroup X x₀) :
    U.holonomyHom x₁ (FundamentalGroup.fundamentalGroupMulEquivOfPath p c) =
      (U.toFun p)⁻¹ * U.holonomyHom x₀ c * U.toFun p := by
  induction c using Quotient.inductionOn with
  | _ ℓ =>
    change (U.toFun (p.symm.trans (ℓ.trans p)))⁻¹ = _
    rw [U.map_trans, U.map_trans, PathTransport.toFun_symm]
    change _ = (U.toFun p)⁻¹ * (U.toFun ℓ)⁻¹ * U.toFun p
    group

/-- The holonomy of a pull-back is conjugate to the homomorphism induced by the map, read at the
base point along any path. -/
theorem holonomyHom_pullTransport_conj {M : Type z} [TopologicalSpace M] (U : PathTransport X G)
    {x₀ : X} (θ : FundamentalGroup X x₀ ≃* G) (hU : U.holonomyHom x₀ = θ.toMonoidHom)
    (f : C(M, X)) (m : M) (p : Path x₀ (f m)) (c : FundamentalGroup M m) :
    (pullTransport U f).holonomyHom m c =
      (U.toFun p)⁻¹ * θ ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm
        (FundamentalGroup.map f m c)) * U.toFun p := by
  rw [holonomyHom_pullTransport_eq_comp, MonoidHom.comp_apply]
  conv_lhs => rw [← (FundamentalGroup.fundamentalGroupMulEquivOfPath p).apply_symm_apply
    (FundamentalGroup.map f m c)]
  rw [holonomyHom_mulEquivOfPath, hU]
  rfl

/-- Conjugate homomorphisms have centralisers of images with as many elements. -/
theorem card_centralizer_range_eq_of_conj {A : Type*} [Group A] {β β' : A →* G} (g : G)
    (h : ∀ a, β' a = g * β a * g⁻¹) :
    Nat.card (Subgroup.centralizer (Set.range β')) =
      Nat.card (Subgroup.centralizer (Set.range β)) := by
  let _ := MonoidHom.conjMulAction A G
  rw [← MonoidHom.stabilizer_conjMulAction, ← MonoidHom.stabilizer_conjMulAction]
  exact (Nat.card_congr (MulAction.stabilizerEquivStabilizer
    (show β' = g • β from MonoidHom.ext h)).toEquiv).symm

section Retract

variable {ι : Type u} [DecidableEq ι] {K : Finset (GridCell ι)} {M : Type z} [TopologicalSpace M]
  {U : PathTransport X G}
  (hsurj : ∀ (x y : X) (a : G), ∃ γ : Path x y, U.toFun γ = a)
  (hinj : ∀ ⦃x y : X⦄ (γ γ' : Path x y), U.toFun γ = U.toFun γ' → γ.Homotopic γ')
  (hπ : ∀ (x : X) (k : ℕ), 2 ≤ k → Subsingleton (HomotopyGroup (Fin k) X x))
  (hK : IsComplex K) (e : C(M, support K)) (r : C(support K, M)) (hre : ∀ m, r (e m) = m)
  [LocallyCompactSpace M] [Nonempty X]

include hsurj hinj hπ hK hre

/-- **Components of maps are bundles.**  The path components of the space of maps correspond to
the isomorphism classes of principal bundles, the component of `f` to the bundles whose path
transport is a gauge transform of the pull-back along `f`. -/
theorem exists_zerothHomotopy_equiv_isoClass [LocallyPathConnectedSpace M]
    (hM : SemilocallySimplyConnected M) :
    ∃ Φ : ZerothHomotopy C(M, X) ≃
        Quotient (isIsomorphicSetoid (FiniteGauge.PrincipalBundleB G M)),
      ∀ (f : C(M, X)) (P : FiniteGauge.PrincipalBundleB G M) (S : ∀ x, P.proj ⁻¹' {x}),
        Φ (ZerothHomotopy.mk f) = Quotient.mk _ P ↔
          (gaugeRel M G).r (pullTransport U f) (P.toPathTransport S) := by
  obtain ⟨Φ, hΦ⟩ := exists_zerothHomotopy_equiv_gaugeClass hsurj hinj hπ hK e r hre
  obtain ⟨Ψ, hΨ⟩ := exists_isoClass_equiv_gaugeClass (G := G) hM
  refine ⟨Φ.trans Ψ.symm, fun f P S => ?_⟩
  rw [Equiv.trans_apply, Equiv.symm_apply_eq, hΦ, hΨ P S]
  exact Quotient.eq

/-- **Components and conjugacy classes.**  On a path connected source the path components of the
space of maps correspond to the conjugacy classes of homomorphisms of the fundamental group, the
component of a map to the class of the homomorphism that it induces. -/
theorem exists_zerothHomotopy_equiv_conjClass [PathConnectedSpace M] {x₀ : X}
    (θ : FundamentalGroup X x₀ ≃* G) (hU : U.holonomyHom x₀ = θ.toMonoidHom) (m : M) :
    ∃ Φ : ZerothHomotopy C(M, X) ≃ @MulAction.orbitRel.Quotient G (FundamentalGroup M m →* G) _
        (MonoidHom.conjMulAction (FundamentalGroup M m) G),
      ∀ (f : C(M, X)) (p : Path x₀ (f m)), Φ (ZerothHomotopy.mk f) =
        (Quotient.mk'' (θ.toMonoidHom.comp ((FundamentalGroup.fundamentalGroupMulEquivOfPath
          p).symm.toMonoidHom.comp (FundamentalGroup.map f m))) :
          @MulAction.orbitRel.Quotient G (FundamentalGroup M m →* G) _
            (MonoidHom.conjMulAction (FundamentalGroup M m) G)) := by
  let _ := MonoidHom.conjMulAction (FundamentalGroup M m) G
  obtain ⟨Φ, hΦ⟩ := exists_zerothHomotopy_equiv_gaugeClass hsurj hinj hπ hK e r hre
  obtain ⟨Ψ, hΨ⟩ := exists_gaugeClass_equiv_conjClass (G := G) m
  refine ⟨Φ.trans Ψ, fun f p => ?_⟩
  rw [Equiv.trans_apply, hΦ, hΨ]
  refine Quotient.sound' ((MonoidHom.mem_orbit_conjMulAction_iff _ _).2
    ⟨(U.toFun p)⁻¹, fun c => ?_⟩)
  rw [holonomyHom_pullTransport_conj U θ hU f m p c, inv_inv]
  rfl

omit [Nonempty X] in
/-- The weight of a map is the reciprocal of the order of the centraliser of the image of the
homomorphism that it induces. -/
theorem homotopyWeight_eq_one_div [PathConnectedSpace M] {x₀ : X}
    (θ : FundamentalGroup X x₀ ≃* G) (hU : U.holonomyHom x₀ = θ.toMonoidHom) (m : M)
    (f : C(M, X)) (p : Path x₀ (f m)) :
    homotopyWeight C(M, X) f = 1 / (Nat.card (Subgroup.centralizer (Set.range
      (θ.toMonoidHom.comp ((FundamentalGroup.fundamentalGroupMulEquivOfPath
        p).symm.toMonoidHom.comp (FundamentalGroup.map f m))))) : ℚ) := by
  rw [homotopyWeight_continuousMap hsurj hinj hπ hK e r hre f, card_gauge_stabilizer _ m]
  congr 2
  refine card_centralizer_range_eq_of_conj (U.toFun p)⁻¹ fun c => ?_
  rw [holonomyHom_pullTransport_conj U θ hU f m p c, inv_inv]
  rfl

end Retract

/-- **Naturality.**  If the pull-back along `f` is, up to a gauge transformation, the path
transport of `P`, then the pull-back along `f ∘ φ` is that of the pull-back bundle `φ^* P`. -/
theorem pullback_class_eq {M N : Type z} [TopologicalSpace M] [TopologicalSpace N]
    {U : PathTransport X G} (f : C(M, X)) (φ : C(N, M)) (P : FiniteGauge.PrincipalBundleB G M)
    (S : ∀ x, P.proj ⁻¹' {x}) (h : (gaugeRel M G).r (pullTransport U f) (P.toPathTransport S)) :
    (gaugeRel N G).r (pullTransport U (f.comp φ))
      (((FiniteGauge.PrincipalBundleB.pullbackFunctor G φ).obj P).toPathTransport
        (P.pullbackPoints φ S)) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k ∘ φ, ?_⟩
  change (P.pullback φ).toPathTransport (P.pullbackPoints φ S) = _
  rw [P.toPathTransport_pullbackPoints φ S, hk]
  rfl

end HomotopyFinite
