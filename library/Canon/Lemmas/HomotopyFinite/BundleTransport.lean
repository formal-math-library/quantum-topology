/-
Isomorphism classes of principal bundles as gauge classes of path transports.
-/
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.FiniteGauge.GaugeStabilizerFinite
import Canon.Lemmas.FiniteGauge.HolonomyCount
import Canon.Lemmas.FiniteGauge.PullbackPoints
import Canon.Lemmas.FiniteGauge.StateSpaceSections
import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# Bundles and gauge classes of path transports

On a locally path-connected, semilocally simply connected space of any universe the isomorphism
classes of principal bundles with discrete group are the gauge classes of path transports,
naturally in the space.  On a path-connected space the gauge classes are the conjugacy classes of
the homomorphisms of the fundamental group, and the gauge transformations that fix a path
transport are as many as the centraliser of its holonomy.

## Main results

* `HomotopyFinite.exists_isoClass_equiv_gaugeClass`: the bijection of bundles and gauge classes.
* `HomotopyFinite.exists_gaugeClass_equiv_conjClass`: gauge classes and conjugacy classes.
* `HomotopyFinite.finite_gaugeClass`, `HomotopyFinite.card_gauge_stabilizer`: finiteness and the
  count of the stabiliser.
-/

open CategoryTheory Topology

noncomputable section

universe u v

namespace HomotopyFinite

variable {M : Type u} [TopologicalSpace M] {G : Type v} [Group G]

variable (M G) in
/-- Two path transports are related when one is a gauge transform of the other. -/
def gaugeRel : Setoid (PathTransport M G) where
  r τ τ' := ∃ k : M → G, τ' = τ.gauge k
  iseqv :=
    { refl := fun τ => ⟨fun _ => 1, τ.gauge_one.symm⟩
      symm := fun {τ τ'} ⟨k, hk⟩ => ⟨fun x => (k x)⁻¹, by
        rw [hk, PathTransport.gauge_gauge]
        simp [PathTransport.gauge_one]⟩
      trans := fun {τ τ' τ''} ⟨k, hk⟩ ⟨k', hk'⟩ => ⟨fun x => k x * k' x, by
        rw [hk', hk, PathTransport.gauge_gauge]⟩ }

section Bundles

variable [LocallyPathConnectedSpace M]

/-- **Bundles are gauge classes of path transports.**  Sending a bundle to the class of its path
transport, for any choice of points in the fibres, is a bijection from the isomorphism classes. -/
theorem exists_isoClass_equiv_gaugeClass (hM : SemilocallySimplyConnected M) :
    ∃ Φ : Quotient (isIsomorphicSetoid (FiniteGauge.PrincipalBundleB G M)) ≃
        Quotient (gaugeRel M G),
      ∀ (P : FiniteGauge.PrincipalBundleB G M) (S : ∀ x, P.proj ⁻¹' {x}),
        Φ (Quotient.mk _ P) = Quotient.mk _ (P.toPathTransport S) := by
  let pt : ∀ P : FiniteGauge.PrincipalBundleB G M, ∀ x, P.proj ⁻¹' {x} := fun P x =>
    ⟨(P.isQuotientCoveringMap.surjective x).choose,
      (P.isQuotientCoveringMap.surjective x).choose_spec⟩
  let F : Quotient (isIsomorphicSetoid (FiniteGauge.PrincipalBundleB G M)) →
      Quotient (gaugeRel M G) :=
    Quotient.lift (fun P => Quotient.mk _ (P.toPathTransport (pt P))) fun P Q ⟨α⟩ => by
      refine Quotient.sound ⟨Q.gaugeDiff (α.hom.mapPoints (pt P)) (pt Q), ?_⟩
      rw [← FiniteGauge.PrincipalBundleB.toPathTransport_mapPoints α.hom (pt P)]
      exact Q.toPathTransport_eq_gauge _ _
  have hF : ∀ (P : FiniteGauge.PrincipalBundleB G M) (S : ∀ x, P.proj ⁻¹' {x}),
      F (Quotient.mk _ P) = Quotient.mk _ (P.toPathTransport S) := fun P S =>
    Quotient.sound ⟨_, P.toPathTransport_eq_gauge _ _⟩
  refine ⟨Equiv.ofBijective F ⟨fun c c' => ?_, fun c => ?_⟩, hF⟩
  · induction c, c' using Quotient.inductionOn₂ with
    | _ P Q =>
      intro h
      obtain ⟨k, hk⟩ := Quotient.exact h
      rw [← P.toPathTransport_smul (pt P) k] at hk
      obtain ⟨φ, -⟩ := FiniteGauge.PrincipalBundleB.exists_hom_mapPoints_eq _ _ hk.symm
      have := FiniteGauge.PrincipalBundleB.isIso_hom φ
      exact Quotient.sound ⟨asIso φ⟩
  · induction c using Quotient.inductionOn with
    | _ τ =>
      obtain ⟨P, S, hS⟩ := FiniteGauge.PrincipalBundleB.exists_toPathTransport_eq hM τ
      exact ⟨Quotient.mk _ P, (hF P S).trans (congrArg _ hS)⟩

end Bundles

/-- Over a compact locally path-connected semilocally simply connected space and a finite group
there are finitely many gauge classes of path transports. -/
theorem finite_gaugeClass [CompactSpace M] [R1Space M] [LocallyPathConnectedSpace M]
    (hM : SemilocallySimplyConnected M) [Finite G] : Finite (Quotient (gaugeRel M G)) := by
  obtain ⟨s, hs, h⟩ := PathTransport.exists_finite_forall_exists_eq_gauge (G := G) hM
  have := hs.to_subtype
  refine Finite.of_surjective (fun σ : s => Quotient.mk (gaugeRel M G) σ.1) fun c => ?_
  induction c using Quotient.inductionOn with
  | _ ρ =>
    obtain ⟨σ, hσ, k, hk⟩ := h ρ
    exact ⟨⟨σ, hσ⟩, Quotient.sound ⟨k, hk⟩⟩

/-- Over a compact locally path-connected space and a finite group finitely many gauge
transformations fix a path transport. -/
theorem finite_gauge_stabilizer [CompactSpace M] [LocallyPathConnectedSpace M] [Finite G]
    (τ : PathTransport M G) : Finite {k : M → G // τ.gauge k = τ} := by
  have := FiniteGauge.finite_gauge_stabilizer (∅ : Set M) τ
  exact Finite.of_injective
    (fun k : {k : M → G // τ.gauge k = τ} => (⟨k.1, by simp, k.2⟩ :
      {k : M → G // (∀ x ∈ (∅ : Set M), k x = 1) ∧ τ.gauge k = τ}))
    fun _ _ h => Subtype.ext (congrArg (fun k => k.1) h)

section Connected

variable [PathConnectedSpace M]

/-- On a path-connected space as many gauge transformations fix a path transport as elements
commute with its holonomy. -/
theorem card_gauge_stabilizer (τ : PathTransport M G) (m : M) :
    Nat.card {k : M → G // τ.gauge k = τ} =
      Nat.card (Subgroup.centralizer (Set.range (τ.holonomyHom m))) := by
  rw [← FiniteGauge.card_stabilizer_eq_card_centralizer τ m]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun k => by simp)

/-- **Gauge classes are conjugacy classes.**  On a path-connected space, sending a path transport
to the class of its holonomy is a bijection from the gauge classes to the orbits of conjugation
on the homomorphisms of the fundamental group. -/
theorem exists_gaugeClass_equiv_conjClass (m : M) :
    ∃ Φ : Quotient (gaugeRel M G) ≃ @MulAction.orbitRel.Quotient G (FundamentalGroup M m →* G) _
        (MonoidHom.conjMulAction (FundamentalGroup M m) G),
      ∀ τ : PathTransport M G, Φ (Quotient.mk _ τ) =
        (Quotient.mk'' (τ.holonomyHom m) : @MulAction.orbitRel.Quotient G
          (FundamentalGroup M m →* G) _ (MonoidHom.conjMulAction (FundamentalGroup M m) G)) := by
  let _ := MonoidHom.conjMulAction (FundamentalGroup M m) G
  let F : Quotient (gaugeRel M G) →
      MulAction.orbitRel.Quotient G (FundamentalGroup M m →* G) :=
    Quotient.lift (fun τ => Quotient.mk'' (τ.holonomyHom m)) fun τ τ' ⟨k, hk⟩ => by
      refine Quotient.sound' ((MonoidHom.mem_orbit_conjMulAction_iff _ _).2 ⟨k m, fun c => ?_⟩)
      rw [hk, PathTransport.holonomyHom_gauge]
      group
  refine ⟨Equiv.ofBijective F ⟨fun c c' => ?_, fun c => ?_⟩, fun τ => rfl⟩
  · induction c, c' using Quotient.inductionOn₂ with
    | _ τ τ' =>
      intro h
      obtain ⟨g, hg⟩ := (MonoidHom.mem_orbit_conjMulAction_iff _ _).1 (Quotient.exact' h)
      obtain ⟨k, hk⟩ := FiniteGauge.exists_eq_gauge_of_holonomyHom_eq (τ.gauge fun _ => g) τ' m
        (MonoidHom.ext fun c => by
          rw [PathTransport.holonomyHom_gauge, hg c]
          group)
      rw [PathTransport.gauge_gauge] at hk
      exact Quotient.sound ⟨_, hk⟩
  · induction c using Quotient.inductionOn' with
    | _ β =>
      obtain ⟨τ, hτ⟩ := PathTransport.exists_holonomyHom_eq m β
      exact ⟨Quotient.mk _ τ, congrArg Quotient.mk'' hτ⟩

end Connected

end HomotopyFinite
