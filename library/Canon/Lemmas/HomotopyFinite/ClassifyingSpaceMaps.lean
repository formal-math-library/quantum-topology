/-
Spaces of maps into a classifying space of a finite group.
-/
import Canon.Lemmas.HomotopyFinite.BundleTransport
import Canon.Lemmas.HomotopyFinite.MappingClasses
import Canon.Lemmas.HomotopyFinite.Weight

/-!
# Maps into an aspherical space

Let `X` be path connected with vanishing higher homotopy groups and fundamental group `G`.
There is a path transport on `X` with values in `G` identifying the fundamental groupoid with `G`
(`HomotopyFinite.exists_transport_of_mulEquiv`).  For a retract `M` of a grid complex the path
components of `C(M, X)` are the gauge classes of path transports on `M`
(`HomotopyFinite.exists_zerothHomotopy_equiv_gaugeClass`), the homotopy weight of a map is the
reciprocal of the order of the stabiliser of its pull-back
(`HomotopyFinite.homotopyWeight_continuousMap`), and for a finite group `C(M, X)` is a finite
`1`-groupoid (`HomotopyFinite.isFiniteGroupoid_continuousMap`).
-/

open Set Topology
open scoped unitInterval Topology.Homotopy

noncomputable section

universe u v w z

namespace HomotopyFinite

variable {X : Type v} [TopologicalSpace X] {G : Type w} [Group G]

/-- A path connected space with fundamental group `G` has a path transport whose holonomy is the
given isomorphism, which takes every value on the paths between two points and separates their
homotopy classes. -/
theorem exists_transport_of_mulEquiv [PathConnectedSpace X] (x₀ : X)
    (θ : FundamentalGroup X x₀ ≃* G) :
    ∃ U : PathTransport X G, U.holonomyHom x₀ = θ.toMonoidHom ∧
      (∀ (x y : X) (a : G), ∃ γ : Path x y, U.toFun γ = a) ∧
        ∀ ⦃x y : X⦄ (γ γ' : Path x y), U.toFun γ = U.toFun γ' → γ.Homotopic γ' := by
  obtain ⟨U, hU⟩ := PathTransport.exists_holonomyHom_eq x₀ θ.toMonoidHom
  let p : ∀ x, Path x₀ x := fun x => PathConnectedSpace.somePath x₀ x
  refine ⟨U, hU, fun x y a => ?_, fun x y γ γ' h => ?_⟩
  · obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Path x₀ x₀, U.toFun ℓ = U.toFun (p x) * a * (U.toFun (p y))⁻¹ := by
      obtain ⟨c, hc⟩ := θ.surjective (U.toFun (p x) * a * (U.toFun (p y))⁻¹)⁻¹
      induction c using Quotient.inductionOn with
      | _ ℓ =>
        refine ⟨ℓ, inv_injective ?_⟩
        rw [← hc]
        exact DFunLike.congr_fun hU (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ))
    refine ⟨((p x).symm.trans ℓ).trans (p y), ?_⟩
    rw [U.map_trans, U.map_trans, PathTransport.toFun_symm, hℓ]
    group
  · let q := Path.Homotopic.Quotient.mk (((p x).trans γ).trans (p y).symm)
    let q' := Path.Homotopic.Quotient.mk (((p x).trans γ').trans (p y).symm)
    have hq : FundamentalGroup.fromPath q = FundamentalGroup.fromPath q' := by
      refine θ.injective ?_
      change θ.toMonoidHom _ = θ.toMonoidHom _
      rw [← hU]
      change (U.toFun _)⁻¹ = (U.toFun _)⁻¹
      rw [U.map_trans, U.map_trans, U.map_trans, U.map_trans, h]
    have hq' : q = q' := hq
    have h2 : (Path.Homotopic.Quotient.mk (p x)).symm.trans
        (q.trans (Path.Homotopic.Quotient.mk (p y))) =
      (Path.Homotopic.Quotient.mk (p x)).symm.trans
        (q'.trans (Path.Homotopic.Quotient.mk (p y))) := by rw [hq']
    refine Path.Homotopic.Quotient.eq.1 ?_
    simpa only [q, q', Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, ← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.mk (p x)).symm, Path.Homotopic.Quotient.refl_trans] using h2

/-- The holonomy of a pull-back is the composite with the induced map of fundamental groups. -/
theorem holonomyHom_pullTransport_eq_comp {M : Type z} [TopologicalSpace M]
    (U : PathTransport X G) (f : C(M, X)) (m : M) :
    (pullTransport U f).holonomyHom m = (U.holonomyHom (f m)).comp (FundamentalGroup.map f m) :=
  MonoidHom.ext fun c => by
    induction c using Quotient.inductionOn with
    | _ p => rfl

section Retract

variable {ι : Type u} [DecidableEq ι] {K : Finset (GridCell ι)} {M : Type z} [TopologicalSpace M]
  {U : PathTransport X G}
  (hsurj : ∀ (x y : X) (a : G), ∃ γ : Path x y, U.toFun γ = a)
  (hinj : ∀ ⦃x y : X⦄ (γ γ' : Path x y), U.toFun γ = U.toFun γ' → γ.Homotopic γ')
  (hπ : ∀ (x : X) (k : ℕ), 2 ≤ k → Subsingleton (HomotopyGroup (Fin k) X x))
  (hK : IsComplex K) (e : C(M, support K)) (r : C(support K, M)) (hre : ∀ m, r (e m) = m)
  [LocallyCompactSpace M]

include hsurj hinj hπ hK hre

/-- **Components of the space of maps.**  The path components of the space of maps are the gauge
classes of path transports, by pulling back. -/
theorem exists_zerothHomotopy_equiv_gaugeClass [Nonempty X] :
    ∃ Φ : ZerothHomotopy C(M, X) ≃ Quotient (gaugeRel M G),
      ∀ f : C(M, X), Φ (ZerothHomotopy.mk f) = Quotient.mk _ (pullTransport U f) := by
  let F : ZerothHomotopy C(M, X) → Quotient (gaugeRel M G) :=
    Quotient.lift (fun f => Quotient.mk _ (pullTransport U f)) fun f g (h : Joined f g) => by
      obtain ⟨γ⟩ := h
      exact Quotient.sound ⟨_, pullTransport_eq_gauge_of_homotopy U
        (f₀ := f) (f₁ := g)
        { toContinuousMap := γ.toContinuousMap.uncurry
          map_zero_left := fun m => congrArg (fun φ : C(M, X) => φ m) γ.source
          map_one_left := fun m => congrArg (fun φ : C(M, X) => φ m) γ.target }⟩
  refine ⟨Equiv.ofBijective F ⟨fun c c' => ?_, fun c => ?_⟩, fun f => rfl⟩
  · induction c, c' using Quotient.inductionOn₂ with
    | _ f g =>
      intro h
      obtain ⟨k, hk⟩ := Quotient.exact h
      obtain ⟨H, -⟩ := exists_homotopy_evalAt hsurj hinj hπ hK e r hre f g k hk
      exact Quotient.sound ⟨⟨H.curry, ContinuousMap.ext fun m => H.apply_zero m,
        ContinuousMap.ext fun m => H.apply_one m⟩⟩
  · induction c using Quotient.inductionOn with
    | _ τ =>
      obtain ⟨f, k, hk⟩ := exists_map_transport_eq_gauge hsurj hinj hπ hK e r hre τ
      refine ⟨ZerothHomotopy.mk f, (Quotient.sound ?_).symm⟩
      exact ⟨k, hk⟩

/-- The homotopy weight of a map is the reciprocal of the order of its gauge stabiliser. -/
theorem homotopyWeight_continuousMap (f : C(M, X)) :
    homotopyWeight C(M, X) f =
      1 / (Nat.card {k : M → G // (pullTransport U f).gauge k = pullTransport U f} : ℚ) := by
  obtain ⟨E⟩ := nonempty_pi_one_equiv_stabilizer hsurj hinj hπ hK e r hre f
  rw [homotopyWeight, finprod_eq_single _ 0, ← Nat.card_congr E]
  · simp
  · intro i hi
    have := subsingleton_homotopyGroup_continuousMap hsurj hinj hπ hK e r hre f (i + 1) (by omega)
    rw [Nat.card_eq_one_iff_unique.2 ⟨this, ⟨1⟩⟩]
    simp

/-- For a finite group the space of maps is a finite `1`-groupoid. -/
theorem isFiniteGroupoid_continuousMap [CompactSpace M] [R1Space M] [LocallyPathConnectedSpace M]
    (hM : SemilocallySimplyConnected M) [Finite G] [Nonempty X] :
    IsFiniteGroupoid 1 C(M, X) := by
  refine ⟨fun k f hk => subsingleton_homotopyGroup_continuousMap hsurj hinj hπ hK e r hre f k hk,
    ?_, fun k f hk => ?_⟩
  · obtain ⟨Φ, -⟩ := exists_zerothHomotopy_equiv_gaugeClass hsurj hinj hπ hK e r hre
    have := finite_gaugeClass (G := G) hM
    exact Finite.of_equiv _ Φ.symm
  · obtain rfl | hk2 : k = 1 ∨ 2 ≤ k := by omega
    · obtain ⟨E⟩ := nonempty_pi_one_equiv_stabilizer hsurj hinj hπ hK e r hre f
      have := finite_gauge_stabilizer (pullTransport U f)
      exact Finite.of_equiv _ E.symm
    · have := subsingleton_homotopyGroup_continuousMap hsurj hinj hπ hK e r hre f k hk2
      exact Finite.of_subsingleton

/-- For a finite group and a path connected source the homotopy cardinality of the space of maps
is the number of homomorphisms of the fundamental group divided by the order of the group. -/
theorem homotopyCardinality_continuousMap [PathConnectedSpace M] [Finite G] [Nonempty X]
    (m : M) :
    homotopyCardinality C(M, X) =
      (Nat.card (FundamentalGroup M m →* G) : ℚ) / (Nat.card G : ℚ) := by
  let _ := MonoidHom.conjMulAction (FundamentalGroup M m) G
  obtain ⟨Φ, hΦ⟩ := exists_zerothHomotopy_equiv_gaugeClass hsurj hinj hπ hK e r hre
  obtain ⟨Ψ, hΨ⟩ := exists_gaugeClass_equiv_conjClass (G := G) m
  let φ : MulAction.orbitRel.Quotient G (FundamentalGroup M m →* G) →
      (FundamentalGroup M m →* G) := fun ω =>
    (pullTransport U ((Φ.trans Ψ).symm ω).out).holonomyHom m
  have hmk : ∀ f : C(M, X), (Φ.trans Ψ) (ZerothHomotopy.mk f) =
      Quotient.mk'' ((pullTransport U f).holonomyHom m) := fun f =>
    (congrArg Ψ (hΦ f)).trans (hΨ _)
  have hφ : Function.LeftInverse Quotient.mk'' φ := fun ω => by
    rw [← hmk]
    exact (congrArg (Φ.trans Ψ) (Quotient.out_eq _)).trans ((Φ.trans Ψ).apply_symm_apply ω)
  rw [← MulAction.finsum_orbit_inv_card_stabilizer G (FundamentalGroup M m →* G) ℚ φ hφ,
    homotopyCardinality]
  refine finsum_eq_of_bijective (Φ.trans Ψ) (Φ.trans Ψ).bijective fun c => ?_
  rw [homotopyWeight_continuousMap hsurj hinj hπ hK e r hre, card_gauge_stabilizer _ m]
  simp only [φ, Equiv.symm_apply_apply]
  rw [MonoidHom.stabilizer_conjMulAction]

end Retract

end HomotopyFinite
