/-
Bundles on a gluing along a connected surface whose loops generate both sides.
-/
import Canon.FiniteGauge.PartitionFunction
import Canon.Lemmas.Bordism.GluingBundleIntegral
import Canon.Lemmas.FiniteGauge.BundleClassIntegral
import Canon.Lemmas.FiniteGauge.BundleIntegralHomeomorph
import Canon.Lemmas.FiniteGauge.HolonomyCount
import Canon.Lemmas.FiniteGauge.HolonomyExists
import Canon.Lemmas.FiniteGauge.PullbackPoints
import Canon.Lemmas.FiniteGauge.RelativeHolonomyCount
import Canon.Lemmas.FiniteGauge.StateSpaceSections

/-!
# Bundles on a gluing along a surface

When the loops of a connected surface generate the fundamental groups of both sides of a gluing,
a principal bundle on the surface extends to a side in at most one way, with the same
automorphisms. So the bundles on the closed gluing are the bundles on the surface which extend to
both sides, and the partition function is the sum of the masses of these.

## Main results

* `FusionFieldTheory.partitionFunction_eq_finsum_of_isGluing`: **the count.**
-/

open CategoryTheory BordismB FiniteGauge Set Function
open scoped Manifold

noncomputable section

namespace FusionFieldTheory

variable {G : Type} [Group G]

section Spaces

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The flat bundles on `Y` which extend along a map, up to gauge transformations. -/
private abbrev extendable (G : Type) [Group G] (ι : C(Y, X)) : Set (PathTransport Y G) :=
  {τ | ∃ (ρ : PathTransport X G) (k : Y → G), ρ.comap ι = τ.gauge k}

/-- Extensions do not see gauge transformations. -/
theorem gauge_mem_extendable_iff (ι : C(Y, X)) (τ : PathTransport Y G) (k : Y → G) :
    τ.gauge k ∈ extendable G ι ↔ τ ∈ extendable G ι := by
  refine ⟨fun ⟨ρ, l, h⟩ => ⟨ρ, fun y => k y * l y, h.trans (τ.gauge_gauge k l)⟩,
    fun ⟨ρ, l, h⟩ => ⟨ρ, fun y => (k y)⁻¹ * l y, h.trans ?_⟩⟩
  rw [PathTransport.gauge_gauge]
  simp only [mul_inv_cancel_left]

/-- The holonomy of a restriction is the restriction of the holonomy. -/
theorem holonomyHom_comap (ρ : PathTransport X G) (ι : C(Y, X)) (y : Y) :
    (ρ.comap ι).holonomyHom y = (ρ.holonomyHom (ι y)).comp (FundamentalGroup.map ι y) := by
  refine MonoidHom.ext fun c => ?_
  induction c using Quotient.inductionOn with
  | _ p => rfl

variable [PathConnectedSpace X] [PathConnectedSpace Y]

/-- A flat bundle extends exactly when its holonomy does. -/
theorem mem_extendable_iff (ι : C(Y, X)) (y : Y) (τ : PathTransport Y G) :
    τ ∈ extendable G ι ↔ ∃ γ : FundamentalGroup X (ι y) →* G,
      γ.comp (FundamentalGroup.map ι y) = τ.holonomyHom y := by
  constructor
  · rintro ⟨ρ, k, h⟩
    refine ⟨(ρ.gauge fun _ => (k y)⁻¹).holonomyHom (ι y), MonoidHom.ext fun c => ?_⟩
    rw [← holonomyHom_comap, PathTransport.comap_gauge, h, PathTransport.gauge_gauge,
      PathTransport.holonomyHom_gauge]
    simp
  · rintro ⟨γ, hγ⟩
    obtain ⟨ρ, rfl⟩ := PathTransport.exists_holonomyHom_eq (ι y) γ
    obtain ⟨k, hk⟩ := exists_eq_gauge_of_holonomyHom_eq τ (ρ.comap ι) y
      ((holonomyHom_comap ρ ι y).trans hγ)
    exact ⟨ρ, k, hk⟩

/-- When the loops of a subspace generate those of the space, the bundles with a given
restriction weigh one if there is an extension and nothing otherwise. -/
theorem bundleIntegral_one_eq_indicator (ι : C(Y, X)) (hι : Injective ι) (y : Y)
    (hs : Surjective (FundamentalGroup.map ι y)) (τ : PathTransport Y G) :
    bundleIntegral (range ι) {ρ : PathTransport X G | ρ.comap ι = τ} (fun _ => (1 : ℂ)) =
      (extendable G ι).indicator 1 τ := by
  classical
  rw [bundleIntegral_one_eq_card_extensions ι hι y τ]
  have hiff : ∀ γ : FundamentalGroup X (ι y) →* G, (∀ p : Path y y,
      γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.map ι.continuous))) =
        (τ.toFun p)⁻¹) ↔ γ.comp (FundamentalGroup.map ι y) = τ.holonomyHom y := fun γ =>
    ((PathTransport.eq_holonomyHom_iff τ (γ.comp (FundamentalGroup.map ι y))).trans Iff.rfl).symm
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)]
  have : Subsingleton {γ : FundamentalGroup X (ι y) →* G //
      γ.comp (FundamentalGroup.map ι y) = τ.holonomyHom y} :=
    ⟨fun a b => Subtype.ext ((MonoidHom.cancel_right hs).1 (a.2.trans b.2.symm))⟩
  by_cases h : τ ∈ extendable G ι
  · obtain ⟨γ, hγ⟩ := (mem_extendable_iff ι y τ).1 h
    have : Nonempty {γ : FundamentalGroup X (ι y) →* G //
        γ.comp (FundamentalGroup.map ι y) = τ.holonomyHom y} := ⟨⟨γ, hγ⟩⟩
    rw [indicator_of_mem h, Pi.one_apply, Nat.card_unique, Nat.cast_one]
  · have : IsEmpty {γ : FundamentalGroup X (ι y) →* G //
        γ.comp (FundamentalGroup.map ι y) = τ.holonomyHom y} :=
      ⟨fun γ => h ((mem_extendable_iff ι y τ).2 ⟨γ.1, γ.2⟩)⟩
    rw [indicator_of_notMem h, Nat.card_of_isEmpty, Nat.cast_zero]

/-- When the loops of a subspace generate those of the space, an integral over the bundles on the
space of a function of the restriction is one over the bundles on the subspace which extend. -/
theorem bundleIntegral_comap_eq [Finite G] (ι : C(Y, X)) (y : Y)
    (hs : Surjective (FundamentalGroup.map ι y)) [Finite (FundamentalGroup Y y →* G)]
    (F : PathTransport Y G → ℂ) (hF : ∀ τ k, F (τ.gauge k) = F τ) :
    bundleIntegral (∅ : Set X) univ (fun ρ => F (ρ.comap ι)) =
      bundleIntegral (∅ : Set Y) univ ((extendable G ι).indicator F) := by
  classical
  let r : (FundamentalGroup X (ι y) →* G) → (FundamentalGroup Y y →* G) :=
    fun γ => γ.comp (FundamentalGroup.map ι y)
  have hr : Injective r := fun γ γ' h => (MonoidHom.cancel_right hs).1 h
  have : Finite (FundamentalGroup X (ι y) →* G) := Finite.of_injective r hr
  choose τX hτX using fun γ : FundamentalGroup X (ι y) →* G =>
    PathTransport.exists_holonomyHom_eq (ι y) γ
  choose τY hτY using fun β : FundamentalGroup Y y →* G =>
    PathTransport.exists_holonomyHom_eq y β
  have hF' : ∀ τ k, (extendable G ι).indicator F (τ.gauge k) =
      (extendable G ι).indicator F τ := fun τ k => by
    simp only [indicator_apply, gauge_mem_extendable_iff, hF]
  rw [bundleIntegral_univ_eq_finsum_holonomy (ι y) _
      (fun ρ k => by rw [PathTransport.comap_gauge, hF]) τX hτX,
    bundleIntegral_univ_eq_finsum_holonomy y _ hF' τY hτY]
  congr 1
  have hmem : ∀ β, τY β ∈ extendable G ι ↔ β ∈ range r := fun β => by
    rw [mem_extendable_iff ι y, hτY]
    rfl
  have hind : ∀ β, (extendable G ι).indicator F (τY β) =
      (range r).indicator (fun β => F (τY β)) β := fun β => by
    simp only [indicator_apply, hmem]
  rw [finsum_congr hind, ← finsum_mem_def, finsum_mem_range hr]
  refine finsum_congr fun γ => ?_
  obtain ⟨k, hk⟩ := exists_eq_gauge_of_holonomyHom_eq (τY (r γ)) ((τX γ).comap ι) y
    ((holonomyHom_comap _ ι y).trans (by rw [hτX, hτY]))
  rw [hk, hF]

omit [PathConnectedSpace X] [PathConnectedSpace Y] in
/-- A principal bundle extends exactly when the flat bundle of any choice of points does. -/
theorem exists_iso_pullback_iff [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace Y]
    (hX : SemilocallySimplyConnected X) (ι : C(Y, X)) (P : PrincipalBundleB G Y)
    (S : ∀ y, P.proj ⁻¹' {y}) :
    (∃ Q : PrincipalBundleB G X, IsIsomorphic (Q.pullback ι) P) ↔
      P.toPathTransport S ∈ extendable G ι := by
  constructor
  · rintro ⟨Q, hQ⟩
    obtain ⟨S'⟩ : Nonempty (∀ x, Q.proj ⁻¹' {x}) := Q.nonempty_points
    obtain ⟨k, hk⟩ :=
      PrincipalBundleB.exists_eq_gauge_of_isIsomorphic hQ (Q.pullbackPoints ι S') S
    rw [PrincipalBundleB.toPathTransport_pullbackPoints] at hk
    rw [hk, gauge_mem_extendable_iff]
    exact ⟨Q.toPathTransport S', fun _ => 1, (PathTransport.gauge_one _).symm⟩
  · rintro ⟨ρ, k, h⟩
    obtain ⟨Q, S', rfl⟩ := PrincipalBundleB.exists_toPathTransport_eq hX ρ
    rw [← PrincipalBundleB.toPathTransport_pullbackPoints] at h
    obtain ⟨i⟩ := PrincipalBundleB.isIsomorphic_of_eq_gauge S (Q.pullbackPoints ι S') k h
    exact ⟨Q, ⟨i.symm⟩⟩

omit [PathConnectedSpace X] [PathConnectedSpace Y] in
/-- Extensions are unchanged when the space is replaced by a homeomorphic one. -/
theorem exists_iso_pullback_homeomorph_iff [LocallyPathConnectedSpace Y] {Z : Type}
    [TopologicalSpace Z] [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace Z]
    (hX : SemilocallySimplyConnected X) (hZ : SemilocallySimplyConnected Z) (ψ : X ≃ₜ Z)
    (ι : C(Y, X)) (ι' : C(Y, Z)) (h : ∀ y, ι' y = ψ (ι y)) (P : PrincipalBundleB G Y) :
    (∃ Q : PrincipalBundleB G Z, IsIsomorphic (Q.pullback ι') P) ↔
      ∃ Q : PrincipalBundleB G X, IsIsomorphic (Q.pullback ι) P := by
  obtain ⟨S⟩ : Nonempty (∀ y, P.proj ⁻¹' {y}) := P.nonempty_points
  obtain rfl : ι' = (ψ : C(X, Z)).comp ι := ContinuousMap.ext h
  rw [exists_iso_pullback_iff hX ι P S, exists_iso_pullback_iff hZ _ P S]
  refine ⟨fun ⟨ρ, k, e⟩ => ⟨ρ.comap (ψ : C(X, Z)), k, e⟩,
    fun ⟨ρ, k, e⟩ => ⟨ρ.comap (ψ.symm : C(Z, X)), k, ?_⟩⟩
  rw [PathTransport.comap_comp, PathTransport.comap_symm_comap]
  exact e

end Spaces

variable {L L₀ : ClosedOrientedManifold 2} {W₁ : BordismB (ClosedOrientedManifold.empty 2) L}
  {W₂ : BordismB L (ClosedOrientedManifold.empty 2)}
  {M : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
  {j₁ : W₁.carrier → M.carrier} {j₂ : W₂.carrier → M.carrier}

/-- **The count.** Let a closed manifold be glued from two path-connected sides along a connected
surface whose loops generate both fundamental groups. Then its partition function is the sum of
the masses of the classes of bundles on the surface, read through any homeomorphism, which
extend to both sides. -/
theorem partitionFunction_eq_finsum_of_isGluing [Finite G] (h : IsGluing W₁ W₂ M j₁ j₂)
    [PathConnectedSpace W₁.carrier] [PathConnectedSpace W₂.carrier]
    [PathConnectedSpace L.carrier] (e : L₀.carrier ≃ₜ L.carrier) (y : L.carrier)
    (h₁ : Surjective (FundamentalGroup.map W₁.outEnd y))
    (h₂ : Surjective (FundamentalGroup.map W₂.inEnd y)) :
    partitionFunction G M.carrier =
      ∑ᶠ c ∈ {c : Quotient (isIsomorphicSetoid (PrincipalBundleB G L₀.carrier)) |
        (∃ Q : PrincipalBundleB G W₁.carrier,
          IsIsomorphic (Q.pullback (W₁.outEnd.comp (e : C(L₀.carrier, L.carrier)))) c.out) ∧
        ∃ Q : PrincipalBundleB G W₂.carrier,
          IsIsomorphic (Q.pullback (W₂.inEnd.comp (e : C(L₀.carrier, L.carrier)))) c.out},
        c.out.mass := by
  classical
  have lpc : ∀ {A B : ClosedOrientedManifold 2} (V : BordismB A B),
      LocallyPathConnectedSpace V.carrier := fun V =>
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (2 + 1)) V.carrier
  have slsc : ∀ {A B : ClosedOrientedManifold 2} (V : BordismB A B),
      SemilocallySimplyConnected V.carrier := fun V =>
    ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ (2 + 1)) V.carrier
  have := lpc W₁; have := lpc W₂; have := lpc M
  have lpcS : ∀ A : ClosedOrientedManifold 2, LocallyPathConnectedSpace A.carrier := fun A =>
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2) A.carrier
  have slscS : ∀ A : ClosedOrientedManifold 2, SemilocallySimplyConnected A.carrier := fun A =>
    ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 2) A.carrier
  have := lpcS L; have := lpcS L₀
  have : Finite (FundamentalGroup L.carrier y →* G) :=
    finite_monoidHom_fundamentalGroup (slscS L) y
  -- the mass of a bundle, in the complex numbers
  have hcast : ∀ {X : Type} [TopologicalSpace X] (f : Quotient (isIsomorphicSetoid
      (PrincipalBundleB G X)) → ℚ),
      ((∑ᶠ c, f c : ℚ) : ℂ) = ∑ᶠ c, (f c : ℂ) := fun f =>
    (Rat.castHom ℂ).toAddMonoidHom.map_finsum_of_injective Rat.cast_injective f
  apply Rat.cast_injective (α := ℂ)
  have hout : partitionFunction G M.carrier =
      ∑ᶠ c : Quotient (isIsomorphicSetoid (PrincipalBundleB G M.carrier)), c.out.mass :=
    finsum_congr fun c => by
      conv_lhs => rw [← Quotient.out_eq c]
      rfl
  rw [hout, hcast, finsum_mem_def, hcast]
  -- both sides as integrals over flat bundles
  have hM : ∑ᶠ c : Quotient (isIsomorphicSetoid (PrincipalBundleB G M.carrier)),
      ((PrincipalBundleB.mass (Γ := G) c.out : ℚ) : ℂ) =
        bundleIntegral (G := G) (∅ : Set M.carrier) univ (fun _ => 1) := by
    refine (finsum_congr fun c => ?_).trans (finsum_isoClass_eq_bundleIntegral (slsc M)
      (fun _ => (1 : ℂ)) (fun _ _ => rfl) (fun _ => 1) fun _ _ => rfl)
    simp [PrincipalBundleB.mass]
  let ε : C(L₀.carrier, L.carrier) := e
  let E : Set (PathTransport L₀.carrier G) :=
    extendable G (W₁.outEnd.comp ε) ∩ extendable G (W₂.inEnd.comp ε)
  have hE : ∀ τ k, E.indicator (1 : PathTransport L₀.carrier G → ℂ) (τ.gauge k) =
      E.indicator 1 τ := fun τ k => by
    simp only [indicator_apply, E, mem_inter_iff, gauge_mem_extendable_iff, Pi.one_apply]
  have hL : ∀ P : PrincipalBundleB G L₀.carrier, ∀ S,
      ((∃ Q : PrincipalBundleB G W₁.carrier,
          IsIsomorphic (Q.pullback (W₁.outEnd.comp ε)) P) ∧
        ∃ Q : PrincipalBundleB G W₂.carrier,
          IsIsomorphic (Q.pullback (W₂.inEnd.comp ε)) P) ↔ P.toPathTransport S ∈ E :=
    fun P S => and_congr (exists_iso_pullback_iff (slsc W₁) _ P S)
      (exists_iso_pullback_iff (slsc W₂) _ P S)
  refine hM.trans (Eq.trans ?_ ((finsum_congr fun c => ?_).trans
    (finsum_isoClass_eq_bundleIntegral (slscS L₀) (E.indicator 1) hE
      (fun P => if (∃ Q : PrincipalBundleB G W₁.carrier,
          IsIsomorphic (Q.pullback (W₁.outEnd.comp ε)) P) ∧
        ∃ Q : PrincipalBundleB G W₂.carrier,
          IsIsomorphic (Q.pullback (W₂.inEnd.comp ε)) P then 1 else 0)
      fun P S => by simp only [indicator_apply, hL P S, Pi.one_apply])).symm)
  swap
  · simp only [indicator_apply, mem_ofPred_eq, ε]
    split_ifs <;> simp [PrincipalBundleB.mass]
  -- the integral over the gluing is an iterated one
  have key := h.bundleIntegral_eq_bundleIntegral_bundleIntegral
    (PathTransport.trivial (ClosedOrientedManifold.empty 2).carrier G) (fun _ _ => (1 : ℂ))
    (fun _ _ _ _ _ _ _ _ => rfl)
  have hend : ∀ {A : ClosedOrientedManifold 2}
      (V : BordismB A (ClosedOrientedManifold.empty 2)),
      range V.outEnd = ∅ ∧ {ρ : PathTransport V.carrier G | ρ.comap V.outEnd =
        PathTransport.trivial (ClosedOrientedManifold.empty 2).carrier G} = univ := fun V =>
    ⟨range_eq_empty _, eq_univ_of_forall fun ρ => PathTransport.eq_of_isEmpty _ _⟩
  rw [(hend M).1, (hend M).2, (hend W₂).1, (hend W₂).2] at key
  rw [key]
  -- each side is one where the bundle on the surface extends
  have hinj : Injective W₁.outEnd := fun a b hab =>
    (Prod.ext_iff.1 (W₁.injective_outCollar hab)).2
  simp only [bundleIntegral_one_eq_indicator W₁.outEnd hinj y h₁]
  rw [bundleIntegral_comap_eq W₂.inEnd y h₂ _ (fun τ k => by
    simp only [indicator_apply, gauge_mem_extendable_iff, Pi.one_apply])]
  -- along the homeomorphism
  have hback : ∀ {X : Type} [TopologicalSpace X] (ι : C(L.carrier, X))
      (τ : PathTransport L₀.carrier G),
      τ.comap (e.symm : C(L.carrier, L₀.carrier)) ∈ extendable G ι ↔
        τ ∈ extendable G (ι.comp ε) := by
    intro X _ ι τ
    constructor
    · rintro ⟨ρ, k, hk⟩
      refine ⟨ρ, k ∘ e, ?_⟩
      rw [PathTransport.comap_comp, hk, PathTransport.comap_gauge,
        PathTransport.comap_symm_comap]
      rfl
    · rintro ⟨ρ, k, hk⟩
      refine ⟨ρ, k ∘ e.symm, ?_⟩
      rw [← PathTransport.comap_comap_symm e (ρ.comap ι)]
      change (ρ.comap (ι.comp ε)).comap (e.symm : C(L.carrier, L₀.carrier)) = _
      rw [hk]
      rfl
  rw [← bundleIntegral_comap_homeomorph e ∅ univ _ (fun τ k _ _ _ => by
    simp only [indicator_apply, gauge_mem_extendable_iff, Pi.one_apply])]
  simp only [preimage_empty, mem_univ, ofPred_true]
  congr 1
  funext τ
  simp only [indicator_apply, hback, E, mem_inter_iff, Pi.one_apply]
  split_ifs <;> first | rfl | tauto

end FusionFieldTheory
