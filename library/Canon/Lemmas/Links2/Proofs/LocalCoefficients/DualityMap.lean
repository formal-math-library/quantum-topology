import Canon.Lemmas.Links2.Proofs.LocalCoefficients.Coboundary
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.FrontCap
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.PairHomology
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapDualityIso

/-!
# Duality by capping with a relative cycle

The proofs about duality cap the cohomology of an open subset `W` of a space `X`, with supports and
with coefficients in a system of rank one, with the late subdivisions of a chain `μ` of `X` whose
boundary lies in a subset `B`.  The classes with supports are those which vanish in a neighbourhood
of the complement of `W`.  On the classes that vanish in a given neighbourhood `N` this is the
official duality map `H^k(W, W ∩ N) → H_j(W, W ∩ B)` of a chain of `W`, up to the sign
`(-1) ^ (k * j)` of the two conventions for the cap product.

## Main definitions

* `Published2.Links.LocalCoefficients.toSupportedCohomology`: the map from the official relative
  cohomology to the cohomology with supports.

## Main results

* `Published2.Links.LocalCoefficients.exists_relativeEquiv_capHomology`: the maps agree.
* `Published2.Links.LocalCoefficients.exists_toSupportedCohomology_eq`: every class with supports
  comes from a neighbourhood.
-/

open CategoryTheory Canon Published2.LocalCoefficients Filter Topology

noncomputable section

namespace Published2.Links.LocalCoefficients

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {W B N : Set X} {n k j : ℕ}

/-! ### Restricting chains to a subspace -/

section Restriction

open Canon.EdgeTwist

/-- The part of a chain of `A` that lies in `W` lies in `A`. -/
theorem restrictChain_mem_within {A : Set X} {c : TwistedChains X R n}
    (hc : c ∈ twistedWithin R A n) :
    restrictChain R W n c ∈ twistedWithin R (Subtype.val ⁻¹' A) n := by
  intro σ hσ
  have h : inclSimplex W σ ∈ c.support := by
    simpa [restrictChain, Finsupp.lcomapDomain] using hσ
  rintro _ ⟨t, rfl⟩
  exact hc h ⟨t, rfl⟩

/-- Taking the part of a chain that lies in `W` commutes with the boundary up to chains of `N` if
every simplex lies in `W` or in `N`. -/
theorem boundary_restrictChain_sub_mem {c : TwistedChains X R (n + 1)}
    (hc : c ∈ twistedSmall R (fun b : Bool => cond b W N) (n + 1)) :
    (EdgeTwist.trivial W R).boundary n (restrictChain R W (n + 1) c) -
        restrictChain R W n ((EdgeTwist.trivial X R).boundary n c) ∈
      twistedWithin R (Subtype.val ⁻¹' N) n := by
  rw [← Finsupp.sum_single c, Finsupp.sum]
  simp only [map_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun σ hσ => ?_
  by_cases hW : Set.range σ ⊆ W
  · obtain ⟨τ, rfl⟩ : ∃ τ, inclSimplex W τ = σ :=
      ⟨⟨fun t => ⟨σ t, hW ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩, ContinuousMap.ext fun _ => rfl⟩
    refine (congrArg (· ∈ _) (sub_eq_zero.2 ?_)).mpr (zero_mem _)
    rw [restrictChain_incl]
    simp only [EdgeTwist.boundary, Finsupp.linearCombination_single, map_sum, map_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (inclSimplex W τ).face i = inclSimplex W (τ.face i) from rfl, restrictChain_incl]
    rfl
  · have hN : Set.range σ ⊆ N := by
      obtain ⟨_ | _, hb⟩ := hc hσ
      exacts [hb, absurd hb hW]
    rw [restrictChain_single_of_not hW, map_zero, zero_sub, neg_mem_iff]
    exact restrictChain_mem_within (boundary_mem_within _ (Finsupp.single_mem_supported R _ hN))

/-- Sums of chains of two subsets are official sums of chains of them. -/
theorem chainEquiv_mem_sup (θ : EdgeTwist W R) {S T : Set W} {c : TwistedChains W R n}
    (hc : c ∈ twistedWithin R S n ⊔ twistedWithin R T n) :
    chainEquiv θ n c ∈ chainsIn (ofUnits (edgeTwistEquiv θ)) S n ⊔
      chainsIn (ofUnits (edgeTwistEquiv θ)) T n := by
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.1 hc
  rw [map_add]
  exact Submodule.add_mem_sup ((chainsIn_comap_chainEquiv θ S n).ge hs)
    ((chainsIn_comap_chainEquiv θ T n).ge ht)

variable (W R) in
/-- The constant system of rank one on `W`. -/
abbrev unitSystem : LocalSystem R W :=
  ofUnits (edgeTwistEquiv (EdgeTwist.trivial W R))

/-- The part in `W` of a subdivision of a chain. -/
def lateChain (W : Set X) (μ : TwistedChains X R (n + 1)) (r : ℕ) :
    Chain (unitSystem R W) (n + 1) :=
  chainEquiv _ (n + 1) (restrictChain R W (n + 1) (subdivisions μ r))

variable {μ : TwistedChains X R (n + 1)}

/-- The parts in `W` of the late subdivisions of a chain with boundary in `B` are cycles relative to
`N` and `B`, for every neighbourhood `N` of the complement of `W`, and consecutive ones are
homologous. -/
theorem eventually_lateChain_mem (hW : IsOpen W) (hN : Wᶜ ⊆ interior N)
    (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R B n) :
    ∀ᶠ r in atTop, lateChain W μ r ∈
        triadCycles (unitSystem R W) (Subtype.val ⁻¹' N) (Subtype.val ⁻¹' B) (n + 1) ∧
      ∃ w, boundary (unitSystem R W) (n + 1) w - (lateChain W μ r - lateChain W μ (r + 1)) ∈
        chainsIn (unitSystem R W) (Subtype.val ⁻¹' N) (n + 1) ⊔
          chainsIn (unitSystem R W) (Subtype.val ⁻¹' B) (n + 1) := by
  filter_upwards [eventually_subdivisions_small μ (U := fun b : Bool => cond b W (interior N))
    (fun b => by cases b; exacts [isOpen_interior, hW])
    fun x => (em (x ∈ W)).elim (fun h => ⟨true, h⟩) fun h => ⟨false, hN h⟩] with r ⟨h1, h2⟩
  have hle (m : ℕ) : twistedWithin R (Subtype.val ⁻¹' interior N : Set W) m ≤
      twistedWithin R (Subtype.val ⁻¹' N) m := fun c hc σ hσ =>
    (hc hσ).trans (Set.preimage_mono interior_subset)
  constructor
  · change boundary (unitSystem R W) n (chainEquiv _ (n + 1) _) ∈ chainsIn _ _ n ⊔ chainsIn _ _ n
    rw [← chainEquiv_boundary]
    refine chainEquiv_mem_sup _ ?_
    rw [← sub_add_cancel ((EdgeTwist.trivial W R).boundary n _)
      (restrictChain R W n ((EdgeTwist.trivial X R).boundary n (subdivisions μ r)))]
    exact Submodule.add_mem_sup (hle n (boundary_restrictChain_sub_mem h1))
      (restrictChain_mem_within (boundary_subdivisions_mem hμ r))
  · refine ⟨chainEquiv _ (n + 2) (restrictChain R W (n + 2) (stepHomotopy μ r)), ?_⟩
    rw [← chainEquiv_boundary, lateChain, lateChain, ← map_sub, ← map_sub, ← map_sub,
      ← boundary_stepHomotopy, map_add, ← sub_sub, sub_eq_add_neg _ (restrictChain R W (n + 1) _)]
    refine chainEquiv_mem_sup _ (Submodule.add_mem_sup
      (hle _ (boundary_restrictChain_sub_mem h2)) (neg_mem (restrictChain_mem_within ?_)))
    rw [← twistedSmall_const]
    exact homotopy_mem_small _ (by rw [twistedSmall_const]; exact boundary_subdivisions_mem hμ r)

end Restriction

/-! ### Cohomology with supports -/

section Supported

variable (θ : EdgeTwist W R)

/-- The coboundary for the inverse units is that of cochains with coefficients in the system. -/
theorem coboundary_inv_eq (φ : SingularSimplex W k → R) :
    θ.inv.coboundary k φ = coboundary (ofUnits (edgeTwistEquiv θ)) k φ := by
  rw [coboundary_eq, show θ.inv.inv = θ from edgeTwist_ext fun σ => inv_inv _]

variable {θ} in
/-- A cochain that vanishes on the simplices in a neighbourhood of the complement of `W` is locally
zero there. -/
theorem mem_locallyZero (hN : Wᶜ ⊆ interior N) {c : Cochain (ofUnits (edgeTwistEquiv θ)) k}
    (hc : c ∈ relativeCochains (ofUnits (edgeTwistEquiv θ)) (Subtype.val ⁻¹' N) k) :
    (c : SingularSimplex W k → R) ∈
      locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ Wᶜ k := fun _ hx =>
  ⟨N, mem_interior_iff_mem_nhds.1 (hN hx), fun σ hσ => hc σ (EdgeTwist.coe_range_subset.1 hσ)⟩

/-- A relative cocycle, as a cocycle with supports. -/
def toSupportedCocycles (hN : Wᶜ ⊆ interior N) (k : ℕ) :
    relativeCocycles (ofUnits (edgeTwistEquiv θ)) (Subtype.val ⁻¹' N) k →ₗ[R]
      θ.supportedCocycles k where
  toFun c := ⟨c.1, mem_locallyZero hN c.2.1, (coboundary_inv_eq θ c.1).trans c.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The map from the cohomology relative to a neighbourhood of the complement of `W` to the
cohomology with supports. -/
def toSupportedCohomology (hN : Wᶜ ⊆ interior N) (k : ℕ) :
    relativeCohomology (ofUnits (edgeTwistEquiv θ)) (Subtype.val ⁻¹' N) k →ₗ[R]
      θ.SupportedCohomology k :=
  Algebra.factor (surjective_relativeCocycleClass _ _ k)
    (Submodule.mkQ _ ∘ₗ toSupportedCocycles θ hN k) fun c hc => by
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      cases k with
      | zero => exact (relativeCocycleClass_zero_eq_zero_iff _ _ c).1 hc
      | succ k =>
        obtain ⟨e, he, h⟩ := (relativeCocycleClass_succ_eq_zero_iff _ _ c).1 hc
        exact ⟨e, mem_locallyZero hN he, (coboundary_inv_eq θ e).trans h⟩

/-- The map on the class of a relative cocycle. -/
theorem toSupportedCohomology_class (hN : Wᶜ ⊆ interior N)
    (c : relativeCocycles (ofUnits (edgeTwistEquiv θ)) (Subtype.val ⁻¹' N) k) :
    toSupportedCohomology θ hN k (relativeCocycleClass _ _ k c) =
      Submodule.Quotient.mk (toSupportedCocycles θ hN k c) :=
  Algebra.factor_apply _ _ _ c

/-- A simplex of `W` with image in a subset `A` is a simplex of `A`. -/
theorem exists_comp_subtypeInclusion {A : Set W} {σ : SingularSimplex W k} (h : Set.range σ ⊆ A) :
    ∃ τ : SingularSimplex A k, (subtypeInclusion A).comp τ = σ :=
  ⟨⟨fun t => ⟨σ t, h ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩, rfl⟩

/-- **Every class with supports** vanishes in a neighbourhood of the complement of `W`, so it comes
from the official relative cohomology. -/
theorem exists_toSupportedCohomology_eq (y : θ.SupportedCohomology k) :
    ∃ (N : Set X) (hN : Wᶜ ⊆ interior N), ∃ x, toSupportedCohomology θ hN k x = y := by
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  choose U hU hU' using fun x : (Wᶜ : Set X) => hφ.1 x x.2
  have hN : Wᶜ ⊆ interior (⋃ x, interior (U x)) := fun x hx => by
    rw [(isOpen_iUnion fun x => isOpen_interior).interior_eq]
    exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (hU ⟨x, hx⟩)⟩
  refine ⟨⋃ x, interior (U x), hN, ?_⟩
  suffices h : ∃ c : relativeCocycles (ofUnits (edgeTwistEquiv θ))
      (Subtype.val ⁻¹' ⋃ x, interior (U x)) k,
      (toSupportedCocycles θ hN k c : SingularSimplex W k → R) - φ ∈ θ.supportedCoboundaries k by
    obtain ⟨c, hc⟩ := h
    exact ⟨relativeCocycleClass _ _ k c, (toSupportedCohomology_class θ hN c).trans
      ((Submodule.Quotient.eq _).2 hc)⟩
  cases k with
  | zero =>
    refine ⟨⟨φ, fun σ hσ => ?_, (coboundary_inv_eq θ φ).symm.trans hφ.2⟩, sub_self φ⟩
    obtain ⟨x, hx⟩ := Set.mem_iUnion.1 (hσ ⟨simplexVertex 0, rfl⟩)
    refine hU' x σ ?_
    rintro _ ⟨t, rfl⟩
    obtain rfl : t = simplexVertex 0 := Subsingleton.elim _ _
    exact interior_subset hx
  | succ k =>
    let A : Set W := Subtype.val ⁻¹' ⋃ x, interior (U x)
    let i : C(A, W) := subtypeInclusion A
    have hsmall (x) (τ : SingularSimplex A (k + 1))
        (h : Set.range τ ⊆ {a | (a : W).1 ∈ interior (U x)}) : φ (i.comp τ) = 0 := by
      refine hU' x _ ?_
      rintro _ ⟨t, rfl⟩
      exact interior_subset (h ⟨t, rfl⟩)
    obtain ⟨ψ, hψ, hd⟩ := (θ.inv.comap i).exists_small_coboundary_eq
      (U := fun x => {a : A | (a : W).1 ∈ interior (U x)})
      (fun x => isOpen_interior.preimage (continuous_subtype_val.comp continuous_subtype_val))
      (fun a => (Set.mem_iUnion (s := fun x => interior (U x))).1 a.2) (φ := fun τ => φ (i.comp τ))
      (by rw [EdgeTwist.coboundary_comap, LinearMap.mem_ker.1 hφ.2]; rfl)
      fun τ ⟨x, h⟩ => hsmall x τ h
    have hi : Function.Injective fun τ : SingularSimplex A k => i.comp τ := fun _ _ h =>
      ContinuousMap.ext fun t => Subtype.ext (DFunLike.congr_fun h t)
    let χ : SingularSimplex W k → R := Function.extend (fun τ => i.comp τ) ψ 0
    have hχ (τ : SingularSimplex A k) : χ (i.comp τ) = ψ τ := hi.extend_apply _ _ τ
    have hd' (τ : SingularSimplex A (k + 1)) :
        θ.inv.coboundary k χ (i.comp τ) = φ (i.comp τ) := by
      refine (congrFun (θ.inv.coboundary_comap i χ) τ).symm.trans (Eq.trans ?_ (congrFun hd τ))
      exact congrFun (congrArg _ (funext hχ)) τ
    refine ⟨⟨φ - θ.inv.coboundary k χ, fun σ hσ => ?_, ?_⟩, -χ, neg_mem fun x hx => ?_, ?_⟩
    · obtain ⟨τ, rfl⟩ := exists_comp_subtypeInclusion hσ
      exact sub_eq_zero.2 (hd' τ).symm
    · refine (coboundary_inv_eq θ _).symm.trans ?_
      rw [map_sub, EdgeTwist.coboundary_coboundary, LinearMap.mem_ker.1 hφ.2, sub_zero]
      rfl
    · refine ⟨interior (U ⟨x, hx⟩), interior_mem_nhds.2 (hU ⟨x, hx⟩), fun σ hσ => ?_⟩
      have hσ' := EdgeTwist.coe_range_subset.1 hσ
      obtain ⟨τ, rfl⟩ := exists_comp_subtypeInclusion (A := A)
        (hσ'.trans (Set.preimage_mono (Set.subset_iUnion (fun x => interior (U x)) ⟨x, hx⟩)))
      refine (hχ τ).trans (hψ τ ⟨⟨x, hx⟩, ?_⟩)
      rintro _ ⟨t, rfl⟩
      exact hσ' ⟨t, rfl⟩
    · rw [map_neg]
      exact (sub_sub_cancel_left φ _).symm

/-- The two descriptions of the class of a cycle. -/
theorem cycleClass_eq (K : ChainComplex (ModuleCat.{0} R) ℕ) {l : ℕ}
    (hl : (ComplexShape.down ℕ).next j = l) (x : LinearMap.ker (K.d j l).hom) :
    Algebra.cycleClass K hl x = AlgebraicTopology.cycleClass R K j x := by
  subst hl
  refine Eq.trans (congrArg (K.homologyπ j).hom ?_)
    (AlgebraicTopology.cycleClass_of_isCycle R j x.1 x.2).symm
  refine (ModuleCat.mono_iff_injective (K.iCycles j)).1 inferInstance ?_
  refine Eq.trans ?_ (AlgebraicTopology.iCycles_moduleCatCyclesIso_inv R j x.1 x.2).symm
  exact ConcreteCategory.congr_hom (K.liftCycles_i (ModuleCat.ofHom
    (LinearMap.ker (K.d j _).hom).subtype) _ rfl (ModuleCat.hom_ext (LinearMap.ext fun x => x.2))) x

/-- The map in relative homology on the class of a relative cycle. -/
theorem relativeHomologyMap_relativeCycleClass {Y : Type} [TopologicalSpace Y] {f : C(X, Y)}
    {L : LocalSystem.{0, 0, 0} R X} {M : LocalSystem.{0, 0, 0} R Y} (φ : L ⟶ pullback f M)
    {S : Set X} {T : Set Y} (h : Set.MapsTo f S T) (c : relativeCycles L S j) :
    (relativeHomologyMap f φ h j).hom (relativeCycleClass L S j c) =
      AlgebraicTopology.cycleClass R (relativeChainComplex M T) j
        ((chainsIn M T j).mkQ (map f φ j c)) :=
  (congrArg (relativeHomologyMap f φ h j).hom (cycleClass_eq _ _ _)).trans
    (AlgebraicTopology.homologyMap_cycleClass R (relativeChainMap f φ h) j _ (Subtype.prop _))

variable {μ : TwistedChains X R (n + 1)}

open EdgeTwist in
/-- **The duality maps agree.**  Let `μ` be a chain with boundary in `B`, `W` an open subset and `N`
a neighbourhood of the complement of `W`.  There is a chain `z` of `W`, a cycle relative to `N` and
`B`, such that for all systems of rank one and all degrees capping with `μ` is, on the classes that
vanish in `N`, the official duality map of `z`, up to the sign `(-1) ^ (k * j)`. -/
theorem exists_relativeEquiv_capHomology (hW : IsOpen W) (hN : Wᶜ ⊆ interior N)
    (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R B n) :
    ∃ z : triadCycles (unitSystem R W) (Subtype.val ⁻¹' N) (Subtype.val ⁻¹' B) (n + 1),
      ∀ (θ : EdgeTwist W R) {k j : ℕ} (h : k + j = n + 1)
        (x : relativeCohomology (ofUnits (edgeTwistEquiv θ)) (Subtype.val ⁻¹' N) k),
        relativeEquiv θ (fun _ => rfl) j
            (θ.capHomology hW hμ h (toSupportedCohomology θ hN k x)) =
          (relativeHomologyMap (ContinuousMap.id W) (tensorTrivial θ) (Set.mapsTo_id _) j).hom
            ((-1 : ℤ) ^ (k * j) • dualityMap (ofUnits (edgeTwistEquiv θ))
              (show j + k = n + 1 by omega) z x) := by
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (eventually_lateChain_mem hW hN hμ)
  refine ⟨⟨_, (hr₀ r₀ le_rfl).1⟩, fun θ k j h x => ?_⟩
  obtain ⟨c, rfl⟩ := surjective_relativeCocycleClass _ _ k x
  have hconst (r : ℕ) (hr : r₀ ≤ r) : dualityMap (ofUnits (edgeTwistEquiv θ))
      (show j + k = n + 1 by omega) ⟨lateChain W μ r₀, (hr₀ r₀ le_rfl).1⟩ =
        dualityMap _ (show j + k = n + 1 by omega) ⟨lateChain W μ r, (hr₀ r hr).1⟩ := by
    induction r, hr using Nat.le_induction with
    | base => rfl
    | succ r hr ih =>
      obtain ⟨w, hw⟩ := (hr₀ r hr).2
      exact ih.trans (dualityMap_eq_of_boundary _ _ w hw)
  obtain ⟨r, hr, hr', hs⟩ := ((eventually_ge_atTop r₀).and
    (θ.capCocycle_spec hW hμ h (toSupportedCocycles θ hN k c))).exists
  rw [toSupportedCohomology_class]
  change relativeEquiv θ _ j (θ.capCocycle hW hμ h (toSupportedCocycles θ hN k c)) = _
  rw [← hs, relativeEquiv_relClass, hconst r hr, ← relativeCycleClass_frontCap h c.2 (hr₀ r hr).1]
  refine Eq.trans ?_ (relativeHomologyMap_relativeCycleClass (tensorTrivial θ) _ _).symm
  exact congrArg (fun c => AlgebraicTopology.cycleClass R (relativeChainComplex _ _) j
    ((chainsIn _ _ j).mkQ c)) (cap_eq_evaluate θ h _ _)

end Supported

end Published2.Links.LocalCoefficients
