/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.Collapse
import Canon.Lemmas.TopologicalTheories.Rank.Base.Linking.ComplexCochain
import Canon.Lemmas.TopologicalTheories.Rank.Base.Linking.TrivialSystem
import Canon.Lemmas.TopologicalTheories.Rank.Base.Seam.Pairing
import Canon.Lemmas.TopologicalTheories.Rank.Base.SeamCorrection

/-!
# Classes across a seam of any genus

Cocycles of the solid times the circle and of the sphere that agree on small simplices of the open
seam make classes of the glued space, whose intersection numbers are products on the sphere.  The
products of the sphere are computed for cochains with values at `1` and at the inverse generator.

## Main definitions and results

* `FurtherTheory.RhoInvariant.exists_seamForms`: the classes and their intersection numbers.
* `FurtherTheory.RhoInvariant.pairCochain`, `FurtherTheory.RhoInvariant.cupValue_pairCochain`.
-/

open CategoryTheory Simplicial Opposite Set Topology AlgebraicTopology GroupRing SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open FarTopology.Rank.Base TopologicalFour TopologicalFour.InfiniteRank
open Knot.CappedTube (Sphere₃)
open Surface (StandardCut.carrier)
open Manifold3 (smoothHandlebody)
open scoped Manifold

noncomputable section

namespace FurtherTheory.RhoInvariant

/-- The cocycle of the collapse is trivial on the open seam. -/
theorem pullCochain_seamInterior (g : ℕ) :
    pullCochain ((bandSolid g).restrict (seamInterior g))
      (pullCochain ContinuousMap.snd collapseCochain) = fun _ => (1 : Multiplicative ℤ) := by
  funext σ
  refine pullCochain_collapseCochain_eq_one _ fun t => ?_
  rw [toMap_toSSet_map]
  exact collapse_arcPoint (abs_lt.2 (toMap σ t).2.2).le

variable {L : Knot.Link (𝓡 3) Sphere₃ 1} {T : Knot.Tube L} {g : ℕ}
  {β : C(StandardCut.carrier g × ℝ, T.exterior)} {W : Type} [TopologicalSpace W] [T2Space W]
  [CompactSpace W] {j : C(Ball₄, W)} {j₂ : C(smoothHandlebody g × Circle, W)}
  {a : singularCochain W (Multiplicative ℤ) 1}

/-- **Classes across the seam from small agreement.** -/
theorem exists_seamForms (h : IsSeamGlued β j j₂) (ha : IsGroupCocycle a)
    (haj : pullCochain j a = fun _ => 1)
    (ha₂ : pullCochain j₂ a = pullCochain ContinuousMap.snd collapseCochain)
    {z : singularChain W 4} (hz : IsRelativeFundamentalCycle z)
    {O : singularChain Sphere₃ 3 → Sphere₃ → Prop} (hO : IsOrientation O) {ι : Type} [Finite ι]
    {Z : ι → Set (smoothHandlebody g × Circle)} (hZ : ∀ k, IsAdmissible (Z k))
    {x : ι → singularCochain (smoothHandlebody g × Circle) (MonoidAlgebra ℂ (Multiplicative ℤ)) 2}
    (hx : ∀ k, equivariantCoboundary (pullCochain ContinuousMap.snd collapseCochain) (x k) = 0)
    (hxZ : ∀ k, IsVanishingOn (x k) (Z k)ᶜ)
    {ℓ : ι → singularCochain Sphere₃ (MonoidAlgebra ℂ (Multiplicative ℤ)) 1}
    {V : ι → singularCochain Sphere₃ (MonoidAlgebra ℂ (Multiplicative ℤ)) 2}
    (hℓV : ∀ k, equivariantCoboundary (fun _ => (1 : Multiplicative ℤ)) (ℓ k) = V k)
    (hVZ : ∀ k, IsVanishingOn (V k) (seamImage β (Z k))ᶜ)
    (hsmall : ∀ k, ∃ 𝒰 : Set (Set (seamInterior g)), (∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = univ ∧
      ∀ σ : (TopCat.toSSet.obj (TopCat.of (seamInterior g))) _⦋2⦌,
        (∃ U ∈ 𝒰, ∀ t, toMap σ t ∈ U) →
          pullCochain ((bandSolid g).restrict (seamInterior g)) (x k) σ =
            pullCochain ((bandSphere β).restrict (seamInterior g)) (V k) σ) :
    ∃ (s : ℤ) (c : singularChain Sphere₃ 3)
      (φ : ι → singularCochain W (MonoidAlgebra ℂ (Multiplicative ℤ)) 2),
      IsUnit s ∧ IsOrientedFundamentalChain O univ c ∧
      (∀ k k', Disjoint (Z k) (Z k') → c ∈ singularChainsIn Sphere₃ (seamImage β (Z k))ᶜ 3 ⊔
        singularChainsIn Sphere₃ (seamImage β (Z k'))ᶜ 3) ∧
      (∀ k, φ k ∈ equivariantCocycles a (boundary 4 W)) ∧
      ∀ k k', Disjoint (Z k) (Z k') → equivariantPairing a z (φ k) (φ k') =
        s • cupValue (fun _ => (1 : Multiplicative ℤ)) 1 2 3 c (ℓ k) (V k') := by
  have h1 : IsGroupCocycle (fun _ => (1 : Multiplicative ℤ) :
      singularCochain Sphere₃ (Multiplicative ℤ) 1) := fun _ => one_mul 1
  have hb : IsEmbedding ((bandSphere β).restrict (seamInterior g)) :=
    (isEmbedding_bandSphere h.isOpenEmbedding_band).comp IsEmbedding.subtypeVal
  have hV : ∀ k, V k ∈ vanishingCochains (seamImage β (Z k))ᶜ 2 := fun k =>
    mem_relativeCochains_iff_forall.2 (hVZ k)
  choose 𝒰 h𝒰 h𝒰' heq using hsmall
  choose θ hθ hθb using fun k => exists_bandCorrection h1 hb
    (S := seamImage β (Z k)) (W := V k)
    (by rw [← hℓV k]; exact twistedCoboundary_twistedCoboundary h1 (ℓ k)) (hV k)
    (ψ := pullCochain ((bandSolid g).restrict (seamInterior g)) (x k))
    (by
      rw [show pullCochain ((bandSphere β).restrict (seamInterior g))
          (fun _ => (1 : Multiplicative ℤ)) =
        pullCochain ((bandSolid g).restrict (seamInterior g))
          (pullCochain ContinuousMap.snd collapseCochain) from
        (pullCochain_seamInterior g).symm, equivariantCoboundary_pullCochain, hx k]
      rfl)
    (mem_relativeCochains_iff_forall.2 fun σ hσ => hxZ k _ fun t ht => by
      rw [toMap_toSSet_map] at ht
      exact hσ t ⟨_, ⟨(toMap σ t).2, ht⟩, rfl⟩)
    (h𝒰 k) (h𝒰' k) (heq k)
  obtain ⟨s, c, φ, hs, hc, hcZ, hφ, hpair, -⟩ := h.exists_seamClasses ha haj hz hO hZ
    (x := x) (fun k => by rw [ha₂]; exact hx k)
    (fun k => mem_relativeCochains_iff_forall.2 (hxZ k))
    (l := fun k => ℓ k + θ k)
    (w := fun k => V k + equivariantCoboundary (fun _ => (1 : Multiplicative ℤ)) (θ k))
    (fun k => by
      rw [← hℓV k, ← twistedCoboundary_apply, ← twistedCoboundary_apply, ← twistedCoboundary_apply,
        map_add])
    (fun k => (relativeCochains ℤ Sphere₃ _ _ 2).add_mem (hV k)
      (coboundary_mem_vanishing (hθ k)))
    hθb
  refine ⟨s, c, φ, hs, hc, hcZ, hφ, fun k k' hkk => ?_⟩
  rw [hpair k k' hkk, cupValue_add_correction h1 (singularChainBoundary_eq_zero_of_univ hc)
    (hcZ k k' hkk) (by rw [hℓV k]; exact hV k) (hθ k) (hV k') (hθ k')]

/-! ### Cochains with two values -/

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- The twisted cochain with the rational values `φ` at `1` and `ψ` at the inverse generator. -/
def pairCochain (φ ψ : singularCochain X ℚ n) :
    singularCochain X (MonoidAlgebra ℂ (Multiplicative ℤ)) n := fun σ =>
  MonoidAlgebra.single 1 (complexify φ σ) +
    MonoidAlgebra.single (Multiplicative.ofAdd (-1)) (complexify ψ σ)

/-- Such a cochain vanishes where both of its parts vanish. -/
theorem isVanishingOn_pairCochain {φ ψ : singularCochain X ℚ n} {S : Set X}
    (hφ : IsVanishingOn φ S) (hψ : IsVanishingOn ψ S) : IsVanishingOn (pairCochain φ ψ) S :=
  fun σ hσ => by simp [pairCochain, complexify, hφ σ hσ, hψ σ hσ]

/-- The coboundary in the trivial system. -/
theorem equivariantCoboundary_pairCochain (φ ψ : singularCochain X ℚ n) :
    equivariantCoboundary (fun _ => (1 : Multiplicative ℤ)) (pairCochain φ ψ) =
      pairCochain (singularCoboundary ℚ X ℚ n φ) (singularCoboundary ℚ X ℚ n ψ) := by
  have h : pairCochain φ ψ = (fun σ => MonoidAlgebra.single 1 (complexify φ σ)) +
    fun σ => MonoidAlgebra.single (Multiplicative.ofAdd (-1)) (complexify ψ σ) := rfl
  rw [h, ← twistedCoboundary_apply, map_add, twistedCoboundary_apply, twistedCoboundary_apply,
    equivariantCoboundary_trivial_single, equivariantCoboundary_trivial_single,
    singularCoboundary_complexify, singularCoboundary_complexify]
  rfl

/-- The rational product of two cochains on a chain. -/
def ratCup (c : singularChain X 3) (φ : singularCochain X ℚ 1) (ψ : singularCochain X ℚ 2) : ℚ :=
  Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3 φ ψ) c

/-- The products in the trivial system. -/
theorem cupValue_pairCochain (c : singularChain X 3) (φ ψ : singularCochain X ℚ 1)
    (φ' ψ' : singularCochain X ℚ 2) :
    cupValue (fun _ => (1 : Multiplicative ℤ)) 1 2 3 c (pairCochain φ ψ) (pairCochain φ' ψ') =
      MonoidAlgebra.single 1 ((ratCup c φ φ' + ratCup c ψ ψ' : ℚ) : ℂ) +
        MonoidAlgebra.single (Multiplicative.ofAdd (-1)) ((ratCup c φ ψ' : ℚ) : ℂ) +
        MonoidAlgebra.single (Multiplicative.ofAdd 1) ((ratCup c ψ φ' : ℚ) : ℂ) := by
  have key : ∀ (s t : Multiplicative ℤ) (ξ : singularCochain X ℚ 1) (η : singularCochain X ℚ 2),
      cupValue (fun _ => (1 : Multiplicative ℤ)) 1 2 3 c
        (fun σ => MonoidAlgebra.single s (complexify ξ σ))
        (fun σ => MonoidAlgebra.single t (complexify η σ)) =
      MonoidAlgebra.single (s⁻¹ * t) ((ratCup c ξ η : ℚ) : ℂ) := fun s t ξ η => by
    rw [cupValue_trivial_single]
    have h : (fun σ => starRingEnd ℂ (complexify ξ σ)) = complexify ξ := funext fun σ => by
      simp [complexify]
    rw [h, cup_complexify, linearCombination_complexify]
    rfl
  have h : ∀ {m : ℕ} (φ ψ : singularCochain X ℚ m), pairCochain φ ψ =
      (fun σ => MonoidAlgebra.single 1 (complexify φ σ)) +
        fun σ => MonoidAlgebra.single (Multiplicative.ofAdd (-1)) (complexify ψ σ) :=
    fun _ _ => rfl
  rw [h φ ψ, h φ' ψ', cupValue_add_left, map_add, map_add, key, key, key, key]
  simp only [inv_one, one_mul, mul_one, ofAdd_neg, inv_inv]
  push_cast
  rw [MonoidAlgebra.single_add]
  abel

end FurtherTheory.RhoInvariant
