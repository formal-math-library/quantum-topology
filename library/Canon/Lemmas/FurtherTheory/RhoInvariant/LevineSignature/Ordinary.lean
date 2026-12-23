/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.Seam.Restrictions
import Canon.Lemmas.TopologicalTheories.Rho.Solution.AbsoluteIndependence
import Canon.Lemmas.FurtherTheory.RhoInvariant.HalfRank
import Canon.Lemmas.FurtherTheory.RhoInvariant.LevineSignature.LinearAlgebra
import Canon.Lemmas.RelativeCohomology.IntegralDetection

/-!
# A four-manifold with ordinary signature zero

Let `W` be a four-manifold with a class in `H¹(W; ℤ)` and `n` relative classes over `ℂ[t, t⁻¹]`,
where `n` is the second Betti number of `W`.  If the intersection matrix of the classes is `t - 1`
times a matrix that is invertible at `t = 1`, the ordinary signature of `W` is zero: at `t = 1` the
classes are isotropic, and a combination of them that vanishes there is `t - 1` times a class with
prescribed intersection numbers.

## Main results

* `FurtherTheory.Rho.isEquivariantL2Signature_unit_zero`: the ordinary signature is zero.
-/

open CategoryTheory Simplicial AlgebraicTopology GroupRing Module Set
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour.InfiniteRank
open TopologicalFour.LTwo FarTopology.Rho
open Finsupp (linearCombination)
open MulOpposite (op)

noncomputable section

namespace FurtherTheory.Rho

/-- The difference `t - 1` in the group algebra of the integers. -/
abbrev subOne : MonoidAlgebra ℂ (Multiplicative ℤ) :=
  MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 - 1

/-- An element of the group algebra of the integers with augmentation zero is divisible by
`t - 1`. -/
theorem subOne_dvd {r : MonoidAlgebra ℂ (Multiplicative ℤ)}
    (h : MonoidAlgebra.lift ℂ ℂ (Multiplicative ℤ) 1 r = 0) : subOne ∣ r := by
  let q := Ideal.Quotient.mk (Ideal.span {subOne})
  have hq : ∀ g, q (MonoidAlgebra.single g 1) = 1 := fun g => by
    have h1 : q.toMonoidHom.comp (MonoidAlgebra.of ℂ (Multiplicative ℤ)) = 1 :=
      MonoidHom.ext_mint <| by
        have h2 : q subOne = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
        rw [map_sub, map_one q, sub_eq_zero] at h2
        exact h2
    exact DFunLike.congr_fun h1 g
  have key : ∀ r, q r = q (algebraMap ℂ _ (MonoidAlgebra.lift ℂ ℂ (Multiplicative ℤ) 1 r)) := by
    intro r
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single g c =>
      have h1 : MonoidAlgebra.single g c = algebraMap ℂ _ c * MonoidAlgebra.single g 1 := by
        simp [MonoidAlgebra.single_mul_single]
      rw [h1, map_mul, hq, mul_one]
      simp
  have := key r
  rw [h, map_zero, map_zero] at this
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 this)

/-- The difference `t - 1` is not zero. -/
theorem subOne_ne_zero : subOne ≠ 0 := fun h => by
  have := congrArg (fun r => r.coeff (Multiplicative.ofAdd 1)) h
  simp [MonoidAlgebra.one_def] at this

variable {W : Type} [TopologicalSpace W] {a : singularCochain W (Multiplicative ℤ) 1} {S : Set W}
  {n : ℕ} {φ : Fin n → singularCochain W (MonoidAlgebra ℂ (Multiplicative ℤ)) 2}

/-- **Division by `t - 1`.**  A combination of twisted classes whose augmentation is a relative
coboundary is, up to a coboundary, `t - 1` times a class. -/
theorem exists_divided_class (ha : IsGroupCocycle a) (hφ : ∀ k, φ k ∈ equivariantCocycles a S)
    {c : Fin n → ℂ}
    (hc : ∑ k, c k • augmentCochain (φ k) ∈ relativeCoboundaries ℂ W ℂ S 2) :
    ∃ ψ ∈ equivariantCocycles a S, ∃ η,
      op subOne • ψ = ∑ k, op (MonoidAlgebra.single (1 : Multiplicative ℤ) (c k)) • φ k -
        equivariantCoboundary a η := by
  obtain ⟨η₀, hη₀S, hη₀⟩ := hc
  let η : singularCochain W (MonoidAlgebra ℂ (Multiplicative ℤ)) 1 :=
    fun σ => MonoidAlgebra.single 1 (η₀ σ)
  set ζ := ∑ k, op (MonoidAlgebra.single (1 : Multiplicative ℤ) (c k)) • φ k -
    equivariantCoboundary a η with hζ
  have hη : augmentCochain η = η₀ := funext fun σ => by simp [augmentCochain, η]
  have haug : augmentCochain ζ = 0 := by
    funext σ
    have h1 := congrFun (singularCoboundary_augmentCochain a η) σ
    rw [hη, hη₀] at h1
    have h2 : augmentCochain ζ σ = (∑ k, c k • augmentCochain (φ k)) σ -
        augmentCochain (equivariantCoboundary a η) σ := by
      simp [augmentCochain, ζ, Finset.sum_apply]
    rw [h2, h1, sub_self, Pi.zero_apply]
  choose ψ hψ using fun σ => subOne_dvd (congrFun haug σ)
  have hsmul : op subOne • ψ = ζ := funext fun σ => by
    rw [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_comm, ← hψ]
  have hη : η ∈ vanishingCochains S 1 := mem_relativeCochains_iff_forall.2 fun σ hσ => by
    simp [η, mem_relativeCochains_iff_forall.1 hη₀S σ hσ]
  refine ⟨ψ, ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, funext fun σ => ?_⟩, η, hsmul⟩
  · have h := hψ σ
    rw [hζ, Pi.sub_apply, mem_relativeCochains_iff_forall.1
      (FarTopology.Rank.Base.coboundary_mem_vanishing hη) σ hσ, Finset.sum_apply,
      Finset.sum_eq_zero fun k _ => by
        rw [Pi.smul_apply, mem_relativeCochains_iff_forall.1 (hφ k).1 σ hσ, smul_zero],
      sub_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_left subOne_ne_zero
  · have h : equivariantCoboundary a (op subOne • ψ) = 0 := by
      rw [hsmul, hζ, ← twistedCoboundary_apply, map_sub, map_sum,
        twistedCoboundary_apply (equivariantCoboundary a η), twistedCoboundary_twistedCoboundary ha]
      simp [(hφ _).2]
    rw [← twistedCoboundary_apply, map_smul] at h
    have h' := congrFun h σ
    rw [Pi.smul_apply, MulOpposite.smul_eq_mul_unop] at h'
    exact (mul_eq_zero.1 h').resolve_right subOne_ne_zero

/-- The augmentation of a relative twisted cocycle is a relative cocycle. -/
theorem augmentCochain_mem {Γ : Type} [Group Γ] {b : singularCochain W Γ 1}
    {ψ : singularCochain W (MonoidAlgebra ℂ Γ) 2} (hψ : ψ ∈ equivariantCocycles b S) :
    augmentCochain ψ ∈ relativeCocycles ℂ W ℂ S 2 := by
  refine ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, mem_singularCocycles_iff.2 ?_⟩
  · simp [augmentCochain, mem_relativeCochains_iff_forall.1 hψ.1 σ hσ]
  · rw [singularCoboundary_augmentCochain b, hψ.2]
    exact funext fun σ => map_zero _

/-- A complex cochain as one with values in the group algebra of the trivial group. -/
def unitCochain {k : ℕ} (x : singularCochain W ℂ k) : singularCochain W (MonoidAlgebra ℂ Unit) k :=
  fun σ => MonoidAlgebra.single 1 (x σ)

/-- The augmentation gives the complex cochain back. -/
theorem augmentCochain_unitCochain {k : ℕ} (x : singularCochain W ℂ k) :
    augmentCochain (unitCochain x) = x :=
  funext fun σ => by simp [augmentCochain, unitCochain]

/-- The augmentation over the trivial group is injective. -/
theorem lift_unit_injective : Function.Injective (MonoidAlgebra.lift ℂ ℂ Unit 1) := fun r s h => by
  rw [eq_single_unit r, eq_single_unit s] at h ⊢
  simpa using h

/-- A complex relative cocycle is one over the trivial group. -/
theorem unitCochain_mem {x : singularCochain W ℂ 2} (hx : x ∈ relativeCocycles ℂ W ℂ S 2) :
    unitCochain x ∈ equivariantCocycles (fun _ => (1 : Unit)) S := by
  refine ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, funext fun σ => lift_unit_injective ?_⟩
  · simp [unitCochain, mem_relativeCochains_iff_forall.1 hx.1 σ hσ]
  · have h := singularCoboundary_augmentCochain (fun _ => (1 : Unit)) (unitCochain x)
    rw [augmentCochain_unitCochain, mem_singularCocycles_iff.1 hx.2] at h
    simpa using (congrFun h σ).symm

/-- The hermitian intersection number of complex cochains, linear in the second. -/
def hermitianValue (z : singularChain W 4) (y : singularCochain W ℂ 2) :
    singularCochain W ℂ 2 →ₗ[ℂ] ℂ where
  toFun x := linearCombination ℤ (cochainCupAux (LinearMap.mul ℂ ℂ) 2 2 4
    (fun σ => starRingEnd ℂ (y σ)) x) z
  map_add' x x' := by simp [Finsupp.linearCombination_apply, Finsupp.sum_add]
  map_smul' c x := by simp [Finsupp.linearCombination_apply, mul_left_comm, Finsupp.mul_sum]

/-- The augmentation of an intersection number. -/
theorem lift_equivariantPairing {Γ : Type} [Group Γ] {b : singularCochain W Γ 1}
    (z : singularChain W 4) (ψ χ : singularCochain W (MonoidAlgebra ℂ Γ) 2) :
    MonoidAlgebra.lift ℂ ℂ Γ 1 (equivariantPairing b z ψ χ) =
      hermitianValue z (augmentCochain ψ) (augmentCochain χ) :=
  lift_cupValue z ψ χ

/-- The hermitian intersection number of relative cocycles is hermitian. -/
theorem hermitianValue_symm {z : singularChain W 4}
    (hz : singularChainBoundary W 4 z ∈ singularChainsIn W S 3) {x y : singularCochain W ℂ 2}
    (hx : x ∈ relativeCocycles ℂ W ℂ S 2) (hy : y ∈ relativeCocycles ℂ W ℂ S 2) :
    hermitianValue z y x = starRingEnd ℂ (hermitianValue z x y) := by
  have h := congrArg (MonoidAlgebra.lift ℂ ℂ Unit 1) (equivariantPairing_symm
    (a := fun _ => (1 : Unit)) (fun _ => rfl) hz (unitCochain_mem hy) (unitCochain_mem hx))
  rwa [lift_adjointElement, lift_equivariantPairing, lift_equivariantPairing,
    augmentCochain_unitCochain, augmentCochain_unitCochain] at h

/-- A coboundary has intersection number zero with a relative cocycle. -/
theorem hermitianValue_coboundary {z : singularChain W 4}
    (hz : singularChainBoundary W 4 z ∈ singularChainsIn W S 3) {y : singularCochain W ℂ 2}
    (hy : y ∈ relativeCocycles ℂ W ℂ S 2) (w : singularCochain W ℂ 1) :
    hermitianValue z y (singularCoboundary ℂ W ℂ 1 w) = 0 := by
  have h := congrArg (MonoidAlgebra.lift ℂ ℂ Unit 1) (cupValue_coboundary_eq_zero
    (a := fun _ => (1 : Unit)) (fun _ => rfl) hz (unitCochain_mem hy) (unitCochain w))
  rwa [← equivariantPairing_eq_cupValue, lift_equivariantPairing, map_zero,
    ← singularCoboundary_augmentCochain, augmentCochain_unitCochain,
    augmentCochain_unitCochain] at h

/-- Where the first homology is free and comes from the subspace, relative classes of degree two
are detected by as many cycles as the rank of the second homology. -/
theorem exists_detecting_chains {M : Type} [TopologicalSpace M] {i : C(M, W)}
    (hi : Topology.IsEmbedding i) (hrange : range i = S)
    (hH1 : Function.Bijective (HomologicalComplex.homologyMap (singularChainMap ℤ i) 1).hom)
    [Module.Free ℤ ((singularChainComplexB ℤ W).homology 1)]
    (e : (singularChainComplexB ℤ W).homology 2 ≃ₗ[ℤ] (Fin n → ℤ)) :
    ∃ c : Fin n → singularChain W 2, ∀ x ∈ relativeCocycles ℂ W ℂ S 2,
      (∀ k, linearCombination ℤ x (c k) = 0) → x ∈ relativeCoboundaries ℂ W ℂ S 2 := by
  classical
  choose c hc using fun k : Fin n =>
    intCycleClass_surjective (X := W) (k := 2) (e.symm (Pi.single k 1))
  refine ⟨fun k => c k, fun x hx h => ?_⟩
  subst hrange
  refine mem_relativeCoboundaries_of_forall_intCycle i hi hH1 hx fun d hd => ?_
  set m := e (intCycleClass W 2 ⟨d, mem_relativeCycles_empty hd⟩) with hm
  obtain ⟨w, hw⟩ := (intCycleClass_eq_zero_iff
    (⟨d, mem_relativeCycles_empty hd⟩ - ∑ k, m k • c k)).1 (by
      rw [map_sub, map_sum, sub_eq_zero]
      refine e.injective ?_
      rw [← hm, map_sum]
      simp only [map_zsmul, hc, LinearEquiv.apply_symm_apply]
      exact pi_eq_sum_univ' m)
  rw [show d = singularChainBoundary W 3 w + ∑ k, m k • (c k : singularChain W 2) by
    rw [hw]; simp, map_add, map_sum, ← linearCombination_singularCoboundary_eq (R := ℂ),
    mem_singularCocycles_iff.1 hx.2]
  simp [h]

/-- **A four-manifold with ordinary signature zero.**  The first homology of `W` is free and comes
from the boundary, the second has rank `n`, and `n` relative classes over `ℂ[t, t⁻¹]` have the
intersection matrix `(t - 1) H`, where `H` is invertible at `t = 1`. -/
theorem isEquivariantL2Signature_unit_zero {M : Type} [TopologicalSpace M]
    (ha : IsGroupCocycle a) {z : singularChain W 4}
    (hz : singularChainBoundary W 4 z ∈ singularChainsIn W (boundary 4 W) 3) {i : C(M, W)}
    (hi : Topology.IsEmbedding i) (hrange : range i = boundary 4 W)
    (hH1 : Function.Bijective (HomologicalComplex.homologyMap (singularChainMap ℤ i) 1).hom)
    [Module.Free ℤ ((singularChainComplexB ℤ W).homology 1)]
    (e : (singularChainComplexB ℤ W).homology 2 ≃ₗ[ℤ] (Fin n → ℤ))
    (hφ : ∀ k, φ k ∈ equivariantCocycles a (boundary 4 W))
    {H : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ (Multiplicative ℤ))}
    (hG : ∀ k l, equivariantPairing a z (φ k) (φ l) = subOne * H k l)
    (hH : (H.map (MonoidAlgebra.lift ℂ ℂ (Multiplicative ℤ) 1)).det ≠ 0) :
    IsEquivariantL2Signature (fun _ => (1 : Unit)) z 0 := by
  classical
  set S := boundary 4 W
  have hU : Group.IsPolyTorsionFreeAbelian Unit :=
    ⟨0, fun _ => ⊤, rfl, Subsingleton.elim _ _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  obtain ⟨cyc, hcyc⟩ := exists_detecting_chains hi hrange hH1 e
  let Z := relativeCocycles ℂ W ℂ S 2
  let ρ : Z →ₗ[ℂ] (Z → ℂ) := LinearMap.pi fun y => (hermitianValue z y.1).comp Z.subtype
  let q : Z →ₗ[ℂ] (Fin n → ℂ) := LinearMap.pi fun k =>
    { toFun := fun x => linearCombination ℤ x.1 (cyc k)
      map_add' := fun x x' => by simp [Finsupp.linearCombination_apply, Finsupp.sum_add]
      map_smul' := fun c x => by
        simp [Finsupp.linearCombination_apply, mul_left_comm, Finsupp.mul_sum] }
  let x : Fin n → Z := fun k => ⟨augmentCochain (φ k), augmentCochain_mem (hφ k)⟩
  let Φ : (Fin n → ℂ) →ₗ[ℂ] Z := Fintype.linearCombination ℂ x
  have hΦ : ∀ c, (Φ c).1 = ∑ k, c k • augmentCochain (φ k) := fun c => by
    simp [Φ, x, Fintype.linearCombination_apply]
  have hq : LinearMap.ker q ≤ LinearMap.ker ρ := fun y hy => funext fun y' => by
    obtain ⟨w, -, hw⟩ := hcyc y y.2 fun k => congrFun hy k
    show hermitianValue z y'.1 y.1 = 0
    rw [← hw]
    exact hermitianValue_coboundary hz y'.2 w
  have horth : ∀ c ∈ LinearMap.ker (q ∘ₗ Φ), ∀ d ∈ LinearMap.ker (ρ ∘ₗ Φ),
      star d ⬝ᵥ (H.map (MonoidAlgebra.lift ℂ ℂ (Multiplicative ℤ) 1)).mulVec c = 0 := by
    intro c hc d hd
    obtain ⟨ψ, hψ, η, hη⟩ := exists_divided_class ha hφ (c := c) (by
      rw [← hΦ]
      exact hcyc _ (Φ c).2 fun k => congrFun hc k)
    have hval : ∀ j, hermitianValue z (augmentCochain (φ j)) (augmentCochain ψ) =
        (H.map (MonoidAlgebra.lift ℂ ℂ (Multiplicative ℤ) 1)).mulVec c j := fun j => by
      have h : subOne * equivariantPairing a z (φ j) ψ =
          subOne * ∑ k, H j k * MonoidAlgebra.single 1 (c k) := by
        have h1 := congrArg (cupValue a 2 2 4 z (φ j)) hη
        rw [map_smul, map_sub, cupValue_coboundary_eq_zero ha hz (hφ j), sub_zero, map_sum,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_comm] at h1
        refine h1.trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, ← mul_assoc, ← hG]
        rfl
      rw [← lift_equivariantPairing (b := a), mul_left_cancel₀ subOne_ne_zero h]
      simp [Matrix.mulVec, dotProduct]
    have hd' := congrArg (starRingEnd ℂ)
      (congrFun (show ρ (Φ d) = 0 from hd) ⟨augmentCochain ψ, augmentCochain_mem hψ⟩)
    change starRingEnd ℂ (hermitianValue z (augmentCochain ψ) (Φ d).1) = starRingEnd ℂ 0 at hd'
    rw [hΦ, map_sum, map_sum, map_zero] at hd'
    rw [← hd']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, map_mul, ← hval,
      hermitianValue_symm hz (augmentCochain_mem hψ) (augmentCochain_mem (hφ j))]
    rfl
  obtain ⟨hfin, hle⟩ := finrank_range_le_two_mul hq Φ
    (finrank_add_finrank_le_of_orthogonal hH horth)
  -- the classes at `t = 1` are isotropic
  have hφΦ : ∀ j d, hermitianValue z (augmentCochain (φ j)) (Φ d).1 = 0 := fun j d => by
    rw [hΦ, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul, ← lift_equivariantPairing (b := a), hG]
    simp
  have hiso : ∀ c d, hermitianValue z (Φ c).1 (Φ d).1 = 0 := fun c d => by
    rw [hermitianValue_symm hz (Φ d).2 (Φ c).2, hΦ c, map_sum, Finset.sum_eq_zero, map_zero]
    intro k _
    rw [map_smul, hermitianValue_symm hz (augmentCochain_mem (hφ k)) (Φ d).2, hφΦ, map_zero,
      smul_zero]
  -- the rows over the trivial group are the conjugates of the values of `ρ`
  have hrow : ∀ {k : ℕ} (ψ : Fin k → equivariantCocycles (fun _ => (1 : Unit)) S)
      (c : Fin k → MonoidAlgebra ℂ Unit),
      (∀ χ : equivariantCocycles (fun _ => (1 : Unit)) S,
        ∑ j, c j * equivariantPairing (fun _ => (1 : Unit)) z (ψ j).1 χ.1 = 0) ↔
      ∑ j, starRingEnd ℂ (MonoidAlgebra.lift ℂ ℂ Unit 1 (c j)) •
        ρ ⟨augmentCochain (ψ j).1, augmentCochain_mem (ψ j).2⟩ = 0 := by
    intro k ψ c
    have key : ∀ χ (hχ : χ ∈ equivariantCocycles (fun _ => (1 : Unit)) S),
        MonoidAlgebra.lift ℂ ℂ Unit 1
          (∑ j, c j * equivariantPairing (fun _ => (1 : Unit)) z (ψ j).1 χ) =
        starRingEnd ℂ ((∑ j, starRingEnd ℂ (MonoidAlgebra.lift ℂ ℂ Unit 1 (c j)) •
          ρ ⟨augmentCochain (ψ j).1, augmentCochain_mem (ψ j).2⟩)
            ⟨augmentCochain χ, augmentCochain_mem hχ⟩) := fun χ hχ => by
      rw [map_sum, Finset.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, lift_equivariantPairing, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_conj]
      exact congrArg _
        (hermitianValue_symm hz (augmentCochain_mem hχ) (augmentCochain_mem (ψ j).2))
    refine ⟨fun h => funext fun y => ?_, fun h χ => lift_unit_injective ?_⟩
    · have := key (unitCochain y.1) (unitCochain_mem y.2)
      rw [h ⟨_, unitCochain_mem y.2⟩, map_zero] at this
      simp only [augmentCochain_unitCochain, Subtype.coe_eta] at this
      exact (map_eq_zero _).1 this.symm
    · rw [key χ.1 χ.2, h, Pi.zero_apply, map_zero, map_zero]
  let b := Module.finBasis ℂ (LinearMap.range (ρ ∘ₗ Φ))
  choose c hc using fun j => (b j).2
  refine RhoInvariant.isEquivariantL2Signature_zero_of_isotropic hU (fun _ => rfl) hz
    (r := finrank ℂ (LinearMap.range (ρ ∘ₗ Φ))) (fun ψ => ?_)
    (fun j => ⟨unitCochain (Φ (c j)).1, unitCochain_mem (Φ (c j)).2⟩) (fun d hd => ?_)
    fun j k => lift_unit_injective ?_
  · have hdep : ¬LinearIndependent ℂ fun j => (⟨ρ ⟨augmentCochain (ψ j).1,
        augmentCochain_mem (ψ j).2⟩, LinearMap.mem_range_self ρ _⟩ : LinearMap.range ρ) := fun h =>
      absurd (h.fintype_card_le_finrank.trans hle) (by simp)
    obtain ⟨g, hg, j, hj⟩ := Fintype.not_linearIndependent_iff.1 hdep
    refine ⟨fun j => MonoidAlgebra.single 1 (starRingEnd ℂ (g j)), fun h => hj ?_,
      (hrow ψ _).2 ?_⟩
    · simpa using congrFun h j
    · simpa using congrArg Subtype.val hg
  · have h := (hrow _ d).1 hd
    simp only [augmentCochain_unitCochain, Subtype.coe_eta] at h
    have hb : ∑ j, starRingEnd ℂ (MonoidAlgebra.lift ℂ ℂ Unit 1 (d j)) • b j = 0 :=
      Subtype.ext (by
        rw [Submodule.coe_sum, Submodule.coe_zero, ← h]
        exact Finset.sum_congr rfl fun j _ => congrArg (_ • ·) (hc j).symm)
    refine funext fun j => lift_unit_injective ?_
    have := Fintype.linearIndependent_iff.1 b.linearIndependent _ hb j
    rw [(map_eq_zero _).1 this, Pi.zero_apply, map_zero]
  · rw [lift_equivariantPairing, augmentCochain_unitCochain, augmentCochain_unitCochain, hiso,
      map_zero]

end FurtherTheory.Rho
