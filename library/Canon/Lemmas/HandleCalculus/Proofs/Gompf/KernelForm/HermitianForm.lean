/-
A hermitian form on the twisted homology of an open set.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Pairing
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.SystemMap

/-!
# A hermitian form on twisted homology

Let a system of rank one on an open set of a closed oriented four-manifold be inverse to its
conjugate under an involution of the ring.  The intersection numbers then give a hermitian form on
the twisted homology of degree two.  Maps of systems over positive local diffeomorphisms keep it.

## Main definitions

* `HandleCalculus.Gompf.hermitianForm`: the form.

## Main results

* `HandleCalculus.Gompf.IsDual.map`: dual cocycles under a map of systems.
* `HandleCalculus.Gompf.hermitianForm_symm`: the form is hermitian.
* `HandleCalculus.Gompf.hermitianForm_mapRing`: mapping the coefficients to another ring.
* `HandleCalculus.Gompf.hermitianForm_homology`: the form under a map of systems.
-/

open Canon Canon.EdgeTwist Finsupp Published2.Links.LocalCoefficients Set
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {R R' : Type} [CommRing R] [CommRing R']

section Dual

variable {X : Type} [TopologicalSpace X] {W : Set X} {θ : EdgeTwist W R} {θ' : EdgeTwist W R'}
  {ψ : R →+* R'} {μ : TwistedChains X R 4} {K : Set W} {φ : SingularSimplex W 2 → R}
  {ν : TwistedChains W R 4}

/-- A dual cocycle under a map of systems over the identity. -/
theorem IsDual.map {x : θ.Homology univ 2} (h : IsDual θ μ K φ ν x) (F : SystemMap θ θ' ψ)
    (hF : F.map = .id W) :
    IsDual θ' (mapCoeffs ψ 4 μ) K (fun σ => ψ (φ σ) * F.unit (σ (simplexVertex 0)))
      (mapCoeffs ψ 4 ν) (F.homology 2 x) := by
  obtain ⟨m, w, hw⟩ := F
  obtain rfl : m = .id W := hF
  set F : SystemMap θ θ' ψ := ⟨.id W, w, hw⟩
  obtain ⟨hφ, hφK, hν, hz, rfl⟩ := h
  let φ' : SingularSimplex W 2 → R' := fun σ => ψ (φ σ) * F.unit (σ (simplexVertex 0))
  have h1 : ∀ σ, φ' (F.map.comp σ) = ψ (φ σ) * F.unit (σ (simplexVertex 0)) := fun σ => rfl
  refine ⟨funext fun σ => ?_, fun σ hσ => ?_, hν.mapCoeffs ψ, ?_⟩
  · have h2 := F.linearCombination_chainMap h1 (θ.inv.boundary 2 (single σ 1))
    rw [F.inv.boundary_chainMap, SystemMap.chainMap_single, linearCombination_boundary,
      linearCombination_boundary, hφ, linearCombination_zero, LinearMap.zero_apply, map_zero,
      linearCombination_single, map_one, one_mul] at h2
    exact (Units.mul_right_eq_zero _).1 h2
  · rw [hφK σ hσ, map_zero, zero_mul]
  · have h2 := F.chainMap_cap (show 2 + 2 = 4 from rfl) h1 ν
    rw [show pushTwisted R' F.map 4 (mapCoeffs ψ 4 ν) = mapCoeffs ψ 4 ν from
      Finsupp.mapDomain_id] at h2
    rw [← h2]
    exact ⟨mapsTo_relCycles F.chainMap (fun _ _ h => F.chainMap_mem_within (mapsTo_univ _ _) h)
      (fun _ c hc => by rw [(Submodule.mem_bot R).1 hc, map_zero]; exact zero_mem _)
      (fun _ c => F.boundary_chainMap c) hz, rfl⟩

end Dual

variable {M : ClosedFour} {U : Set M.carrier} {θ : EdgeTwist U R} {τ : R →+* R}

/-- If the inverse of a system is its conjugate, the system is the inverse of its conjugate. -/
theorem eq_inv_of_mapRing {X : Type} [TopologicalSpace X] {θ : EdgeTwist X R}
    (h : θ.mapRing τ = θ.inv) : θ = (θ.mapRing τ).inv := by
  rw [h]
  exact edgeTwist_ext fun e => (inv_inv _).symm

/-- The intersection numbers with coefficients in a system whose inverse is its conjugate, as a
sesquilinear form. -/
def hermitianForm (hU : IsOpen U) (h : θ.mapRing τ = θ.inv) :
    θ.Homology univ 2 →ₗ[R] θ.Homology univ 2 →ₛₗ[τ] R :=
  (twistedForm hU h).compl₂ (mapRingHomology θ τ 2)

theorem hermitianForm_apply (hU : IsOpen U) (h : θ.mapRing τ = θ.inv) (x y : θ.Homology univ 2) :
    hermitianForm hU h x y = twistedForm hU h x (mapRingHomology θ τ 2 y) :=
  rfl

/-- The values of the form in terms of a dual cocycle. -/
theorem hermitianForm_relClass (hU : IsOpen U) (h : θ.mapRing τ = θ.inv) {K : Set U}
    {φ : SingularSimplex U 2 → R} {ν : TwistedChains U R 4} {x : θ.Homology univ 2}
    (hK : IsCompact K) (hx : IsDual θ (fundamentalChain M R) K φ ν x)
    (z : relCycles θ.boundary (twistedWithin R univ) (fun _ => ⊥) 2) :
    hermitianForm hU h x (relClass _ _ _ 2 z) = linearCombination R φ (mapCoeffs τ 2 z.1) := by
  have hφ : (θ.mapRing τ).coboundary 2 φ = 0 := h ▸ hx.coboundary_eq_zero
  rw [hermitianForm_apply, twistedForm_eq_cocycleEval hU h hK hx hφ]
  rfl

/-- The form is **hermitian**. -/
theorem hermitianForm_symm (hU : IsOpen U) (h : θ.mapRing τ = θ.inv) (hτ : ∀ a, τ (τ a) = a)
    (x y : θ.Homology univ 2) : τ (hermitianForm hU h x y) = hermitianForm hU h y x := by
  obtain ⟨K, φ, ν, hK, hx⟩ := exists_isDual_fundamentalChain hU x
  have hx' := hx.mapRing τ
  rw [mapCoeffs_fundamentalChain] at hx'
  have h' := eq_inv_of_mapRing h
  rw [hermitianForm_apply hU h y, twistedForm_symm hU h h', twistedForm_eq_cocycleEval hU h' hK hx'
    (h' ▸ hx'.coboundary_eq_zero)]
  obtain ⟨z, rfl⟩ := relClass_surjective y
  rw [hermitianForm_relClass hU h hK hx]
  change _ = linearCombination R (τ ∘ φ) z.1
  induction z.1 using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a => simp [mapCoeffs_single, hτ]

/-- The form when the coefficients are mapped to another ring. -/
theorem hermitianForm_mapRing (hU : IsOpen U) (h : θ.mapRing τ = θ.inv) {ψ : R →+* R'}
    {τ' : R' →+* R'} (hψ : ∀ a, τ' (ψ a) = ψ (τ a))
    (h' : (θ.mapRing ψ).mapRing τ' = (θ.mapRing ψ).inv) (x y : θ.Homology univ 2) :
    hermitianForm hU h' (mapRingHomology θ ψ 2 x) (mapRingHomology θ ψ 2 y) =
      ψ (hermitianForm hU h x y) := by
  obtain ⟨K, φ, ν, hK, hx⟩ := exists_isDual_fundamentalChain hU x
  have hx' := hx.mapRing ψ
  rw [mapCoeffs_fundamentalChain] at hx'
  obtain ⟨z, rfl⟩ := relClass_surjective y
  rw [hermitianForm_relClass hU h hK hx]
  refine (hermitianForm_relClass hU h' hK hx' ⟨mapCoeffs ψ 2 z.1, _⟩).trans ?_
  change linearCombination R' _ (mapCoeffs τ' 2 (mapCoeffs ψ 2 z.1)) = _
  induction z.1 using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a => simp [mapCoeffs_single, hψ]

/-- The form under a map of systems over the identity. -/
theorem hermitianForm_homology_of_id (hU : IsOpen U) (h : θ.mapRing τ = θ.inv)
    {θ' : EdgeTwist U R'} {τ' : R' →+* R'} (h' : θ'.mapRing τ' = θ'.inv) {ψ : R →+* R'}
    (F : SystemMap θ θ' ψ) (hF : F.map = .id U) (hψ : ∀ a, τ' (ψ a) = ψ (τ a))
    (hu : ∀ x, τ' (F.unit x) * F.unit x = 1) (x y : θ.Homology univ 2) :
    hermitianForm hU h' (F.homology 2 x) (F.homology 2 y) = ψ (hermitianForm hU h x y) := by
  obtain ⟨K, φ, ν, hK, hx⟩ := exists_isDual_fundamentalChain hU x
  have hx' := hx.map F hF
  rw [mapCoeffs_fundamentalChain] at hx'
  obtain ⟨z, rfl⟩ := relClass_surjective y
  rw [hermitianForm_relClass hU h hK hx]
  refine (hermitianForm_relClass hU h' hK hx' ⟨F.chainMap 2 z.1, _⟩).trans ?_
  change linearCombination R' _ (mapCoeffs τ' 2 (F.chainMap 2 z.1)) = _
  induction z.1 using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a =>
    rw [SystemMap.chainMap_single, mapCoeffs_single, mapCoeffs_single, linearCombination_single,
      linearCombination_single, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hF, hψ, mul_assoc]
    refine congrArg (ψ (τ a) * ·) ((mul_left_comm _ _ _).trans ?_)
    exact (congrArg (_ * ·) (hu _)).trans (mul_one _)

/-- **The form under a map of systems** over an injective map of open sets that is a positive local
diffeomorphism. -/
theorem hermitianForm_homology {M' : ClosedFour} {U' : Set M'.carrier} (hU : IsOpen U)
    (hU' : IsOpen U') (h : θ.mapRing τ = θ.inv) {θ' : EdgeTwist U' R'} {τ' : R' →+* R'}
    (h' : θ'.mapRing τ' = θ'.inv) {ψ : R →+* R'} (F : SystemMap θ θ' ψ)
    (hψ : ∀ a, τ' (ψ a) = ψ (τ a)) (hu : ∀ x, τ' (F.unit x) * F.unit x = 1)
    (hF : Function.Injective F.map) {g : M.carrier → M'.carrier}
    (hg : ∀ u, (F.map u : M'.carrier) = g u)
    (hd : ∀ u ∈ U, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g u)
    (ho : ∀ u ∈ U, M.orientation.PreservesAt M'.orientation g u) (x y : θ.Homology univ 2) :
    hermitianForm hU' h' (F.homology 2 x) (F.homology 2 y) = ψ (hermitianForm hU h x y) := by
  let G : SystemMap θ (θ'.comap F.map) ψ := ⟨.id U, F.unit, F.unit_mul⟩
  have hG : ∀ x, F.homology 2 x = pushHomology θ' F.map 2 (G.homology 2 x) := fun x => by
    obtain ⟨z, rfl⟩ := relClass_surjective x
    refine congrArg (relClass _ _ _ 2) (Subtype.ext ?_)
    change F.chainMap 2 z.1 = pushTwisted R' F.map 2 (G.chainMap 2 z.1)
    induction z.1 using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single σ a =>
      rw [SystemMap.chainMap_single, SystemMap.chainMap_single, pushTwisted_single]
      rfl
  have h1 : (θ'.comap F.map).mapRing τ' = (θ'.comap F.map).inv :=
    congrArg (EdgeTwist.comap · F.map) h'
  rw [← hermitianForm_homology_of_id hU h h1 G rfl hψ hu x y, hG, hG, hermitianForm_apply,
    mapRingHomology_pushHomology, hermitianForm_apply]
  exact twistedForm_push hU hU' hF hg hd ho h' h1 _ _

end HandleCalculus.Gompf
