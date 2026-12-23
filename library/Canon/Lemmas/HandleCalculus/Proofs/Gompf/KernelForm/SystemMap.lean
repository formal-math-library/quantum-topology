import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Umkehr

/-!
# Semilinear maps of twisted homology

A system of rank one over a ring `R` and one over a ring `R'` can be compared over a continuous map
and a ring homomorphism `ψ : R →+* R'`. The comparison gives `ψ`-semilinear maps of the chains and
the homology groups. A deck transformation of a double cover is an example, with an involution of
the ring.

## Main definitions

* `Canon.EdgeTwist.SystemMap`: a map of systems over a continuous map and a ring homomorphism.
* `Canon.EdgeTwist.SystemMap.homology`: its maps of homology groups.

## Main results

* `Canon.EdgeTwist.SystemMap.homology_homology`: the square of a map over an involution.
-/

open Set Finsupp

noncomputable section

namespace Canon.EdgeTwist

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {j k m n : ℕ}

/-- A map of systems of rank one over a continuous map and a ring homomorphism: units `unit x` that
compare the systems at `x`. -/
structure SystemMap (θ : EdgeTwist X R) (θ' : EdgeTwist Y R') (ψ : R →+* R') where
  /-- The map of spaces. -/
  map : C(X, Y)
  /-- The map of the systems at a point. -/
  unit : X → R'ˣ
  /-- The maps at the points commute with the systems. -/
  unit_mul : ∀ e : SingularSimplex X 1, (θ.mapRing ψ).val e * unit (e (simplexVertex 1)) =
    unit (e (simplexVertex 0)) * θ'.val (map.comp e)

namespace SystemMap

variable {θ : EdgeTwist X R} {θ' : EdgeTwist Y R'} {ψ : R →+* R'} (F : SystemMap θ θ' ψ)

/-- The map of chains. -/
def chainMap (k : ℕ) : TwistedChains X R k →ₛₗ[ψ] TwistedChains Y R' k :=
  (linearCombination R' fun σ : SingularSimplex X k =>
    single (F.map.comp σ) (F.unit (σ (simplexVertex 0)) : R')).comp (mapCoeffs ψ k)

/-- The map of chains on a simplex. -/
theorem chainMap_single (σ : SingularSimplex X k) (a : R) :
    F.chainMap k (single σ a) =
      single (F.map.comp σ) (ψ a * (F.unit (σ (simplexVertex 0)) : R')) := by
  simp [chainMap, mapCoeffs_single]

/-- The units compare the trivialisations on a simplex. -/
theorem height_mul (σ : SingularSimplex X n) (p : ClosedSimplex n) :
    (θ.mapRing ψ).height σ p * F.unit (σ p) =
      F.unit (σ (simplexVertex 0)) * θ'.height (F.map.comp σ) p := by
  have h := F.unit_mul (σ.comp (affineSimplex ![simplexVertex 0, p]))
  rwa [ContinuousMap.comp_apply, ContinuousMap.comp_apply, affineSimplex_vertex,
    affineSimplex_vertex] at h

/-- The map of chains commutes with the boundary. -/
theorem boundary_chainMap (c : TwistedChains X R (k + 1)) :
    F.chainMap k (θ.boundary k c) = θ'.boundary k (F.chainMap (k + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [← smul_single_one σ a, map_smul, map_smulₛₗ, map_smulₛₗ, map_smul]
    congr 1
    simp only [boundary, linearCombination_single, one_smul, map_sum, chainMap_single, map_one,
      one_mul, Finset.smul_sum, smul_single, smul_eq_mul, mul_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := congrArg Units.val (F.height_mul σ (simplexVertex (i.succAbove 0)))
    have h0 : (σ.face i) (simplexVertex 0) = σ (simplexVertex (i.succAbove 0)) :=
      congrArg σ (stdSimplex.map_vertex _ _)
    rw [Units.val_mul, Units.val_mul] at h
    refine congrArg (single _) ?_
    rw [h0, map_mul, map_pow, map_neg, map_one, mul_assoc]
    exact (congrArg _ h).trans (mul_left_comm _ _ _)

/-- Chains in `A` go to chains in `B` if `A` goes to `B`. -/
theorem chainMap_mem_within {A : Set X} {B : Set Y} (h : MapsTo F.map A B)
    {c : TwistedChains X R k} (hc : c ∈ twistedWithin R A k) :
    F.chainMap k c ∈ twistedWithin R' B k := by
  rw [← sum_single c, Finsupp.sum, map_sum]
  refine sum_mem fun σ hσ ↦ ?_
  rw [chainMap_single]
  refine single_mem_supported R' _ ?_
  rintro _ ⟨t, rfl⟩
  exact h (hc hσ ⟨t, rfl⟩)

/-- The map of homology. -/
def homology (k : ℕ) : θ.Homology univ k →ₛₗ[ψ] θ'.Homology univ k :=
  relMap F.chainMap (fun _ _ hc => F.chainMap_mem_within (mapsTo_univ _ _) hc)
    (fun _ c hc => by rw [(Submodule.mem_bot R).1 hc, map_zero]; exact zero_mem _)
    (fun _ c => F.boundary_chainMap c) k

/-- The map of chains on the cap product with a cochain, for corresponding cochains. -/
theorem chainMap_cap (h : k + m = n) {φ : SingularSimplex X k → R}
    {φ' : SingularSimplex Y k → R'}
    (hφ : ∀ σ, φ' (F.map.comp σ) = ψ (φ σ) * F.unit (σ (simplexVertex 0)))
    (c : TwistedChains X R n) :
    F.chainMap m (θ.cap h φ c) = θ'.cap h φ' (pushTwisted R' F.map n (mapCoeffs ψ n c)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ r =>
    rw [← Finsupp.smul_single_one σ r, map_smul, map_smulₛₗ, map_smulₛₗ, map_smul, map_smul]
    congr 1
    rw [mapCoeffs_single, map_one, pushTwisted_single, cap_single, cap_single, map_smulₛₗ]
    simp only [realize_single, one_smul, chainMap_single, smul_single]
    have h1 := congrArg Units.val (F.height_mul σ ((simplexVertex ∘ backIndex h) 0))
    have h2 := hφ (σ.comp (affineSimplex (simplexVertex ∘ frontIndex (show k ≤ n by omega))))
    rw [ContinuousMap.comp_apply, affineSimplex_vertex] at h2
    rw [ContinuousMap.comp_apply, affineSimplex_vertex]
    refine congrArg (single _) (Eq.trans ?_ (congrArg (· • _) h2.symm))
    rw [Units.val_mul, Units.val_mul] at h1
    simp only [smul_eq_mul, mul_one, mul_assoc]
    exact congrArg _ h1

/-- The map of the inverse systems. -/
@[simps]
protected def inv : SystemMap θ.inv θ'.inv ψ where
  map := F.map
  unit x := (F.unit x)⁻¹
  unit_mul e := by
    have h := congrArg (·⁻¹) (F.unit_mul e)
    simp only [mul_inv] at h
    exact h

/-- The square of a map over an involution. -/
theorem homology_homology {σ : R →+* R} (F : SystemMap θ θ σ) {c : R}
    (hF : ∀ x, F.map (F.map x) = x) (hσ : ∀ a, σ (σ a) = a)
    (hc : ∀ x, σ (F.unit x) * F.unit (F.map x) = c) (x : θ.Homology univ k) :
    F.homology k (F.homology k x) = c • x := by
  obtain ⟨z, rfl⟩ := relClass_surjective x
  refine congrArg (relClass _ _ _ k) (Subtype.ext ?_)
  change F.chainMap k (F.chainMap k z.1) = c • z.1
  induction z.1 using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | single τ a =>
    rw [chainMap_single, chainMap_single, map_mul, hσ, mul_assoc, ContinuousMap.comp_apply, hc,
      smul_single, smul_eq_mul, mul_comm]
    exact congrArg (fun τ => single τ (c * a)) (ContinuousMap.ext fun t => hF _)

/-- The values of corresponding cochains. -/
theorem linearCombination_chainMap {φ : SingularSimplex X k → R} {φ' : SingularSimplex Y k → R'}
    (hφ : ∀ σ, φ' (F.map.comp σ) = ψ (φ σ) * F.unit (σ (simplexVertex 0)))
    (c : TwistedChains X R k) :
    linearCombination R' φ' (F.inv.chainMap k c) = ψ (linearCombination R φ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single τ a =>
    rw [chainMap_single, linearCombination_single, linearCombination_single, smul_eq_mul,
      smul_eq_mul, inv_map, hφ, map_mul, inv_unit, mul_assoc, mul_left_comm _ (ψ (φ τ)),
      Units.inv_mul, mul_one]

/-- The map of chains on affine chains in a simplex. -/
theorem chainMap_realize (τ : SingularSimplex X n) (c : AffineChains n k) :
    F.chainMap k (θ.realize τ k c) =
      (F.unit (τ (simplexVertex 0)) : R') • θ'.realize (F.map.comp τ) k c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | single v a =>
    have h := congrArg Units.val (F.height_mul τ (v 0))
    rw [Units.val_mul, Units.val_mul] at h
    rw [realize_single, realize_single, map_zsmul, map_smulₛₗ, chainMap_single, map_one, one_mul,
      ContinuousMap.comp_apply, affineSimplex_vertex, smul_comm _ a]
    refine congrArg (a • ·) ?_
    rw [smul_single, smul_single, smul_single, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one]
    exact congrArg (single _) h

end SystemMap

end Canon.EdgeTwist
