/-
Maps of twisted homology induced by continuous maps and by ring homomorphisms.
-/
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.Kronecker

/-!
# Maps of twisted homology

A continuous map induces a map on homology with coefficients in a pulled back system of rank one,
and a ring homomorphism one between homology over the two rings.

## Main definitions

* `Canon.EdgeTwist.pushHomology`: the map induced by a continuous map.
* `Canon.EdgeTwist.mapRingHomology`: the map induced by a ring homomorphism.
-/

open Set

noncomputable section

namespace Canon.EdgeTwist

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {R R' : Type} [CommRing R] [CommRing R'] {k m n : ℕ}

/-- A composition induces the composition on chains. -/
theorem pushTwisted_comp (g : C(Y, Z)) (f : C(X, Y)) (c : TwistedChains X R k) :
    pushTwisted R (g.comp f) k c = pushTwisted R g k (pushTwisted R f k c) :=
  Finsupp.mapDomain_comp (v := c) (f := fun σ : SingularSimplex X k => f.comp σ)
    (g := fun σ : SingularSimplex Y k => g.comp σ)

/-- The map on twisted homology induced by a continuous map. -/
def pushHomology (θ : EdgeTwist Y R) (f : C(X, Y)) (k : ℕ) :
    (θ.comap f).Homology univ k →ₗ[R] θ.Homology univ k :=
  relMap (pushTwisted R f) (fun _ _ hc => pushTwisted_mem_within f (mapsTo_univ _ _) hc)
    (fun _ c hc => by rw [(Submodule.mem_bot R).1 hc, map_zero]; exact zero_mem _)
    (fun _ => θ.boundary_pushTwisted f) k

/-- The map on twisted homology induced by a ring homomorphism. -/
def mapRingHomology (θ : EdgeTwist X R) (ψ : R →+* R') (k : ℕ) :
    θ.Homology univ k →ₛₗ[ψ] (θ.mapRing ψ).Homology univ k :=
  relMap (mapCoeffs ψ) (fun _ _ h => mapCoeffs_mem_within ψ h)
    (fun _ c hc => by rw [(Submodule.mem_bot R).1 hc, map_zero]; exact zero_mem _)
    (boundary_mapCoeffs θ ψ) k

/-- The identity induces the identity. -/
theorem pushHomology_id (θ : EdgeTwist X R) (x : θ.Homology univ k) :
    pushHomology θ (ContinuousMap.id X) k x = x := by
  obtain ⟨z, rfl⟩ := relClass_surjective x
  exact congrArg _ (Subtype.ext Finsupp.mapDomain_id)

/-- A composition induces the composition. -/
theorem pushHomology_comp (θ : EdgeTwist Z R) (g : C(Y, Z)) (f : C(X, Y))
    (x : (θ.comap (g.comp f)).Homology univ k) :
    pushHomology θ (g.comp f) k x = pushHomology θ g k (pushHomology (θ.comap g) f k x) := by
  obtain ⟨z, rfl⟩ := relClass_surjective x
  exact congrArg (relClass _ _ _ k) (Subtype.ext (pushTwisted_comp g f z.1))

/-- The two kinds of maps commute. -/
theorem mapRingHomology_pushHomology (θ : EdgeTwist Y R) (ψ : R →+* R') (f : C(X, Y))
    (x : (θ.comap f).Homology univ k) :
    mapRingHomology θ ψ k (pushHomology θ f k x) =
      pushHomology (θ.mapRing ψ) f k (mapRingHomology (θ.comap f) ψ k x) := by
  obtain ⟨z, rfl⟩ := relClass_surjective x
  exact congrArg (relClass _ _ _ k)
    (Subtype.ext (Finsupp.mapDomain_mapRange _ z.1 ψ (map_zero ψ) (map_add ψ)).symm)

/-- The value of a cochain on a chain that is pushed forward. -/
theorem linearCombination_pushTwisted (f : C(X, Y)) (φ : SingularSimplex Y n → R)
    (c : TwistedChains X R n) : Finsupp.linearCombination R φ (pushTwisted R f n c) =
      Finsupp.linearCombination R (fun σ => φ (f.comp σ)) c :=
  Finsupp.linearCombination_mapDomain R _ c

/-- The value of a cocycle on a class that is pushed forward. -/
theorem cocycleEval_pushHomology (θ : EdgeTwist Y R) (f : C(X, Y)) {φ : SingularSimplex Y k → R}
    (hφ : θ.coboundary k φ = 0) (hφf : (θ.comap f).coboundary k (fun σ => φ (f.comp σ)) = 0)
    (x : (θ.comap f).Homology univ k) :
    θ.cocycleEval k ⟨φ, hφ⟩ (pushHomology θ f k x) = (θ.comap f).cocycleEval k ⟨_, hφf⟩ x := by
  obtain ⟨z, rfl⟩ := relClass_surjective x
  exact linearCombination_pushTwisted f φ z.1

/-- **Projection formula.** -/
theorem cap_pushTwisted (h : k + m = n) (θ : EdgeTwist Y R) (f : C(X, Y))
    (φ : SingularSimplex Y k → R) (c : TwistedChains X R n) :
    θ.cap h φ (pushTwisted R f n c) =
      pushTwisted R f m ((θ.comap f).cap h (fun σ => φ (f.comp σ)) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ r =>
    rw [← Finsupp.smul_single_one σ r]
    simp only [map_smul, pushTwisted_single, cap_single, realize_single, one_smul]
    rfl

end Canon.EdgeTwist
