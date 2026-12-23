/-
The value in the plane of the closed idempotents.
-/
import Canon.Lemmas.Homfly.PlaneValue.Closure
import Canon.Lemmas.Homfly.TorusPlethysm.IdempotentExists
import Canon.Lemmas.Homfly.TorusPlethysm.SlValue

/-!
# The value in the plane of the closed idempotents

A linear form on the skein of space that takes every framed link to its value in the plane takes
the closure of an element of the skein algebra of braids to the value of that element.  So at
`v = s ^ (-N)` it takes the closed idempotent of `ν` to its Schur function.  Where the skein of
space is spanned by the empty link, such forms commute with every change of coefficients.

## Main results

* `Homfly.TorusPlethysm.apply_pushMap_closure`: the value of a closure.
* `Homfly.TorusPlethysm.apply_pushMap_idempotentClosure`: the value of a closed idempotent.
* `Homfly.TorusPlethysm.map_apply_eq_apply_map`: forms normalised on the empty link commute with a
  change of coefficients.
-/

noncomputable section

namespace Homfly.TorusPlethysm

open JacobiTrudi

variable {K : Type*} [Field K] (x v s : Kˣ) {z : K} (hz : IsUnit z)

/-- **The value in the plane of a closure** is the value of the element of the skein algebra. -/
theorem apply_pushMap_closure (hzs : z = (s : K) - (s : K)⁻¹) (hv : (v : K) ^ 2 ≠ 1)
    {X : ClosedSkein Set.univ x v z →ₗ[K] K}
    (hX : ∀ L, X (ClosedSkein.mk x v z L) = planeInvariant x v hz L)
    (hI : IsEmbeddingFamily (fun _ => Annulus.region) Set.univ fun _ : Fin 1 => id) (n : ℕ)
    (u : MonoidAlgebra K (Braid.BraidGroup n)) :
    X (ClosedSkein.pushMap hI x v z fun _ => Annulus.closure x v z n
        (braidSkeinClass ((x⁻¹ : Kˣ) : K) z n u)) =
      skeinTrace x v s n (braidSkeinClass (x : K)⁻¹ ((s : K) - (s : K)⁻¹) n u) := by
  rw [show Annulus.closure x v z n (braidSkeinClass ((x⁻¹ : Kˣ) : K) z n u) =
      Annulus.closureLin x v z n u from
    (congrArg _ (DFunLike.congr_fun (mkAlgHom_eq_skeinClass _ _ n) u).symm).trans
      (Annulus.closure_mk x v _ u)]
  exact apply_pushMap_closureLin_eq_skeinTrace x v s hz hzs hv hX hI n u

end Homfly.TorusPlethysm

namespace Homfly.TorusPlethysm

open JacobiTrudi

/-- **The value in the plane of the closed idempotent at `v = s ^ (-N)`.** -/
theorem apply_pushMap_idempotentClosure {K : Type} [Field K] [CharZero K] (x v s : Kˣ)
    (hz : IsUnit ((s : K) - ((s⁻¹ : Kˣ) : K))) (hs : Transcendental ℤ (s : K)) {N : ℕ}
    (hN : 0 < N) (hv : v = s ^ (-(N : ℤ)))
    {X : ClosedSkein Set.univ x v ((s : K) - ((s⁻¹ : Kˣ) : K)) →ₗ[K] K}
    (hX : ∀ L, X (ClosedSkein.mk x v _ L) = planeInvariant x v hz L)
    (hI : IsEmbeddingFamily (fun _ => Annulus.region) Set.univ fun _ : Fin 1 => id) {ν : YoungDiagram}
    {Q} (hQ : Annulus.IsIdempotentClosure x v s ν Q) :
    X (ClosedSkein.pushMap hI x v _ fun _ => Q) =
      jtDet (completeHom fun a : Fin N => ((s ^ (2 * (a : ℤ) + 1 - N) : Kˣ) : K))
        (ν.rowSeq (ν.colLen 0)) := by
  obtain ⟨α, hα, hQ⟩ := hQ
  have hzs : (s : K) - ((s⁻¹ : Kˣ) : K) = (s : K) - (s : K)⁻¹ := by
    rw [Units.val_inv_eq_inv_val]
  have hv2 : (v : K) ^ 2 ≠ 1 := fun h => by
    refine hs ⟨Polynomial.X ^ (2 * N) - 1, Polynomial.X_pow_sub_C_ne_zero (by omega) 1, ?_⟩
    rw [hv, Units.val_zpow_eq_zpow_val, zpow_neg, zpow_natCast, inv_pow, ← pow_mul, inv_eq_one,
      mul_comm] at h
    rw [map_sub, map_pow, Polynomial.aeval_X, map_one, h, sub_self]
  rw [aistonMortonElement, mkAlgHom_eq_skeinClass] at hα hQ
  obtain ⟨J, hJ⟩ := exists_algHom_skeinClass (y' := ((x⁻¹ : Kˣ) : K))
    (z := (s : K) - ((s⁻¹ : Kˣ) : K)) (n := ν.cells.card) (Units.val_inv_eq_inv_val x).symm
    (AlgHom.id K (SkeinAlgebra K (x : K)⁻¹ ((s : K) - ((s⁻¹ : Kˣ) : K)) ν.cells.card))
  have hα' := congrArg J hα
  replace hα' := (_root_.map_mul J _ _).symm.trans (hα'.trans (map_smul J _ _))
  erw [hJ] at hα'
  simp only [AlgHom.coe_id, id_eq] at hα'
  have hval := skeinTrace_normalised_eq_jtDet x v s hs hN hv ν (α := (α : K)) (by
    rw [hzs] at hα'
    exact hα')
  refine Eq.trans ?_ hval
  let L := X ∘ₗ (ClosedSkein.pushMap hI x v ((s : K) - ((s⁻¹ : Kˣ) : K))).toLinearMap (fun _ => Q) 0
  have hL : ∀ y, L y = X (ClosedSkein.pushMap hI x v _ fun _ => y) := fun y => by
    simp only [L, LinearMap.comp_apply, MultilinearMap.toLinearMap_apply]
    congr 2
    funext i
    rw [Subsingleton.elim i 0, Function.update_self]
  rw [← hL, eq_inv_smul_iff₀ (Units.ne_zero α), ← map_smul, hQ, hL]
  exact apply_pushMap_closure x v s hz hzs hv2 hX hI _ _

/-- **Forms normalised on the empty link commute with a change of coefficients** where the skein
of space is spanned by the empty link. -/
theorem map_apply_eq_apply_map {R K : Type*} [CommRing R] [CommRing K] {σ : R →+* K} {x v : Rˣ}
    {z : R} {x' v' : Kˣ} {z' : K} (h : ParamMap σ x v z x' v' z')
    (hspan : ∀ L : ClosedLink (Set.univ : Set ℂ), ∃ c : R,
      ClosedSkein.mk x v z L = c • ClosedSkein.mk x v z (ClosedLink.empty Set.univ))
    {X₀ : ClosedSkein Set.univ x v z →ₗ[R] R}
    (hX₀ : X₀ (ClosedSkein.mk x v z (ClosedLink.empty Set.univ)) = 1)
    {X : ClosedSkein Set.univ x' v' z' →ₗ[K] K}
    (hX : X (ClosedSkein.mk x' v' z' (ClosedLink.empty Set.univ)) = 1)
    (y : ClosedSkein Set.univ x v z) : σ (X₀ y) = X (ClosedSkein.map h y) := by
  induction y using ClosedSkein.induction_mk with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | smul r L =>
    obtain ⟨c, hc⟩ := hspan L
    rw [hc, smul_smul, map_smul X₀, hX₀, smul_eq_mul, mul_one, LinearMap.map_smulₛₗ,
      ClosedSkein.map_mk, map_smul X, hX, smul_eq_mul, mul_one]

end Homfly.TorusPlethysm
