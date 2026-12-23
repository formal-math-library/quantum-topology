/-
The values of closed braids under homomorphisms of the coefficients.
-/
import Canon.Lemmas.Hecke.SkeinDescent
import Canon.Lemmas.Hecke.TraceWeights
import Canon.Lemmas.Homfly.AistonMorton
import Canon.Lemmas.Homfly.SkeinHeckeValue

/-!
# Values of closed braids under specialisation

Let `x`, `v`, `s` be units of a commutative ring `Λ` with `s - s⁻¹` and `1 - v²` invertible.  The
value of a combination of closed braids with coefficients in `Λ` is an element of `Λ`, and every
homomorphism to a field takes it to the value at the images.

## Main results

* `HeckeAlgebraB.Induced.map_family_braidHom`: the Ocneanu trace of braids commutes with ring
  homomorphisms.
* `Homfly.exists_map_eq_skeinTrace`: one element that specialises to the values in two fields.
-/

namespace HeckeAlgebraB.Induced

variable {P K : Type*} [CommRing P] [CommRing K] (φ : P →+* K)

/-- The Ocneanu trace of the image of a braid commutes with ring homomorphisms. -/
theorem map_family_braidHom [Invertible (1 : P)] [Invertible (1 : K)] (z τ : P) {z' τ' : K}
    (hz : φ z = z') (hτ : φ τ = τ') (n : ℕ) (β : Braid.BraidGroup n) :
    φ (family τ n (braidHom z 1 n β)) = family τ' n (braidHom z' 1 n β) := by
  subst hz hτ
  let G : HeckeAlgebraB P z 1 n →* HeckeAlgebraB K (φ z) 1 n :=
    ((congrParam n rfl (map_one φ)).toAlgHom.toRingHom.comp
      (HeckeAlgebraB.mapRingHom φ z 1 n)).toMonoidHom
  have hG : G.comp (braidHom z 1 n) = braidHom (φ z) 1 n :=
    Braid.BraidGroup.monoidHom_ext fun i => by
      show congrParam n rfl (map_one φ)
          (HeckeAlgebraB.mapRingHom φ z 1 n (braidHom z 1 n (Braid.BraidGroup.σ i))) = _
      rw [braidHom_σ, mapRingHom_T, congrParam_apply_T, braidHom_σ]
  rw [← hG]
  show _ = family (φ τ) n (congrParam n rfl (map_one φ)
    (HeckeAlgebraB.mapRingHom φ z 1 n (braidHom z 1 n β)))
  cases n with
  | zero =>
    obtain ⟨r, hr⟩ := eq_algebraMap_of_le_one (Nat.zero_le 1) (braidHom z 1 0 β)
    rw [hr, Algebra.algebraMap_eq_smul_one, mapRingHom_smul,
      map_one (HeckeAlgebraB.mapRingHom φ z 1 0), map_smul (congrParam 0 rfl (map_one φ)),
      map_one (congrParam 0 rfl (map_one φ)), map_smul (family τ 0), map_smul (family (φ τ) 0),
      family_one, family_one, smul_eq_mul, smul_eq_mul, map_mul φ, map_one φ]
  | succ m => exact ((trGen_congrParam rfl (map_one φ) _ m _).trans (trGen_mapRingHom φ τ m _)).symm

end HeckeAlgebraB.Induced

namespace Homfly

open HeckeAlgebraB

variable {Λ : Type*} [CommRing Λ]

/-- **The value of a closed braid is the image of an element** of the ring of coefficients. -/
theorem map_eq_skeinTrace_ofBraid {K : Type*} [Field K] [Invertible (1 : Λ)] (f : Λ →+* K)
    (x v s : Λˣ) (hz : IsUnit ((s : Λ) - ↑s⁻¹)) (hv : IsUnit (1 - (v : Λ) ^ 2)) (n : ℕ)
    (β : Braid.BraidGroup n) :
    f (((↑v⁻¹ - (v : Λ)) * ↑hz.unit⁻¹) ^ n *
        ↑(x ^ Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β)) *
        Induced.family (((s : Λ) - ↑s⁻¹) * ↑hv.unit⁻¹) n (braidHom ((s : Λ) - ↑s⁻¹) 1 n β)) =
      skeinTrace (Units.map (f : Λ →* K) x) (Units.map (f : Λ →* K) v)
        (Units.map (f : Λ →* K) s) n (SkeinAlgebra.ofBraid _ _ β) := by
  let _ : Invertible (1 : K) := invertibleOne
  have hu : ∀ u : Λˣ, f ↑u⁻¹ = (f (u : Λ))⁻¹ := fun u => map_units_inv f u
  have hs' : f ((s : Λ) - ↑s⁻¹) = (Units.map (f : Λ →* K) s : K) -
      (Units.map (f : Λ →* K) s : K)⁻¹ := by
    rw [map_sub, hu]; rfl
  rw [skeinTrace_ofBraid _ _ _ (IsOcneanuTrace.mk (Induced.family_one _) (Induced.family_incl _)
      (Induced.family_comm _) (Induced.family_mid _)), map_mul, map_mul, map_pow, map_mul,
    Induced.map_family_braidHom f _ _ hs' ?_]
  · congr 2
    · congr 1
      rw [circleValue, hu, IsUnit.unit_spec, hs', map_sub, hu, div_eq_mul_inv]
      rfl
    · rw [← Units.val_zpow_eq_zpow_val, ← map_zpow]
      rfl
  · rw [map_mul, hu, IsUnit.unit_spec, hs', map_sub, map_one, map_pow, div_eq_mul_inv]
    rfl

/-- **The value of a combination of closed braids is the image of one element.** -/
theorem exists_map_eq_skeinTrace {K L : Type*} [Field K] [Field L] (f : Λ →+* K) (g : Λ →+* L)
    (x v s : Λˣ) (hz : IsUnit ((s : Λ) - ↑s⁻¹)) (hv : IsUnit (1 - (v : Λ) ^ 2)) (n : ℕ)
    (a : MonoidAlgebra Λ (Braid.BraidGroup n)) :
    ∃ c : Λ, f c = skeinTrace (Units.map (f : Λ →* K) x) (Units.map (f : Λ →* K) v)
        (Units.map (f : Λ →* K) s) n (braidSkeinClass _ _ n (MonoidAlgebra.mapRingHom _ f a)) ∧
      g c = skeinTrace (Units.map (g : Λ →* L) x) (Units.map (g : Λ →* L) v)
        (Units.map (g : Λ →* L) s) n (braidSkeinClass _ _ n (MonoidAlgebra.mapRingHom _ g a)) := by
  let _ : Invertible (1 : Λ) := invertibleOne
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by rw [map_zero f, map_zero, map_zero (braidSkeinClass _ _ n), map_zero],
      by rw [map_zero g, map_zero, map_zero (braidSkeinClass _ _ n), map_zero]⟩
  | add a b ha hb =>
    obtain ⟨c, hc, hc'⟩ := ha
    obtain ⟨d, hd, hd'⟩ := hb
    exact ⟨c + d, by rw [map_add f, map_add, map_add (braidSkeinClass _ _ n), map_add, hc, hd],
      by rw [map_add g, map_add, map_add (braidSkeinClass _ _ n), map_add, hc', hd']⟩
  | single β r =>
    have hc := map_eq_skeinTrace_ofBraid f x v s hz hv n β
    have hc' := map_eq_skeinTrace_ofBraid g x v s hz hv n β
    refine ⟨r * (((↑v⁻¹ - (v : Λ)) * ↑hz.unit⁻¹) ^ n *
      ↑(x ^ Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β)) *
      Induced.family (((s : Λ) - ↑s⁻¹) * ↑hv.unit⁻¹) n
        (braidHom ((s : Λ) - ↑s⁻¹) 1 n β)), ?_, ?_⟩
    · rw [MonoidAlgebra.mapRingHom_single, braidSkeinClass_single, map_smul, map_mul, hc, smul_eq_mul]
    · rw [MonoidAlgebra.mapRingHom_single, braidSkeinClass_single, map_smul, map_mul, hc', smul_eq_mul]

end Homfly
