import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Canon.Lemmas.RingTheory.DerivationTranscendence
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Constants of derivations

The common kernel of derivations of a normal domain is normal.  In characteristic zero, if a
subalgebra of an affine domain is killed by `m` derivations that are independent at the generic
point, then its dimension is smaller by at least `m`.

## Main results

* `FurtherTheory.GinzburgKazhdan.isIntegrallyClosed_of_forall_eq_zero`: constants are normal.
* `FurtherTheory.GinzburgKazhdan.ringKrullDim_add_le_of_det_ne_zero`: the bound of the dimension.
-/

open Matrix

namespace FurtherTheory.GinzburgKazhdan

/-- A ring that embeds in a normal domain as the common kernel of derivations is normal. -/
theorem isIntegrallyClosed_of_forall_eq_zero {k A B ι : Type*} [CommRing k] [CommRing A]
    [IsDomain A] [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Algebra k B] (i : A →+* B)
    (hi : Function.Injective i) (D : ι → Derivation k B B) (hD : ∀ j a, D j (i a) = 0)
    (hker : ∀ b, (∀ j, D j b = 0) → ∃ a, i a = b) : IsIntegrallyClosed A := by
  refine (isIntegrallyClosed_iff (FractionRing A)).2 fun {x} hx ↦ ?_
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have his0 : i s ≠ 0 := (map_ne_zero_iff i hi).2 hs0
  let f : FractionRing A →+* FractionRing B := IsFractionRing.map hi
  have hf : ∀ a, f (algebraMap A _ a) = algebraMap B _ (i a) := fun a ↦ IsLocalization.map_eq _ a
  obtain ⟨c, hc⟩ := (isIntegrallyClosed_iff (FractionRing B)).1 ‹_› (hx.map_of_comp_eq i f
    (RingHom.ext fun a ↦ (hf a).symm))
  have hcs : c * i s = i a := by
    apply IsFractionRing.injective B (FractionRing B)
    rw [map_mul, hc, map_div₀, hf, hf, div_mul_cancel₀]
    exact (map_ne_zero_iff _ (IsFractionRing.injective B (FractionRing B))).2 his0
  obtain ⟨a', rfl⟩ := hker c fun j ↦ by
    have h := congrArg (D j) hcs
    rw [Derivation.leibniz, hD, hD, smul_zero, zero_add, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left his0
  refine ⟨a', ?_⟩
  rw [← map_mul] at hcs
  rw [← hi hcs, map_mul, mul_div_cancel_right₀]
  exact (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 hs0

universe u

/-- If `m` derivations of an affine domain that are independent at the generic point kill a
subalgebra of finite type, the dimension of the subalgebra is smaller by at least `m`. -/
theorem ringKrullDim_add_le_of_det_ne_zero {k A B : Type u} [Field k] [CharZero k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] (i : A →ₐ[k] B) (hi : Function.Injective i) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (D : ι → Derivation k B B) (hD : ∀ j a, D j (i a) = 0) (b : ι → B)
    (hdet : (Matrix.of fun j l ↦ D j (b l)).det ≠ 0) :
    ringKrullDim A + Fintype.card ι ≤ ringKrullDim B := by
  obtain ⟨p, hp, hpA⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := A)
  obtain ⟨q, hq, hqB⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := B)
  have : FaithfulSMul k A := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  obtain ⟨κ, x, hx⟩ := exists_isTranscendenceBasis' k A
  have hκ : Cardinal.mk κ = p := hx.cardinalMk_eq_trdeg.trans hp
  have hxi : AlgebraicIndependent k (i ∘ x) := hx.1.map' hi
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset hxi.to_subtype_range
  have htq : Cardinal.mk t = q := ht.cardinalMk_eq_trdeg.trans hq
  have hsp : Cardinal.mk (Set.range (i ∘ x)) = p :=
    (Cardinal.mk_range_eq _ hxi.injective).trans hκ
  have : Finite t := Cardinal.lt_aleph0_iff_finite.1 (htq ▸ Cardinal.natCast_lt_aleph0)
  have htf : t.Finite := this
  have hsn : (Set.range (i ∘ x)).ncard = p := by
    rw [Set.ncard_def, Set.encard, ENat.card, hsp]
    simp
  have htn : t.ncard = q := by
    rw [Set.ncard_def, Set.encard, ENat.card, htq]
    simp
  have hdiff := Set.ncard_sdiff_add_ncard_of_subset hst htf
  rw [hsn, htn] at hdiff
  rw [hpA, hqB]
  suffices p + Fintype.card ι ≤ q by exact_mod_cast this
  by_contra! hlt
  let L := FractionRing B
  let r := t \ Set.range (i ∘ x)
  have := (htf.subset (Set.sdiff_subset (t := Set.range (i ∘ x)))).fintype
  let φ : (ι → L) →ₗ[L] r → L :=
    LinearMap.pi fun y ↦ Fintype.linearCombination L fun j ↦ algebraMap B L (D j y)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := φ) (by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      ← Nat.card_eq_fintype_card]
    change (t \ Set.range (i ∘ x)).ncard < Fintype.card ι
    omega))
  let d : Derivation k B L := ∑ j, c j • (Algebra.linearMap B L).compDer (D j)
  have hd : ∀ y, d y = ∑ j, c j * algebraMap B L (D j y) := fun y ↦ by
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  have : Algebra.IsAlgebraic (Algebra.adjoin k t) B := by
    rw [← Subtype.range_coe (s := t)]
    exact ht.isAlgebraic
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have h0 : d = 0 := d.eq_zero_of_isAlgebraic_adjoin t (fun y hy ↦ by
    rw [hd]
    by_cases hys : y ∈ Set.range (i ∘ x)
    · obtain ⟨a, rfl⟩ := hys
      simp [hD]
    · have := congrFun (LinearMap.mem_ker.1 hc) ⟨y, hy, hys⟩
      simpa [φ, Fintype.linearCombination_apply] using this) (IsFractionRing.injective B L)
  refine hc0 (eq_zero_of_vecMul_eq_zero
    (M := (Matrix.of fun j l ↦ D j (b l)).map (algebraMap B L)) ?_ (funext fun l ↦ ?_))
  · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff _ (IsFractionRing.injective B L)).2 hdet
  · simpa [vecMul, dotProduct, h0] using (hd (b l)).symm

end FurtherTheory.GinzburgKazhdan
