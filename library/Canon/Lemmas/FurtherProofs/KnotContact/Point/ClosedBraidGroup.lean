/-
The group of a closed braid with its meridian and longitude.
-/
import Canon.KnotContact.Conormal
import Canon.Knot.AssociatedSphereLink
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Knot.PeripheralCommute
import Canon.Lemmas.Knot.PeripheralPairInvariance
import Canon.Lemmas.KnotContact.RepAugmentation

/-!
# The group of a closed braid

The group of a knot that closes a braid is presented by the Artin relators of each word of the
braid.  A generator is the inverse of the meridian, and the product of the conjugators along the
strands is the inverse of the longitude times a power of the meridian, the exponent sum of the word.

## Main results

* `KnotContact.exists_cordGroup`: the classes of the torus in the presentation.
-/

open scoped Manifold
open Multiplicative Braid Knot

namespace KnotContact

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The group of a closed braid, with its meridian and longitude in the presentation. -/
private theorem exists_presentation (hw : w ≠ []) {L : SpaceKnot} (hL : IsClosedBraid w L) :
    ∃ (x : L.toSphere.complement) (μ ℓ : FundamentalGroup L.toSphere.complement x)
      (E : PresentedGroup (Set.range (artinRelator w)) ≃*
        FundamentalGroup L.toSphere.complement x) (k : Fin n),
      IsPeripheralPair L.toSphere μ ℓ ∧ (∀ i j, (strandPerm w).SameCycle i j) ∧
      E (.of k) = μ⁻¹ ∧
      E (.mk _ ((List.range n).map fun i => strandConjugator w ((strandPerm w)^[i] k)).prod) =
        ℓ⁻¹ * μ ^ ((w.countP fun a => a.2 = false : ℤ) - w.countP fun a => a.2 = true) := by
  obtain ⟨f, hf⟩ := hL
  have hcyc : ∀ i j, (strandPerm w).SameCycle i j := fun i j => by
    obtain ⟨c, hc, -⟩ := hf.1 i
    obtain ⟨c', hc', -⟩ := hf.1 j
    rw [Subsingleton.elim c' c] at hc'
    exact hc.symm.trans hc'
  let k : Fin n := f 0
  obtain ⟨T, hz, ho, -⟩ := Tube.exists_isZeroFramed_preservesOrientation_sphere L.toSphere
    isOpen_univ (Set.subset_univ _)
  obtain ⟨E, hmer, hpush⟩ := hf.exists_mulEquiv_tube_zpow hw (T.basePoint 0)
  obtain ⟨q, b, e, j, hb, hμE, hPE⟩ := hpush T 0 k (hcyc _ _)
  have hpp : IsPeripheralPair L.toSphere _ _ := ⟨T, hz, ho, q, rfl, rfl⟩
  obtain ⟨χ, hχ, hχℓ⟩ := T.exists_monoidHom_meridian_parallel ho 0 q
  have hχμ := hχ 0 _ ⟨T, ho, q, rfl⟩
  rw [if_pos rfl] at hχμ
  have hc := commute_of_isPeripheralPair hpp
  set μ := FundamentalGroup.fundamentalGroupMulEquivOfPath q (T.meridianClass 0)
  set ℓ := FundamentalGroup.fundamentalGroupMulEquivOfPath q (T.parallelClass 0)
  have hχE : ∀ k, χ (E (.of k)) = (ofAdd 1)⁻¹ := fun k => by
    have h := hχ 0 _ (hmer 0 k (hcyc _ _))
    rwa [if_pos rfl, map_inv, inv_eq_iff_eq_inv] at h
  have he : e = -1 := by
    have h := hχE k
    rw [← hμE, map_zpow, hχμ, ← ofAdd_zsmul, ← ofAdd_neg] at h
    simpa using ofAdd.injective h
  have hEk : E (.of k) = μ⁻¹ := by rw [← hμE, he, zpow_neg_one]
  have hχE' : ∀ g, χ (E (.mk _ g)) =
      (FreeGroup.lift (fun _ : Fin n => ofAdd (1 : ℤ)) g)⁻¹ := fun g => by
    induction g using FreeGroup.induction_on with
    | C1 => rw [map_one, map_one, map_one, map_one, inv_one]
    | of k =>
      rw [FreeGroup.lift_apply_of]
      exact hχE k
    | inv_of k ih => rw [map_inv, map_inv, map_inv, map_inv, ih]
    | mul g h hg hh => rw [map_mul, map_mul, map_mul, map_mul, hg, hh, mul_inv]
  replace hχℓ : χ ℓ = 1 := by
    rw [← Abelianization.lift_apply_of χ, hpp.abelianization_of_eq_one, map_one]
  rw [minimalPeriod_eq_of_forall_sameCycle hcyc] at hb
  have hret : (strandPerm w)^[n] k = k :=
    (congrArg (fun N => (strandPerm w)^[N] k)
      (minimalPeriod_eq_of_forall_sameCycle hcyc k).symm).trans Function.iterate_minimalPeriod
  obtain ⟨i, hi⟩ := exists_zpow_mul_mk_prod_eq_of_iterate w
    (artinWordEquiv_of_eq_strandConjugator w) hret hb
  set P := ((List.range n).map fun i => strandConjugator w ((strandPerm w)^[i] k)).prod with hP
  change _ = PresentedGroup.of k ^ i * .mk _ P at hi
  have hEP : E (.mk _ P) = ℓ⁻¹ * μ ^ (i - j) := by
    rw [← inv_mul_eq_of_eq_mul hi, map_mul, map_inv, map_zpow, hEk, ← inv_inv (E (.mk _ b)), ← hPE,
      inv_zpow, inv_inv, mul_inv_rev, ← zpow_neg, ← mul_assoc, ← zpow_add, sub_eq_add_neg]
    exact (hc.inv_right.zpow_left _).eq
  refine ⟨_, μ, ℓ, E, k, hpp, hcyc, hEk, hEP.trans ?_⟩
  have h := congrArg (fun g => (χ g).toAdd) hEP
  simp only [hχE', map_mul, map_inv, map_zpow, hχμ, hχℓ, toAdd_mul, toAdd_inv, toAdd_zpow,
    toAdd_one, toAdd_ofAdd] at h
  rw [toAdd_lift_prod_strandConjugator hcyc] at h
  congr 2
  simpa using h.symm

/-- **The group of a closed braid**, its meridian and its longitude, in the presentation by a word
of the braid. -/
theorem exists_cordGroup (hw : w ≠ []) {K : SpaceKnot}
    (hK : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) K) :
    ∃ (x : K.associatedSphereLink.complement)
      (t : Multiplicative (ℤ × ℤ) →* FundamentalGroup K.associatedSphereLink.complement x)
      (E : PresentedGroup (Set.range (artinRelator w)) ≃*
        FundamentalGroup K.associatedSphereLink.complement x) (k : Fin n),
      IsPeripheralPair K.associatedSphereLink (t (ofAdd (0, -1))) (t (ofAdd (-1, 0))) ∧
      (∀ i j, (strandPerm w).SameCycle i j) ∧ E (.of k) = t (ofAdd (0, 1)) ∧
      E (.mk _ ((List.range n).map fun i => strandConjugator w ((strandPerm w)^[i] k)).prod) =
        t (ofAdd (1, (w.countP fun a => a.2 = true : ℤ) - w.countP fun a => a.2 = false)) := by
  obtain ⟨w', L', hw', hL', hLK⟩ := hK
  obtain ⟨L, hL, hLL'⟩ := hL'.exists_isotopic_of_mk_eq hw'
  obtain ⟨_, μ₀, ℓ₀, E, k, hp₀, hcyc, hk, hE⟩ := exists_presentation hw hL
  obtain ⟨T, hz, ho, -⟩ := Tube.exists_isZeroFramed_preservesOrientation_sphere
    K.associatedSphereLink isOpen_univ (Set.subset_univ _)
  have hp : IsPeripheralPair K.associatedSphereLink _ _ := ⟨T, hz, ho, .refl _, rfl, rfl⟩
  have hK : K.associatedSphereLink = K.toSphere := Link.eq_of_coe_apply_eq fun i s =>
    (Classical.choose_spec K.exists_sphere_apply_eq i s).trans (stereoInv_coe (K i s)).symm
  obtain ⟨e, hμ, hℓ⟩ := (hK ▸ (hLL'.symm.trans hLK).toSphere :
    L.toSphere.IsotopicB K.associatedSphereLink).exists_mulEquiv_of_isPeripheralPair hp₀ hp
  have hc := commute_of_isPeripheralPair hp
  set μ := FundamentalGroup.fundamentalGroupMulEquivOfPath (.refl _) (T.meridianClass 0)
  set ℓ := FundamentalGroup.fundamentalGroupMulEquivOfPath (.refl _) (T.parallelClass 0)
  let t : Multiplicative (ℤ × ℤ) →* FundamentalGroup K.associatedSphereLink.complement _ :=
    .mk' (fun a => ℓ ^ (-a.toAdd.1) * μ ^ (-a.toAdd.2)) fun a b => by
      rw [toAdd_mul, Prod.fst_add, Prod.snd_add, neg_add, neg_add, zpow_add, zpow_add]
      exact (hc.symm.zpow_zpow _ _).mul_mul_mul_comm _ _
  have ht : ∀ i j : ℤ, t (ofAdd (i, j)) = ℓ ^ (-i) * μ ^ (-j) := fun _ _ => rfl
  refine ⟨_, t, E.trans e, k, by simpa only [ht, neg_neg, neg_zero, zpow_zero, zpow_one, one_mul,
    mul_one] using hp, hcyc, ?_, ?_⟩
  · rw [ht, neg_zero, zpow_zero, one_mul, zpow_neg_one, ← hμ, ← map_inv, ← hk]
    rfl
  · refine (congrArg e hE).trans ?_
    rw [ht, map_mul, map_inv, map_zpow, hμ, hℓ, zpow_neg_one, neg_sub]

end KnotContact
