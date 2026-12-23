/-
The product of enhanced knot contact homology descends by the Leibniz rule.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LeibnizRelations
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.InducedMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LowestCounts

/-!
# The product descends

The Leibniz rule one degree above the lowest one says that the products with relations of the
modules are relations of the ring.

## Main results

* `KnotContact.LinkChoices.extendProduct_dB`,
  `KnotContact.LinkChoices.extendProduct_dC`: the products with relations of the modules.
* `KnotContact.LinkChoices.isWellDefined_of_leibniz`: the product descends.
-/

open MulOpposite
open scoped LaurentPolynomial

noncomputable section

namespace KnotContact

namespace DiscKind.Count

variable {X : Type} {𝒟 : DiscKind X X} {𝒟₀ : DiscKind (X × X) X} (C : 𝒟.Count) (P : 𝒟₀.Count)
  (a : X × X)

/-- The buildings with a disc on top at infinity, by that disc. -/
theorem leftValue_eq_sum {k : ∀ i : C.index a.1, Fin (𝒟.arity (C.disc i))}
    (hk : ∀ i, (k i : ℕ) + 1 = 𝒟.arity (C.disc i)) :
    leftValue C P a = ∑ i : C.toDiscCount.disc a.1, C.toDiscCount.coeff i •
      (MonoidAlgebra.of _ _ (C.toDiscCount.wordBefore i (k i)) *
        P.toDiscCount.value (𝒟.chord (C.disc i) (k i), a.2)) := by
  let := C.fintype
  let := P.fintype
  let e (x : Σ i : C.index a.1, P.index (𝒟.chord (C.disc i) (k i), a.2)) : LeftJoin C P a :=
    ⟨x.1, k x.1, x.2, hk x.1⟩
  have he : Function.Bijective e := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, j⟩ ⟨i', j'⟩ h
      cases h
      rfl
    · rintro ⟨i, l, j, hl⟩
      obtain rfl : l = k i := Fin.ext (by have := hk i; omega)
      exact ⟨⟨i, j⟩, rfl⟩
  rw [leftValue, ← finsum_comp _ he, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [DiscCount.value, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, smul_smul, ← map_mul]
  refine congrArg (· • _) ?_
  refine Eq.trans ?_ (smul_mul_smul_comm ..).symm
  rw [← LaurentPolynomial.T_add]
  rfl

/-- The buildings with a disc on top at the second positive puncture, by that disc. -/
theorem rightValue_eq_sum {k : ∀ i : C.index a.2, Fin (𝒟.arity (C.disc i))}
    (hk : ∀ i, (k i : ℕ) = 0) :
    rightValue C P a = ∑ i : C.toDiscCount.disc a.2, C.toDiscCount.coeff i •
      (P.toDiscCount.value (a.1, 𝒟.chord (C.disc i) (k i)) *
        MonoidAlgebra.of _ _ (C.toDiscCount.wordAfter i (k i))) := by
  let := C.fintype
  let := P.fintype
  let e (x : Σ i : C.index a.2, P.index (a.1, 𝒟.chord (C.disc i) (k i))) : RightJoin C P a :=
    ⟨x.1, k x.1, x.2, hk x.1⟩
  have he : Function.Bijective e := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, j⟩ ⟨i', j'⟩ h
      cases h
      rfl
    · rintro ⟨i, l, j, hl⟩
      obtain rfl : l = k i := Fin.ext (hl.trans (hk i).symm)
      exact ⟨⟨i, j⟩, rfl⟩
  rw [rightValue, ← finsum_comp _ he, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [DiscCount.value, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, smul_smul, ← map_mul]
  refine congrArg (· • _) ?_
  refine Eq.trans ?_ (smul_mul_smul_comm ..).symm
  rw [← LaurentPolynomial.T_add]
  rfl

end DiscKind.Count

namespace LinkChoices

variable {K : SpaceKnot} {D : LinkChoices K} {hD : D.HasFiniteCounts}
  {𝒞 : DiscKind (LinkChord K D.point) (LinkChord K D.point)}
  {𝒢 : DiscKind (LinkChord K D.point × LinkChord K D.point) (LinkChord K D.point)} {C : 𝒞.Count}
  {P : 𝒢.Count} (h : HasValues hD C.toDiscCount.value P.toDiscCount.value)
  (hC : C.HasPathWords (fun a => a.finish ∈ unitConormal K) (fun a => a.start ∈ unitConormal K)
    LinkChord.degree 1)

include h hC

/-- The product with a relation of the left module. -/
private theorem extendProduct_dB_eq (b : ToKnotChord K D.point 1) (c : FromKnotChord K D.point 1) :
    extendProduct (fun b c => toDegreeZero (product hD ⟨b.1, b.2.1⟩ ⟨c.1, c.2.1⟩)) (dB hD b)
      (Finsupp.single c 1) = lowestRing (DiscKind.Count.leftValue C P (b.1, c.1)) := by
  choose k b' hk hb hw _ using
    hC.exists_toKnot b.2.1.2 (D.notMem_unitConormal b.2.1.1) b.2.2
  let Λ := (Finsupp.liftAddHom fun b : ToKnotChord K D.point 0 =>
    AddMonoidHom.mulRight (toDegreeZero (product hD ⟨b.1, b.2.1⟩ ⟨c.1, c.2.1⟩))).comp lowestLeft
  have h1 : lowestLeft (C.toDiscCount.value b.1) = dB hD b := by
    rw [h.toKnot, ← one_mul (leftWords _), lowestLeft_mul_leftWords, map_one, one_smul]
  rw [DiscKind.Count.leftValue_eq_sum C P (b.1, c.1) hk, map_sum, ← h1]
  refine Eq.trans (b := Λ (C.toDiscCount.value b.1))
    (Finsupp.sum_congr fun b _ => by simp) ?_
  rw [hC.value_eq, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : LaurentPolynomial.eval₂ (.id ℤ) 1 (C.toDiscCount.coeff i) = C.sign i := by
    simp [DiscKind.Count.toDiscCount]
  have h3 : 𝒞.chord (C.disc i) (k i) = (b' i).1 := hb i
  rw [map_zsmul, lowestRing_smul, h2, map_mul lowestRing, h3,
    h.product ⟨_, (b' i).2.1⟩ ⟨_, c.2.1⟩, lowestRing_pureWords_eq_toDegreeZero]
  refine congrArg _ ?_
  change Finsupp.liftAddHom _ (lowestLeft _) = _
  rw [hw, map_mul, lowestLeft_mul_chordLetter, Finsupp.liftAddHom_apply_single]
  rfl

/-- The product with a relation of the right module. -/
private theorem extendProduct_dC_eq (b : ToKnotChord K D.point 0) (c : FromKnotChord K D.point 2) :
    extendProduct (fun b c => toDegreeZero (product hD ⟨b.1, b.2.1⟩ ⟨c.1, c.2.1⟩))
      (Finsupp.single b 1) (dC hD c) = lowestRing (DiscKind.Count.rightValue C P (b.1, c.1)) := by
  choose k c' hk hc hw _ using
    hC.exists_fromKnot (D.notMem_unitConormal c.2.1.2) c.2.1.1 c.2.2
  let Λ := (Finsupp.liftAddHom fun c : FromKnotChord K D.point 1 =>
    AddMonoidHom.mulLeft (toDegreeZero (product hD ⟨b.1, b.2.1⟩ ⟨c.1, c.2.1⟩))).comp lowestRight
  have h1 : lowestRight (C.toDiscCount.value c.1) = dC hD c := by
    rw [h.fromKnot, ← mul_one (rightWords _), lowestRight_rightWords_mul, map_one]
    exact Finsupp.ext fun _ => mul_one _
  rw [DiscKind.Count.rightValue_eq_sum C P (b.1, c.1) hk, map_sum, ← h1, extendProduct,
    Finsupp.sum_single_index (by simp)]
  refine Eq.trans (b := Λ (C.toDiscCount.value c.1))
    (Finsupp.sum_congr fun c _ => by simp) ?_
  rw [hC.value_eq, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : LaurentPolynomial.eval₂ (.id ℤ) 1 (C.toDiscCount.coeff i) = C.sign i := by
    simp [DiscKind.Count.toDiscCount]
  have h3 : 𝒞.chord (C.disc i) (k i) = (c' i).1 := hc i
  rw [map_zsmul, lowestRing_smul, h2, map_mul lowestRing, h3,
    h.product ⟨_, b.2.1⟩ ⟨_, (c' i).2.1⟩, lowestRing_pureWords_eq_toDegreeZero]
  refine congrArg _ ?_
  change Finsupp.liftAddHom _ (lowestRight _) = _
  rw [hw, map_mul, lowestRight_chordLetter_mul, Finsupp.liftAddHom_apply_single]
  rfl

/-- **The product with a relation of the left module**, by the Leibniz rule. -/
theorem extendProduct_dB {b : ToKnotChord K D.point 1} {c : FromKnotChord K D.point 1} {κ κ' : ℤˣ}
    (hleibniz : wordDer LinkChord.degree C.toDiscCount.value (P.toDiscCount.value (b.1, c.1)) +
      (κ : ℤ) • DiscKind.Count.leftValue C P (b.1, c.1) +
        (κ' : ℤ) • DiscKind.Count.rightValue C P (b.1, c.1) = 0) :
    extendProduct (fun b c => toDegreeZero (product hD ⟨b.1, b.2.1⟩ ⟨c.1, c.2.1⟩)) (dB hD b)
      (Finsupp.single c 1) = -(κ : ℤ) • lowestRing (wordDer LinkChord.degree C.toDiscCount.value
        (P.toDiscCount.value (b.1, c.1))) := by
  have h2 : IsEmpty (DiscKind.Count.RightJoin C P (b.1, c.1)) := by
    refine ⟨fun t => ?_⟩
    obtain ⟨k, -, h2, -⟩ := hC.exists_first (D.notMem_unitConormal c.2.1.2) c.2.1.1 t.top
    have h3 := (hC c.1 t.top).2.1
    rw [c.2.2, Nat.add_eq_right] at h3
    exact (LinkChord.degree_pos_of_notMem h2).ne'
      (Finset.sum_eq_zero_iff.1 h3 k (Finset.mem_univ k))
  rw [DiscKind.Count.rightValue, finsum_of_isEmpty, smul_zero, add_zero] at hleibniz
  rw [extendProduct_dB_eq h hC, eq_neg_of_add_eq_zero_left hleibniz, map_neg, map_zsmul,
    neg_smul_neg, smul_smul, Int.units_coe_mul_self, one_smul]

/-- **The product with a relation of the right module**, by the Leibniz rule. -/
theorem extendProduct_dC {b : ToKnotChord K D.point 0} {c : FromKnotChord K D.point 2} {κ κ' : ℤˣ}
    (hleibniz : wordDer LinkChord.degree C.toDiscCount.value (P.toDiscCount.value (b.1, c.1)) +
      (κ : ℤ) • DiscKind.Count.leftValue C P (b.1, c.1) +
        (κ' : ℤ) • DiscKind.Count.rightValue C P (b.1, c.1) = 0) :
    extendProduct (fun b c => toDegreeZero (product hD ⟨b.1, b.2.1⟩ ⟨c.1, c.2.1⟩))
      (Finsupp.single b 1) (dC hD c) = -(κ' : ℤ) • lowestRing (wordDer LinkChord.degree
        C.toDiscCount.value (P.toDiscCount.value (b.1, c.1))) := by
  have h2 : IsEmpty (DiscKind.Count.LeftJoin C P (b.1, c.1)) := by
    refine ⟨fun t => ?_⟩
    have h3 := (hC b.1 t.top).2.1
    rw [b.2.2] at h3
    omega
  rw [DiscKind.Count.leftValue, finsum_of_isEmpty, smul_zero, add_zero] at hleibniz
  rw [extendProduct_dC_eq h hC, eq_neg_of_add_eq_zero_left hleibniz, map_neg, map_zsmul,
    neg_smul_neg, smul_smul, Int.units_coe_mul_self, one_smul]

/-- **The product descends**, by the Leibniz rule. -/
theorem isWellDefined_of_leibniz
    (hleibniz : ∀ a : LinkChord K D.point × LinkChord K D.point, a.1.IsToKnot →
      a.2.IsFromKnot → a.1.degree + a.2.degree = 2 → ∃ κ κ' : ℤˣ,
        wordDer LinkChord.degree C.toDiscCount.value (P.toDiscCount.value a) +
          (κ : ℤ) • DiscKind.Count.leftValue C P a +
            (κ' : ℤ) • DiscKind.Count.rightValue C P a = 0) :
    D.IsWellDefined := by
  obtain ⟨μ, -, hμ⟩ := exists_isPairing_cokernel (dA := dA hD) (dB := dB hD) (dC := dC hD)
    (P := fun b c => toDegreeZero (product hD ⟨b.1, b.2.1⟩ ⟨c.1, c.2.1⟩))
    (fun b c => by
      obtain ⟨κ, κ', h1⟩ := hleibniz (b.1, c.1) b.2.1 c.2.1 (by rw [b.2.2, c.2.2])
      rw [extendProduct_dB h hC h1, map_zsmul, h.toCokernelRing_wordDer hC, smul_zero])
    fun b c => by
      obtain ⟨κ, κ', h1⟩ := hleibniz (b.1, c.1) b.2.1 c.2.1 (by rw [b.2.2, c.2.2])
      rw [extendProduct_dC h hC h1, map_zsmul, h.toCokernelRing_wordDer hC, smul_zero]
  refine ⟨hD, fun x₁ x₂ y₁ y₂ hx hy => ?_⟩
  rw [lowestProduct_eq_extendProduct, lowestProduct_eq_extendProduct, ← hμ, ← hμ, hx, hy]

end LinkChoices

end KnotContact

end
