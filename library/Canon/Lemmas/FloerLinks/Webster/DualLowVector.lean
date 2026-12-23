import Canon.Lemmas.FloerLinks.Webster.CapCoherenceSequence
import Canon.Lemmas.FloerLinks.Webster.ColouringCompare
import Canon.Lemmas.FloerLinks.Webster.CupCapClass
import Canon.Lemmas.FloerLinks.Webster.WeightBasis
import Canon.Lemmas.FoamCategories.Webster.LongestWords
import Canon.QuantumGroup.LusztigRepDual

/-!
# The lowest vector of a dual colour

In the dual of the module of a colour the operators of the extremal sequence carry the highest
weight vector of the dual to a linear form that takes at the highest weight vector of the colour
the inverse of the factor `(-1) ^ 2ρ^∨(μ) q^(2⟨μ, ρ⟩)` of the shift of a cup.

## Main results

* `FloerLinks.Webster.contragredient_foldl_F`: the operators of a sequence on a linear form.
* `FloerLinks.Webster.lowVector_eq_of_isLongestWord`: every word gives the same lowest vector.
* `FloerLinks.Webster.cupFactor_mul_dual_lowVector`: the value at the highest weight vector.
-/

universe u

open scoped LaurentPolynomial

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] {C : CartanDatum I} {hC : C.IsFiniteType} {hN : C.IsNormalized}
  {q : ℤ[T;T⁻¹]ˣ}

/-- **The operators of an extremal sequence on a linear form** act as those of the sequence on
vectors, read from the other end, times a sign and a power of the parameter. -/
theorem contragredient_foldl_F
    (X : LusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q) :
    ∀ (u : List I) (x : I → ℤ),
      (∀ u' i v', u = u' ++ i :: v' → 0 ≤ C.weightWord u'.reverse x i) →
      ∀ (f : Module.Dual ℤ[T;T⁻¹] X.V) (z : X.V), z ∈ X.weight x →
        ((extremalSequence C u x).reverse.foldl (fun g e => RestrictedUq.contragredient X.ρ
            (RestrictedUq.F (ReductiveDatum.simplyConnected C hC hN).latticeDatum
              ℤ[T;T⁻¹] q e.1 e.2) g) f) z =
          ((-1) ^ ((extremalSequence C u x).map Prod.snd).sum *
            ((q⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
              ((extremalSequence C u x).map fun p => C.d p.1 * p.2).sum) *
          f ((extremalSequence C u x).foldl (fun y e => X.ρ
            (RestrictedUq.F (ReductiveDatum.simplyConnected C hC hN).latticeDatum
              ℤ[T;T⁻¹] q e.1 e.2) y) z)
  | [], x, _, f, z, _ => by simp [extremalSequence]
  | i :: u, x, hpos, f, z, hz => by
    have hxi : 0 ≤ x i := hpos [] i u rfl
    obtain ⟨m, hm⟩ : ∃ m : ℕ, x i = m := ⟨(x i).toNat, (Int.toNat_of_nonneg hxi).symm⟩
    have hmem : X.ρ (RestrictedUq.F (ReductiveDatum.simplyConnected C hC hN).latticeDatum
        ℤ[T;T⁻¹] q i m) z ∈ X.weight (C.simpleReflection i x) := by
      have h := X.F_mem i m x z hz
      have hx' : (x - m • (ReductiveDatum.simplyConnected C hC hN).root i) =
          C.simpleReflection i x := by
        funext l
        simp [CartanDatum.simpleReflection, CartanDatum.simpleRoot, hm,
          ReductiveDatum.simplyConnected]
      rwa [hx'] at h
    have hrefl : C.simpleReflection i x i = -(m : ℤ) := by
      simp [CartanDatum.simpleReflection, CartanDatum.simpleRoot, C.cartan_diag, hm]
      ring
    have ih := contragredient_foldl_F X u (C.simpleReflection i x) (fun u' j v' h => by
      have := hpos (i :: u') j v' (by rw [h]; rfl)
      rwa [List.reverse_cons, CartanDatum.weightWord_append, CartanDatum.weightWord_cons,
        CartanDatum.weightWord_nil] at this) f _ hmem
    rw [extremalSequence, hm, Int.toNat_natCast, List.reverse_cons, List.foldl_append,
      List.foldl_cons, List.foldl_nil, RestrictedUq.contragredient_apply_apply,
      RestrictedUq.antipodeHom_F, MulOpposite.unop_op, map_smul, map_mul, LinearMap.smul_apply,
      Module.End.mul_apply, X.K_pow_apply _ m hmem, smul_smul, map_smul, smul_eq_mul, ih,
      LusztigRep.zpow_latticeDatum_root]
    have hcoef : ((-1 : ℤ[T;T⁻¹]) ^ m * ((q ^ C.d i : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ (m * (m - 1))) *
        (((q ^ C.d i) ^ (C.simpleReflection i x i) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ m =
        (-1) ^ m * ((q⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ (C.d i * m) := by
      rw [mul_assoc, hrefl]
      congr 1
      simp only [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_mul,
        inv_zpow', ← zpow_add]
      congr 2
      rcases m with _ | m
      · simp
      · push_cast
        ring
    simp only [List.map_cons, List.sum_cons, List.foldl_cons, pow_add,
      show (ReductiveDatum.simplyConnected C hC hN).cartan.d i = C.d i from rfl,
      show (ReductiveDatum.simplyConnected C hC hN).coroot i (C.simpleReflection i x) =
        C.simpleReflection i x i from rfl]
    linear_combination ((-1 : ℤ[T;T⁻¹]) ^ ((extremalSequence C u (C.simpleReflection i x)).map
        Prod.snd).sum * ((q⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          ((extremalSequence C u (C.simpleReflection i x)).map fun p => C.d p.1 * p.2).sum *
        f ((extremalSequence C u (C.simpleReflection i x)).foldl (fun y e => X.ρ
          (RestrictedUq.F (ReductiveDatum.simplyConnected C hC hN).latticeDatum
            ℤ[T;T⁻¹] q e.1 e.2) y) (X.ρ (RestrictedUq.F
          (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] q i m) z))) * hcoef

variable [DecidableEq I] {w : List I} {S : STData C hC hN w} (col : Colouring C hC hN S.q w)

/-- Every reduced word of the longest element gives the lowest vector of a colour. -/
theorem lowVector_eq_of_isLongestWord {w' : List I} (hw' : C.IsLongestWord w') (μ : I → ℕ) :
    lowVector w' (col.obj μ).obj μ (col.vec μ) = lowVector w (col.obj μ).obj μ (col.vec μ) := by
  obtain ⟨N, e, deg, top, low, he, hspan, htop, hlow⟩ := exists_weightBasis C μ hC S.longest
  obtain ⟨f, hfv, hfρ, -, hflow, -⟩ :=
    exists_linearEquiv_colouring S col μ e deg he hspan htop hlow
  refine f.injective (Eq.trans ?_ hflow.symm)
  let G := ReductiveDatum.simplyConnected C hC hN
  have hom : ∀ (L : List (I × ℕ)) (z : (col.obj μ).obj.V),
      f (L.foldl (fun x p => (col.obj μ).obj.ρ
          (RestrictedUq.F G.latticeDatum ℤ[T;T⁻¹] S.q p.1 p.2) x) z) =
        L.foldl (fun x p => weylRep G μ (fun i => (μ i : ℤ)) (fun _ => rfl) e deg he hspan
          ℤ[T;T⁻¹] S.q (RestrictedUq.F G.latticeDatum ℤ[T;T⁻¹] S.q p.1 p.2) x) (f z) := by
    intro L
    induction L with
    | nil => exact fun z => rfl
    | cons p L ih =>
      intro z
      rw [List.foldl_cons, List.foldl_cons, ih, hfρ (RestrictedUq.F G.latticeDatum _ S.q p.1 p.2)]
  rw [lowVector, hom]
  have hwY : specVec G μ e ℤ[T;T⁻¹] S.q
      (IntegrableModule.RootForm.vector C μ) = Pi.single top 1 := by
    rw [← htop]
    exact specVec_basis G μ e _ S.q top
  rw [hfv, ← hwY]
  refine (foldl_F_specVec G μ (fun i => (μ i : ℤ))
    (fun _ => rfl) e deg he hspan ℤ[T;T⁻¹] S.q [] w').trans ?_
  rw [List.nil_append]
  exact (congrArg (specVec G μ e ℤ[T;T⁻¹] S.q)
    ((IntegrableModule.RootForm.extremalVector_eq_of_isLongestWord C μ hC
      (CartanDatum.IsLongestWord.reverse C hw')
      (CartanDatum.IsLongestWord.reverse C S.longest)).trans hlow.symm)).trans
    (specVec_basis G μ e _ S.q low)

include S in
/-- The factor of the shift of a cup, for the image of `q`. -/
theorem cupFactor_eq {D : ℕ} (hD : (D : ℤ) = C.index) (μ : I → ℕ) :
    cupFactor C D w μ = (-1) ^ twoRhoCheck C w μ *
      ((S.q ^ KLR.CupCap.twoRho C w μ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := by
  have hq : (S.q : ℤ[T;T⁻¹]) = LaurentPolynomial.T (D : ℤ) := by
    rw [← S.datum.qRoot_zpow, S.denom_eq, ← hD, zpow_natCast, Units.val_pow_eq_pow_val,
      S.qRoot_eq, LaurentPolynomial.T_pow, mul_one]
  rw [cupFactor, Units.val_pow_eq_pow_val, hq, LaurentPolynomial.T_pow]
  congr 1
  · rw [Int.coe_negOnePow_natCast]
    push_cast
    rfl
  · congr 1
    ring

/-- **The lowest vector of a dual colour at the highest weight vector** is the inverse of the
factor of the shift of a cup. -/
theorem cupFactor_mul_dual_lowVector {D : ℕ} (hD : (D : ℤ) = C.index) (μ : I → ℕ) :
    letI := (col.obj μ).property.1
    cupFactor C D w μ * Module.Dual.eval ℤ[T;T⁻¹] (col.obj μ).obj.V (col.vec μ)
      (lowVector w (col.obj μ).obj.dual (dualWeight C w μ) (col.dualVec μ)) = 1 := by
  let _ := (col.obj μ).property.1
  have hrev := CartanDatum.IsLongestWord.reverse C S.longest
  have hseq : extremalSequence C w (fun j => (dualWeight C w μ j : ℤ)) =
      (extremalSequence C w.reverse fun j => (μ j : ℤ)).reverse := by
    rw [← extremalSequence_reverse, List.reverse_reverse]
    congr 1
    funext j
    rw [natCast_dualWeight C S.longest, Pi.neg_apply,
      weightWord_eq_of_isLongestWord C S.longest hrev]
  have hpos : ∀ u' i v', w.reverse = u' ++ i :: v' →
      0 ≤ C.weightWord u'.reverse (fun j => (μ j : ℤ)) i := fun u' i v' h => by
    have hr : C.IsReducedWord (i :: u'.reverse) := by
      have h1 : C.IsReducedWord (u' ++ [i] ++ v') := by
        rw [List.append_assoc, List.singleton_append, ← h]
        exact hrev.1
      simpa using (h1.of_append_left C).reverse C
    have := (IntegrableModule.RootForm.extremalVector_cons C μ hC hr).2.1
    rwa [IntegrableModule.RootForm.extremalWeight_eq_foldr] at this
  have hvalue : Module.Dual.eval ℤ[T;T⁻¹] (col.obj μ).obj.V (col.vec μ)
      (lowVector w (col.obj μ).obj.dual (dualWeight C w μ) (col.dualVec μ)) =
      (-1) ^ twoRhoCheck C w.reverse μ *
        ((S.q⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ KLR.CupCap.twoRho C w.reverse μ *
        col.dualVec μ (lowVector w.reverse (col.obj μ).obj μ (col.vec μ)) := by
    unfold lowVector
    rw [hseq]
    exact contragredient_foldl_F (col.obj μ).obj w.reverse _ hpos (col.dualVec μ) (col.vec μ)
      (col.vec_mem μ)
  rw [hvalue, lowVector_eq_of_isLongestWord col hrev, col.dualVec_lowVector, mul_one,
    twoRhoCheck_eq_card_content, twoRho_eq_sum_content, content_eq_of_isLongestWord C hrev S.longest,
    ← twoRhoCheck_eq_card_content, ← twoRho_eq_sum_content, cupFactor_eq (S := S) hD,
    Units.val_pow_eq_pow_val, mul_mul_mul_comm, ← mul_pow, ← mul_pow, neg_mul_neg, mul_one,
    one_pow, one_mul, Units.mul_inv, one_pow]

end FloerLinks.Webster

end
