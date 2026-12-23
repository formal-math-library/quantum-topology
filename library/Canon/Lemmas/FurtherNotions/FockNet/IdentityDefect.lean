/-
The identity defect of the Fock net and its vacuum sector.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.MiddleThird
import Canon.Lemmas.FurtherNotions.FockNet.Dualizable
import Canon.FieldTheoryResults.ConformalNets.Units

/-!
# The identity defect of the Fock net

Its algebras are not commutative and grow with the interval. So on a vacuum sector the elements of
one interval lie among those of another only if the first interval lies in the second, and some
element of an interval is not carried along by any automorphism.

## Main definitions

* `FurtherNotions.FockNet.finiteNet`: the Fock net as a finite conformal net.

## Main results

* `FurtherNotions.FockNet.subset_of_upper`, `FurtherNotions.FockNet.subset_of_lower`: the intervals of a
  vacuum sector.
* `FurtherNotions.FockNet.exists_not_intertwines`: an element no automorphism carries along.
-/

open ConformalNet VonNeumannAlgebra Set
open FieldTheoryResults.ConformalNets FurtherNotions.ConformalNets

noncomputable section

namespace FurtherNotions.FockNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval

/-- The Fock net as a finite conformal net. -/
def finiteNet : FiniteNet := ⟨net, isConformal, isFinite⟩

/-- The identity defect of the Fock net. -/
abbrev identity : BicolouredNet net net := BicolouredNet.identity net

/-- The identity of the Fock net is a defect. -/
theorem isDefect_identity : identity.IsDefect := isConformal.isDefect_identity

/-- An embedding that induces a surjection of the identity defect is onto. -/
theorem range_eq_of_surjective {I J : BiInterval} (f : Emb I J)
    (hf : Function.Surjective (identity.map f)) : f.toEmb.range = J.toInterval.carrier := by
  have h : f.oriented.range = J.oriented.carrier := by
    by_contra h
    exact not_surjective_map f.oriented h hf
  refine Subset.antisymm (by rintro _ ⟨t, rfl⟩; exact (f.toFun t).2) fun y hy => ?_
  obtain ⟨t, ht⟩ := h.ge (sign_mul_mem_oriented hy)
  refine ⟨I.ofOriented t, ?_⟩
  have h' := congrArg (J.sign * ·) ht
  exact (sign_mul_sign_mul J _).symm.trans (h'.trans (sign_mul_sign_mul J y))

/-- The algebras of the Fock net are not commutative. -/
theorem exists_mul_ne (I : Interval) : ∃ x y : Op I, x * y ≠ y * x := by
  by_contra! h
  obtain ⟨m, hm, hm'⟩ := exists_between I.lt
  refine not_surjective_map (Interval.Emb.incl (I := I.initial hm) (J := I) le_rfl hm'.le)
    (fun he => ?_) fun y => ?_
  · obtain ⟨t, ht⟩ := he.ge I.hi_mem
    exact (ht.symm.trans_le t.2.2).not_gt hm'
  · obtain ⟨c, hc⟩ := isFactor_iff_isFactorB.1 (isIrreducible I) y.1 y.2
      (mem_commutant_iff.2 fun g _ => h g y.1)
    refine ⟨c • 1, ?_⟩
    rw [map_smul, net.map_one]
    exact Subtype.ext hc.symm

/-- If every `b* b` is central, everything is. -/
theorem commute_of_star_mul_self {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
    (h : ∀ b x : R, Commute (star b * b) x) (z x : R) : Commute z x := by
  have hadd : ∀ w : R, Commute (w + star w) x := fun w => by
    have e : w + star w = star (1 + w) * (1 + w) - (1 + star w * w) := by
      rw [star_add, star_one]
      noncomm_ring
    rw [e]
    exact (h _ x).sub_left ((Commute.one_left x).add_left (h w x))
  have e : z = (1 / 2 : ℂ) • ((z + star z) +
      (-Complex.I) • (Complex.I • z + star (Complex.I • z))) := by
    rw [star_smul, Complex.star_def, Complex.conj_I]
    match_scalars
    · linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
    · linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I
  rw [e]
  exact (((hadd z).add_left ((hadd _).smul_left _)).smul_left _)

/-- If `b` carries a star map along, `b* b` is central. -/
theorem commute_of_intertwines {R : Type*} [Ring R] [StarRing R] {b : R} {ψ : R → R}
    (hψ : ∀ x, ψ (star x) = star (ψ x)) (h : ∀ x, b * x = ψ x * b) (x : R) :
    Commute (star b * b) x := by
  have h' : x * star b = star b * ψ x := star_injective <| by
    rw [star_mul, star_mul, star_star, h, hψ]
  show star b * b * x = x * (star b * b)
  rw [mul_assoc, h, ← mul_assoc, ← h', mul_assoc]

/-- Some `b* b` is not central. -/
theorem exists_not_commute (I : Interval) : ∃ b x : Op I, ¬ Commute (star b * b) x := by
  by_contra! h
  obtain ⟨x, y, hxy⟩ := exists_mul_ne I
  exact hxy (commute_of_star_mul_self h x y)

/-- **Some element of an interval is carried along by no automorphism.** -/
theorem exists_not_intertwines (I : BiInterval) : ∃ b : (identity.alg I).Elements,
    ∀ φ : NormalStarAlgHom (identity.alg I).alg (identity.alg I).alg, ∃ x, b * x ≠ φ x * b := by
  obtain ⟨b, x, hbx⟩ := exists_not_commute I.oriented
  refine ⟨⟨b, mem_allOperators b⟩, fun φ => ?_⟩
  by_contra! h
  exact hbx (congrArg Subtype.val (commute_of_intertwines (ψ := fun x => φ x)
    (fun x => map_star φ.toStarAlgHom x) h ⟨x, mem_allOperators x⟩).eq)

/-- **On a vacuum sector a smaller interval around the upper point has fewer elements.** -/
theorem subset_of_upper {V : Sector identity identity} (hV : V.IsVacuum) {I J : BiInterval}
    (hI : I.IsUpper) (hJ : J.IsUpper) (h : ∀ y, ∃ x, V.upper J hJ y = V.upper I hI x) :
    I.lo ≤ J.lo ∧ J.hi ≤ I.hi := by
  let K : BiInterval := ⟨⟨min I.lo J.lo, max I.hi J.hi,
    (min_le_left _ _).trans_lt (I.lt.trans_le (le_max_left _ _))⟩,
    (min_le_left _ _).trans_lt I.lo_neg, I.hi_pos.trans_le (le_max_left _ _), true⟩
  have hK : K.IsUpper := ⟨rfl, lt_min hI.2.1 hJ.2.1, max_lt hI.2.2 hJ.2.2⟩
  let f : Emb I K := Emb.incl (min_le_left _ _) (le_max_left _ _)
  let g : Emb J K := Emb.incl (min_le_right _ _) (le_max_right _ _)
  have hf : f.toEmb.range = Icc I.lo I.hi := Subtype.range_coe
  have hr := range_eq_of_surjective f <| map_surjective_of_cover isDefect_identity f g hI.1 (by
    rw [hf, show g.toEmb.range = Icc J.lo J.hi from Subtype.range_coe,
      Icc_union_Icc' (by linarith [I.hi_pos, J.lo_neg]) (by linarith [J.hi_pos, I.lo_neg])]
    rfl) fun y => by
    obtain ⟨x, hx⟩ := h y
    exact ⟨x, injective_upper_of_both hV isConformal isConformal isDefect_identity hK <|
      (V.upper_incl hI hK _ _ x).trans (hx.symm.trans (V.upper_incl hJ hK _ _ y).symm)⟩
  rw [hf] at hr
  have h₁ : K.lo ∈ Icc I.lo I.hi := hr ▸ K.toInterval.lo_mem
  have h₂ : K.hi ∈ Icc I.lo I.hi := hr ▸ K.toInterval.hi_mem
  exact ⟨h₁.1.trans (min_le_right _ _), (le_max_right _ _).trans h₂.2⟩

/-- **The same around the lower point.** -/
theorem subset_of_lower {V : Sector identity identity} (hV : V.IsVacuum) {I J : BiInterval}
    (hI : I.IsLower) (hJ : J.IsLower) (h : ∀ y, ∃ x, V.lower J hJ y = V.lower I hI x) :
    I.lo ≤ J.lo ∧ J.hi ≤ I.hi := by
  let K : BiInterval := ⟨⟨min I.lo J.lo, max I.hi J.hi,
    (min_le_left _ _).trans_lt (I.lt.trans_le (le_max_left _ _))⟩,
    (min_le_left _ _).trans_lt I.lo_neg, I.hi_pos.trans_le (le_max_left _ _), true⟩
  have hK : K.IsUpper := ⟨rfl, lt_min hI.2.1 hJ.2.1, max_lt hI.2.2 hJ.2.2⟩
  let f : Emb I K.reverse := Emb.incl (min_le_left _ _) (le_max_left _ _)
  let g : Emb J K.reverse := Emb.incl (min_le_right _ _) (le_max_right _ _)
  have hf : f.toEmb.range = Icc I.lo I.hi := Subtype.range_coe
  have hr := range_eq_of_surjective f <| map_surjective_of_cover isDefect_identity f g hI.1 (by
    rw [hf, show g.toEmb.range = Icc J.lo J.hi from Subtype.range_coe,
      Icc_union_Icc' (by linarith [I.hi_pos, J.lo_neg]) (by linarith [J.hi_pos, I.lo_neg])]
    rfl) fun y => by
    obtain ⟨x, hx⟩ := h y
    exact ⟨x, injective_lower hV isConformal isConformal isDefect_identity hK <|
      (V.lower_incl hI hK.isLower_reverse _ _ x).trans
        (hx.symm.trans (V.lower_incl hJ hK.isLower_reverse _ _ y).symm)⟩
  rw [hf] at hr
  have h₁ : K.lo ∈ Icc I.lo I.hi := hr ▸ K.toInterval.lo_mem
  have h₂ : K.hi ∈ Icc I.lo I.hi := hr ▸ K.toInterval.hi_mem
  exact ⟨h₁.1.trans (min_le_right _ _), (le_max_right _ _).trans h₂.2⟩

end FurtherNotions.FockNet

end
