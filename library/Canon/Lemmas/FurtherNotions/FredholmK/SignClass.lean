import Canon.Lemmas.BandInsulator.SystemRealize

/-!
# Classes of pairs of sign fields

Two sign fields of a band have a class in Karoubi's group. It is constant along paths, additive on
block sums, and zero if the fields agree.

## Main definitions

* `FurtherNotions.signClass`: the class.
-/

noncomputable section

open KTheory Matrix Bundle
open scoped unitInterval

namespace FurtherNotions

variable {τ : EquivariantTwist} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {B : BandFrame τ n} {B' : BandFrame τ m}

/-- The class in Karoubi's group of two sign fields of a band. -/
def signClass {A A' : τ.space → Matrix n n ℂ} (h : B.IsSign A) (h' : B.IsSign A') : KaroubiK τ :=
  KaroubiK.mk (B.triple h.odd h.sq h'.odd h'.sq)

/-- Equal sign fields have class zero. -/
lemma signClass_self {A : τ.space → Matrix n n ℂ} (h h' : B.IsSign A) : signClass h h' = 0 :=
  KaroubiK.mk_of_eq rfl

/-- Equal second fields give equal classes. -/
lemma signClass_congr {A A' A'' : τ.space → Matrix n n ℂ} (h : B.IsSign A) (h' : B.IsSign A')
    (h'' : B.IsSign A'') (e : A' = A'') : signClass h h' = signClass h h'' := by
  subst e
  rfl

/-- The class is constant along paths of the second field. -/
lemma signClass_path {A : τ.space → Matrix n n ℂ} (h : B.IsSign A)
    {F : I → τ.space → Matrix n n ℂ} (hc : Continuous fun p : I × τ.space => F p.1 p.2)
    (hF : ∀ t, B.IsSign (F t)) : signClass h (hF 0) = signClass h (hF 1) :=
  B.mk_triple_path hc (fun t => (hF t).odd) (fun t => (hF t).sq) h.odd h.sq

/-- The class of block sums. -/
lemma signClass_sum {A A' : τ.space → Matrix n n ℂ} {D D' : τ.space → Matrix m m ℂ}
    (h : B.IsSign A) (h' : B.IsSign A') (k : B'.IsSign D) (k' : B'.IsSign D') :
    signClass (h.sum k) (h'.sum k') = signClass h h' + signClass k k' :=
  KaroubiK.mk_of_isDirectSum ⟨_, B.isSumMap_sum B',
    B.gradation_sum_apply B' h.odd h.sq k.odd k.sq (h.sum k).odd (h.sum k).sq,
    B.gradation_sum_apply B' h'.odd h'.sq k'.odd k'.sq (h'.sum k').odd (h'.sum k').sq⟩

/-- The sign of a block sum of gapped fields. -/
lemma flatField_fromBlocks {a : τ.space → Matrix n n ℂ} {b : τ.space → Matrix m m ℂ}
    (ha : B.IsGapped a) (hb : B'.IsGapped b) :
    (B.sum B').flatField (fun x => fromBlocks (a x) 0 0 (b x)) =
      fun x => fromBlocks (B.flatField a x) 0 0 (B'.flatField b x) := by
  funext x
  have e : fromBlocks (a x) 0 0 (b x) + (1 - (B.sum B').P x) =
      fromBlocks (a x + (1 - B.P x)) 0 0 (b x + (1 - B'.P x)) := by
    rw [BandFrame.sum_P, ← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add,
      fromBlocks_add]
    simp [sub_eq_add_neg]
  rw [BandFrame.flatField, e,
    FreeFermion.flat_fromBlocks (ha.isHermitian_add x) (hb.isHermitian_add x), BandFrame.sum_P,
    fromBlocks_multiply]
  simp [BandFrame.flatField]

/-- A Hermitian odd field is gapped if it is injective on the band. -/
lemma isGapped_of_injective {A : τ.space → Matrix n n ℂ} (ho : B.IsOddField A)
    (hh : ∀ x, (A x).IsHermitian)
    (hi : ∀ x (z : n → ℂ), B.P x *ᵥ z = z → A x *ᵥ z = 0 → z = 0) : B.IsGapped A := by
  refine ⟨ho, hh, fun x => mulVec_injective_iff_isUnit.1 fun v w hvw => sub_eq_zero.1 ?_⟩
  have h0 : (A x + (1 - B.P x)) *ᵥ (v - w) = 0 := by
    rw [mulVec_sub, sub_eq_zero]
    exact hvw
  have hz : B.P x *ᵥ (v - w) = v - w := by
    have := congrArg ((1 - B.P x) *ᵥ ·) h0
    simp only [mulVec_mulVec, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, ho.proj_mul, B.idem, sub_self, zero_add, sub_zero, mulVec_zero] at this
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at this
    exact this.symm
  rw [add_mulVec, sub_mulVec, one_mulVec, hz, sub_self, add_zero] at h0
  exact hi x _ hz h0

end FurtherNotions

end
