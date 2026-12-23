import Canon.Lemmas.FurtherTheory.Webster.CapVectors
import Canon.Lemmas.KhovanovStudies.WebsterCapPassing.RedCrossing

/-!
# The basis of a cap with one strand besides it

For `𝔰𝔩₂`, the red labels `2`, `1`, `1` and a cap at the last two of them, with one black strand
besides that of the cap, the bimodule of the coevaluation is free of rank four over the dual
numbers, the dot on the strand above the cap being the infinitesimal: an element of
`T^λ ⊗ T^{λ⁺}` kills the generator exactly when its matrix kills the sum of the first two vectors.

## Main results

* `FurtherTheory.WebsterCapBasis.exists_combination`: four diagrams below the cap span.
* `FurtherTheory.WebsterCapBasis.eval_shuffles`: they take the generator to the unit vectors.
* `FurtherTheory.WebsterCapBasis.mem_span_capKilled_iff`: the elements that are killed.
-/

universe v

namespace FurtherTheory.WebsterCapBasis

open KLR KLR.CupCap QuantumGroup FoamCat.Webster KhovanovStudies KhovanovStudies.WebsterCapPassing
open FloerLinks.Webster.InsertDescent
open KhovanovStudies.WebsterCapPassing.RedCrossing (tensor_tmul_mul)
open StendhalTriple (onePos)
open scoped TensorProduct

variable {k : Type v} [Field k] (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k) (D : ℕ)

/-- The algebra above the cap. -/
abbrev Above : Type v :=
  TensorProductAlgebra Q (ends ∘ gapSkip (1 : Fin 2)) ({0} : Multiset (Fin 1))

/-- The algebra below it. -/
abbrev Below : Type v := TensorProductAlgebra Q ends below

/-- Above the cap one arrangement is not violated. -/
theorem idem_above (s : StendhalTriple (ends ∘ gapSkip (1 : Fin 2)) ({0} : Multiset (Fin 1))) :
    (TensorProductAlgebra.idem Q _ s : Above Q) = if (s.kappa 0 : ℕ) = 0 then 1 else 0 := by
  have hv : ∀ t : StendhalTriple (ends ∘ gapSkip (1 : Fin 2)) ({0} : Multiset (Fin 1)),
      (t.kappa 0 : ℕ) ≠ 0 → TensorProductAlgebra.idem Q _ t = 0 := fun t ht =>
    TensorProductAlgebra.idem_eq_zero_of_isViolated Q _ ⟨⟨0, by simp⟩, fun m => by
      obtain rfl := Subsingleton.elim m 0
      exact Nat.pos_of_ne_zero ht⟩
  split_ifs with h
  · rw [← TensorProductAlgebra.sum_idem Q]
    refine (Finset.sum_eq_single_of_mem s (Finset.mem_univ s) fun t _ hts => hv t fun ht => hts
      (StendhalTriple.ext (Subtype.ext (funext fun a => Subsingleton.elim _ _))
        (OrderHom.ext _ _ (funext fun m => Fin.ext ?_)))).symm
    obtain rfl := Subsingleton.elim m 0
    exact ht.trans h.symm
  · exact hv s h

/-- The dot on the strand above the cap. -/
noncomputable def outerDot : Above Q :=
  TensorProductAlgebra.mk Q _ (StendhalAlgebra.dot Q _ ⟨0, by simp⟩ (onePos _ 0 1))

/-- Its square is zero, as the red strand has weight two. -/
theorem outerDot_mul_self : outerDot Q * outerDot Q = 0 := by
  have hs : (onePos (ends ∘ gapSkip (1 : Fin 2)) (0 : Fin 1) 1).Step (0 : Fin 1) (onePos _ 0 0) :=
    StendhalTriple.onePos_step Nat.one_pos
  have h := TensorProductAlgebra.mk_dot_pow_mul_idem_eq_zero Q (ends ∘ gapSkip (1 : Fin 2)) hs
    ((StendhalTriple.onePos_isViolated_iff (Nat.zero_le _)).2 rfl)
  rw [map_mul, TensorProductAlgebra.mk_idem, idem_above,
    if_pos (show ((onePos (ends ∘ gapSkip (1 : Fin 2)) (0 : Fin 1) 1).kappa 0 : ℕ) = 0 by
      rw [StendhalTriple.onePos_kappa]; rfl), mul_one, map_pow] at h
  exact (pow_two _).symm.trans h

/-- The dual numbers act above the cap. -/
noncomputable def dual : DualNumber k →ₐ[k] Above Q :=
  DualNumber.lift ⟨(Algebra.ofId k _, outerDot Q), outerDot_mul_self Q,
    fun r => (Algebra.commutes r (outerDot Q)).symm⟩

/-- They are the whole algebra. -/
theorem dual_topScalar (a : Above Q) :
    dual Q (topScalar Q DualNumber.eps DualNumber.eps_mul_eps a) = a := by
  refine DFunLike.congr_fun (?_ : (dual Q).comp
    (topScalar Q DualNumber.eps DualNumber.eps_mul_eps) = AlgHom.id k (Above Q)) a
  refine TensorProductAlgebra.hom_ext Q _ (RingQuot.ringQuot_ext' _ _ _
    (FreeAlgebra.hom_ext (funext fun g => ?_)))
  refine (congrArg (dual Q) (topScalar_gen Q DualNumber.eps_mul_eps g)).trans ?_
  rcases g with s | ⟨b, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · refine Eq.trans ?_ (idem_above Q s).symm
    show dual Q (if (s.kappa 0 : ℕ) = 0 then 1 else 0) = _
    split_ifs
    exacts [map_one _, map_zero _]
  · show dual Q (if (s.kappa 0 : ℕ) = 0 then DualNumber.eps else 0) =
      TensorProductAlgebra.mk Q _ (StendhalAlgebra.dot Q _ b s)
    split_ifs with h
    · have hs : s = onePos _ 0 1 := by
        rw [s.eq_onePos]
        exact congrArg _ (le_antisymm s.pos_le ((s.kappa_eq_zero_iff 0).1 h))
      subst hs
      exact (DualNumber.lift_apply_eps _).trans (congrArg (fun b =>
        TensorProductAlgebra.mk Q _ (StendhalAlgebra.dot Q _ b (onePos _ 0 1)))
        (Subsingleton.elim (α := Fin 1) _ b))
    · rw [map_zero, ← StendhalAlgebra.dot_mul_idem, map_mul, TensorProductAlgebra.mk_idem,
        idem_above, if_neg h, mul_zero]
  · exact a.elim0
  · show dual Q 0 = TensorProductAlgebra.mk Q _ (StendhalAlgebra.up Q _ h)
    obtain rfl := Subsingleton.elim m 0
    have ht : (t.kappa 0 : ℕ) ≠ 0 := fun e => Nat.succ_ne_zero _ (h.2.1.symm.trans e)
    rw [map_zero, ← StendhalAlgebra.idem_mul_up, map_mul, TensorProductAlgebra.mk_idem,
      idem_above, if_neg ht, zero_mul]
  · show dual Q 0 = TensorProductAlgebra.mk Q _ (StendhalAlgebra.down Q _ h)
    obtain rfl := Subsingleton.elim m 0
    have ht : (t.kappa 0 : ℕ) ≠ 0 := fun e => Nat.succ_ne_zero _ (h.2.1.symm.trans e)
    rw [map_zero, ← StendhalAlgebra.down_mul_idem, map_mul, TensorProductAlgebra.mk_idem,
      idem_above, if_neg ht, mul_zero]

/-- The dual numbers are the scalars of the diagrams above the cap. -/
theorem topScalar_dual (c : DualNumber k) :
    topScalar Q DualNumber.eps DualNumber.eps_mul_eps (dual Q c) = c := by
  refine DFunLike.congr_fun (DualNumber.algHom_ext ?_ : (topScalar Q DualNumber.eps
    DualNumber.eps_mul_eps).comp (dual Q) = AlgHom.id k (DualNumber k)) c
  refine (congrArg (topScalar Q DualNumber.eps DualNumber.eps_mul_eps)
    (DualNumber.lift_apply_eps _)).trans ((topScalar_gen Q DualNumber.eps_mul_eps _).trans ?_)
  show (if ((onePos (ends ∘ gapSkip (1 : Fin 2)) (0 : Fin 1) 1).kappa 0 : ℕ) = 0 then
    DualNumber.eps else 0) = (DualNumber.eps : DualNumber k)
  rw [StendhalTriple.onePos_kappa]
  rfl

/-- The black strands that leave the maximum. -/
abbrev boxStrands : Multiset (Fin 1) := capContent (CartanDatum.typeA 1) [0] ends (1 : Fin 2)

/-- The arrangement of the strand of the cap between its two ends. -/
def middle : StendhalTriple (capPair ends (1 : Fin 2)) boxStrands :=
  ⟨⟨fun _ => 0, by decide⟩, ⟨![0, Fin.last _], Fin.monotone_iff_le_succ.2 fun a => by
    obtain rfl := Subsingleton.elim a 0; exact Fin.zero_le _⟩⟩

/-- The maximum with `p` strands on its left. -/
def capPlace (p : Fin 2) : CapPlace ends (1 : Fin 2) ({0} : Multiset (Fin 1)) :=
  ⟨(onePos (ends ∘ gapSkip (1 : Fin 2)) 0 1, ⟨p, by have := p.isLt; simp; omega⟩), fun m =>
    ⟨fun _ => Fin.le_def.2 ((le_of_eq ((StendhalTriple.onePos_kappa 1 m).trans
      (if_pos (by have := m.isLt; omega)))).trans (Nat.zero_le _)),
    fun h => absurd h (by simp)⟩⟩

/-- The places of the arrangement below it. -/
theorem hasPlaces_capPlace (p : Fin 2) :
    HasPlaces (insertTriple (capPlace p) middle) p (p + 1) := by
  refine (hasPlaces_insertTriple (capPlace p) middle _ _).2 ⟨?_, rfl, rfl⟩
  exact (StendhalTriple.onePos_kappa 1 0).trans rfl

/-- The idempotent of the cap is that of this arrangement. -/
theorem capIdem_eq (x : CapPlace ends (1 : Fin 2) ({0} : Multiset (Fin 1))) :
    capIdem (CartanDatum.typeA 1) Q [0] x =
      TensorProductAlgebra.idem Q ends (insertTriple x middle) := by
  let S := {s : StendhalTriple (capPair ends (1 : Fin 2)) boxStrands //
    (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card boxStrands}
  let s₀ : S := ⟨middle, rfl, rfl⟩
  have : Subsingleton S := ⟨fun s t => Subtype.ext
    (StendhalTriple.ext (Subtype.ext (funext fun a => Subsingleton.elim _ _))
      (OrderHom.ext _ _ (funext fun m => Fin.ext (by
        fin_cases m
        exacts [s.2.1.trans t.2.1.symm, s.2.2.trans t.2.2.symm]))))⟩
  rw [capIdem, finsum_eq_single _ s₀ fun s hs => absurd (Subsingleton.elim s s₀) hs]

/-- The element of a diagram below one of the two maxima. -/
theorem capTensor_capPlace (a : Above Q) (p : Fin 2) (z : Below Q) :
    capTensor (CartanDatum.typeA 1) Q [0] a (capPlace p) z =
      a ⊗ₜ[k] (TensorProductAlgebra.flip Q ends z *
        TensorProductAlgebra.idem Q ends (insertTriple (capPlace p) middle)) := by
  have h : ((capPlace p).triple.kappa 0 : ℕ) = 0 := (StendhalTriple.onePos_kappa 1 0).trans rfl
  rw [capTensor, idem_above, if_pos h, mul_one, TensorProductAlgebra.flip_mul, capIdem_eq,
    TensorProductAlgebra.flip_idem]

variable [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)]

/-- The relations of the box are the kernel of its character. -/
theorem mem_span_killed {y : TensorProductAlgebra Q (fundamentalEnds (I := Fin 1))
      ({0} : Multiset (Fin 1))}
    (hy : fundamentalCharacter (CartanDatum.typeA 1) D (0 : Fin 1) Q y = 0) :
    (show Block (CartanDatum.typeA 1) Q [0] (ends (1 : Fin 2).castSucc) (ends (1 : Fin 2).succ)
      from y) ∈ Submodule.span
      (Block (CartanDatum.typeA 1) Q [0] (ends (1 : Fin 2).castSucc) (ends (1 : Fin 2).succ))
      (killed (CartanDatum.typeA 1) Q D [0] (ends (1 : Fin 2).castSucc) (ends (1 : Fin 2).succ) :
        Set (Block (CartanDatum.typeA 1) Q [0] (ends (1 : Fin 2).castSucc)
          (ends (1 : Fin 2).succ))) := by
  have h := (middleValue_eq_iff (C := CartanDatum.typeA 1) (Q := Q) (D := D)
    (lam := fundamentalEnds) (i := (0 : Fin 1)) rfl le_rfl).1 hy
  rw [zero_smul, sub_zero] at h
  have hb := boxIdem_singleton (CartanDatum.typeA 1) (0 : Fin 1) Q (fun _ => 1)
  refine Submodule.span_mono (R := TensorProductAlgebra Q (fundamentalEnds (I := Fin 1))
    ({0} : Multiset (Fin 1))) (M := TensorProductAlgebra Q (fundamentalEnds (I := Fin 1))
    ({0} : Multiset (Fin 1))) (t := killed (CartanDatum.typeA 1) Q D [0]
      (ends (1 : Fin 2).castSucc) (ends (1 : Fin 2).succ)) ?_ h
  rintro z (rfl | ⟨n, y, hy, rfl⟩)
  · exact Or.inl (congrArg (fun e : TensorProductAlgebra Q (fundamentalEnds (I := Fin 1))
      ({0} : Multiset (Fin 1)) => 1 - e) hb.symm)
  · refine Or.inr ⟨onePos _ 0 2, ?_, n, y, hy, congrArg (fun e : TensorProductAlgebra Q
      (fundamentalEnds (I := Fin 1)) ({0} : Multiset (Fin 1)) =>
        TensorProductAlgebra.idem Q fundamentalEnds (onePos _ 0 2) *
          (show TensorProductAlgebra Q (fundamentalEnds (I := Fin 1)) ({0} : Multiset (Fin 1))
            from y) * e) hb.symm⟩
    exact Nat.one_pos

/-- The left ideal of the relations. -/
abbrev relations : Submodule (Above Q ⊗[k] Below Q) (Above Q ⊗[k] Below Q) :=
  Submodule.span _ {z | IsCapRelation (CartanDatum.typeA 1) Q D [0] (lamPlus := ends)
    (j := (1 : Fin 2)) (ν := ({0} : Multiset (Fin 1))) z}

/-- Below a maximum the diagrams in the kernel of the character of the box are killed. -/
theorem box_mem (p : Fin 2) {y : StendhalAlgebra.Gen (capPair ends (1 : Fin 2)) boxStrands}
    (hy : boxCharacter Q D (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _
      (FreeAlgebra.ι k y))) = 0) :
    (1 : Above Q) ⊗ₜ[k] (TensorProductAlgebra.flip Q ends (TensorProductAlgebra.mk Q ends
        (StendhalAlgebra.mk Q ends (FreeAlgebra.ι k (frameGen (capPlace p) y)))) *
      TensorProductAlgebra.idem Q ends (insertTriple (capPlace p) middle)) ∈ relations Q D := by
  have h := IsCapRelation.box (C := CartanDatum.typeA 1) (Q := Q) (D := D) (w := [0])
    (lamPlus := ends) (j := (1 : Fin 2)) (capPlace p) (FreeAlgebra.ι k y)
    (mem_span_killed Q D ((fundamentalCharacter_flip (CartanDatum.typeA 1) D (0 : Fin 1) Q _).trans
      hy))
  rw [capTensor_capPlace, insertDiagram, FreeAlgebra.lift_ι_apply, (insertGen_eq Q _ y).1,
    frameValue, AlgHom.comp_apply, frameMap, FreeAlgebra.lift_ι_apply] at h
  exact Submodule.subset_span h

/-- The strand of the cap does not leave it to the left. -/
theorem up_mem (p : Fin 2) {t : StendhalTriple ends below}
    (h : (insertTriple (capPlace p) middle).Step (1 : Fin 3) t) :
    (1 : Above Q) ⊗ₜ[k] TensorProductAlgebra.mk Q ends (StendhalAlgebra.up Q ends h) ∈
      relations Q D := by
  let t₀ : StendhalTriple (capPair ends (1 : Fin 2)) boxStrands :=
    ⟨middle.seq, ⟨fun _ => Fin.last _, fun _ _ _ => le_rfl⟩⟩
  have h₀ : middle.Step (0 : Fin 2) t₀ := ⟨rfl, rfl, fun m hm => by
    obtain rfl : m = 1 := by omega
    rfl⟩
  obtain rfl : insertTriple (capPlace p) t₀ = t := (step (capPlace p) h₀).unique h
  have key := box_mem Q D p (y := Sum3.in₂ (Sum3.in₂ ⟨(0, middle, t₀), h₀⟩))
    ((middleCharacter_gen (C := CartanDatum.typeA 1) (Q := Q) (D := D) (lam := fundamentalEnds)
      (i := (0 : Fin 1)) rfl le_rfl rfl).2 h₀).2
  have e : TensorProductAlgebra.flip Q ends (TensorProductAlgebra.mk Q ends
      (StendhalAlgebra.down Q ends (step (capPlace p) h₀))) *
        TensorProductAlgebra.idem Q ends (insertTriple (capPlace p) middle) =
      TensorProductAlgebra.mk Q ends (StendhalAlgebra.up Q ends (step (capPlace p) h₀)) := by
    rw [TensorProductAlgebra.flip_mk, StendhalAlgebra.flip_down, TensorProductAlgebra.idem,
      ← map_mul, StendhalAlgebra.up_mul_idem]
  exact (congrArg (fun z => (1 : Above Q) ⊗ₜ[k] z ∈ relations Q D) e).mp key

/-- The strand of the cap does not leave it to the right. -/
theorem down_mem (p : Fin 2) {t : StendhalTriple ends below}
    (h : t.Step (2 : Fin 3) (insertTriple (capPlace p) middle)) :
    (1 : Above Q) ⊗ₜ[k] TensorProductAlgebra.mk Q ends (StendhalAlgebra.down Q ends h) ∈
      relations Q D := by
  let t₀ : StendhalTriple (capPair ends (1 : Fin 2)) boxStrands :=
    ⟨middle.seq, ⟨fun _ => 0, fun _ _ _ => le_rfl⟩⟩
  have h₀ : t₀.Step (1 : Fin 2) middle := ⟨rfl, rfl, fun m hm => by
    obtain rfl : m = 0 := by omega
    rfl⟩
  obtain rfl : insertTriple (capPlace p) t₀ = t := (step (capPlace p) h₀).unique_left h
  have key := box_mem Q D p (y := Sum3.in₂ (Sum3.in₁ ⟨(1, t₀, middle), h₀⟩))
    ((middleCharacter_gen (C := CartanDatum.typeA 1) (Q := Q) (D := D) (lam := fundamentalEnds)
      (i := (0 : Fin 1)) rfl le_rfl rfl).2 h₀).1
  have e : TensorProductAlgebra.flip Q ends (TensorProductAlgebra.mk Q ends
      (StendhalAlgebra.up Q ends (step (capPlace p) h₀))) *
        TensorProductAlgebra.idem Q ends (insertTriple (capPlace p) middle) =
      TensorProductAlgebra.mk Q ends (StendhalAlgebra.down Q ends (step (capPlace p) h₀)) := by
    rw [TensorProductAlgebra.flip_mk, StendhalAlgebra.flip_up, TensorProductAlgebra.idem,
      ← map_mul, StendhalAlgebra.down_mul_idem]
  exact (congrArg (fun z => (1 : Above Q) ⊗ₜ[k] z ∈ relations Q D) e).mp key

/-- The dots below a maximum: on the strand of the cap they are zero, on the other strand they
are the dot above. -/
theorem dot_mem (p : Fin 2) (b : Fin (Multiset.card below)) :
    (if (b : ℕ) = p then 0 else (outerDot Q ⊗ₜ[k]
        TensorProductAlgebra.idem Q ends (insertTriple (capPlace p) middle) :
          Above Q ⊗[k] Below Q)) -
      (1 : Above Q) ⊗ₜ[k] TensorProductAlgebra.mk Q ends
        (StendhalAlgebra.dot Q ends b (insertTriple (capPlace p) middle)) ∈ relations Q D := by
  have e : ∀ c : Fin (Multiset.card below), TensorProductAlgebra.flip Q ends
      (TensorProductAlgebra.mk Q ends
        (StendhalAlgebra.dot Q ends c (insertTriple (capPlace p) middle))) *
        TensorProductAlgebra.idem Q ends (insertTriple (capPlace p) middle) =
      TensorProductAlgebra.mk Q ends
        (StendhalAlgebra.dot Q ends c (insertTriple (capPlace p) middle)) := fun c => by
    rw [TensorProductAlgebra.flip_mk, StendhalAlgebra.flip_dot, TensorProductAlgebra.idem,
      ← map_mul, StendhalAlgebra.dot_mul_idem]
  split_ifs with hb
  · have key := box_mem Q D p (y := Sum3.in₁ (⟨0, by decide⟩, middle))
      ((middleCharacter_gen (C := CartanDatum.typeA 1) (Q := Q) (D := D) (lam := fundamentalEnds)
        (i := (0 : Fin 1)) rfl le_rfl rfl).1 _ _)
    rw [zero_sub, neg_mem_iff]
    obtain rfl : place (capPlace p) (⟨0, by decide⟩ : Fin (Multiset.card boxStrands)) = b :=
      Fin.ext hb.symm
    exact (congrArg (fun z => (1 : Above Q) ⊗ₜ[k] z ∈ relations Q D) (e _)).mp key
  · have h := IsCapRelation.dot (C := CartanDatum.typeA 1) (Q := Q) (D := D) (w := [0])
      (lamPlus := ends) (j := (1 : Fin 2)) (capPlace p)
      (⟨0, by simp⟩ : Fin (Multiset.card ({0} : Multiset (Fin 1))))
    have hout : outerPlace (capPlace p) boxStrands 0 = b := by
      have hb' : (b : ℕ) < 2 := b.isLt.trans_eq card_below
      have hc : Multiset.card boxStrands = 1 := card_cap
      have hp : (capPlace p).pos = p := rfl
      rw [outerPlace, hp, hc]
      split_ifs <;> omega
    rw [capTensor_capPlace, capTensor_capPlace, capIdem_eq, hout, dotAt_mul, e,
      TensorProductAlgebra.flip_apply, map_one, MulOpposite.unop_one, one_mul] at h
    exact Submodule.subset_span h

/-- The two maxima make up the generator. -/
theorem one_sub_mem : (1 : Above Q ⊗[k] Below Q) -
    ((1 : Above Q) ⊗ₜ[k] TensorProductAlgebra.idem Q ends (insertTriple (capPlace 1) middle) +
      (1 : Above Q) ⊗ₜ[k] TensorProductAlgebra.idem Q ends (insertTriple (capPlace 0) middle)) ∈
      relations Q D := by
  classical
  have : Finite (CapPlace ends (1 : Fin 2) ({0} : Multiset (Fin 1))) :=
    Finite.of_injective (Subtype.val) Subtype.val_injective
  have := Fintype.ofFinite (CapPlace ends (1 : Fin 2) ({0} : Multiset (Fin 1)))
  have h := IsCapRelation.unit (C := CartanDatum.typeA 1) (Q := Q) (D := D) (w := [0])
    (lamPlus := ends) (j := (1 : Fin 2)) (ν := ({0} : Multiset (Fin 1)))
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_subset (Finset.subset_univ {capPlace 1, capPlace 0})
    fun x _ hx => ?_, Finset.sum_pair fun e => absurd (congrArg CapPlace.pos e) (by decide),
    capTensor_capPlace, capTensor_capPlace, TensorProductAlgebra.flip_apply, map_one,
    MulOpposite.unop_one, one_mul, one_mul] at h
  · exact Submodule.subset_span h
  · have hk : (x.triple.kappa 0 : ℕ) ≠ 0 := fun hk => by
      have hX : x.triple = onePos (ends ∘ gapSkip (1 : Fin 2)) 0 1 := by
        rw [x.triple.eq_onePos]
        exact congrArg _ (le_antisymm x.triple.pos_le ((x.triple.kappa_eq_zero_iff 0).1 hk))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.le_of_lt_succ x.1.2.isLt) with hp | hp
      · exact hx.2 (Subtype.ext (Prod.ext hX (Fin.ext hp)))
      · exact hx.1 (Subtype.ext (Prod.ext hX (Fin.ext hp)))
    rw [capTensor, idem_above, if_neg hk, mul_zero, TensorProduct.zero_tmul]

omit [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)] in
/-- Between the two maxima one diagram is left of the crossings of the strand that passes. -/
theorem idem_mul_pass_mul_idem {r s t : StendhalTriple ends below} (hr : HasPlaces r 0 1)
    (ht : HasPlaces t 1 2) (h₂ : r.Step (2 : Fin 3) s) (h₁ : s.Step (1 : Fin 3) t)
    (a : Fin (Multiset.card below - 1)) (h : s.Adjacent a) :
    TensorProductAlgebra.idem Q ends t * (redAt Q ends 1 * crossAt Q ends a * redAt Q ends 2) *
        TensorProductAlgebra.idem Q ends r =
      TensorProductAlgebra.mk Q ends (StendhalAlgebra.up Q ends h₁ *
        StendhalAlgebra.cross Q ends a s h * StendhalAlgebra.up Q ends h₂) := by
  have hzero : ∀ u v : StendhalTriple ends below, ¬ (u = s ∧ v = s) →
      TensorProductAlgebra.idem Q ends t * redAt Q ends 1 * TensorProductAlgebra.idem Q ends u *
        (TensorProductAlgebra.idem Q ends u *
          (crossAt Q ends a * TensorProductAlgebra.idem Q ends v)) *
        (TensorProductAlgebra.idem Q ends v * redAt Q ends 2 *
          TensorProductAlgebra.idem Q ends r) = 0 := fun u v huv => by
    by_cases e : u = v
    · subst e
      by_cases h1 : u.Step (1 : Fin 3) t
      · exact absurd ⟨h1.unique_left h₁, h1.unique_left h₁⟩ huv
      by_cases h2 : r.Step (2 : Fin 3) u
      · exact absurd ⟨h2.unique h₂, h2.unique h₂⟩ huv
      by_cases h3 : t.Step (1 : Fin 3) u
      · rw [WebsterCapDegree.idem_redAt_idem_eq_zero h2 fun h4 => ?_, mul_zero]
        have := h4.2.1
        have := congrArg Fin.val (h3.2.2 2 (by decide))
        omega
      · rw [WebsterCapDegree.idem_redAt_idem_eq_zero h1 h3, zero_mul, zero_mul]
    · have hm : TensorProductAlgebra.idem Q ends u *
          (crossAt Q ends a * TensorProductAlgebra.idem Q ends v) = 0 := by
        rw [← WebsterCapDegree.idem_swap_crossAt, swap_eq, ← mul_assoc,
          TensorProductAlgebra.idem_mul_idem_of_ne Q ends e, zero_mul]
      rw [hm, mul_zero, zero_mul]
  rw [WebsterCapDegree.mul_mul_eq_sum_sum _ (TensorProductAlgebra.sum_idem Q ends)
    (TensorProductAlgebra.idem_mul_idem Q ends), Finset.sum_eq_single_of_mem s (Finset.mem_univ _)
      fun u _ hu => Finset.sum_eq_zero fun v _ => hzero u v fun e => hu e.1,
    Finset.sum_eq_single_of_mem s (Finset.mem_univ _) fun v _ hv => hzero s v fun e => hv e.2,
    (idem_redAt_idem Q h₁).1, (idem_redAt_idem Q h₂).1, crossAt_mul Q h]
  have hc := StendhalAlgebra.idem_mul_cross Q ends a s h
  rw [swap_eq] at hc
  rw [TensorProductAlgebra.idem, ← map_mul, hc, map_mul, map_mul]

/-- The strand that passes from the left of the cap to its right changes the sign. -/
theorem pass_mem {s : StendhalTriple ends below}
    (h₂ : (insertTriple (capPlace 0) middle).Step (2 : Fin 3) s)
    (h₁ : s.Step (1 : Fin 3) (insertTriple (capPlace 1) middle))
    (a : Fin (Multiset.card below - 1)) (h : s.Adjacent a) :
    (1 : Above Q) ⊗ₜ[k] TensorProductAlgebra.mk Q ends (StendhalAlgebra.down Q ends h₂ *
        StendhalAlgebra.cross Q ends a s h * StendhalAlgebra.down Q ends h₁) +
      (1 : Above Q) ⊗ₜ[k] TensorProductAlgebra.idem Q ends (insertTriple (capPlace 0) middle) ∈
      relations Q D := by
  have key := IsCapRelation.fromLeft (C := CartanDatum.typeA 1) (Q := Q) (D := D) (w := [0])
    (lamPlus := ends) (j := (1 : Fin 2)) (capPlace 1) (capPlace 0)
    (⟨0, by simp⟩ : Fin (Multiset.card ({0} : Multiset (Fin 1)))) rfl ⟨rfl, rfl⟩ 1
  have hs : capScalar (CartanDatum.typeA 1) Q [0] ends (1 : Fin 2) 0 = -1 := by
    rw [capScalar, show capContent (CartanDatum.typeA 1) [0] ends (1 : Fin 2) = {0} by decide]
    simp
  rw [capTensor_capPlace, capTensor_capPlace, map_one, map_one, one_mul,
    Subsingleton.elim ((capPlace 1).triple.seq _) 0, hs] at key
  have e : TensorProductAlgebra.flip Q ends (redAt Q ends 1 * crossAt Q ends a * redAt Q ends 2 *
        TensorProductAlgebra.idem Q ends (insertTriple (capPlace 0) middle)) *
      TensorProductAlgebra.idem Q ends (insertTriple (capPlace 1) middle) =
      TensorProductAlgebra.mk Q ends (StendhalAlgebra.down Q ends h₂ *
        StendhalAlgebra.cross Q ends a s h * StendhalAlgebra.down Q ends h₁) := by
    conv_lhs => arg 2; rw [← TensorProductAlgebra.flip_idem]
    rw [← TensorProductAlgebra.flip_mul, ← mul_assoc, idem_mul_pass_mul_idem Q
      (hasPlaces_capPlace 0) (hasPlaces_capPlace 1) h₂ h₁ a h, TensorProductAlgebra.flip_mk,
      StendhalAlgebra.flip_mul, StendhalAlgebra.flip_mul, StendhalAlgebra.flip_up,
      StendhalAlgebra.flip_up, StendhalAlgebra.flip_cross,
      StendhalAlgebra.cross_cast Q ends (swap_eq s a), mul_assoc]
  have ha : (capPlace 0).pos + 0 = (a : ℕ) := (lo_hi_val card_below a).1.symm
  rw [card_cap, List.range_one, List.map_singleton, List.prod_singleton, capIdem_eq, ha,
    neg_smul, one_smul, sub_neg_eq_add, TensorProductAlgebra.flip_apply Q ends 1, map_one,
    MulOpposite.unop_one, one_mul] at key
  exact (congrArg (fun z => (1 : Above Q) ⊗ₜ[k] z + (1 : Above Q) ⊗ₜ[k]
    TensorProductAlgebra.idem Q ends (insertTriple (capPlace 0) middle) ∈ relations Q D) e).mp
      (Submodule.subset_span key)

/-- The class of a diagram below the cap. -/
noncomputable abbrev cls (z : Below Q) : (Above Q ⊗[k] Below Q) ⧸ relations Q D :=
  Submodule.Quotient.mk ((1 : Above Q) ⊗ₜ[k] z)

/-- The diagrams below the cap, in the algebra that acts. -/
noncomputable abbrev act : StendhalAlgebra Q ends below →ₐ[k] Above Q ⊗[k] Below Q :=
  Algebra.TensorProduct.includeRight.comp (TensorProductAlgebra.mk Q ends)

/-- They act on the classes by multiplication. -/
theorem act_smul_cls (z : StendhalAlgebra Q ends below) (z' : Below Q) :
    act Q z • cls Q D z' = cls Q D (TensorProductAlgebra.mk Q ends z * z') := by
  refine congrArg Submodule.Quotient.mk ((tensor_tmul_mul _ _ _ _).trans ?_)
  rw [one_mul]
  rfl

/-- The diagrams above the cap commute with those below it. -/
theorem act_smul_comm (y : StendhalAlgebra Q ends below) (b : Above Q)
    (x : (Above Q ⊗[k] Below Q) ⧸ relations Q D) :
    act Q y • (b ⊗ₜ[k] (1 : Below Q)) • x = (b ⊗ₜ[k] (1 : Below Q)) • act Q y • x := by
  rw [smul_smul, smul_smul]
  refine congrArg (· • x) ((tensor_tmul_mul _ _ _ _).trans
    (Eq.trans ?_ (tensor_tmul_mul _ _ _ _).symm))
  rw [one_mul, mul_one, one_mul, mul_one]

/-- The class of a maximum. -/
noncomputable abbrev maxClass (p : Fin 2) : (Above Q ⊗[k] Below Q) ⧸ relations Q D :=
  cls Q D (TensorProductAlgebra.idem Q ends (insertTriple (capPlace p) middle))

/-- The dots on it. -/
theorem dot_smul_maxClass (p : Fin 2) (b : Fin (Multiset.card below)) :
    act Q (StendhalAlgebra.dot Q ends b (insertTriple (capPlace p) middle)) • maxClass Q D p =
      if (b : ℕ) = p then 0 else (outerDot Q ⊗ₜ[k] (1 : Below Q)) • maxClass Q D p := by
  rw [act_smul_cls, TensorProductAlgebra.idem, ← map_mul, StendhalAlgebra.dot_mul_idem]
  refine ((Submodule.Quotient.eq _).2 (dot_mem Q D p b)).symm.trans ?_
  split_ifs
  · exact Submodule.Quotient.mk_zero _
  · refine congrArg Submodule.Quotient.mk (Eq.trans ?_ (tensor_tmul_mul _ _ _ _).symm)
    rw [mul_one, one_mul]

/-- The classes of the two maxima satisfy the relations. -/
theorem isCapPair :
    IsCapPair Q (act Q) (outerDot Q ⊗ₜ[k] (1 : Below Q)) (maxClass Q D) where
  smul_comm z x := act_smul_comm Q D z _ x
  violated {s} hs := by
    have h : s.IsViolated := ⟨⟨0, by rw [card_below]; omega⟩, fun m =>
      (Nat.pos_of_ne_zero hs).trans_le (s.kappa.monotone (Fin.zero_le m))⟩
    exact (congrArg ((1 : Above Q) ⊗ₜ[k] ·)
      (TensorProductAlgebra.idem_eq_zero_of_isViolated Q ends h)).trans
        (TensorProduct.tmul_zero _ _)
  idem_smul {s p} hs := by
    obtain rfl := hs.unique (hasPlaces_capPlace p)
    exact (act_smul_cls Q D _ _).trans (congrArg _ (TensorProductAlgebra.idem_mul_idem Q ends _))
  dot_smul {s p} hs b := by
    obtain rfl := hs.unique (hasPlaces_capPlace p)
    exact dot_smul_maxClass Q D p b
  up_smul {s t p} hs h := by
    obtain rfl := hs.unique (hasPlaces_capPlace p)
    rw [act_smul_cls, TensorProductAlgebra.idem, ← map_mul, StendhalAlgebra.up_mul_idem]
    exact (Submodule.Quotient.mk_eq_zero _).2 (up_mem Q D p h)
  down_smul {s t p} hs h := by
    obtain rfl := hs.unique (hasPlaces_capPlace p)
    rw [act_smul_cls, TensorProductAlgebra.idem, ← map_mul, StendhalAlgebra.down_mul_idem]
    exact (Submodule.Quotient.mk_eq_zero _).2 (down_mem Q D p h)
  pass_smul {r s t} hr ht h₂ h₁ a h := by
    obtain rfl := hr.unique (hasPlaces_capPlace 0)
    obtain rfl := ht.unique (hasPlaces_capPlace 1)
    rw [smul_smul, smul_smul, ← map_mul, ← map_mul, act_smul_cls, TensorProductAlgebra.idem,
      ← map_mul, mul_assoc, StendhalAlgebra.down_mul_idem]
    exact eq_neg_of_add_eq_zero_left ((Submodule.Quotient.mk_eq_zero _).2 (pass_mem Q D h₂ h₁ a h))

/-- The relations are killed by the evaluation at the generator. -/
theorem eval_mul_generator_of_mem {z : Above Q ⊗[k] Below Q} (hz : z ∈ relations Q D) :
    eval Q (y := (DualNumber.eps : DualNumber k)) DualNumber.eps_mul_eps z *
      generator (DualNumber k) = 0 := by
  induction hz using Submodule.span_induction with
  | mem z hz => exact eval_mul_generator_of_isCapRelation Q DualNumber.eps_mul_eps D hz
  | zero => rw [map_zero, zero_mul]
  | add a b _ _ ha hb => rw [map_add, add_mul, ha, hb, add_zero]
  | smul r a _ ha => rw [smul_eq_mul, map_mul, mul_assoc, ha, mul_zero]

/-- The combinations of four diagrams below the cap, with dots above it as coefficients. -/
noncomputable def combination (v : Fin 4 → Below Q) :
    (Fin 4 → DualNumber k) →+ (Above Q ⊗[k] Below Q) ⧸ relations Q D :=
  AddMonoidHom.mk' (fun r => Submodule.Quotient.mk (∑ j, dual Q (r j) ⊗ₜ[k] v j)) fun r r' => by
    rw [← Submodule.Quotient.mk_add, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by
      rw [Pi.add_apply, map_add, TensorProduct.add_tmul])

/-- The dots above the cap act on the coefficients. -/
theorem dual_smul_combination (v : Fin 4 → Below Q) (c : DualNumber k) (r : Fin 4 → DualNumber k) :
    (dual Q c ⊗ₜ[k] (1 : Below Q)) • combination Q D v r = combination Q D v (c • r) := by
  refine congrArg Submodule.Quotient.mk ((Finset.mul_sum _ _ _).trans
    (Finset.sum_congr rfl fun j _ => (tensor_tmul_mul _ _ _ _).trans ?_))
  rw [one_mul, Pi.smul_apply, smul_eq_mul, map_mul]

/-- They are sums of multiples of the classes. -/
theorem combination_apply (v : Fin 4 → Below Q) (r : Fin 4 → DualNumber k) :
    combination Q D v r = ∑ j, (dual Q (r j) ⊗ₜ[k] (1 : Below Q)) • cls Q D (v j) := by
  refine (map_sum (relations Q D).mkQ _ _).trans (Finset.sum_congr rfl fun j _ =>
    congrArg Submodule.Quotient.mk (Eq.trans ?_ (tensor_tmul_mul _ _ _ _).symm))
  rw [mul_one, one_mul]

variable {s : StendhalTriple ends below}
  (h₁ : s.Step (1 : Fin 3) (insertTriple (capPlace 1) middle))
  (a : Fin (Multiset.card below - 1)) (h : s.Adjacent a)

/-- The four diagrams below the cap. -/
noncomputable def shuffles : Fin 4 → Below Q :=
  ![TensorProductAlgebra.idem Q ends (insertTriple (capPlace 1) middle),
    TensorProductAlgebra.idem Q ends (insertTriple (capPlace 0) middle),
    TensorProductAlgebra.mk Q ends
      (StendhalAlgebra.cross Q ends a s h * StendhalAlgebra.down Q ends h₁),
    TensorProductAlgebra.mk Q ends (StendhalAlgebra.down Q ends h₁)]

omit [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)] in
/-- They take the generator to the unit vectors. -/
theorem eval_shuffles (hs : HasPlaces s 0 2) (c : DualNumber k) (j : Fin 4) :
    eval Q (y := (DualNumber.eps : DualNumber k)) DualNumber.eps_mul_eps
        (dual Q c ⊗ₜ[k] shuffles Q h₁ a h j) * generator (DualNumber k) =
      Matrix.single j 0 c := by
  have h1 := hasPlaces_capPlace 1
  have h0 := hasPlaces_capPlace 0
  have he : ∀ z, eval Q (y := (DualNumber.eps : DualNumber k)) DualNumber.eps_mul_eps
      (dual Q c ⊗ₜ[k] z) = algebraMap (DualNumber k) (Matrix (Fin 4) (Fin 4) (DualNumber k)) c *
        rep (DualNumber k) DualNumber.eps Q DualNumber.eps_mul_eps card_below z := fun z => by
    refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
    exact congrArg (algebraMap (DualNumber k) (Matrix (Fin 4) (Fin 4) (DualNumber k)) · * _)
      (topScalar_dual Q c)
  have hdown : rep (DualNumber k) DualNumber.eps Q DualNumber.eps_mul_eps card_below
      (TensorProductAlgebra.mk Q ends (StendhalAlgebra.down Q ends h₁)) = Matrix.single 3 0 1 := by
    rw [rep_mk]
    exact (stendhalRep_gen _ _ Q _ _ _).trans (if_pos ⟨hs, h1⟩)
  have hcross : rep (DualNumber k) DualNumber.eps Q DualNumber.eps_mul_eps card_below
      (TensorProductAlgebra.mk Q ends (StendhalAlgebra.cross Q ends a s h)) =
        Matrix.single 2 3 1 := by
    rw [rep_mk]
    exact (stendhalRep_gen _ _ Q _ _ _).trans (if_pos hs)
  have hc : ∀ M : Matrix (Fin 4) (Fin 4) (DualNumber k), M * generator (DualNumber k) =
      Matrix.single j 0 1 → algebraMap (DualNumber k) (Matrix (Fin 4) (Fin 4) (DualNumber k)) c *
        M * generator (DualNumber k) = Matrix.single j 0 c := fun M hM => by
    rw [mul_assoc, hM, ← Algebra.smul_def, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [he]
  refine hc _ ?_
  fin_cases j
  · show rep _ _ Q _ _ (TensorProductAlgebra.idem Q ends _) * _ = _
    have : value (DualNumber k) DualNumber.eps (Sum3.in₀ (insertTriple (capPlace 1) middle)) =
      Matrix.single 0 0 1 := by
      simp only [value, Sum3.in₀, Sum.elim_inl]
      exact if_pos h1
    rw [rep_idem, this]
    simp [mul_add]
  · show rep _ _ Q _ _ (TensorProductAlgebra.idem Q ends _) * _ = _
    have : value (DualNumber k) DualNumber.eps (Sum3.in₀ (insertTriple (capPlace 0) middle)) =
      Matrix.single 1 1 1 := by
      simp only [value, Sum3.in₀, Sum.elim_inl]
      exact (if_neg fun h => zero_ne_one (h0.2.1.symm.trans h.2.1)).trans (if_pos h0)
    rw [rep_idem, this]
    simp [mul_add]
  · show rep _ _ Q _ _ (TensorProductAlgebra.mk Q ends (_ * _)) * _ = _
    rw [map_mul, map_mul, hcross, hdown]
    simp [mul_add]
  · show rep _ _ Q _ _ (TensorProductAlgebra.mk Q ends _) * _ = _
    rw [hdown]
    simp [mul_add]

/-- Every class is a combination of theirs. -/
theorem exists_combination (hs : HasPlaces s 0 2) (z : Above Q ⊗[k] Below Q) :
    ∃ r, combination Q D (shuffles Q h₁ a h) r = Submodule.Quotient.mk z := by
  have H := isCapPair Q D
  let v := shuffles Q h₁ a h
  let S := (combination Q D v).range
  have hv : ∀ j, cls Q D (v j) ∈ S := fun j => by
    refine ⟨Pi.single j 1, ?_⟩
    rw [combination_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun i _ hi => ?_]
    · rw [Pi.single_eq_same, map_one]
      exact one_smul _ _
    · rw [Pi.single_eq_of_ne hi, map_zero, TensorProduct.zero_tmul, zero_smul]
  have hdual : ∀ c, ∀ x ∈ S, (dual Q c ⊗ₜ[k] (1 : Below Q)) • x ∈ S := by
    rintro c _ ⟨r, rfl⟩
    exact ⟨c • r, (dual_smul_combination Q D v c r).symm⟩
  have e₃ : act Q (StendhalAlgebra.down Q ends h₁) • maxClass Q D 1 = cls Q D (v 3) := by
    rw [act_smul_cls, TensorProductAlgebra.idem, ← map_mul, StendhalAlgebra.down_mul_idem]
    rfl
  have e₂ : act Q (StendhalAlgebra.cross Q ends a s h) •
      act Q (StendhalAlgebra.down Q ends h₁) • maxClass Q D 1 = cls Q D (v 2) := by
    rw [e₃]
    exact (act_smul_cls Q D _ _).trans (congrArg _ (map_mul _ _ _).symm)
  have hgen : ∀ g, ∀ x ∈ S, act Q (StendhalAlgebra.mk Q ends (FreeAlgebra.ι k g)) • x ∈ S := by
    rintro g _ ⟨r, rfl⟩
    rw [combination_apply, Finset.smul_sum]
    refine S.sum_mem fun j _ => ?_
    rw [act_smul_comm]
    refine hdual _ _ (H.gen_mem (hasPlaces_capPlace 1) h₁ h (hasPlaces_capPlace 0) hs
      ((step_of_places (hasPlaces_capPlace 0) hs).2 rfl rfl) (fun x hx => ?_) (hv 0) (hv 1)
      (e₃ ▸ hv 3) (e₂ ▸ hv 2) g ?_)
    · have := hdual DualNumber.eps x hx
      rwa [show dual Q DualNumber.eps = outerDot Q from DualNumber.lift_apply_eps _] at this
    · fin_cases j
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl e₂.symm)),
        Or.inr (Or.inr (Or.inr e₃.symm))]
  have hact : ∀ y, ∀ x ∈ S, act Q y • x ∈ S := fun y => by
    obtain ⟨p, rfl⟩ := StendhalAlgebra.mk_surjective Q ends y
    induction p using FreeAlgebra.induction with
    | grade0 r =>
      intro x hx
      have := hdual (algebraMap k _ r) x hx
      rw [AlgHom.commutes, AlgHom.commutes]
      rwa [AlgHom.commutes] at this
    | grade1 g => exact hgen g
    | mul p q hp hq =>
      intro x hx
      rw [map_mul, map_mul, mul_smul]
      exact hp _ (hq _ hx)
    | add p q hp hq =>
      intro x hx
      rw [map_add, map_add, add_smul]
      exact S.add_mem (hp _ hx) (hq _ hx)
  have hall : ∀ x ∈ S, z • x ∈ S := fun x hx => by
    induction z using TensorProduct.induction_on with
    | zero => rw [zero_smul]; exact S.zero_mem
    | add z z' h h' => rw [add_smul]; exact S.add_mem h h'
    | tmul b y =>
      obtain ⟨y, rfl⟩ := TensorProductAlgebra.mk_surjective Q ends y
      have := hdual (topScalar Q DualNumber.eps DualNumber.eps_mul_eps b) _ (hact y x hx)
      rw [dual_topScalar, smul_smul] at this
      refine (congrArg (· • x ∈ S) ((tensor_tmul_mul _ _ _ _).trans ?_)).mp this
      rw [mul_one, one_mul]
      rfl
  obtain ⟨r, hr⟩ := hall _ (S.add_mem (hv 0) (hv 1))
  refine ⟨r, hr.trans ?_⟩
  have h1 : cls Q D (v 0) + cls Q D (v 1) = Submodule.Quotient.mk 1 :=
    ((Submodule.Quotient.eq _).2 (one_sub_mem Q D)).symm
  rw [h1]
  exact congrArg Submodule.Quotient.mk (mul_one z)

/-- The basis of a cap with a strand besides it: a class is zero exactly when its value at the
generator is, a column over the dual numbers. -/
theorem mem_span_capKilled_iff
    (z : TensorProductAlgebra Q (ends ∘ gapSkip (1 : Fin 2)) ({0} : Multiset (Fin 1)) ⊗[k]
      TensorProductAlgebra Q ends below) :
    z ∈ Submodule.span
        (TensorProductAlgebra Q (ends ∘ gapSkip (1 : Fin 2)) ({0} : Multiset (Fin 1)) ⊗[k]
          TensorProductAlgebra Q ends below)
        (capKilled (CartanDatum.typeA 1) Q D [0] ends (1 : Fin 2) {0} :
          Set (TensorProductAlgebra Q (ends ∘ gapSkip (1 : Fin 2)) ({0} : Multiset (Fin 1)) ⊗[k]
            TensorProductAlgebra Q ends below)) ↔
      eval Q (y := (DualNumber.eps : DualNumber k)) DualNumber.eps_mul_eps z *
        generator (DualNumber k) = 0 := by
  have hdual : ends (1 : Fin 2).succ =
      dualWeight (CartanDatum.typeA 1) [0] (ends (1 : Fin 2).castSucc) := by decide
  refine (Eq.to_iff (congrArg (z ∈ ·) (WebsterCapDegree.span_capKilled_eq
    CartanDatum.isLongestWord_typeA_one hdual))).trans
      ⟨eval_mul_generator_of_mem Q D, fun hz => ?_⟩
  obtain ⟨s, hs⟩ := exists_hasPlaces (ν := below) (p := 0) (q := 2) (by omega) card_below.ge
  have h₁ := (step_of_places hs (hasPlaces_capPlace 1)).1 rfl rfl
  let a : Fin (Multiset.card below - 1) := ⟨0, by rw [card_below]; omega⟩
  have ha := adjacent_of_places hs (by decide) (by decide) a
  obtain ⟨r, hr⟩ := exists_combination Q D h₁ a ha hs z
  have h := eval_mul_generator_of_mem Q D ((Submodule.Quotient.eq _).1 hr)
  rw [map_sub, sub_mul, hz, sub_zero, map_sum, Finset.sum_mul] at h
  simp only [eval_shuffles Q h₁ a ha hs] at h
  have hr0 : r = 0 := funext fun j => by
    have := congrFun (congrFun h j) 0
    rw [Matrix.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun i _ hi =>
      Matrix.single_apply_of_row_ne hi _ _ _] at this
    exact (Matrix.single_apply_same _ _ _).symm.trans this
  rw [hr0, map_zero] at hr
  exact (Submodule.Quotient.mk_eq_zero _).1 hr.symm

end FurtherTheory.WebsterCapBasis
