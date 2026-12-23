import Canon.Lemmas.FoamCategories.Webster.TrivialCap
import Canon.Lemmas.KhovanovStudies.WebsterCapDegree.Homogeneous
import Canon.Lemmas.KLR.OneBlackStrand
import Canon.Lemmas.RootSystem.LongestWords
import Mathlib.Data.Matrix.Basis

/-!
# A red crossing moves past a cap to the shifted red strand

For `𝔰𝔩₂` a cap of weight `0` on the left of two red strands of weight `1` and one black strand,
the crossing of the black strand with the second red strand above the cap is not killed: below the
cap it is the crossing with the fourth red strand, and both act by the same unit matrix on the two
arrangements that are not violated.

## Main results

* `KhovanovStudies.WebsterCapPassing.RedCrossing.up_tmul_one_notMem_span`: the crossing times the
  generator is not killed.
-/

universe v

namespace KhovanovStudies.WebsterCapPassing.RedCrossing

open FoamCat.Webster KLR KLR.CupCap QuantumGroup Matrix
open StendhalTriple (onePos)
open scoped TensorProduct

variable {k : Type v} [Field k] (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k)

section Model

variable {n : ℕ} {lam : Fin n → Fin 1 → ℕ} {ν : Multiset (Fin 1)}

/-- The black strand has exactly `p` red strands on its left. -/
abbrev IsPos (s : StendhalTriple lam ν) (p : ℕ) : Prop :=
  ∀ m : Fin n, (s.kappa m : ℕ) = if (m : ℕ) < p then 0 else 1

/-- The number determines the arrangement. -/
theorem IsPos.unique {s t : StendhalTriple lam ν} {p : ℕ} (hs : IsPos s p) (ht : IsPos t p) :
    s = t :=
  StendhalTriple.ext (Subtype.ext (funext fun _ => Subsingleton.elim _ _))
    (OrderHom.ext _ _ (funext fun m => Fin.ext ((hs m).trans (ht m).symm)))

/-- The number is determined by the arrangement. -/
theorem IsPos.not_isPos {s : StendhalTriple lam ν} {p p' : ℕ} (hs : IsPos s p) (hp : p < p')
    (hn : p < n) : ¬ IsPos s p' := fun h => by
  have h1 := hs ⟨p, hn⟩
  rw [h ⟨p, hn⟩] at h1
  simp [hp] at h1

open Classical in
/-- The values of the generating diagrams on the arrangements `q`, `q + 1`: the crossing to the
left is a unit matrix, the other crossings and the dots act as zero. -/
noncomputable def value (k : Type v) [Field k] (q : ℕ) :
    StendhalAlgebra.Gen lam ν → Matrix (Fin 2) (Fin 2) k :=
  Sum.elim
    (fun s => if IsPos s q then single 0 0 1 else if IsPos s (q + 1) then single 1 1 1 else 0)
    (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim
      (fun x => if IsPos x.1.2.1 (q + 1) ∧ IsPos x.1.2.2 q then single 0 1 1 else 0) fun _ => 0)))

variable {q : ℕ} (hq : q + 1 ≤ n) (hν : Multiset.card ν = 1)
  (hlam : ∀ m : Fin n, q ≤ (m : ℕ) + 1 → lam m 0 ≠ 0)

open Classical in
include hq hν hlam in
/-- The values satisfy the local relations. -/
theorem value_rel {p p' : FreeAlgebra k (StendhalAlgebra.Gen lam ν)}
    (h : StendhalAlgebra.Rel Q lam ν p p') :
    FreeAlgebra.lift k (value k q) p = FreeAlgebra.lift k (value k q) p' := by
  have hcross : ∀ a : Fin (Multiset.card ν - 1), False := fun a => by
    have := a.isLt
    omega
  have hex : ∀ r, ∃ s : StendhalTriple lam ν, IsPos s r := fun r => by
    obtain ⟨a⟩ := KLRAlgebra.Seq.nonempty ν
    refine ⟨⟨a, ⟨fun m => if (m : ℕ) < r then 0 else ⟨1, by rw [hν]; decide⟩, fun x y hxy => ?_⟩⟩,
      fun m => ?_⟩
    · have hxy' : (x : ℕ) ≤ y := hxy
      show (if (x : ℕ) < r then _ else _ : Fin _) ≤ if (y : ℕ) < r then _ else _
      split_ifs with h1 h2 h2
      exacts [le_rfl, Fin.zero_le _, absurd (lt_of_le_of_lt hxy' h2) h1, le_rfl]
    · show ((if (m : ℕ) < r then (0 : Fin _) else ⟨1, by rw [hν]; decide⟩ : Fin _) : ℕ) = _
      split_ifs <;> rfl
  rcases h with h | h | h | h
  · rcases h with ⟨s, rfl, rfl⟩ | ⟨s, t, hst, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, s, rfl, rfl⟩ |
      ⟨a, -⟩ | ⟨m, s, t, hm, rfl, rfl⟩ | ⟨m, s, t, hm, rfl, rfl⟩
    · simp only [StendhalAlgebra.idemF, map_mul, FreeAlgebra.lift_ι_apply, value, Sum3.in₀,
        Sum.elim_inl]
      split_ifs <;> simp
    · simp only [StendhalAlgebra.idemF, map_mul, map_zero, FreeAlgebra.lift_ι_apply, value,
        Sum3.in₀, Sum.elim_inl]
      split_ifs with a a' b b' <;> first
        | exact absurd (IsPos.unique ‹IsPos s _› ‹IsPos t _›) hst
        | simp
    · obtain ⟨A, hA⟩ := hex q
      obtain ⟨B, hB⟩ := hex (q + 1)
      have := Fintype.ofFinite (StendhalTriple lam ν)
      have hBq : ¬ IsPos B q := fun h => IsPos.not_isPos h (Nat.lt_succ_self q) hq hB
      rw [finsum_eq_sum_of_fintype, map_sum, map_one,
        ← Finset.sum_subset (Finset.subset_univ {A, B}) fun s _ hs => ?_,
        Finset.sum_pair fun e => hBq (by rw [← e]; exact hA)]
      · simp only [StendhalAlgebra.idemF, FreeAlgebra.lift_ι_apply, value, Sum3.in₀, Sum.elim_inl]
        rw [if_pos hA, if_neg hBq, if_pos hB]
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        simp only [StendhalAlgebra.idemF, FreeAlgebra.lift_ι_apply, value, Sum3.in₀, Sum.elim_inl]
        rw [if_neg fun h => hs.1 (h.unique hA), if_neg fun h => hs.2 (h.unique hB)]
    · simp [StendhalAlgebra.idemF, StendhalAlgebra.dotF, value, Sum3.in₀, Sum3.in₁]
    · exact (hcross a).elim
    · simp only [StendhalAlgebra.idemF, StendhalAlgebra.upF, map_mul, FreeAlgebra.lift_ι_apply,
        value, Sum3.in₀, Sum3.in₁, Sum3.in₂, Sum.elim_inl, Sum.elim_inr]
      by_cases hb : IsPos s (q + 1) ∧ IsPos t q
      · have hs : ¬ IsPos s q := fun h => IsPos.not_isPos h (Nat.lt_succ_self q) hq hb.1
        rw [if_pos hb, if_pos hb.2, if_neg hs, if_pos hb.1]
        simp
      · rw [if_neg hb, mul_zero, zero_mul]
    · simp [StendhalAlgebra.idemF, StendhalAlgebra.downF, value, Sum3.in₀, Sum3.in₂]
  · rcases h with ⟨a, b, s, rfl, rfl⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨b, m, s, t, hm, rfl, rfl⟩ |
      ⟨b, m, s, t, hm, rfl, rfl⟩ | ⟨a, -⟩ | ⟨a, -⟩ |
      ⟨m, m', s, t, t', u, e1, e2, e3, e4, hne, rfl, rfl⟩ |
      ⟨m, m', s, t, t', u, e1, e2, e3, e4, hne, rfl, rfl⟩ |
      ⟨m, m', s, t, t', u, e1, e2, e3, e4, hne, rfl, rfl⟩
    all_goals first
      | exact (hcross (by assumption)).elim
      | (simp only [StendhalAlgebra.dotF, StendhalAlgebra.upF, StendhalAlgebra.downF, map_mul,
          FreeAlgebra.lift_ι_apply, value, Sum3.in₁, Sum3.in₂, Sum.elim_inl, Sum.elim_inr]
         all_goals first | rfl | simp)
  · rcases h with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ <;>
      exact (hcross a).elim
  · rcases h with ⟨m, s, t, hm, rfl, rfl⟩ | ⟨m, s, t, hm, rfl, rfl⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ |
      ⟨a, -⟩
    iterate 4 on_goal 3 => exact (hcross a).elim
    all_goals
      have e1 := hm.2.1
      have e2 := (t.kappa m).isLt
      simp only [StendhalAlgebra.downF, StendhalAlgebra.upF, StendhalAlgebra.dotF,
        StendhalAlgebra.idemF, map_mul, map_pow, FreeAlgebra.lift_ι_apply, value, Sum3.in₀,
        Sum3.in₁, Sum3.in₂, Sum.elim_inr, Sum.elim_inl, zero_mul, mul_zero]
      rw [show lam m (s.seq hm.strand) = lam m 0 from congrArg _ (Subsingleton.elim _ _)]
    · by_cases hs : IsPos s q ∨ IsPos s (q + 1)
      · have hm1 : q ≤ (m : ℕ) + 1 := by
          by_contra hlt
          have h3 : (m : ℕ) + 1 < n := by omega
          have h4 : (t.kappa m : ℕ) ≤ t.kappa ⟨m + 1, h3⟩ :=
            t.kappa.monotone (Fin.le_def.2 (Nat.le_succ _))
          rw [hm.2.2 ⟨m + 1, h3⟩ (fun e => absurd (congrArg Fin.val e) (by simp))] at h4
          rcases hs with hs | hs <;>
            (rw [hs ⟨m + 1, h3⟩, if_pos (by show (m : ℕ) + 1 < _; omega)] at h4; omega)
        simp [zero_pow (hlam m hm1)]
      · simp only [not_or] at hs
        simp [hs.1, hs.2]
    · by_cases ht : IsPos t q ∨ IsPos t (q + 1)
      · have hm1 : q ≤ (m : ℕ) + 1 := by
          rcases ht with ht | ht <;> have h3 := ht m <;> split_ifs at h3 <;> omega
        simp [zero_pow (hlam m hm1)]
      · simp only [not_or] at ht
        simp [ht.1, ht.2]

/-- The representation, for a first arrangement with a red strand on the left of the black one. -/
noncomputable def rep (hq0 : 1 ≤ q) :
    TensorProductAlgebra Q lam ν →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  RingQuot.liftAlgHom k ⟨RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k (value k q), fun _ _ h => value_rel Q hq hν hlam h⟩, fun a b h => by
      obtain ⟨s, ⟨x, hx⟩, rfl, rfl⟩ := h
      have h0 : 0 < n := by omega
      refine Eq.trans ?_ (map_zero _).symm
      refine (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans
        ((FreeAlgebra.lift_ι_apply _ _).trans ?_)
      have hno : ∀ r, 1 ≤ r → ¬ IsPos s r := fun r hr h => by
        have h1 := hx ⟨0, h0⟩
        rw [h ⟨0, h0⟩, if_pos (show (0 : ℕ) < r from hr)] at h1
        omega
      simp only [value, Sum3.in₀, Sum.elim_inl, if_neg (hno q hq0),
        if_neg (hno (q + 1) (Nat.le_add_left 1 q))]⟩

/-- The value on a generator. -/
theorem rep_gen (hq0 : 1 ≤ q) (g : StendhalAlgebra.Gen lam ν) :
    rep Q hq hν hlam hq0 (TensorProductAlgebra.mk Q lam
      (StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g))) = value k q g :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans
    ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _))

end Model

/-- The labels `0`, `0`, `1`, `1`. -/
abbrev ends : Fin (2 + 2) → Fin 1 → ℕ := ![fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 1]

/-- The algebra at the top. -/
abbrev Above : Type v :=
  TensorProductAlgebra Q (ends ∘ gapSkip (0 : Fin 3)) ({0} : Multiset (Fin 1))

/-- The black strands below the cap. -/
abbrev below : Multiset (Fin 1) :=
  ({0} : Multiset (Fin 1)) + capContent (CartanDatum.typeA 1) [0] ends (0 : Fin 3)

/-- The algebra at the bottom. -/
abbrev Below : Type v := TensorProductAlgebra Q ends below

/-- There is one black strand below. -/
theorem card_below : Multiset.card below = 1 := by decide

/-- The action above. -/
noncomputable def top : Above Q →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  rep (q := 1) Q le_rfl rfl (fun m _ => by fin_cases m <;> exact one_ne_zero) le_rfl

/-- The action below. -/
noncomputable def bottom : Below Q →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  rep (q := 3) Q le_rfl card_below (fun m h => by
    fin_cases m <;> first | exact one_ne_zero | simp at h) (by omega)

/-- A tensor acts by the diagram above and the one below, read upwards. -/
noncomputable def value₂ :
    Above Q ⊗[k] Below Q →ₗ[k] Matrix (Fin 2) (Fin 2) k :=
  TensorProduct.lift ((LinearMap.mul k (Matrix (Fin 2) (Fin 2) k)).compl₁₂ (top Q).toLinearMap
    ((bottom Q).toLinearMap.comp (TensorProductAlgebra.flip Q ends)))

/-- Its value on a tensor. -/
theorem value₂_tmul (a : Above Q) (z : Below Q) :
    value₂ Q (a ⊗ₜ[k] z) = top Q a * bottom Q (TensorProductAlgebra.flip Q ends z) := by
  rw [value₂, TensorProduct.lift.tmul]
  rfl

/-- Tensors multiply factor by factor, for algebras over the field. -/
theorem tensor_tmul_mul {A B : Type*} [Ring A] [Ring B] [Algebra k A] [Algebra k B] (a a' : A)
    (b b' : B) : a ⊗ₜ[k] b * a' ⊗ₜ[k] b' = (a * a') ⊗ₜ[k] (b * b') :=
  Algebra.TensorProduct.tmul_mul_tmul a a' b b'

/-- Its value at one maximum. -/
theorem value₂_capTensor (a : Above Q) (x : CapPlace ends (0 : Fin 3) ({0} : Multiset (Fin 1)))
    (z : Below Q) :
    value₂ Q (capTensor (CartanDatum.typeA 1) Q [0] a x z) =
      top Q a * (top Q (TensorProductAlgebra.idem Q _ x.triple) *
        bottom Q (capIdem (CartanDatum.typeA 1) Q [0] x)) * bottom Q z := by
  rw [capTensor, value₂_tmul, TensorProductAlgebra.flip_flip, map_mul, map_mul]
  simp only [mul_assoc]

/-- Its kernel is stable under the algebra from the left. -/
theorem value₂_mul_eq_zero (r : Above Q ⊗[k] Below Q) {z : Above Q ⊗[k] Below Q}
    (hz : value₂ Q z = 0) : value₂ Q (r * z) = 0 := by
  induction r using TensorProduct.induction_on with
  | zero => rw [zero_mul, map_zero]
  | add r r' h h' => rw [add_mul, map_add, h, h', add_zero]
  | tmul a b =>
    have key : ∀ w : Above Q ⊗[k] Below Q, value₂ Q ((a ⊗ₜ[k] b) * w) =
        top Q a * value₂ Q w * bottom Q (TensorProductAlgebra.flip Q ends b) := fun w => by
      induction w using TensorProduct.induction_on with
      | zero => rw [mul_zero, map_zero, mul_zero, zero_mul]
      | add w w' h h' => rw [mul_add, map_add, map_add, h, h', mul_add, add_mul]
      | tmul a' b' =>
        refine ((congrArg (value₂ Q) (tensor_tmul_mul (k := k) a a' b b')).trans
          (value₂_tmul Q (a * a') (b * b'))).trans ?_
        rw [value₂_tmul, TensorProductAlgebra.flip_mul, map_mul, map_mul]
        simp only [mul_assoc]
    rw [key, hz, mul_zero, zero_mul]

/-- The arrangement above a maximum has its black strand right of the first red strand unless
the idempotent above acts as zero; the maximum is then left of the black strand. -/
theorem pos_eq_zero {x : CapPlace ends (0 : Fin 3) ({0} : Multiset (Fin 1))}
    (hx : (x.triple.kappa 0 : ℕ) = 0) : x.pos = 0 :=
  Nat.le_zero.1 ((Fin.le_def.1 ((x.2 0).2 le_rfl)).trans (le_of_eq hx))

/-- The cap has no black strand. -/
theorem card_cap : Multiset.card (capContent (CartanDatum.typeA 1) [0] ends (0 : Fin 3)) = 0 := by
  decide

open Classical in
/-- The idempotent above acts as zero on a violated arrangement. -/
theorem top_idem_eq_zero {X : StendhalTriple (ends ∘ gapSkip (0 : Fin 3)) ({0} : Multiset (Fin 1))}
    (hX : (X.kappa 0 : ℕ) ≠ 0) : top Q (TensorProductAlgebra.idem Q _ X) = 0 := by
  refine (rep_gen Q _ _ _ _ _).trans ?_
  simp only [value, Sum3.in₀, Sum.elim_inl]
  rw [if_neg fun e => hX (e 0), if_neg fun e => hX (e 0)]

open Classical in
/-- The idempotent below a maximum acts as the one above it. -/
theorem bottom_capIdem {x : CapPlace ends (0 : Fin 3) ({0} : Multiset (Fin 1))}
    (hx : (x.triple.kappa 0 : ℕ) = 0) :
    bottom Q (capIdem (CartanDatum.typeA 1) Q [0] x) =
      top Q (TensorProductAlgebra.idem Q _ x.triple) := by
  have : Subsingleton (StendhalTriple (capPair ends (0 : Fin 3))
      (capContent (CartanDatum.typeA 1) [0] ends (0 : Fin 3))) :=
    StendhalTriple.subsingleton_zero (lam := capPair ends (0 : Fin 3))
  let s₀ : StendhalTriple (capPair ends (0 : Fin 3))
      (capContent (CartanDatum.typeA 1) [0] ends (0 : Fin 3)) :=
    ⟨⟨fun _ => 0, by decide⟩, ⟨fun _ => 0, fun _ _ _ => le_rfl⟩⟩
  have h0 : top Q (TensorProductAlgebra.idem Q _ x.triple) = value k 1 (Sum3.in₀ x.triple) :=
    rep_gen Q _ _ _ _ _
  have hb : bottom Q (capIdem (CartanDatum.typeA 1) Q [0] x) =
      value k 3 (Sum3.in₀ (insertTriple x s₀)) := by
    rw [capIdem, finsum_eq_single _ ⟨s₀, rfl, card_cap.symm⟩ fun s hs =>
      absurd (Subtype.ext (Subsingleton.elim _ _)) hs]
    exact rep_gen Q _ _ _ _ _
  have hp := pos_eq_zero hx
  have hk : ((insertTriple x s₀).kappa 0 : ℕ) = 0 ∧ ((insertTriple x s₀).kappa 1 : ℕ) = 0 ∧
      ((insertTriple x s₀).kappa 2 : ℕ) = 0 ∧
      ((insertTriple x s₀).kappa 3 : ℕ) = x.triple.kappa 1 :=
    ⟨(congrArg (· + 0) hp : x.pos + 0 = 0 + 0), (congrArg (· + 0) hp : x.pos + 0 = 0 + 0),
      (congrArg (· + 0) hx : (x.triple.kappa 0 : ℕ) + 0 = 0 + 0),
      (congrArg ((x.triple.kappa 1 : ℕ) + ·) card_cap :)⟩
  have h1 : (x.triple.kappa 1 : ℕ) ≤ 1 := Nat.le_of_lt_succ (x.triple.kappa 1).isLt
  rw [h0, hb]
  simp only [value, Sum3.in₀, Sum.elim_inl]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h | h
  · have hA : IsPos x.triple 2 := fun m => by fin_cases m; exacts [hx, h]
    have hB : IsPos (insertTriple x s₀) 4 := fun m => by
      fin_cases m; exacts [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.trans h]
    rw [if_neg fun e => IsPos.not_isPos e Nat.one_lt_two Nat.one_lt_two hA,
      if_neg fun e => IsPos.not_isPos e (Nat.lt_succ_self 3) (Nat.lt_succ_self 3) hB,
      if_pos hA, if_pos hB]
  · have hA : IsPos x.triple 1 := fun m => by fin_cases m; exacts [hx, h]
    have hB : IsPos (insertTriple x s₀) 3 := fun m => by
      fin_cases m; exacts [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.trans h]
    rw [if_pos hA, if_pos hB]

/-- The idempotent below a maximum does nothing to the one above it. -/
theorem top_mul_bottom_capIdem (x : CapPlace ends (0 : Fin 3) ({0} : Multiset (Fin 1))) :
    top Q (TensorProductAlgebra.idem Q _ x.triple) *
        bottom Q (capIdem (CartanDatum.typeA 1) Q [0] x) =
      top Q (TensorProductAlgebra.idem Q _ x.triple) := by
  by_cases hx : (x.triple.kappa 0 : ℕ) = 0
  · rw [bottom_capIdem Q hx, ← map_mul, TensorProductAlgebra.idem_mul_idem]
  · rw [top_idem_eq_zero Q hx, zero_mul]

open Classical in
/-- Below the cap the third red strand is crossed by zero and the fourth by the unit matrix. -/
theorem bottom_redAt :
    bottom Q (redAt Q ends 2) = 0 ∧ bottom Q (redAt Q ends 3) = single 0 1 1 := by
  have := Fintype.ofFinite (StendhalTriple ends below)
  have hval : ∀ {m : Fin 4} {s t : StendhalTriple ends below} (h : s.Step m t),
      bottom Q (TensorProductAlgebra.mk Q ends (StendhalAlgebra.up Q ends h) +
        TensorProductAlgebra.mk Q ends (StendhalAlgebra.down Q ends h)) =
        if IsPos s 4 ∧ IsPos t 3 then single 0 1 1 else 0 := fun h => by
    rw [map_add]
    exact (congrArg₂ (· + ·) (rep_gen Q _ _ _ _ _) (rep_gen Q _ _ _ _ _)).trans (add_zero _)
  constructor
  · have := Fintype.ofFinite
      {x : StendhalTriple ends below × StendhalTriple ends below // x.1.Step (2 : Fin 4) x.2}
    rw [redAt, finsum_eq_sum_of_fintype, map_sum]
    refine Finset.sum_eq_zero fun x _ => (hval x.2).trans (if_neg fun h => ?_)
    have h1 := x.2.2.1
    rw [h.1 2, h.2 2] at h1
    simp at h1
  · let s : StendhalTriple ends below :=
      ⟨⟨fun _ => 0, by decide⟩, ⟨fun _ => 0, fun _ _ _ => le_rfl⟩⟩
    let t : StendhalTriple ends below :=
      ⟨⟨fun _ => 0, by decide⟩, ⟨![0, 0, 0, Fin.last _], Fin.monotone_iff_le_succ.2 fun a => by
        fin_cases a <;> exact Fin.zero_le _⟩⟩
    have h4 : IsPos s 4 := fun m => by fin_cases m <;> rfl
    have h3 : IsPos t 3 := fun m => by fin_cases m <;> rfl
    have hst : s.Step 3 t := ⟨rfl, rfl, fun m hm => by
      fin_cases m <;> first | rfl | exact absurd rfl hm⟩
    have := Fintype.ofFinite
      {x : StendhalTriple ends below × StendhalTriple ends below // x.1.Step (3 : Fin 4) x.2}
    rw [redAt, finsum_eq_sum_of_fintype, map_sum,
      Finset.sum_eq_single_of_mem ⟨(s, t), hst⟩ (Finset.mem_univ _) fun x _ hx =>
        (hval x.2).trans (if_neg fun h => hx (Subtype.ext
          (Prod.ext (h.1.unique h4) (h.2.unique h3))))]
    exact (hval hst).trans (if_pos ⟨h4, h3⟩)

open Classical in
/-- The relations of the red crossings. -/
theorem top_red_eq {x y : CapPlace ends (0 : Fin 3) ({0} : Multiset (Fin 1))} {m : Fin 2}
    (h : x.triple.Step m y.triple) :
    top Q (TensorProductAlgebra.mk Q _ (StendhalAlgebra.up Q _ h)) *
          top Q (TensorProductAlgebra.idem Q _ x.triple) =
        top Q (TensorProductAlgebra.idem Q _ y.triple) * (bottom Q (redAt Q ends (gapSkip 0 m)) *
          bottom Q (capIdem (CartanDatum.typeA 1) Q [0] x)) ∧
      top Q (TensorProductAlgebra.idem Q _ x.triple) * (bottom Q (redAt Q ends (gapSkip 0 m)) *
          bottom Q (capIdem (CartanDatum.typeA 1) Q [0] y)) = 0 := by
  have e := h.2.1
  have hlt := (y.triple.kappa m).isLt
  have hc : Multiset.card ({0} : Multiset (Fin 1)) = 1 := rfl
  have hmono := x.triple.kappa.monotone (show (0 : Fin 2) ≤ 1 by decide)
  have hmono' := y.triple.kappa.monotone (show (0 : Fin 2) ≤ 1 by decide)
  rw [Fin.le_def] at hmono hmono'
  have hx : (x.triple.kappa 0 : ℕ) = 0 := by
    fin_cases m <;> simp at e hlt <;> omega
  have hup : top Q (TensorProductAlgebra.mk Q _ (StendhalAlgebra.up Q _ h)) =
      if IsPos x.triple 2 ∧ IsPos y.triple 1 then single 0 1 1 else 0 := rep_gen Q _ _ _ _ _
  have h0 : ∀ X : StendhalTriple (ends ∘ gapSkip (0 : Fin 3)) ({0} : Multiset (Fin 1)),
      top Q (TensorProductAlgebra.idem Q _ X) =
        if IsPos X 1 then single 0 0 1 else if IsPos X 2 then single 1 1 1 else 0 :=
    fun X => rep_gen Q _ _ _ _ _
  rw [hup, bottom_capIdem Q hx]
  fin_cases m
  · have hy : (y.triple.kappa 0 : ℕ) ≠ 0 := by simp at e; omega
    have hg : gapSkip (0 : Fin 3) 0 = (2 : Fin 4) := by decide
    rw [top_idem_eq_zero Q hy, if_neg fun e' => hy (e'.2 0)]
    refine ⟨by simp, ?_⟩
    show top Q _ * (bottom Q (redAt Q ends (gapSkip (0 : Fin 3) 0)) * _) = 0
    rw [hg, (bottom_redAt Q).1, zero_mul, mul_zero]
  · have hy0 : (y.triple.kappa 0 : ℕ) = 0 :=
      (congrArg Fin.val (h.2.2 0 (by decide))).trans hx
    have e' : (y.triple.kappa 1 : ℕ) = (x.triple.kappa 1 : ℕ) + 1 := e
    have hlt' := (y.triple.kappa 1).isLt
    have hx1 : (x.triple.kappa 1 : ℕ) = 0 := by omega
    have hX : IsPos x.triple 2 := fun r => by fin_cases r; exacts [hx, hx1]
    have hY : IsPos y.triple 1 := fun r => by
      fin_cases r; exacts [hy0, e'.trans (congrArg (· + 1) hx1)]
    have hX' : ¬ IsPos x.triple 1 := fun h' => IsPos.not_isPos h' (by decide) (by decide) hX
    have hg : gapSkip (0 : Fin 3) 1 = (3 : Fin 4) := by decide
    rw [if_pos ⟨hX, hY⟩, bottom_capIdem Q hy0, h0, h0, if_neg hX', if_pos hX, if_pos hY]
    show _ = _ * (bottom Q (redAt Q ends (gapSkip (0 : Fin 3) 1)) * _) ∧
      _ * (bottom Q (redAt Q ends (gapSkip (0 : Fin 3) 1)) * _) = 0
    rw [hg, (bottom_redAt Q).2]
    simp

/-- The diagrams of the cap are scalars on the box. -/
theorem exists_scalar_insertDiagram (x : CapPlace ends (0 : Fin 3) ({0} : Multiset (Fin 1)))
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair ends (0 : Fin 3))
      (capContent (CartanDatum.typeA 1) [0] ends (0 : Fin 3)))) :
    ∃ c : k, TensorProductAlgebra.mk Q (capPair ends (0 : Fin 3)) (StendhalAlgebra.mk Q _ v) =
        algebraMap k _ c ∧
      capIdem (CartanDatum.typeA 1) Q [0] x * insertDiagram x v =
        c • capIdem (CartanDatum.typeA 1) Q [0] x := by
  have : Subsingleton (StendhalTriple (capPair ends (0 : Fin 3))
      (capContent (CartanDatum.typeA 1) [0] ends (0 : Fin 3))) :=
    StendhalTriple.subsingleton_zero (lam := capPair ends (0 : Fin 3))
  induction v using FreeAlgebra.induction with
  | grade0 r => exact ⟨r, by rw [AlgHom.commutes, AlgHom.commutes],
      by rw [AlgHom.commutes, ← Algebra.commutes, Algebra.smul_def]⟩
  | grade1 g =>
    rcases g with s | ⟨b, -⟩ | ⟨⟨a, -⟩, -⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
    · refine ⟨1, ?_, ?_⟩
      · rw [map_one, ← TensorProductAlgebra.sum_idem Q (capPair ends (0 : Fin 3)),
          Fintype.sum_subsingleton _ s]
        rfl
      · rw [one_smul, insertDiagram, FreeAlgebra.lift_ι_apply]
        show _ * TensorProductAlgebra.idem Q ends (insertTriple x s) = _
        have hs : (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) =
            Multiset.card (capContent (CartanDatum.typeA 1) [0] ends (0 : Fin 3)) := by
          have := (s.kappa 0).isLt; have := (s.kappa 1).isLt
          have : Multiset.card (capContent (CartanDatum.typeA 1) [0] ends (0 : Fin 3)) = 0 := by
            decide
          omega
        rw [capIdem, finsum_eq_single _ ⟨s, hs⟩ fun t ht =>
          absurd (Subtype.ext (Subsingleton.elim _ _)) ht, TensorProductAlgebra.idem_mul_idem]
    · exact absurd b.isLt (fun h => Nat.not_lt_zero _ (h.trans_eq card_cap))
    · exact absurd a.isLt (by simp [card_cap])
    all_goals exact absurd h.strand.isLt (fun h' => Nat.not_lt_zero _ (h'.trans_eq card_cap))
  | mul u v hu hv =>
    obtain ⟨c, hc, hc'⟩ := hu
    obtain ⟨d, hd, hd'⟩ := hv
    refine ⟨c * d, by rw [map_mul, map_mul, hc, hd, map_mul], ?_⟩
    rw [map_mul, ← mul_assoc, hc', Algebra.smul_mul_assoc, hd', smul_smul]
  | add u v hu hv =>
    obtain ⟨c, hc, hc'⟩ := hu
    obtain ⟨d, hd, hd'⟩ := hv
    exact ⟨c + d, by rw [map_add, map_add, hc, hd, map_add],
      by rw [map_add, mul_add, hc', hd', add_smul]⟩

variable (D : ℕ) [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)]

open Classical in
/-- Every relation is mapped to zero. -/
theorem value₂_eq_zero_of_isCapRelation {z : Above Q ⊗[k] Below Q}
    (hz : IsCapRelation (CartanDatum.typeA 1) Q D [0] (lamPlus := ends) (j := (0 : Fin 3))
      (ν := ({0} : Multiset (Fin 1))) z) : value₂ Q z = 0 := by
  cases hz with
  | unit =>
    have : Finite (CapPlace ends (0 : Fin 3) ({0} : Multiset (Fin 1))) :=
      Finite.of_injective Subtype.val Subtype.val_injective
    have := Fintype.ofFinite (CapPlace ends (0 : Fin 3) ({0} : Multiset (Fin 1)))
    rw [finsum_eq_sum_of_fintype, map_sub, map_sum]
    refine (congrArg (· - _) (value₂_tmul Q 1 1)).trans ?_
    rw [map_one, one_mul]
    simp only [value₂_capTensor, map_one, one_mul, mul_one, top_mul_bottom_capIdem]
    rw [TensorProductAlgebra.flip_apply, map_one, MulOpposite.unop_one, map_one, sub_eq_zero,
      ← map_one (top Q), ← TensorProductAlgebra.sum_idem Q, map_sum]
    let F : StendhalTriple (ends ∘ gapSkip (0 : Fin 3)) ({0} : Multiset (Fin 1)) →
        CapPlace ends (0 : Fin 3) ({0} : Multiset (Fin 1)) := fun X =>
      ⟨(X, 0), fun m => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => Fin.zero_le _⟩⟩
    refine (Finset.sum_bij_ne_zero (s := Finset.univ) (t := Finset.univ)
      (f := fun X => top Q (TensorProductAlgebra.idem Q _ X))
      (g := fun x : CapPlace ends (0 : Fin 3) ({0} : Multiset (Fin 1)) =>
        top Q (TensorProductAlgebra.idem Q _ x.triple)) (fun X _ _ => F X)
      (fun _ _ _ => Finset.mem_univ _)
      (fun a _ _ b _ _ e => congrArg CapPlace.triple e)
      (fun x _ hne => ⟨x.triple, Finset.mem_univ _, hne, Subtype.ext (Prod.ext rfl (Fin.ext ?_))⟩)
      fun _ _ _ => rfl).trans ?_
    · refine (pos_eq_zero ?_).symm
      by_contra hx
      refine hne ((rep_gen Q _ _ _ _ _).trans ?_)
      simp only [value, Sum3.in₀, Sum.elim_inl]
      rw [if_neg fun e => hx (e 0), if_neg fun e => hx (e 0)]
    · rfl
  | box x v hv =>
    obtain ⟨c, hc, hc'⟩ := exists_scalar_insertDiagram Q x v
    have hbot : Submodule.span (Block (CartanDatum.typeA 1) Q [0] (ends (Fin.castSucc (0 : Fin 3)))
        (ends (Fin.succ (0 : Fin 3))))
        (killed (CartanDatum.typeA 1) Q D [0] (ends (Fin.castSucc (0 : Fin 3)))
          (ends (Fin.succ (0 : Fin 3))) : Set (Block (CartanDatum.typeA 1) Q [0]
            (ends (Fin.castSucc (0 : Fin 3))) (ends (Fin.succ (0 : Fin 3))))) ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro y (rfl | ⟨s, hs, -⟩)
      · exact sub_eq_zero.2 (boxIdem_trivialEnds (CartanDatum.typeA 1) Q (0 : Fin 1) _).symm
      · exact absurd hs (Nat.not_lt_zero _)
    have h1 := (Submodule.mem_bot _).1 (hbot hv)
    rw [hc] at h1
    have hc0 : c = 0 := by
      refine (TensorProductAlgebra.algebraMap_zero_bijective Q (capPair ends (0 : Fin 3))).1 ?_
      rw [map_zero, ← TensorProductAlgebra.flip_flip Q _ (algebraMap k _ c)]
      exact (congrArg (TensorProductAlgebra.flip Q _) h1).trans (map_zero _)
    rw [value₂_capTensor, mul_assoc, mul_assoc, ← map_mul, hc', hc0, zero_smul, map_zero,
      mul_zero, mul_zero]
  | dot x b =>
    rw [map_sub, value₂_capTensor, value₂_capTensor,
      show top Q (TensorProductAlgebra.mk Q _ (StendhalAlgebra.dot Q _ b x.triple)) = 0
        from rep_gen Q _ _ _ _ _, map_mul (bottom Q)]
    have hd : bottom Q (dotAt Q ends (outerPlace x (capContent (CartanDatum.typeA 1) [0] ends
        (0 : Fin 3)) b)) = 0 := by
      rw [dotAt]
      split_ifs with h
      · exact finsum_induction (fun z => bottom Q z = 0) (map_zero _)
          (fun {a b} ha hb => by rw [map_add, ha, hb, add_zero]) fun s => rep_gen Q _ _ _ _ _
      · exact map_zero _
    simp only [hd, zero_mul, mul_zero, sub_zero]
  | cross x y b => exact b.elim0
  | up x y m h hpos =>
    rw [map_sub, value₂_capTensor, value₂_capTensor, map_one, map_one, one_mul, mul_one,
      top_mul_bottom_capIdem, top_mul_bottom_capIdem, map_mul, sub_eq_zero]
    exact (top_red_eq Q h).1
  | down x y m h hpos =>
    rw [map_sub, value₂_capTensor, value₂_capTensor, map_one, map_one, one_mul, mul_one,
      top_mul_bottom_capIdem, top_mul_bottom_capIdem, map_mul, (top_red_eq Q h).2,
      show top Q (TensorProductAlgebra.mk Q _ (StendhalAlgebra.down Q _ h)) = 0
        from rep_gen Q _ _ _ _ _, zero_mul, sub_zero]
  | fromLeft x y b hy hp v =>
    have hx : (x.triple.kappa 0 : ℕ) ≠ 0 := fun e => by
      have := pos_eq_zero e
      have := hp.2
      omega
    rw [map_sub, map_smul, value₂_capTensor, value₂_capTensor, top_idem_eq_zero Q hx,
      top_idem_eq_zero Q (X := y.triple) (hy ▸ hx)]
    simp
  | fromRight x y b hy hp v =>
    have hy' : (y.triple.kappa 0 : ℕ) ≠ 0 := fun e => by
      have := pos_eq_zero e
      have := hp.2
      omega
    rw [map_sub, value₂_capTensor, value₂_capTensor, top_idem_eq_zero Q hy',
      top_idem_eq_zero Q (X := x.triple) (hy ▸ hy')]
    simp

/-- The crossing times the generator is not killed. -/
theorem up_tmul_one_notMem_span :
    TensorProductAlgebra.mk Q (ends ∘ gapSkip (0 : Fin 3)) (StendhalAlgebra.upAt Q _ (0 : Fin 1) 1)
        ⊗ₜ[k] (1 : Below Q) ∉
      Submodule.span (Above Q ⊗[k] Below Q)
        (capKilled (CartanDatum.typeA 1) Q D [0] ends (0 : Fin 3) {0} :
          Set (Above Q ⊗[k] Below Q)) := by
  intro h
  have hdual : ends (0 : Fin 3).succ =
      dualWeight (CartanDatum.typeA 1) [0] (ends (0 : Fin 3).castSucc) := by decide
  have h' := (WebsterCapDegree.span_capKilled_eq (D := D)
    CartanDatum.isLongestWord_typeA_one hdual).le h
  have h1 : value₂ Q (TensorProductAlgebra.mk Q (ends ∘ gapSkip (0 : Fin 3))
      (StendhalAlgebra.upAt Q _ (0 : Fin 1) 1) ⊗ₜ[k] (1 : Below Q)) = 0 :=
    Submodule.span_induction (p := fun z _ => value₂ Q z = 0)
      (fun z hz => value₂_eq_zero_of_isCapRelation Q D hz) (map_zero _)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun r z _ hz => value₂_mul_eq_zero Q r hz) h'
  rw [value₂_tmul, TensorProductAlgebra.flip_apply, map_one, MulOpposite.unop_one, map_one,
    mul_one, StendhalAlgebra.upAt, dif_pos (by decide : 1 < 2)] at h1
  have hs : IsPos (onePos (ends ∘ gapSkip (0 : Fin 3)) (0 : Fin 1) 2) 2 ∧
      IsPos (onePos (ends ∘ gapSkip (0 : Fin 3)) (0 : Fin 1) 1) 1 :=
    ⟨fun m => StendhalTriple.onePos_kappa 2 m, fun m => StendhalTriple.onePos_kappa 1 m⟩
  classical
  have h2 : (single 0 1 1 : Matrix (Fin 2) (Fin 2) k) = 0 := by
    refine Eq.trans ?_ ((rep_gen (q := 1) Q _ _ _ _ _).symm.trans h1)
    simp only [value, Sum3.in₁, Sum3.in₂, Sum.elim_inl, Sum.elim_inr]
    rw [if_pos hs]
  simpa using congrFun (congrFun h2 0) 1

end KhovanovStudies.WebsterCapPassing.RedCrossing
