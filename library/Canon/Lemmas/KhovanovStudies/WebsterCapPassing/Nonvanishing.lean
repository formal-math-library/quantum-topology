import Canon.Lemmas.FoamCategories.Webster.FundamentalCup
import Canon.Lemmas.KhovanovStudies.WebsterCapDegree.Homogeneous
import Canon.Lemmas.KhovanovStudies.WebsterCapPassing.Model
import Canon.Lemmas.RootSystem.LongestWords
import Mathlib.Algebra.DualNumber

/-!
# A cap with a strand that passes under it

For `𝔰𝔩₂` a red strand of weight `2` and a cap of weight `1` on its right, with one black strand
besides that of the cap, the bimodule of the coevaluation is not zero, and the dot on the outer
strand does not kill its generator: the relations that move a dot past the maximum and those that
let the strand pass under the cap hold in a module of rank four over the dual numbers, in which
this dot is the infinitesimal.

## Main results

* `KhovanovStudies.WebsterCapPassing.dot_tmul_one_notMem_span`: the dotted generator is not killed.
* `KhovanovStudies.WebsterCapPassing.one_notMem_span`: the generator is not killed.
-/

universe v w

namespace KhovanovStudies.WebsterCapPassing

open FoamCat.Webster KLR KLR.CupCap QuantumGroup Matrix
open KLRAlgebra (lo hi)
open StendhalTriple (onePos)
open scoped TensorProduct

variable {k : Type v} [Field k] (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k)
  {R : Type w} [CommRing R] [Algebra k R] {y : R}

/-- The black strands below the cap. -/
abbrev below : Multiset (Fin 1) :=
  ({0} : Multiset (Fin 1)) + capContent (CartanDatum.typeA 1) [0] ends (1 : Fin 2)

/-- There are two of them. -/
theorem card_below : Multiset.card below = 2 := by decide

variable (R y) in
open Classical in
/-- The values on the block above the cap. -/
noncomputable def topValue :
    StendhalAlgebra.Gen (ends ∘ gapSkip (1 : Fin 2)) ({0} : Multiset (Fin 1)) → R :=
  Sum.elim (fun s => if (s.kappa 0 : ℕ) = 0 then 1 else 0)
    (Sum.elim (fun x => if (x.2.kappa 0 : ℕ) = 0 then y else 0)
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun _ => 0)))

open Classical in
/-- They satisfy the local relations. -/
theorem topValue_rel (hy : y * y = 0)
    {p q : FreeAlgebra k (StendhalAlgebra.Gen (ends ∘ gapSkip (1 : Fin 2))
      ({0} : Multiset (Fin 1)))}
    (h : StendhalAlgebra.Rel Q (ends ∘ gapSkip (1 : Fin 2)) {0} p q) :
    FreeAlgebra.lift k (topValue R y) p = FreeAlgebra.lift k (topValue R y) q := by
  rcases h with h | h | h | h
  · rcases h with ⟨s, rfl, rfl⟩ | ⟨s, t, hst, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, s, rfl, rfl⟩ |
      ⟨a, s, ha, rfl, rfl⟩ | ⟨m, s, t, hm, rfl, rfl⟩ | ⟨m, s, t, hm, rfl, rfl⟩
    · simp only [StendhalAlgebra.idemF, map_mul, FreeAlgebra.lift_ι_apply, topValue, Sum3.in₀,
        Sum.elim_inl]
      split_ifs <;> simp
    · have h1 := s.kappa_le_one 0
      have h2 := t.kappa_le_one 0
      have : (s.kappa 0 : ℕ) ≠ t.kappa 0 := fun e => hst
        (StendhalTriple.ext (Subtype.ext (funext fun a => Subsingleton.elim _ _))
          (OrderHom.ext _ _ (funext fun m => Fin.ext (Subsingleton.elim m 0 ▸ e))))
      simp only [StendhalAlgebra.idemF, map_mul, map_zero, FreeAlgebra.lift_ι_apply, topValue,
        Sum3.in₀, Sum.elim_inl]
      split_ifs <;> first | omega | simp
    · have := Fintype.ofFinite (StendhalTriple (ends ∘ gapSkip (1 : Fin 2))
        ({0} : Multiset (Fin 1)))
      rw [finsum_eq_sum_of_fintype, map_sum, map_one,
        Finset.sum_eq_single_of_mem (onePos (ends ∘ gapSkip (1 : Fin 2)) 0 1) (Finset.mem_univ _)]
      · simp only [StendhalAlgebra.idemF, FreeAlgebra.lift_ι_apply, topValue, Sum3.in₀,
          Sum.elim_inl]
        exact if_pos (show ((onePos (ends ∘ gapSkip (1 : Fin 2)) 0 1).kappa 0 : ℕ) = 0 by
          rw [StendhalTriple.onePos_kappa]; rfl)
      · intro s _ hs
        simp only [StendhalAlgebra.idemF, FreeAlgebra.lift_ι_apply, topValue, Sum3.in₀,
          Sum.elim_inl]
        refine if_neg fun h0 => hs ?_
        rw [s.eq_onePos]
        exact congrArg _ (le_antisymm s.pos_le ((s.kappa_eq_zero_iff 0).1 h0))
    all_goals simp only [StendhalAlgebra.idemF, StendhalAlgebra.dotF, StendhalAlgebra.crossF,
      StendhalAlgebra.upF, StendhalAlgebra.downF, map_mul, FreeAlgebra.lift_ι_apply, topValue,
      Sum3.in₀, Sum3.in₁, Sum3.in₂, Sum.elim_inl, Sum.elim_inr]
    all_goals (split_ifs <;> simp)
  · rcases h with ⟨a, b, s, rfl, rfl⟩ | ⟨a, b, s, ha, hb1, hb2, rfl, rfl⟩ |
      ⟨a, b, s, ha, hb, hab, -⟩ | ⟨b, m, s, t, hm, rfl, rfl⟩ | ⟨b, m, s, t, hm, rfl, rfl⟩ |
      ⟨a, m, s, t, hm, hm', hs, ht, rfl, rfl⟩ | ⟨a, m, s, t, hm, hm', hs, ht, rfl, rfl⟩ |
      ⟨m, m', s, t, t', u, e1, e2, e3, e4, hne, rfl, rfl⟩ |
      ⟨m, m', s, t, t', u, e1, e2, e3, e4, hne, rfl, rfl⟩ |
      ⟨m, m', s, t, t', u, e1, e2, e3, e4, hne, rfl, rfl⟩
    · simp [StendhalAlgebra.dotF, topValue, Sum3.in₁, mul_comm]
    · exact a.elim0
    · exact a.elim0
    all_goals simp [StendhalAlgebra.dotF, StendhalAlgebra.crossF, StendhalAlgebra.upF,
      StendhalAlgebra.downF, topValue, Sum3.in₁, Sum3.in₂]
  · rcases h with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ <;>
      exact a.elim0
  · rcases h with ⟨m, s, t, hm, rfl, rfl⟩ | ⟨m, s, t, hm, rfl, rfl⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ |
      ⟨a, -⟩
    · obtain rfl := Subsingleton.elim m 0
      simp only [StendhalAlgebra.downF, StendhalAlgebra.upF, StendhalAlgebra.dotF,
        StendhalAlgebra.idemF, map_mul, map_pow, FreeAlgebra.lift_ι_apply, topValue, Sum3.in₀,
        Sum3.in₁, Sum3.in₂, Sum.elim_inr, Sum.elim_inl]
      split_ifs with h0
      · show (0 : R) * 0 = y ^ 2 * 1
        rw [pow_two, hy, zero_mul, zero_mul]
      · simp
    · obtain rfl := Subsingleton.elim m 0
      have := hm.2.1
      simp only [StendhalAlgebra.downF, StendhalAlgebra.upF, StendhalAlgebra.dotF,
        StendhalAlgebra.idemF, map_mul, map_pow, FreeAlgebra.lift_ι_apply, topValue, Sum3.in₀,
        Sum3.in₁, Sum3.in₂, Sum.elim_inr, Sum.elim_inl]
      simp only [if_neg (by omega : ¬(t.kappa 0 : ℕ) = 0), mul_zero]
    all_goals exact a.elim0

variable (y) in
/-- The scalar of a diagram above the cap. -/
noncomputable def topScalar (hy : y * y = 0) :
    TensorProductAlgebra Q (ends ∘ gapSkip (1 : Fin 2)) ({0} : Multiset (Fin 1)) →ₐ[k] R :=
  RingQuot.liftAlgHom k ⟨RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k (topValue R y), fun _ _ h => topValue_rel Q hy h⟩, fun p q h => by
      obtain ⟨s, ⟨a, ha⟩, rfl, rfl⟩ := h
      have := ha 0
      refine Eq.trans ?_ (map_zero _).symm
      refine (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans
        ((FreeAlgebra.lift_ι_apply _ _).trans ?_)
      exact if_neg (by omega)⟩

/-- The value on a generator. -/
theorem topScalar_gen (hy : y * y = 0)
    (g : StendhalAlgebra.Gen (ends ∘ gapSkip (1 : Fin 2)) ({0} : Multiset (Fin 1))) :
    topScalar Q y hy (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ (FreeAlgebra.ι k g))) =
      topValue R y g :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans
    ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _))

variable (hy : y * y = 0)

/-- The representation, read through the reflection. -/
noncomputable def flipped :
    TensorProductAlgebra Q ends below →ₐ[k] (Matrix (Fin 4) (Fin 4) R)ᵐᵒᵖ :=
  (AlgHom.op (rep R y Q hy card_below)).comp (TensorProductAlgebra.flipHom Q ends)

/-- Its value. -/
theorem flipped_unop (z : TensorProductAlgebra Q ends below) :
    (flipped Q hy z).unop = rep R y Q hy card_below (TensorProductAlgebra.flip Q ends z) := rfl

open Classical in
/-- The sum of the dots at one place. -/
theorem flipped_dotAt : (flipped Q hy (dotAt Q ends 0)).unop =
      single 0 0 y + single 3 2 1 + single 3 3 y ∧
    (flipped Q hy (dotAt Q ends 1)).unop = single 1 1 y + single 2 2 y - single 3 2 1 := by
  obtain ⟨A, hA⟩ := exists_hasPlaces (ν := below) (p := 1) (q := 2) (by omega) card_below.ge
  obtain ⟨B, hB⟩ := exists_hasPlaces (ν := below) (p := 0) (q := 1) (by omega)
    (by rw [card_below]; omega)
  obtain ⟨E, hE⟩ := exists_hasPlaces (ν := below) (p := 0) (q := 2) (by omega) card_below.ge
  have := Fintype.ofFinite (StendhalTriple ends below)
  have key : ∀ (b : ℕ) (hb : b < Multiset.card below), (flipped Q hy (dotAt Q ends b)).unop =
      value R y (Sum3.in₁ (⟨b, hb⟩, A)) + value R y (Sum3.in₁ (⟨b, hb⟩, B)) +
        value R y (Sum3.in₁ (⟨b, hb⟩, E)) := by
    intro b hb
    rw [dotAt, dif_pos hb, finsum_eq_sum_of_fintype, map_sum, Finset.unop_sum]
    have hval : ∀ s, (flipped Q hy (TensorProductAlgebra.mk Q ends
        (StendhalAlgebra.dot Q ends ⟨b, hb⟩ s))).unop = value R y (Sum3.in₁ (⟨b, hb⟩, s)) :=
      fun s => by
        rw [flipped_unop, TensorProductAlgebra.flip_mk, rep_mk, StendhalAlgebra.flip_dot]
        exact stendhalRep_gen R y Q hy card_below _
    simp only [hval]
    rw [← Finset.sum_subset (Finset.subset_univ {A, B, E}) fun s _ hs => ?_]
    · rw [Finset.sum_insert, Finset.sum_pair, add_assoc]
      · rintro rfl; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor <;> rintro rfl <;> omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      simp only [value, Sum3.in₁, Sum.elim_inr, Sum.elim_inl]
      rw [if_neg fun h => hs.1 (h.unique hA), if_neg fun h => hs.2.1 (h.unique hB),
        if_neg fun h => hs.2.2 (h.unique hE)]
  constructor
  · rw [key 0 (by rw [card_below]; omega)]
    simp (disch := omega) only [value, Sum3.in₁, Sum.elim_inr, Sum.elim_inl, if_pos, if_neg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [key 1 (by rw [card_below]; omega)]
    simp (disch := omega) only [value, Sum3.in₁, Sum.elim_inr, Sum.elim_inl, if_pos, if_neg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

open Classical in
/-- The crossing of the two black strands. -/
theorem flipped_crossAt : (flipped Q hy (crossAt Q ends 0)).unop = single 2 3 1 := by
  obtain ⟨E, hE⟩ := exists_hasPlaces (ν := below) (p := 0) (q := 2) (by omega) card_below.ge
  have hb : 0 < Multiset.card below - 1 := by rw [card_below]; omega
  have hadj : E.Adjacent ⟨0, hb⟩ := fun m => by
    have : (hi (⟨0, hb⟩ : Fin (Multiset.card below - 1)) : ℕ) = 1 := rfl
    rw [this]
    fin_cases m
    exacts [fun h => Nat.zero_ne_one (hE.1.symm.trans h),
      fun h => Nat.zero_ne_one (hE.2.1.symm.trans h),
      fun h => (by decide : (2 : ℕ) ≠ 1) (hE.2.2.symm.trans h)]
  have := Fintype.ofFinite {s : StendhalTriple ends below // s.Adjacent ⟨0, hb⟩}
  rw [crossAt, dif_pos hb, finsum_eq_sum_of_fintype, map_sum, Finset.unop_sum]
  have hval : ∀ (s : StendhalTriple ends below) (h : s.Adjacent ⟨0, hb⟩),
      (flipped Q hy (TensorProductAlgebra.mk Q ends
        (StendhalAlgebra.cross Q ends ⟨0, hb⟩ s h))).unop =
        if HasPlaces s 0 2 then single 2 3 1 else 0 := fun s h => by
    rw [flipped_unop, TensorProductAlgebra.flip_mk, rep_mk, StendhalAlgebra.flip_cross]
    exact stendhalRep_gen R y Q hy card_below _
  rw [Finset.sum_eq_single_of_mem ⟨E, hadj⟩ (Finset.mem_univ _) fun s _ hs => ?_]
  · rw [hval, if_pos hE]
  · rw [hval, if_neg fun h => hs (Subtype.ext (h.unique hE))]

open Classical in
/-- The red crossings at the two ends of the cap. -/
theorem flipped_redAt : (flipped Q hy (redAt Q ends 1)).unop =
      single 0 2 1 + single 0 3 y + single 3 0 1 ∧
    (flipped Q hy (redAt Q ends 2)).unop = single 3 1 1 - single 2 1 y - single 1 2 1 := by
  obtain ⟨A, hA⟩ := exists_hasPlaces (ν := below) (p := 1) (q := 2) (by omega) card_below.ge
  obtain ⟨B, hB⟩ := exists_hasPlaces (ν := below) (p := 0) (q := 1) (by omega)
    (by rw [card_below]; omega)
  obtain ⟨E, hE⟩ := exists_hasPlaces (ν := below) (p := 0) (q := 2) (by omega) card_below.ge
  have key : ∀ {m : Fin 3} {p q : StendhalTriple ends below} (h : p.Step m q),
      (∀ s t, ∀ g : s.Step m t, HasPlaces s 0 2 ∧ HasPlaces t 1 2 ∧ (m : ℕ) = 1 ∨
        HasPlaces s 0 1 ∧ HasPlaces t 0 2 ∧ (m : ℕ) = 2 → s = p ∧ t = q) →
      (flipped Q hy (redAt Q ends m)).unop =
        value R y (Sum3.in₂ (Sum3.in₂ ⟨(m, p, q), h⟩)) +
          value R y (Sum3.in₂ (Sum3.in₁ ⟨(m, p, q), h⟩)) := by
    intro m p q h huniq
    have := Fintype.ofFinite
      {x : StendhalTriple ends below × StendhalTriple ends below // x.1.Step m x.2}
    have hval : ∀ (s t : StendhalTriple ends below) (g : s.Step m t),
        (flipped Q hy (TensorProductAlgebra.mk Q ends (StendhalAlgebra.up Q ends g) +
          TensorProductAlgebra.mk Q ends (StendhalAlgebra.down Q ends g))).unop =
          value R y (Sum3.in₂ (Sum3.in₂ ⟨(m, s, t), g⟩)) +
            value R y (Sum3.in₂ (Sum3.in₁ ⟨(m, s, t), g⟩)) := fun s t g => by
      rw [flipped_unop, map_add, map_add, TensorProductAlgebra.flip_mk,
        TensorProductAlgebra.flip_mk, rep_mk, rep_mk, StendhalAlgebra.flip_up,
        StendhalAlgebra.flip_down]
      exact congrArg₂ (· + ·) (stendhalRep_gen R y Q hy card_below _)
        (stendhalRep_gen R y Q hy card_below _)
    rw [redAt, finsum_eq_sum_of_fintype, map_sum, Finset.unop_sum,
      Finset.sum_eq_single_of_mem ⟨(p, q), h⟩ (Finset.mem_univ _) fun x _ hx => ?_]
    · exact hval p q h
    · rw [hval _ _ x.2]
      have hne : ∀ h', ¬ (x.1.1 = p ∧ x.1.2 = q) ∧ h' = x.2 := fun h' =>
        ⟨fun e => hx (Subtype.ext (Prod.ext e.1 e.2)), rfl⟩
      rcases value_up R y x.2 with u | ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩
      · rcases value_down R y x.2 with d | ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩
        · rw [u, d, add_zero]
        · exact absurd (huniq _ _ x.2 (Or.inl ⟨h1, h2, h3⟩)) (hne x.2).1
        · exact absurd (huniq _ _ x.2 (Or.inr ⟨h1, h2, h3⟩)) (hne x.2).1
      · exact absurd (huniq _ _ x.2 (Or.inl ⟨h1, h2, h3⟩)) (hne x.2).1
      · exact absurd (huniq _ _ x.2 (Or.inr ⟨h1, h2, h3⟩)) (hne x.2).1
  have hseq : ∀ s t : StendhalTriple ends below, s.seq = t.seq := fun s t =>
    Subtype.ext (funext fun a => Subsingleton.elim _ _)
  have h1 : E.Step (1 : Fin 3) A := ⟨hseq _ _, by omega, fun m hm => Fin.ext (by
    fin_cases m <;> simp at hm ⊢ <;> omega)⟩
  have h2 : B.Step (2 : Fin 3) E := ⟨hseq _ _, by omega, fun m hm => Fin.ext (by
    fin_cases m <;> simp at hm ⊢ <;> omega)⟩
  constructor
  · rw [key h1 fun s t _ h => ?_]
    · simp (disch := omega) only [value, Sum3.in₁, Sum3.in₂, Sum.elim_inr, Sum.elim_inl, if_pos]
      abel
    · rcases h with ⟨hs, ht, -⟩ | ⟨-, -, e⟩
      · exact ⟨hs.unique hE, ht.unique hA⟩
      · exact absurd e (by decide)
  · rw [key h2 fun s t _ h => ?_]
    · simp (disch := omega) only [value, Sum3.in₁, Sum3.in₂, Sum.elim_inr, Sum.elim_inl, if_pos,
        if_neg]
      abel
    · rcases h with ⟨-, -, e⟩ | ⟨hs, ht, -⟩
      · exact absurd e (by decide)
      · exact ⟨hs.unique hB, ht.unique hE⟩

/-- The arrangement below a cap, by its places. -/
theorem hasPlaces_insertTriple {g : Multiset (Fin 1)}
    (x : CapPlace ends (1 : Fin 2) ({0} : Multiset (Fin 1)))
    (s : StendhalTriple (capPair ends (1 : Fin 2)) g) (p q : ℕ) :
    HasPlaces (insertTriple x s) p q ↔
      (x.triple.kappa 0 : ℕ) = 0 ∧ x.pos + s.kappa 0 = p ∧ x.pos + s.kappa 1 = q :=
  Iff.rfl

/-- The basis vector of a place of the maximum. -/
def vec (x : CapPlace ends (1 : Fin 2) ({0} : Multiset (Fin 1))) : Fin 4 :=
  if x.pos = 1 then 0 else 1

variable (R) in
/-- The projection to it. -/
abbrev proj (x : CapPlace ends (1 : Fin 2) ({0} : Multiset (Fin 1))) : Matrix (Fin 4) (Fin 4) R :=
  single (vec x) (vec x) 1

/-- The content of the cap is one strand. -/
theorem card_cap : Multiset.card (capContent (CartanDatum.typeA 1) [0] ends (1 : Fin 2)) = 1 := by
  decide

open Classical in
/-- The idempotent below a maximum acts as the projection exactly for the middle arrangement. -/
theorem flipped_idem_insertTriple {x : CapPlace ends (1 : Fin 2) ({0} : Multiset (Fin 1))}
    (hk : (x.triple.kappa 0 : ℕ) = 0)
    (s : StendhalTriple (capPair ends (1 : Fin 2))
      (capContent (CartanDatum.typeA 1) [0] ends (1 : Fin 2))) :
    (flipped Q hy (TensorProductAlgebra.idem Q ends (insertTriple x s))).unop =
      if (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = 1 then proj R x else 0 := by
  have h1 : x.pos ≤ 1 := Nat.le_of_lt_succ x.1.2.isLt
  have h2 : (s.kappa 1 : ℕ) ≤ 1 := (Nat.le_of_lt_succ (s.kappa 1).isLt).trans_eq card_cap
  have h3 : (s.kappa 0 : ℕ) ≤ s.kappa 1 := s.kappa.monotone (by decide : (0 : Fin 2) ≤ 1)
  rw [flipped_unop, TensorProductAlgebra.flip_idem, rep_idem]
  simp only [value, Sum3.in₀, Sum.elim_inl, hasPlaces_insertTriple, hk, true_and]
  by_cases hp : x.pos = 1 <;> simp only [proj, vec, hp, if_true, if_false] <;>
    split_ifs <;> first | rfl | omega

open Classical in
/-- The idempotent of the cap acts as the projection. -/
theorem flipped_capIdem {x : CapPlace ends (1 : Fin 2) ({0} : Multiset (Fin 1))}
    (hk : (x.triple.kappa 0 : ℕ) = 0) :
    (flipped Q hy (capIdem (CartanDatum.typeA 1) Q [0] x)).unop = proj R x := by
  let S := {s : StendhalTriple (capPair ends (1 : Fin 2))
      (capContent (CartanDatum.typeA 1) [0] ends (1 : Fin 2)) //
    (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) =
      Multiset.card (capContent (CartanDatum.typeA 1) [0] ends (1 : Fin 2))}
  let s₀ : S := ⟨⟨⟨fun _ => 0, by decide⟩, ⟨![0, Fin.last _], Fin.monotone_iff_le_succ.2 fun a => by
    obtain rfl := Subsingleton.elim a 0; exact Fin.zero_le _⟩⟩, rfl, rfl⟩
  have : Subsingleton S := ⟨fun s t => Subtype.ext
    (StendhalTriple.ext (Subtype.ext (funext fun a => Subsingleton.elim _ _))
      (OrderHom.ext _ _ (funext fun m => Fin.ext (by
        fin_cases m
        exacts [s.2.1.trans t.2.1.symm, s.2.2.trans t.2.2.symm]))))⟩
  rw [capIdem, finsum_eq_single _ s₀ fun s hs => absurd (Subsingleton.elim s s₀) hs]
  exact (flipped_idem_insertTriple Q hy hk s₀.1).trans (if_pos ⟨s₀.2.1, s₀.2.2.trans card_cap⟩)

/-- The character of the diagrams that leave the maximum. -/
noncomputable abbrev boxCharacter (D : ℕ) [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)] :
    TensorProductAlgebra Q (capPair ends (1 : Fin 2))
      (capContent (CartanDatum.typeA 1) [0] ends (1 : Fin 2)) →ₐ[k] k :=
  fundamentalCharacter (CartanDatum.typeA 1) D (0 : Fin 1) Q

variable (D : ℕ) [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)]

open Classical in
/-- Diagrams placed below a maximum act on its vector by their character. -/
theorem flipped_insertDiagram {x : CapPlace ends (1 : Fin 2) ({0} : Multiset (Fin 1))}
    (hk : (x.triple.kappa 0 : ℕ) = 0)
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair ends (1 : Fin 2))
      (capContent (CartanDatum.typeA 1) [0] ends (1 : Fin 2)))) :
    (flipped Q hy (insertDiagram x v)).unop * proj R x =
      boxCharacter Q D (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ v)) • proj R x := by
  have hdot : (flipped Q hy (dotAt Q ends x.pos)).unop * proj R x = 0 := by
    have h1 : x.pos ≤ 1 := Nat.le_of_lt_succ x.1.2.isLt
    by_cases hp : x.pos = 1
    · rw [hp, (flipped_dotAt Q hy).2]
      simp [proj, vec, hp, add_mul, sub_mul]
    · rw [show x.pos = 0 by omega, (flipped_dotAt Q hy).1]
      simp [proj, vec, hp, add_mul]
  obtain ⟨hd, hr⟩ := middleCharacter_gen (C := CartanDatum.typeA 1) (Q := Q) (D := D)
    (lam := fundamentalEnds) (i := (0 : Fin 1)) rfl le_rfl rfl
  induction v using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    exact (Algebra.smul_def r _).symm
  | grade1 g =>
    rw [insertDiagram, FreeAlgebra.lift_ι_apply]
    have hmid : ∀ s : StendhalTriple (capPair ends (1 : Fin 2))
        (capContent (CartanDatum.typeA 1) [0] ends (1 : Fin 2)),
        boxCharacter Q D (TensorProductAlgebra.idem Q _ s) =
          if (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = 1 then 1 else 0 := fun s => by
      let t : StendhalTriple (fundamentalEnds (I := Fin 1)) ({0} : Multiset (Fin 1)) := s
      have e : t = onePos fundamentalEnds 0 1 ↔ (t.kappa 0 : ℕ) = 0 ∧ (t.kappa 1 : ℕ) = 1 := by
        refine ⟨fun e => by rw [e]; exact ⟨rfl, rfl⟩, fun h => ?_⟩
        refine StendhalTriple.ext (Subtype.ext (funext fun a => Subsingleton.elim _ _))
          (OrderHom.ext _ _ (funext fun m => Fin.ext ?_))
        fin_cases m
        exacts [h.1, h.2]
      split_ifs with h
      · exact (congrArg (fun t => boxCharacter Q D (TensorProductAlgebra.idem Q _ t))
          (e.2 h)).trans (middleCharacter_idem_one _ _)
      · exact middleCharacter_idem _ _ fun h' => h (e.1 h')
    have hstep : ∀ {m} {s t : StendhalTriple (capPair ends (1 : Fin 2))
        (capContent (CartanDatum.typeA 1) [0] ends (1 : Fin 2))}, s.Step m t →
        ∀ Z : Matrix (Fin 4) (Fin 4) R,
          (flipped Q hy (TensorProductAlgebra.idem Q ends (insertTriple x s))).unop *
              (Z * ((flipped Q hy (TensorProductAlgebra.idem Q ends (insertTriple x t))).unop *
                proj R x)) = 0 ∧
          (flipped Q hy (TensorProductAlgebra.idem Q ends (insertTriple x t))).unop *
              (Z * ((flipped Q hy (TensorProductAlgebra.idem Q ends (insertTriple x s))).unop *
                proj R x)) = 0 := by
      intro m s t h Z
      have hm := h.2.1
      rw [flipped_idem_insertTriple Q hy hk s, flipped_idem_insertTriple Q hy hk t]
      split_ifs with a b
      · fin_cases m <;> simp at hm <;> omega
      all_goals simp
    rcases g with s | ⟨b, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
    · show (flipped Q hy (TensorProductAlgebra.idem Q ends (insertTriple x s))).unop * _ =
        boxCharacter Q D (TensorProductAlgebra.idem Q _ s) • _
      rw [flipped_idem_insertTriple Q hy hk s, hmid]
      split_ifs <;> simp [proj]
    · show (flipped Q hy (dotAt Q ends (x.pos + b) *
          TensorProductAlgebra.idem Q ends (insertTriple x s))).unop * _ =
        boxCharacter Q D (TensorProductAlgebra.mk Q _ (StendhalAlgebra.dot Q _ b s)) • _
      rw [show boxCharacter Q D (TensorProductAlgebra.mk Q _ (StendhalAlgebra.dot Q _ b s)) = 0
        from hd b s, zero_smul, map_mul, MulOpposite.unop_mul, mul_assoc,
        show (b : ℕ) = 0 by have := b.isLt; have := card_cap; omega, add_zero, hdot, mul_zero]
    · exact absurd a.isLt (by have := card_cap; omega)
    · show (flipped Q hy (TensorProductAlgebra.idem Q ends (insertTriple x t) *
          redAt Q ends ⟨((1 : Fin 2) : ℕ) + m, by omega⟩ *
          TensorProductAlgebra.idem Q ends (insertTriple x s))).unop * _ =
        boxCharacter Q D (TensorProductAlgebra.mk Q _ (StendhalAlgebra.up Q _ h)) • _
      rw [show boxCharacter Q D (TensorProductAlgebra.mk Q _ (StendhalAlgebra.up Q _ h)) = 0
        from (hr h).1, zero_smul, map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul,
        mul_assoc, mul_assoc]
      exact (hstep h _).1
    · show (flipped Q hy (TensorProductAlgebra.idem Q ends (insertTriple x s) *
          redAt Q ends ⟨((1 : Fin 2) : ℕ) + m, by omega⟩ *
          TensorProductAlgebra.idem Q ends (insertTriple x t))).unop * _ =
        boxCharacter Q D (TensorProductAlgebra.mk Q _ (StendhalAlgebra.down Q _ h)) • _
      rw [show boxCharacter Q D (TensorProductAlgebra.mk Q _ (StendhalAlgebra.down Q _ h)) = 0
        from (hr h).2, zero_smul, map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul,
        mul_assoc, mul_assoc]
      exact (hstep h _).2
  | mul u v hu hv =>
    rw [map_mul, map_mul, MulOpposite.unop_mul, mul_assoc, hu, Algebra.mul_smul_comm, hv,
      smul_smul, map_mul, map_mul, map_mul]
  | add u v hu hv =>
    rw [map_add, map_add, MulOpposite.unop_add, add_mul, hu, hv, map_add, map_add, map_add,
      add_smul]

/-- The evaluation: the diagrams above give scalars. -/
noncomputable def eval :
    TensorProductAlgebra Q (ends ∘ gapSkip (1 : Fin 2)) ({0} : Multiset (Fin 1)) ⊗[k]
      TensorProductAlgebra Q ends below →ₐ[k] Matrix (Fin 4) (Fin 4) R :=
  Algebra.TensorProduct.lift
    (((Algebra.ofId R (Matrix (Fin 4) (Fin 4) R)).restrictScalars k).comp (topScalar Q y hy))
    (rep R y Q hy card_below) fun a _ => Algebra.commute_algebraMap_left (topScalar Q y hy a) _

variable (R) in
/-- The sum of the vectors of the two places, as a column. -/
abbrev generator : Matrix (Fin 4) (Fin 4) R := single 0 0 1 + single 1 0 1

omit [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)] in
/-- The value at one maximum. -/
theorem eval_capTensor
    (a : TensorProductAlgebra Q (ends ∘ gapSkip (1 : Fin 2)) ({0} : Multiset (Fin 1)))
    (x : CapPlace ends (1 : Fin 2) ({0} : Multiset (Fin 1)))
    (z : TensorProductAlgebra Q ends below) :
    eval Q hy (capTensor (CartanDatum.typeA 1) Q [0] a x z) * generator R =
      if (x.triple.kappa 0 : ℕ) = 0 then
        topScalar Q y hy a • ((flipped Q hy z).unop * single (vec x) 0 1) else 0 := by
  unfold capTensor
  have ht : topScalar Q y hy (TensorProductAlgebra.idem Q _ x.triple) =
      if (x.triple.kappa 0 : ℕ) = 0 then 1 else 0 := topScalar_gen Q hy _
  refine (congrArg (· * generator R) (Algebra.TensorProduct.lift_tmul _ _ _ _ _)).trans ?_
  simp only [AlgHom.comp_apply, map_mul, ht]
  split_ifs with hk
  · rw [map_one, mul_one]
    show algebraMap R (Matrix (Fin 4) (Fin 4) R) (topScalar Q y hy a) *
      (flipped Q hy (capIdem (CartanDatum.typeA 1) Q [0] x * z)).unop * generator R = _
    rw [map_mul, MulOpposite.unop_mul, flipped_capIdem Q hy hk, mul_assoc, mul_assoc,
      Algebra.smul_def]
    congr 2
    by_cases hp : x.pos = 1 <;> simp [proj, vec, hp, mul_add]
  · simp

include hy in
open Classical in
/-- Every relation kills the sum of the two vectors. -/
theorem eval_mul_generator_of_isCapRelation
    {z : TensorProductAlgebra Q (ends ∘ gapSkip (1 : Fin 2)) ({0} : Multiset (Fin 1)) ⊗[k]
      TensorProductAlgebra Q ends below}
    (hz : IsCapRelation (CartanDatum.typeA 1) Q D [0] (lamPlus := ends) (j := (1 : Fin 2))
      (ν := ({0} : Multiset (Fin 1))) z) :
    eval Q hy z * generator R = 0 := by
  have hpos : ∀ x : CapPlace ends (1 : Fin 2) ({0} : Multiset (Fin 1)),
      x.pos ≤ 1 ∧ (x.triple.kappa 0 : ℕ) ≤ x.pos := fun x =>
    ⟨Nat.le_of_lt_succ x.1.2.isLt, (x.2 0).1 (by decide)⟩
  have hbox : ∀ {x : CapPlace ends (1 : Fin 2) ({0} : Multiset (Fin 1))},
      (x.triple.kappa 0 : ℕ) = 0 → ∀ v,
        (flipped Q hy (insertDiagram x v)).unop * single (vec x) 0 1 =
          boxCharacter Q D (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ v)) •
            (single (vec x) 0 1 : Matrix (Fin 4) (Fin 4) R) := fun {x} hk v => by
    have h := congrArg (· * (single (vec x) 0 1 : Matrix (Fin 4) (Fin 4) R))
      (flipped_insertDiagram Q hy D hk v)
    simpa [proj, mul_assoc, Algebra.smul_mul_assoc] using h
  cases hz with
  | unit =>
    let L : CapPlace ends (1 : Fin 2) ({0} : Multiset (Fin 1)) :=
      ⟨(onePos (ends ∘ gapSkip (1 : Fin 2)) 0 1, ⟨1, by simp⟩), fun m =>
        ⟨fun _ => Fin.le_def.2 ((le_of_eq ((StendhalTriple.onePos_kappa 1 m).trans
          (if_pos (by have := m.isLt; omega)))).trans (Nat.zero_le _)),
        fun h => absurd h (by simp)⟩⟩
    let T : CapPlace ends (1 : Fin 2) ({0} : Multiset (Fin 1)) :=
      ⟨(onePos (ends ∘ gapSkip (1 : Fin 2)) 0 1, 0), fun m =>
        ⟨fun _ => Fin.le_def.2 ((le_of_eq ((StendhalTriple.onePos_kappa 1 m).trans
          (if_pos (by have := m.isLt; omega)))).trans (Nat.zero_le _)),
        fun h => absurd h (by simp)⟩⟩
    have : Finite (CapPlace ends (1 : Fin 2) ({0} : Multiset (Fin 1))) :=
      Finite.of_injective (Subtype.val) Subtype.val_injective
    have := Fintype.ofFinite (CapPlace ends (1 : Fin 2) ({0} : Multiset (Fin 1)))
    rw [finsum_eq_sum_of_fintype, map_sub, map_one, map_sum, sub_mul, Finset.sum_mul, one_mul]
    simp only [eval_capTensor, map_one, MulOpposite.unop_one, one_mul, one_smul]
    rw [← Finset.sum_subset (Finset.subset_univ {L, T}) fun x _ hx => if_neg fun hk => ?_,
      Finset.sum_pair (fun e => absurd (congrArg CapPlace.pos e) (by simp [L, T]))]
    · have h0 : ((onePos (ends ∘ gapSkip (1 : Fin 2)) 0 1).kappa 0 : ℕ) = 0 := by
        rw [StendhalTriple.onePos_kappa]; rfl
      rw [if_pos (show (L.triple.kappa 0 : ℕ) = 0 from h0),
        if_pos (show (T.triple.kappa 0 : ℕ) = 0 from h0)]
      simp [L, T, vec, CapPlace.pos]
    · have hX : x.triple = onePos (ends ∘ gapSkip (1 : Fin 2)) 0 1 := by
        rw [x.triple.eq_onePos]
        exact congrArg _ (le_antisymm x.triple.pos_le ((x.triple.kappa_eq_zero_iff 0).1 hk))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hpos x).1 with hp | hp
      · exact hx.2 (Subtype.ext (Prod.ext hX (Fin.ext hp)))
      · exact hx.1 (Subtype.ext (Prod.ext hX (Fin.ext hp)))
  | box x v hv =>
    rw [eval_capTensor]
    split_ifs with hk
    · have h0 : boxCharacter Q D (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ v)) = 0 := by
        refine (fundamentalCharacter_flip (CartanDatum.typeA 1) D (0 : Fin 1) Q _).symm.trans ?_
        refine Submodule.span_induction (p := fun z _ => boxCharacter Q D z = 0) ?_ (map_zero _)
          (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
          (fun r a _ ha => (map_mul (boxCharacter Q D) r a).trans (by rw [ha, mul_zero])) hv
        have hb : boxCharacter Q D (boxIdem (CartanDatum.typeA 1) Q [0] (ends (1 : Fin 2).castSucc)
            (ends (1 : Fin 2).succ)) = 1 :=
          (congrArg (boxCharacter Q D) (boxIdem_singleton (CartanDatum.typeA 1) (0 : Fin 1) Q
            (fun _ => 1))).trans (middleCharacter_idem_one _ _)
        rintro z (rfl | ⟨s, hs, n, u, -, rfl⟩)
        · exact (map_sub _ _ _).trans (by rw [map_one, hb, sub_self])
        · have hs0 : boxCharacter Q D (TensorProductAlgebra.idem Q _ s) = 0 :=
            middleCharacter_idem _ _ fun e => absurd hs (not_lt.2 (le_of_eq
              (card_cap.trans
                (congrArg (fun t => ((StendhalTriple.kappa t 1 : Fin _) : ℕ)) e).symm)))
          exact (map_mul _ _ _).trans (mul_eq_zero_of_left
            ((map_mul _ _ _).trans (mul_eq_zero_of_left hs0 _)) _)
      rw [hbox hk, h0, zero_smul, smul_zero]
    · rfl
  | dot x b =>
    have hb : (b : ℕ) = 0 := Nat.lt_one_iff.1 b.isLt
    rw [map_sub, sub_mul, eval_capTensor, eval_capTensor]
    split_ifs with hk
    · rw [map_one, MulOpposite.unop_one, one_mul, map_one, one_smul,
        show topScalar Q y hy (TensorProductAlgebra.mk Q _ (StendhalAlgebra.dot Q _ b x.triple)) = y
          from (topScalar_gen Q hy _).trans (if_pos hk),
        map_mul, MulOpposite.unop_mul, flipped_capIdem Q hy hk, sub_eq_zero]
      have := hpos x
      by_cases hp : x.pos = 1
      · rw [outerPlace, if_pos (by omega), hb, (flipped_dotAt Q hy).1]
        simp [proj, vec, hp, mul_add]
      · rw [outerPlace, if_neg (by omega), hb, card_cap, zero_add, (flipped_dotAt Q hy).2]
        simp [proj, vec, hp, mul_add, mul_sub]
    · exact sub_zero 0
  | cross x y b => exact b.elim0
  | up x x' m h hpos' =>
    have h1 := h.2.1
    obtain rfl := Subsingleton.elim m 0
    rw [map_sub, sub_mul, eval_capTensor, eval_capTensor,
      if_neg (by omega : ¬(x'.triple.kappa 0 : ℕ) = 0),
      show topScalar Q y hy (TensorProductAlgebra.mk Q _ (StendhalAlgebra.up Q _ h)) = 0
        from topScalar_gen Q hy _, zero_smul, ite_self, sub_zero]
  | down x x' m h hpos' =>
    have h1 := h.2.1
    obtain rfl := Subsingleton.elim m 0
    rw [map_sub, sub_mul, eval_capTensor, eval_capTensor,
      if_neg (by omega : ¬(x'.triple.kappa 0 : ℕ) = 0)]
    split_ifs with hk
    · have hz : (flipped Q hy (capIdem (CartanDatum.typeA 1) Q [0] x')).unop = 0 := by
        have := Fintype.ofFinite {s : StendhalTriple (capPair ends (1 : Fin 2))
            (capContent (CartanDatum.typeA 1) [0] ends (1 : Fin 2)) //
          (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) =
            Multiset.card (capContent (CartanDatum.typeA 1) [0] ends (1 : Fin 2))}
        rw [capIdem, finsum_eq_sum_of_fintype, map_sum, Finset.unop_sum]
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [flipped_unop, TensorProductAlgebra.flip_idem, rep_idem]
        simp only [value, Sum3.in₀, Sum.elim_inl, hasPlaces_insertTriple]
        split_ifs <;> first | rfl | omega
      rw [map_mul, MulOpposite.unop_mul, hz, zero_mul, zero_mul, smul_zero, sub_zero]
    · exact sub_zero 0
  | fromLeft x x' b hy' hp v =>
    obtain ⟨h1, h2⟩ := hp
    have hb : (b : ℕ) = 0 := Nat.lt_one_iff.1 b.isLt
    have hk' : (x'.triple.kappa 0 : ℕ) = 0 := by have := hpos x'; omega
    have hk : (x.triple.kappa 0 : ℕ) = 0 := hy' ▸ hk'
    have hs : capScalar (CartanDatum.typeA 1) Q [0] ends (1 : Fin 2) (x.triple.seq b) = -1 := by
      rw [capScalar, show capContent (CartanDatum.typeA 1) [0] ends (1 : Fin 2) = {0} by decide,
        Subsingleton.elim (x.triple.seq b) 0]
      simp
    rw [map_sub, map_smul, sub_mul, Algebra.smul_mul_assoc, eval_capTensor, eval_capTensor,
      if_pos hk, if_pos hk', hs, map_one, one_smul, one_smul, card_cap, List.range_one,
      List.map_singleton, List.prod_singleton, show x'.pos + 0 = 0 by omega,
      map_mul, MulOpposite.unop_mul, mul_assoc, hbox hk, hbox hk', Algebra.mul_smul_comm,
      map_mul, map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul, MulOpposite.unop_mul,
      flipped_capIdem Q hy hk', flipped_crossAt,
      show redAt Q ends (Fin.castSucc (1 : Fin 2)) = redAt Q ends 1 from rfl,
      show redAt Q ends (Fin.succ (1 : Fin 2)) = redAt Q ends 2 from rfl,
      (flipped_redAt Q hy).1, (flipped_redAt Q hy).2]
    simp [proj, vec, show x.pos = 1 by omega, show x'.pos = 0 by omega, mul_add, sub_mul]
  | fromRight x x' b hy' hp v =>
    obtain ⟨h1, h2⟩ := hp
    have hb : (b : ℕ) = 0 := Nat.lt_one_iff.1 b.isLt
    have hk : (x.triple.kappa 0 : ℕ) = 0 := by have := hpos x; omega
    have hk' : (x'.triple.kappa 0 : ℕ) = 0 := hy' ▸ hk
    rw [map_sub, sub_mul, eval_capTensor, eval_capTensor,
      if_pos hk, if_pos hk', map_one, one_smul, one_smul, card_cap, List.range_one,
      List.reverse_singleton, List.map_singleton, List.prod_singleton,
      show x.pos + 0 = 0 by omega, map_mul, MulOpposite.unop_mul, mul_assoc, hbox hk, hbox hk',
      Algebra.mul_smul_comm, map_mul, map_mul, map_mul, MulOpposite.unop_mul,
      MulOpposite.unop_mul, MulOpposite.unop_mul, flipped_capIdem Q hy hk', flipped_crossAt,
      show redAt Q ends (Fin.castSucc (1 : Fin 2)) = redAt Q ends 1 from rfl,
      show redAt Q ends (Fin.succ (1 : Fin 2)) = redAt Q ends 2 from rfl,
      (flipped_redAt Q hy).1, (flipped_redAt Q hy).2]
    simp [proj, vec, show x.pos = 0 by omega, show x'.pos = 1 by omega, add_mul, mul_sub]

/-- The dot on the outer strand does not kill the generator. -/
theorem dot_tmul_one_notMem_span :
    TensorProductAlgebra.mk Q (ends ∘ gapSkip (1 : Fin 2)) (StendhalAlgebra.dot Q _
        (⟨0, by simp⟩ : Fin (Multiset.card ({0} : Multiset (Fin 1))))
        (onePos (ends ∘ gapSkip (1 : Fin 2)) 0 1)) ⊗ₜ[k]
        (1 : TensorProductAlgebra Q ends below) ∉
      Submodule.span
        (TensorProductAlgebra Q (ends ∘ gapSkip (1 : Fin 2)) ({0} : Multiset (Fin 1)) ⊗[k]
          TensorProductAlgebra Q ends below)
        (capKilled (CartanDatum.typeA 1) Q D [0] ends (1 : Fin 2) {0} :
          Set (TensorProductAlgebra Q (ends ∘ gapSkip (1 : Fin 2)) ({0} : Multiset (Fin 1)) ⊗[k]
            TensorProductAlgebra Q ends below)) := by
  intro h
  have hy : (DualNumber.eps : DualNumber k) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
  have hdual : ends (1 : Fin 2).succ =
      dualWeight (CartanDatum.typeA 1) [0] (ends (1 : Fin 2).castSucc) := by decide
  have h' : _ ∈ Submodule.span _ {z | IsCapRelation (CartanDatum.typeA 1) Q D [0] (lamPlus := ends)
      (j := (1 : Fin 2)) (ν := ({0} : Multiset (Fin 1))) z} :=
    (WebsterCapDegree.span_capKilled_eq CartanDatum.isLongestWord_typeA_one hdual).le h
  have h0 : ∀ z ∈ Submodule.span _ {z | IsCapRelation (CartanDatum.typeA 1) Q D [0]
      (lamPlus := ends) (j := (1 : Fin 2)) (ν := ({0} : Multiset (Fin 1))) z},
      eval Q hy z * generator (DualNumber k) = 0 := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz => exact eval_mul_generator_of_isCapRelation Q hy D hz
    | zero => rw [map_zero, zero_mul]
    | add a b _ _ ha hb => rw [map_add, add_mul, ha, hb, add_zero]
    | smul r a _ ha => rw [smul_eq_mul, map_mul, mul_assoc, ha, mul_zero]
  have h1 := h0 _ h'
  have h3 : topScalar Q (DualNumber.eps : DualNumber k) hy (TensorProductAlgebra.mk Q _
      (StendhalAlgebra.dot Q _ (⟨0, by simp⟩ : Fin (Multiset.card ({0} : Multiset (Fin 1))))
        (onePos (ends ∘ gapSkip (1 : Fin 2)) 0 1))) = DualNumber.eps := by
    refine (topScalar_gen Q hy _).trans ?_
    show (if ((onePos (ends ∘ gapSkip (1 : Fin 2)) (0 : Fin 1) 1).kappa 0 : ℕ) = 0 then
      DualNumber.eps else 0) = (DualNumber.eps : DualNumber k)
    rw [StendhalTriple.onePos_kappa]
    rfl
  have h4 : algebraMap (DualNumber k) (Matrix (Fin 4) (Fin 4) (DualNumber k)) DualNumber.eps * 1 *
      generator (DualNumber k) = 0 := by
    refine Eq.trans ?_ h1
    refine congrArg (· * generator (DualNumber k)) (Eq.symm ?_)
    refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (congrArg₂ (· * ·) ?_ (map_one _))
    exact congrArg (algebraMap (DualNumber k) _) h3
  have h2 := congrArg TrivSqZeroExt.snd (congrFun (congrFun h4 0) 0)
  simp [Matrix.algebraMap_eq_diagonal, Matrix.mul_apply, Fin.sum_univ_four] at h2

/-- With a strand that passes under the cap the generator is not killed. -/
theorem one_notMem_span :
    (1 : TensorProductAlgebra Q (ends ∘ gapSkip (1 : Fin 2)) ({0} : Multiset (Fin 1)) ⊗[k]
        TensorProductAlgebra Q ends below) ∉
      Submodule.span
        (TensorProductAlgebra Q (ends ∘ gapSkip (1 : Fin 2)) ({0} : Multiset (Fin 1)) ⊗[k]
          TensorProductAlgebra Q ends below)
        (capKilled (CartanDatum.typeA 1) Q D [0] ends (1 : Fin 2) {0} :
          Set (TensorProductAlgebra Q (ends ∘ gapSkip (1 : Fin 2)) ({0} : Multiset (Fin 1)) ⊗[k]
            TensorProductAlgebra Q ends below)) := fun h => by
  refine dot_tmul_one_notMem_span Q D ?_
  have h' := Submodule.smul_mem _ (TensorProductAlgebra.mk Q (ends ∘ gapSkip (1 : Fin 2))
    (StendhalAlgebra.dot Q _ (⟨0, by simp⟩ : Fin (Multiset.card ({0} : Multiset (Fin 1))))
      (onePos (ends ∘ gapSkip (1 : Fin 2)) 0 1)) ⊗ₜ[k] (1 : TensorProductAlgebra Q ends below)) h
  exact Eq.subst (motive := fun t => t ∈ Submodule.span _ _) (mul_one _) h'

end KhovanovStudies.WebsterCapPassing
