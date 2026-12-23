/-
The reduced matrix of a corner sum between strip states.
-/
import Canon.Lemmas.Grid.ConnectedSum.Entries
import Canon.Lemmas.Grid.ConnectedSum.SquareRelation

/-!
# The reduced matrix between strip states

Seen in the parts of the two-chains, a matrix on the glued states of a corner sum with the square
and the two-chains of the reduced matrix has no entry from a strip state to a block state, and
between strip states it counts the empty rectangles of either summand once each: the square fixes
all the coefficients.

## Main definitions

* `Grid.cornerRing`: two-chains read through their parts.

## Main results

* `Grid.Diagram.IsCornerSum.cornerRing_apply_block`.
* `Grid.Diagram.IsCornerSum.cornerRing_apply_strip`.

This file contains lemmas and auxiliary definitions for them only.
-/

open Fin Finset Grid.Diagram AddMonoidAlgebra

namespace Grid

variable {o k : ℕ} [NeZero k]

/-- The group algebra of two-chains read through their parts. -/
noncomputable def cornerRing (o k : ℕ) [NeZero k] :
    CellRing (o + 1 + k) →+* AddMonoidAlgebra (ZMod 2) (CornerParts o k) :=
  mapDomainRingHom (ZMod 2) (cornerParts o k)

/-- Gluing is injective. -/
theorem glue_inj {σ σ' : Bool} {x x' : Equiv.Perm (Fin (o + 1))} {y y' : Equiv.Perm (Fin k)}
    (h : glue σ x y = glue σ' x' y') : σ = σ' ∧ x = x' ∧ y = y' := by
  have hσ : σ = σ' := by
    have h0 := congrArg (fun u => u (cornerLine (0 : Fin k))) h
    rw [glue_cornerLine, glue_cornerLine] at h0
    cases σ <;> cases σ' <;> simp_all [castAdd_ne_cornerLine, (castAdd_ne_cornerLine _ _).symm]
  subst hσ
  have hx : x = x' := Equiv.ext fun i => by
    have h0 := congrArg (fun u => u (castAdd k i)) h
    rw [glue_castAdd, glue_castAdd] at h0
    split_ifs at h0 with h1 h2 h2
    · exact h1.2.trans h2.2.symm
    · exact absurd h0.symm (castAdd_ne_cornerLine _ _)
    · exact absurd h0 (castAdd_ne_cornerLine _ _)
    · exact castAdd_injective _ _ h0
  subst hx
  refine ⟨rfl, rfl, Equiv.ext fun c => ?_⟩
  rcases eq_or_ne c 0 with rfl | hc
  · cases σ
    · have h0 := congrArg (fun u => u (cornerLine (0 : Fin k))) h
      simp only [glue_cornerLine, Bool.false_eq_true, false_and, if_false] at h0
      exact cornerLine_injective h0
    · have h0 := congrArg (fun u => u (castAdd k (x.symm 0))) h
      simp only [glue_castAdd, Equiv.apply_symm_apply, and_self, if_true] at h0
      exact cornerLine_injective h0
  · have h0 := congrArg (fun u => u (cornerLine c)) h
    simp only [glue_cornerLine, hc, and_false, if_false] at h0
    exact cornerLine_injective h0

omit [NeZero k] in
/-- The coefficient of an exponent in an image comes from its preimages. -/
theorem exists_of_coeff_mapDomain_ne_zero {M N : Type*} {π : M → N}
    {f : AddMonoidAlgebra (ZMod 2) M} {P : N} (h : (AddMonoidAlgebra.mapDomain π f).coeff P ≠ 0) :
    ∃ D ∈ f.coeff.support, π D = P := by
  classical
  exact Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 h))

omit [NeZero k] in
/-- A product vanishes at an exponent that is no sum. -/
theorem coeff_mul_eq_zero_of_forall {M : Type*} [AddMonoid M] {f g : AddMonoidAlgebra (ZMod 2) M}
    {P : M} (h : ∀ a b, f.coeff a ≠ 0 → g.coeff b ≠ 0 → a + b ≠ P) : (f * g).coeff P = 0 := by
  classical
  by_contra hP
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Finset.mem_add.1 (support_coeff_mul_subset f g (Finsupp.mem_support_iff.2 hP))
  exact h a b (Finsupp.mem_support_iff.1 ha) (Finsupp.mem_support_iff.1 hb) hab

section Weights

variable {n : ℕ} {P : Type*} [AddCommGroup P] (η : (Fin n × Fin n → ℤ) →+ P)

/-- The weighted empty rectangles from one state to another. -/
noncomputable def chainRectSum (N : EmptyRectB n → ZMod 2) (x z : Equiv.Perm (Fin n)) :
    AddMonoidAlgebra (ZMod 2) P :=
  ∑ r ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
    if r.tgt = z then AddMonoidAlgebra.single (η r.rect.chain) (N r) else 0

/-- The rectangles with weight one are the matrix of empty rectangles. -/
theorem chainRectSum_one (x z : Equiv.Perm (Fin n)) :
    chainRectSum η (fun _ => 1) x z = mapDomainRingHom (ZMod 2) η (cellMatrix n x z) := by
  rw [cellMatrix, Matrix.of_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

variable {η} (hη : Function.Injective η)
include hη

/-- The coefficient of one rectangle. -/
theorem coeff_chainRectSum (N : EmptyRectB n → ZMod 2) (r : EmptyRectB n) :
    (chainRectSum η N r.src r.tgt).coeff (η r.rect.chain) = N r := by
  classical
  rw [chainRectSum, coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single r]
  · simp
  · intro r' hr' hne
    split_ifs with ht
    · rw [coeff_single, Finsupp.single_eq_of_ne]
      exact fun h => hne (EmptyRectB.ext_chain (mem_filter.1 hr').2 ht (hη h).symm)
    · simp
  · exact fun h => absurd (by simp) h

/-- An element supported on rectangles is a weighted sum of them. -/
theorem eq_chainRectSum {f : AddMonoidAlgebra (ZMod 2) P} {x z : Equiv.Perm (Fin n)}
    {N : EmptyRectB n → ZMod 2}
    (hN : ∀ r : EmptyRectB n, r.src = x → r.tgt = z → f.coeff (η r.rect.chain) = N r)
    (hf : ∀ p, f.coeff p ≠ 0 → ∃ r : EmptyRectB n, r.src = x ∧ r.tgt = z ∧ η r.rect.chain = p) :
    f = chainRectSum η N x z := by
  classical
  refine coeff_injective (Finsupp.ext fun p => ?_)
  by_cases hp : ∃ r : EmptyRectB n, r.src = x ∧ r.tgt = z ∧ η r.rect.chain = p
  · obtain ⟨r, rfl, rfl, rfl⟩ := hp
    rw [hN r rfl rfl, coeff_chainRectSum hη]
  · rw [of_not_not fun h => hp (hf p h), chainRectSum, coeff_sum, Finsupp.finsetSum_apply]
    refine (Finset.sum_eq_zero fun r hr => ?_).symm
    split_ifs with ht
    · rw [coeff_single, Finsupp.single_eq_of_ne]
      exact fun h => hp ⟨r, (mem_filter.1 hr).2, ht, h.symm⟩
    · simp

omit hη in
/-- The square of a weighted sum is a sum over juxtapositions. -/
theorem sum_chainRectSum_mul (N : EmptyRectB n → ZMod 2) (x z : Equiv.Perm (Fin n)) :
    ∑ w, chainRectSum η N x w * chainRectSum η N w z =
      ∑ q ∈ (pairsFrom x).filter (fun q => q.2.tgt = z),
        AddMonoidAlgebra.single (η (juxt q.1 q.2)) (N q.1 * N q.2) := by
  simp only [chainRectSum, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm, Finset.sum_filter (fun q : EmptyRectB n × EmptyRectB n => q.2.tgt = z),
    ← sum_sum_filter_src x fun r₁ r₂ : EmptyRectB n => if r₂.tgt = z then
      AddMonoidAlgebra.single (η (juxt r₁ r₂)) (N r₁ * N r₂) else 0]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Fintype.sum_eq_single r₁.tgt fun w hw => if_neg hw.symm, if_pos rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  rw [mul_ite, mul_zero, single_mul_single, ← map_add]
  rfl

/-- **The square relation of the weights.** -/
theorem square_of_sum_chainRectSum {N : EmptyRectB n → ZMod 2}
    (h : ∀ x z D, x ≠ z → (∑ w, chainRectSum η N x w * chainRectSum η N w z).coeff (η D) = 0)
    (q : EmptyRectB n × EmptyRectB n) (hq : q.1.tgt = q.2.src) (hne : q.2.tgt ≠ q.1.src) :
    N q.1 * N q.2 + N (flipPair q).1 * N (flipPair q).2 = 0 := by
  classical
  have hq' : q.1.tgt = q.2.src ∧ q.2.tgt ≠ q.1.src := ⟨hq, hne⟩
  have hflip : flipPair q ≠ q := fun e =>
    flipPair_snd_src_ne hq' (congrArg (fun q => q.2.src) e)
  have key := h q.1.src q.2.tgt (juxt q.1 q.2) hne.symm
  rw [sum_chainRectSum_mul, coeff_sum, Finsupp.finsetSum_apply] at key
  rw [← key, Finset.sum_eq_add q (flipPair q) hflip.symm]
  · simp [juxt_flipPair hq']
  · rintro p hp ⟨hp1, hp2⟩
    simp only [pairsFrom, mem_filter, mem_univ, true_and] at hp
    rw [coeff_single, Finsupp.single_eq_of_ne]
    exact fun e => (eq_flipPair_of_juxt_eq hq' hp.1.2 hp.1.1 hp.2 (hη e).symm).elim hp1 hp2
  · exact fun hc => absurd (by simp [pairsFrom, hq]) hc
  · exact fun hc => absurd (by
      simp [pairsFrom, flipPair_fst_tgt hq', flipPair_fst_src hq', flipPair_snd_tgt hq']) hc

/-- The weights of the two rectangles of a thin annulus. -/
theorem mul_eq_one_of_annulus {N : EmptyRectB n → ZMod 2} {x : Equiv.Perm (Fin n)}
    {q : EmptyRectB n × EmptyRectB n} {A : Fin n × Fin n → ℤ} (hs : q.1.src = x)
    (hq : q.1.tgt = q.2.src) (ht : q.2.tgt = x) (hA : juxt q.1 q.2 = A)
    (huniq : ∀ p : EmptyRectB n × EmptyRectB n, p.1.src = x → p.1.tgt = p.2.src → p.2.tgt = x →
      juxt p.1 p.2 = A → p = q)
    (h : (∑ w, chainRectSum η N x w * chainRectSum η N w x).coeff (η A) = 1) :
    N q.1 * N q.2 = 1 := by
  classical
  rw [← h, sum_chainRectSum_mul, coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single q]
  · simp [hA]
  · intro p hp hne
    simp only [pairsFrom, mem_filter, mem_univ, true_and] at hp
    rw [coeff_single, Finsupp.single_eq_of_ne]
    exact fun e => hne (huniq p hp.1.1 hp.1.2 hp.2 (hη e).symm)
  · exact fun hc => absurd (by simp [pairsFrom, hs, hq, ht]) hc

end Weights

omit [NeZero k] in
/-- A row is no column. -/
theorem hAnnulus_ne_column {n : ℕ} (hn : 2 ≤ n) (c a : Fin n) (m : ℤ) :
    hAnnulus c (finRotate n c) ≠ fun p => if p.1 = a then m else 0 := by
  intro h
  have := congrFun h (finRotate n a, c)
  rw [hAnnulus_finRotate_apply hn, if_pos rfl, if_neg (finRotate_ne_self hn)] at this
  exact one_ne_zero this

omit [NeZero k] in
/-- A column is no row. -/
theorem vAnnulus_ne_row {n : ℕ} (hn : 2 ≤ n) (c a : Fin n) (m : ℤ) :
    vAnnulus c (finRotate n c) ≠ fun p => if p.2 = a then m else 0 := by
  intro h
  have := congrFun h (c, finRotate n a)
  rw [vAnnulus_finRotate_apply hn, if_pos rfl, if_neg (finRotate_ne_self hn)] at this
  exact one_ne_zero this

/-- Spreading from the first summand is injective. -/
theorem spreadLeft_injective : Function.Injective (spreadLeft o k) := fun _ _ h =>
  congrArg Prod.fst h

/-- Spreading from the second summand is injective. -/
theorem spreadRight_injective : Function.Injective (spreadRight o k) := fun _ _ h =>
  congrArg (fun P => P.2.1) h

namespace Diagram

variable {G : Diagram (o + 1 + k)} {G₁ : Diagram (o + 1)} {G₂ : Diagram k}
  (hG : G.IsCornerSum G₁ G₂)
include hG

/-- The first summand has at least two lines. -/
theorem IsCornerSum.two_le_left : 2 ≤ o + 1 := by
  by_contra h
  obtain rfl : o = 0 := by omega
  exact G₁.O_ne_X 0 (Fin.subsingleton_one.elim _ _)

/-- The second summand has at least two lines. -/
theorem IsCornerSum.two_le_right : 2 ≤ k := by
  have := hG.X_zero_ne
  have := (G₂.X 0).isLt
  rw [ne_eq, Fin.ext_iff, Fin.val_zero] at *
  omega

variable {J : Matrix (Equiv.Perm (Fin (o + 1 + k))) (Equiv.Perm (Fin (o + 1 + k)))
    (CellRing (o + 1 + k))}
  (hJ : ∀ v u, J v u ≠ 0 → IsGlued v ∧ IsGlued u)
  (hJJ : ∀ v u, IsGlued v → IsGlued u →
    (J * J) v u = if v = u then annulusSum (o + 1 + k) else 0)
  (hJT : ∀ v u, ∀ D ∈ (J v u).coeff.support, G.IsStripChain 1 v u D)
include hJT

/-- The block states reached from a strip state. -/
theorem IsCornerSum.eq_zero_of_ne {x x' : Equiv.Perm (Fin (o + 1))} {y y' : Equiv.Perm (Fin k)}
    (h : ¬ (x = x' ∧ y = y')) : J (glue true x y) (glue false x' y') = 0 := by
  by_contra hne
  obtain ⟨D, hD⟩ := Finsupp.support_nonempty_iff.2 fun h0 => hne (coeff_injective h0)
  rcases IsStripChain.eq_or_exists_rect hG (hJT _ _ D hD) with
    ⟨-, h1, h2, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · exact h ⟨h1, h2⟩
  · exact Bool.false_ne_true h1
  · exact Bool.false_ne_true h1

/-- The entries between strip states have their exponents on the rectangles of a summand. -/
theorem IsCornerSum.exists_of_coeff_strip_ne_zero {x x' : Equiv.Perm (Fin (o + 1))}
    {y y' : Equiv.Perm (Fin k)} {p : CornerParts o k}
    (h : (cornerRing o k (J (glue true x y) (glue true x' y'))).coeff p ≠ 0) :
    (y = y' ∧ ∃ r : EmptyRectB (o + 1),
        r.src = x ∧ r.tgt = x' ∧ spreadLeft o k r.rect.chain = p) ∨
      (x = x' ∧ ∃ r : EmptyRectB k,
        r.src = y ∧ r.tgt = y' ∧ spreadRight o k r.rect.chain = p) := by
  obtain ⟨D, hD, rfl⟩ := exists_of_coeff_mapDomain_ne_zero h
  rcases IsStripChain.eq_or_exists_rect hG (hJT _ _ D hD) with
    ⟨h1, -⟩ | ⟨-, h1, r, hr⟩ | ⟨-, h1, r, hr⟩
  · exact absurd h1.symm Bool.false_ne_true
  · exact Or.inl ⟨h1, r, hr.1, hr.2.1, hr.2.2.symm⟩
  · exact Or.inr ⟨h1, r, hr.1, hr.2.1, hr.2.2.symm⟩

/-- The value where the last lines meet vanishes between strip states. -/
theorem IsCornerSum.snd_snd_eq_zero {x x' : Equiv.Perm (Fin (o + 1))}
    {y y' : Equiv.Perm (Fin k)} {p : CornerParts o k}
    (h : (cornerRing o k (J (glue true x y) (glue true x' y'))).coeff p ≠ 0) : p.2.2 = 0 := by
  rcases hG.exists_of_coeff_strip_ne_zero hJT h with
    ⟨-, r, -, -, rfl⟩ | ⟨-, r, -, -, rfl⟩ <;> rfl

include hJ hJJ

/-- **No entry from a strip state to a block state survives.** -/
theorem IsCornerSum.cornerRing_apply_block (x x' : Equiv.Perm (Fin (o + 1)))
    (y y' : Equiv.Perm (Fin k)) :
    cornerRing o k (J (glue true x y) (glue false x' y')) = 0 := by
  classical
  by_cases hsame : x = x' ∧ y = y'
  swap
  · rw [hG.eq_zero_of_ne hJT hsame, map_zero]
  obtain ⟨rfl, rfl⟩ := hsame
  have hk := hG.two_le_right
  set S := glue true x y
  set B := glue false x y
  let π := mapDomainRingHom (ZMod 2) (cornerPartsFine o k)
  set a : ℤ → CornerParts o k × ℤ := fun g => (0, g) with ha
  set f := π (J S B)
  set f₂ := π (J B S)
  -- the exponents
  have hf : ∀ p, f.coeff p ≠ 0 → p = a 0 ∨ p = a 1 := fun p hp => by
    obtain ⟨D, hD, rfl⟩ := exists_of_coeff_mapDomain_ne_zero hp
    have hs := hJT _ _ D hD
    obtain ⟨-, -, -, hg, hh, -⟩ := hs.nonneg
    rcases IsStripChain.eq_or_exists_rect hG hs with ⟨-, -, -, h0, h1⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · change (cornerParts o k D, D (rightCell o k)) = _ ∨ (cornerParts o k D, D (rightCell o k)) = _
      rw [h0]
      rcases (show D (rightCell o k) = 0 ∨ D (rightCell o k) = 1 by omega) with e | e
      · exact Or.inl (by rw [e])
      · exact Or.inr (by rw [e])
    · exact absurd h1 Bool.false_ne_true
    · exact absurd h1 Bool.false_ne_true
  have hf₂ : ∀ g ≠ 0, f₂.coeff ((0, 0, 1), g) = 0 := fun g hg => by
    by_contra hp
    obtain ⟨D, hD, hDp⟩ := exists_of_coeff_mapDomain_ne_zero hp
    have hs := hJT _ _ D hD
    obtain ⟨hE, -, -, hg', hh, -⟩ := hs.nonneg
    obtain ⟨h0, h1⟩ := Prod.mk.inj (show (cornerParts o k D, D (rightCell o k)) = _ from hDp)
    obtain ⟨hE0, hF0, hf0⟩ : Grid.leftPart o k D = 0 ∧ Grid.rightPart o k D = 0 ∧
        D (doubleCell o k) = 1 := ⟨congrArg Prod.fst h0, congrArg (fun P => P.2.1) h0,
      congrArg (fun P => P.2.2) h0⟩
    have h2 := hs.1.apply_doubleCell
    have h3 : D (sharedCell o k) = 0 := congrFun hE0 (last o, last o)
    simp only [Bool.false_eq_true, if_false, if_true] at h2
    omega
  -- the coefficient of the square
  have hkey : ∀ g : ℤ, g = 0 ∨ g = 1 → (f * f₂).coeff ((0, 0, 1), g) = 1 := fun g hg => by
    have hsum : π ((J * J) S S) = ∑ w, π (J S w) * π (J w S) := by
      rw [Matrix.mul_apply, map_sum]
      simp only [map_mul]
    have hz : ∀ w, w ≠ B → (π (J S w) * π (J w S)).coeff ((0, 0, 1), g) = 0 := by
      intro w hw
      by_cases h0 : J S w = 0
      · rw [h0, map_zero, zero_mul, coeff_zero, Finsupp.zero_apply]
      obtain ⟨-, σ, x'', y'', rfl⟩ := hJ S w h0
      cases σ
      · exact absurd (hG.eq_zero_of_ne hJT fun e => hw (by rw [← e.1, ← e.2])) h0
      refine coeff_mul_eq_zero_of_forall fun p q hp hq hpq => ?_
      obtain ⟨D, hD, rfl⟩ := exists_of_coeff_mapDomain_ne_zero hp
      obtain ⟨D', hD', rfl⟩ := exists_of_coeff_mapDomain_ne_zero hq
      have h1 : (cornerParts o k D).2.2 = 0 := by
        rcases IsStripChain.eq_or_exists_rect hG (hJT _ _ D hD) with
          ⟨h1, -⟩ | ⟨-, -, r, -, -, h1⟩ | ⟨-, -, r, -, -, h1⟩
        · exact absurd h1.symm Bool.false_ne_true
        all_goals rw [h1]; rfl
      have h2 : (cornerParts o k D').2.2 = 0 := by
        rcases IsStripChain.eq_or_exists_rect hG (hJT _ _ D' hD') with
          ⟨h1, -⟩ | ⟨-, -, r, -, -, h1⟩ | ⟨-, -, r, -, -, h1⟩
        · exact absurd h1.symm Bool.false_ne_true
        all_goals rw [h1]; rfl
      have h3 : (cornerParts o k D).2.2 + (cornerParts o k D').2.2 = 1 :=
        congrArg (fun P : CornerParts o k × ℤ => P.1.2.2) hpq
      omega
    have hA : (π (annulusSum (o + 1 + k))).coeff ((0, 0, 1), g) = 1 := by
      have hn : 2 ≤ o + 1 + k := by omega
      simp only [annulusSum, π, map_sum, map_add, mapDomainRingHom_apply, mapDomain_single,
        coeff_sum, coeff_add, Finsupp.finsetSum_apply, Finsupp.add_apply, coeff_single]
      have hrow : ∀ i, cornerPartsFine o k (hAnnulus i (finRotate _ i)) = ((0, 0, 1), g) ↔
          i = cornerLine 0 ∧ g = 0 := fun i => by
        constructor
        · intro h
          have h1 : hAnnulus i (finRotate _ i) (doubleCell o k) = 1 :=
            congrArg (fun P : CornerParts o k × ℤ => P.1.2.2) h
          have h2 : hAnnulus i (finRotate _ i) (rightCell o k) = g := congrArg Prod.snd h
          rw [hAnnulus_finRotate_apply hn] at h1 h2
          split_ifs at h1 with h3
          · refine ⟨h3.symm, ?_⟩
            rw [← h3, if_neg (castAdd_ne_cornerLine _ _)] at h2
            exact h2.symm
          · exact absurd h1 zero_ne_one
        · rintro ⟨rfl, rfl⟩
          have hb : ∀ c : Fin k, (blockLine c : Fin (o + 1 + k)) ≠ cornerLine 0 := fun c e => by
            have := congrArg Fin.val e
            rw [val_blockLine, val_cornerLine, if_pos rfl] at this
            omega
          simp only [cornerPartsFine, cornerParts, Grid.leftPart, Grid.rightPart, Prod.ext_iff,
            funext_iff, AddMonoidHom.prod_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
            Pi.evalAddMonoidHom_apply, hAnnulus_finRotate_apply hn]
          simp [castAdd_ne_cornerLine, hb]
      have hcol : ∀ i, cornerPartsFine o k (vAnnulus i (finRotate _ i)) = ((0, 0, 1), g) ↔
          i = cornerLine 0 ∧ g = 1 := fun i => by
        constructor
        · intro h
          have h1 : vAnnulus i (finRotate _ i) (doubleCell o k) = 1 :=
            congrArg (fun P : CornerParts o k × ℤ => P.1.2.2) h
          have h2 : vAnnulus i (finRotate _ i) (rightCell o k) = g := congrArg Prod.snd h
          rw [vAnnulus_finRotate_apply hn] at h1 h2
          split_ifs at h1 with h3
          · refine ⟨h3.symm, ?_⟩
            rw [if_pos h3] at h2
            exact h2.symm
          · exact absurd h1 zero_ne_one
        · rintro ⟨rfl, rfl⟩
          have hb : ∀ c : Fin k, (blockLine c : Fin (o + 1 + k)) ≠ cornerLine 0 := fun c e => by
            have := congrArg Fin.val e
            rw [val_blockLine, val_cornerLine, if_pos rfl] at this
            omega
          simp only [cornerPartsFine, cornerParts, Grid.leftPart, Grid.rightPart, Prod.ext_iff,
            funext_iff, AddMonoidHom.prod_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
            Pi.evalAddMonoidHom_apply, vAnnulus_finRotate_apply hn]
          simp [castAdd_ne_cornerLine, hb]
      rcases hg with rfl | rfl <;>
        (simp only [Finsupp.single_apply, hrow, hcol, Finset.sum_add_distrib]; simp)
    rw [← hA, ← show (J * J) S S = annulusSum _ from
      (hJJ S S ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩).trans (if_pos rfl), hsum, coeff_sum,
      Finsupp.finsetSum_apply, Fintype.sum_eq_single B hz]
  -- solve for the coefficients
  have hsplit : f = AddMonoidAlgebra.single (a 0) (f.coeff (a 0)) +
      AddMonoidAlgebra.single (a 1) (f.coeff (a 1)) := by
    refine coeff_injective (Finsupp.ext fun p => ?_)
    have h01 : a 0 ≠ a 1 := fun e => zero_ne_one (congrArg Prod.snd e)
    by_cases h : f.coeff p = 0
    · simp only [coeff_add, coeff_single, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs with e1 e2 e2 <;> simp_all
    · rcases hf p h with rfl | rfl <;> simp [h01, h01.symm]
  have e0 := hkey 0 (Or.inl rfl)
  have e1 := hkey 1 (Or.inr rfl)
  rw [hsplit, add_mul, coeff_add, Finsupp.add_apply, coeff_single_mul_apply,
    coeff_single_mul_apply] at e0 e1
  simp only [ha, Prod.neg_mk, neg_zero, Prod.mk_add_mk, zero_add, add_zero,
    show f₂.coeff ((0, 0, 1), (-1 : ℤ)) = 0 from hf₂ _ (by omega),
    show f₂.coeff ((0, 0, 1), (1 : ℤ)) = 0 from hf₂ _ (by omega),
    neg_add_cancel, mul_zero] at e0 e1
  have key : ∀ u v : ZMod 2, u * v = 1 → u = 1 := by decide
  rw [show cornerRing o k (J S B) =
      mapDomainRingHom (ZMod 2) (AddMonoidHom.fst (CornerParts o k) ℤ) f by
    refine coeff_injective ?_
    simp only [cornerRing, f, π, mapDomainRingHom_apply, mapDomain, ← Finsupp.mapDomain_comp]
    rfl, hsplit, key _ _ e0, key _ _ e1, map_add]
  simp only [mapDomainRingHom_apply, mapDomain_single, ha, AddMonoidHom.coe_fst]
  rw [← AddMonoidAlgebra.single_add, CharTwo.add_self_eq_zero, AddMonoidAlgebra.single_zero]

/-- The square between strip states, through the strip states. -/
theorem IsCornerSum.sum_strip_mul (x x' : Equiv.Perm (Fin (o + 1)))
    (y y' : Equiv.Perm (Fin k)) :
    ∑ x'' : Equiv.Perm (Fin (o + 1)), ∑ y'' : Equiv.Perm (Fin k),
      cornerRing o k (J (glue true x y) (glue true x'' y'')) *
        cornerRing o k (J (glue true x'' y'') (glue true x' y')) =
      if x = x' ∧ y = y' then cornerRing o k (annulusSum (o + 1 + k)) else 0 := by
  classical
  have h : cornerRing o k ((J * J) (glue true x y) (glue true x' y')) =
      if x = x' ∧ y = y' then cornerRing o k (annulusSum (o + 1 + k)) else 0 := by
    rw [hJJ _ _ ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩, apply_ite (cornerRing o k), map_zero]
    exact if_congr ⟨fun e => (glue_inj e).2, fun e => by rw [e.1, e.2]⟩ rfl rfl
  rw [← h, Matrix.mul_apply, map_sum]
  simp only [map_mul]
  refine (Fintype.sum_prod_type' fun x'' y'' => _).symm.trans ?_
  refine (Fintype.sum_of_injective (fun p : _ × _ => glue true p.1 p.2)
    (fun p q e => Prod.ext (glue_inj e).2.1 (glue_inj e).2.2) _ _ (fun w hw => ?_) fun _ => rfl)
  by_cases h0 : J (glue true x y) w = 0
  · rw [h0, map_zero, zero_mul]
  obtain ⟨-, σ, x'', y'', rfl⟩ := hJ _ _ h0
  cases σ
  · rw [hG.cornerRing_apply_block hJ hJJ hJT, zero_mul]
  · exact absurd ⟨(x'', y''), rfl⟩ hw

/-- The entries that change the first state. -/
theorem IsCornerSum.cornerRing_apply_left (x x' : Equiv.Perm (Fin (o + 1)))
    (y : Equiv.Perm (Fin k)) :
    cornerRing o k (J (glue true x y) (glue true x' y)) =
      chainRectSum (spreadLeft o k) (fun _ => 1) x x' := by
  classical
  let N : EmptyRectB (o + 1) → ZMod 2 := fun r =>
    (cornerRing o k (J (glue true r.src y) (glue true r.tgt y))).coeff (spreadLeft o k r.rect.chain)
  have hK : ∀ x x', cornerRing o k (J (glue true x y) (glue true x' y)) =
      chainRectSum (spreadLeft o k) N x x' := fun x x' =>
    eq_chainRectSum spreadLeft_injective (fun r h1 h2 => by subst h1 h2; rfl) fun p hp => by
      rcases hG.exists_of_coeff_strip_ne_zero hJT hp with ⟨-, h⟩ | ⟨-, r, h1, h2, -⟩
      · exact h
      · exact absurd (h2.trans h1.symm) r.tgt_ne_src
  have hcoeff : ∀ x z D, (x = z → ∀ a m, D ≠ fun p => if p.1 = a then m else 0) →
      (∑ w, chainRectSum (spreadLeft o k) N x w * chainRectSum (spreadLeft o k) N w z).coeff
          (spreadLeft o k D) =
        (if x = z then cornerRing o k (annulusSum (o + 1 + k)) else 0).coeff
          (spreadLeft o k D) := by
    intro x z D hD
    have h := congrArg (fun f => f.coeff (spreadLeft o k D))
      (hG.sum_strip_mul hJ hJJ hJT x z y y)
    simp only [and_true, coeff_sum, Finsupp.finsetSum_apply] at h ⊢
    rw [← h]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Fintype.sum_eq_single y fun y'' hy => ?_, hK, hK]
    refine coeff_mul_eq_zero_of_forall fun a b ha hb hab => ?_
    rcases hG.exists_of_coeff_strip_ne_zero hJT ha with ⟨e, -⟩ | ⟨rfl, r, -, -, rfl⟩
    · exact hy e.symm
    rcases hG.exists_of_coeff_strip_ne_zero hJT hb with ⟨e, -⟩ | ⟨rfl, r', -, -, rfl⟩
    · exact hy e
    refine hD rfl (last o) (r.rect.chain (0, 0) + r'.rect.chain (0, 0))
      ((congrArg Prod.fst hab).symm.trans ?_)
    funext p
    simp only [spreadRight, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_add_mk, Pi.add_apply]
    split_ifs <;> simp
  have hsq := square_of_sum_chainRectSum spreadLeft_injective (N := N) fun x z D hxz => by
    rw [hcoeff x z D fun e => absurd e hxz, if_neg hxz]
    rfl
  have hn := hG.two_le_left
  have hrow : ∀ x c, N (rowPair hn x c).1 = 1 := fun x c => by
    refine (show ∀ u v : ZMod 2, u * v = 1 → u = 1 by decide) _ (N (rowPair hn x c).2) ?_
    refine mul_eq_one_of_annulus (spreadLeft_injective (o := o) (k := k)) (x := x)
      (A := hAnnulus c (finRotate _ c)) rfl rfl (rowPair_snd_tgt hn x c) (juxt_rowPair hn x c)
      (fun p h1 h2 h3 h4 => ?_) ?_
    · rcases eq_colPair_or_eq_rowPair hn h2 (h3.trans h1.symm) with e | e
      · rw [e, juxt_colPair] at h4
        refine absurd h4.symm ?_
        rw [show vAnnulus p.1.rect.left (finRotate _ p.1.rect.left) =
          fun q => if q.1 = p.1.rect.left then (1 : ℤ) else 0 from
            funext (vAnnulus_finRotate_apply hn _)]
        exact hAnnulus_ne_column hn c _ _
      · rw [e, juxt_rowPair] at h4
        have h5 := congrFun h4 (0, c)
        rw [hAnnulus_finRotate_apply hn, hAnnulus_finRotate_apply hn, if_pos rfl] at h5
        split_ifs at h5 with h6
        · rw [e, h1, ← show c = p.1.rect.bottom from h6]
        · exact absurd h5 zero_ne_one
    · rw [hcoeff x x _ fun _ a m => hAnnulus_ne_column hn c a m, if_pos rfl]
      have hN : 2 ≤ o + 1 + k := by omega
      simp only [annulusSum, cornerRing, map_sum, map_add, mapDomainRingHom_apply,
        mapDomain_single, coeff_sum, coeff_add, Finsupp.finsetSum_apply, Finsupp.add_apply,
        coeff_single]
      rw [Finset.sum_eq_single (castAdd k c)]
      · have hv : cornerParts o k (vAnnulus (castAdd k c) (finRotate _ (castAdd k c))) ≠
            spreadLeft o k (hAnnulus c (finRotate _ c)) := fun e => by
          refine hAnnulus_ne_column hn c c 1 ((congrArg Prod.fst e).symm.trans ?_)
          funext p
          change vAnnulus _ _ _ = _
          rw [vAnnulus_finRotate_apply hN]
          simp
        rw [Finsupp.single_eq_of_ne hv.symm, add_zero, Finsupp.single_apply, if_pos]
        refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_) ?_)
        · change hAnnulus _ _ _ = hAnnulus _ _ _
          rw [hAnnulus_finRotate_apply hN, hAnnulus_finRotate_apply hn]
          simp
        · change hAnnulus _ _ _ = if p.2 = 0 then hAnnulus _ _ _ else 0
          rw [hAnnulus_finRotate_apply hN, hAnnulus_finRotate_apply hn]
          simp only [Fin.ext_iff, val_blockLine, val_castAdd, val_last, Fin.val_zero]
          split_ifs <;> omega
        · change hAnnulus _ _ _ = 0
          rw [hAnnulus_finRotate_apply hN, if_neg (castAdd_ne_cornerLine _ _).symm]
      · intro i _ hi
        rw [Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne, add_zero]
        · intro e
          have h1 := congrFun (congrArg Prod.fst e)
          by_cases h : ∃ j, i = castAdd k j
          · obtain ⟨j, rfl⟩ := h
            have h2 := h1 (finRotate _ j, c)
            change hAnnulus _ _ _ = vAnnulus _ _ _ at h2
            rw [hAnnulus_finRotate_apply hn, vAnnulus_finRotate_apply hN, if_pos rfl,
              if_neg fun e => finRotate_ne_self hn (castAdd_injective _ _ e)] at h2
            exact one_ne_zero h2
          · have h2 := h1 (c, c)
            change hAnnulus _ _ _ = vAnnulus _ _ _ at h2
            rw [hAnnulus_finRotate_apply hn, vAnnulus_finRotate_apply hN, if_pos rfl,
              if_neg fun e => h ⟨c, e.symm⟩] at h2
            exact one_ne_zero h2
        · intro e
          have h2 := congrFun (congrArg Prod.fst e) (c, c)
          change hAnnulus _ _ _ = hAnnulus _ _ _ at h2
          rw [hAnnulus_finRotate_apply hn, hAnnulus_finRotate_apply hN, if_pos rfl,
            if_neg fun e => hi e.symm] at h2
          exact one_ne_zero h2
      · exact fun h => absurd (Finset.mem_univ _) h
  rw [hK, show N = fun _ => 1 from funext (eq_one_of_rows hsq hn hrow)]

/-- The entries that change the second state. -/
theorem IsCornerSum.cornerRing_apply_right (x : Equiv.Perm (Fin (o + 1)))
    (y y' : Equiv.Perm (Fin k)) :
    cornerRing o k (J (glue true x y) (glue true x y')) =
      chainRectSum (spreadRight o k) (fun _ => 1) y y' := by
  classical
  let N : EmptyRectB k → ZMod 2 := fun r =>
    (cornerRing o k (J (glue true x r.src) (glue true x r.tgt))).coeff
      (spreadRight o k r.rect.chain)
  have hK : ∀ y y', cornerRing o k (J (glue true x y) (glue true x y')) =
      chainRectSum (spreadRight o k) N y y' := fun y y' =>
    eq_chainRectSum spreadRight_injective (fun r h1 h2 => by subst h1 h2; rfl) fun p hp => by
      rcases hG.exists_of_coeff_strip_ne_zero hJT hp with ⟨-, r, h1, h2, -⟩ | ⟨-, h⟩
      · exact absurd (h2.trans h1.symm) r.tgt_ne_src
      · exact h
  have hcoeff : ∀ y z D, (y = z → ∀ a m, D ≠ fun p => if p.2 = a then m else 0) →
      (∑ w, chainRectSum (spreadRight o k) N y w * chainRectSum (spreadRight o k) N w z).coeff
          (spreadRight o k D) =
        (if y = z then cornerRing o k (annulusSum (o + 1 + k)) else 0).coeff
          (spreadRight o k D) := by
    intro y z D hD
    have h := congrArg (fun f => f.coeff (spreadRight o k D))
      (hG.sum_strip_mul hJ hJJ hJT x x y z)
    rw [Finset.sum_comm] at h
    simp only [true_and, coeff_sum, Finsupp.finsetSum_apply] at h ⊢
    rw [← h]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Fintype.sum_eq_single x fun x'' hx => ?_, hK, hK]
    refine coeff_mul_eq_zero_of_forall fun a b ha hb hab => ?_
    rcases hG.exists_of_coeff_strip_ne_zero hJT ha with ⟨rfl, r, -, -, rfl⟩ | ⟨e, -⟩
    · rcases hG.exists_of_coeff_strip_ne_zero hJT hb with ⟨rfl, r', -, -, rfl⟩ | ⟨e, -⟩
      · refine hD rfl 0 (r.rect.chain (last o, last o) + r'.rect.chain (last o, last o))
          ((congrArg (fun P => P.2.1) hab).symm.trans ?_)
        funext p
        simp only [spreadLeft, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_add_mk, Pi.add_apply]
        split_ifs <;> simp
      · exact hx e
    · exact hx e.symm
  have hsq := square_of_sum_chainRectSum spreadRight_injective (N := N) fun y z D hyz => by
    rw [hcoeff y z D fun e => absurd e hyz, if_neg hyz]
    rfl
  have hn := hG.two_le_right
  have hcol : ∀ y c, N (colPair hn y c).1 = 1 := fun y c => by
    refine (show ∀ u v : ZMod 2, u * v = 1 → u = 1 by decide) _ (N (colPair hn y c).2) ?_
    refine mul_eq_one_of_annulus (spreadRight_injective (o := o) (k := k)) (x := y)
      (A := vAnnulus c (finRotate _ c)) rfl rfl (colPair_snd_tgt hn y c) (juxt_colPair hn y c)
      (fun p h1 h2 h3 h4 => ?_) ?_
    · rcases eq_colPair_or_eq_rowPair hn h2 (h3.trans h1.symm) with e | e
      · rw [e, juxt_colPair] at h4
        have h5 := congrFun h4 (c, 0)
        rw [vAnnulus_finRotate_apply hn, vAnnulus_finRotate_apply hn, if_pos rfl] at h5
        split_ifs at h5 with h6
        · rw [e, h1, ← show c = p.1.rect.left from h6]
        · exact absurd h5 zero_ne_one
      · rw [e, juxt_rowPair] at h4
        refine absurd h4.symm ?_
        rw [show hAnnulus p.1.rect.bottom (finRotate _ p.1.rect.bottom) =
          fun q => if q.2 = p.1.rect.bottom then (1 : ℤ) else 0 from
            funext (hAnnulus_finRotate_apply hn _)]
        exact vAnnulus_ne_row hn c _ _
    · rw [hcoeff y y _ fun _ a m => vAnnulus_ne_row hn c a m, if_pos rfl]
      have hN : 2 ≤ o + 1 + k := by omega
      have hbinj : ∀ i j : Fin k, (blockLine i : Fin (o + 1 + k)) = blockLine j → i = j :=
        fun i j e => Fin.ext (by simpa [val_blockLine] using congrArg Fin.val e)
      simp only [annulusSum, cornerRing, map_sum, map_add, mapDomainRingHom_apply,
        mapDomain_single, coeff_sum, coeff_add, Finsupp.finsetSum_apply, Finsupp.add_apply,
        coeff_single]
      rw [Finset.sum_eq_single (blockLine c)]
      · have hh : cornerParts o k (hAnnulus (blockLine c) (finRotate _ (blockLine c))) ≠
            spreadRight o k (vAnnulus c (finRotate _ c)) := fun e => by
          refine vAnnulus_ne_row hn c c 1 ((congrArg (fun P => P.2.1) e).symm.trans ?_)
          funext p
          change hAnnulus _ _ _ = _
          rw [hAnnulus_finRotate_apply hN]
          exact if_congr ⟨hbinj _ _, fun e => by rw [e]⟩ rfl rfl
        rw [Finsupp.single_eq_of_ne hh.symm, zero_add, Finsupp.single_apply, if_pos]
        refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_) ?_)
        · change vAnnulus _ _ _ = if p.1 = last o then vAnnulus _ _ _ else 0
          rw [vAnnulus_finRotate_apply hN, vAnnulus_finRotate_apply hn]
          simp only [Fin.ext_iff, val_blockLine, val_castAdd, val_last, Fin.val_zero]
          have := p.1.isLt
          split_ifs <;> omega
        · change vAnnulus _ _ _ = vAnnulus _ _ _
          rw [vAnnulus_finRotate_apply hN, vAnnulus_finRotate_apply hn]
          exact if_congr ⟨hbinj _ _, fun e => by rw [e]⟩ rfl rfl
        · change vAnnulus _ _ _ = 0
          rw [vAnnulus_finRotate_apply hN, if_neg]
          intro e
          have := congrArg Fin.val e
          rw [val_cornerLine, if_pos rfl, val_blockLine] at this
          omega
      · intro i _ hi
        rw [Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne, add_zero]
        · intro e
          have h2 := congrFun (congrArg (fun P => P.2.1) e) (c, c)
          change vAnnulus _ _ _ = vAnnulus _ _ _ at h2
          rw [vAnnulus_finRotate_apply hn, vAnnulus_finRotate_apply hN, if_pos rfl,
            if_neg fun e => hi e.symm] at h2
          exact one_ne_zero h2
        · intro e
          by_cases h : ∃ j, i = blockLine j
          · obtain ⟨j, rfl⟩ := h
            have h2 := congrFun (congrArg (fun P => P.2.1) e) (c, finRotate _ j)
            change vAnnulus _ _ _ = hAnnulus _ _ _ at h2
            rw [vAnnulus_finRotate_apply hn, hAnnulus_finRotate_apply hN, if_pos rfl,
              if_neg fun e => finRotate_ne_self hn (hbinj _ _ e)] at h2
            exact one_ne_zero h2
          · have h2 := congrFun (congrArg (fun P => P.2.1) e) (c, c)
            change vAnnulus _ _ _ = hAnnulus _ _ _ at h2
            rw [vAnnulus_finRotate_apply hn, hAnnulus_finRotate_apply hN, if_pos rfl,
              if_neg fun e => h ⟨c, e.symm⟩] at h2
            exact one_ne_zero h2
      · exact fun h => absurd (Finset.mem_univ _) h
  rw [hK, show N = fun _ => 1 from funext (eq_one_of_cols hsq hn hcol)]

/-- **The entries between strip states** count the rectangles of the two summands. -/
theorem IsCornerSum.cornerRing_apply_strip (x x' : Equiv.Perm (Fin (o + 1)))
    (y y' : Equiv.Perm (Fin k)) :
    cornerRing o k (J (glue true x y) (glue true x' y')) =
      (if y = y' then mapDomainRingHom (ZMod 2) (spreadLeft o k) (cellMatrix (o + 1) x x') else 0) +
      if x = x' then mapDomainRingHom (ZMod 2) (spreadRight o k) (cellMatrix k y y') else 0 := by
  classical
  rw [← chainRectSum_one, ← chainRectSum_one]
  have hself : ∀ {n : ℕ} {P : Type} [AddCommGroup P] (η : (Fin n × Fin n → ℤ) →+ P)
      (z : Equiv.Perm (Fin n)), chainRectSum η (fun _ => 1) z z = 0 := fun η z =>
    Finset.sum_eq_zero fun r hr => if_neg fun h =>
      r.tgt_ne_src (h.trans (mem_filter.1 hr).2.symm)
  by_cases hy : y = y'
  · subst hy
    rw [if_pos rfl, hG.cornerRing_apply_left hJ hJJ hJT]
    split_ifs with hx
    · rw [hself (spreadRight o k), add_zero]
    · rw [add_zero]
  · rw [if_neg hy, zero_add]
    split_ifs with hx
    · subst hx
      exact hG.cornerRing_apply_right hJ hJJ hJT x y y'
    · refine coeff_injective (Finsupp.ext fun p => ?_)
      by_contra h
      rcases hG.exists_of_coeff_strip_ne_zero hJT h with ⟨e, -⟩ | ⟨e, -⟩
      · exact hy e
      · exact hx e

end Diagram

end Grid
